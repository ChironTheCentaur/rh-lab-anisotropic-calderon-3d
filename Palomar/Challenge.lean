/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Non-Vacuous `H¹(Q_L)` Sobolev 3D Anisotropic Calderón Recovery and Gauge Invariance

Ten self-contained Mathlib-only theorems uniting the nonlinear non-vacuous Hilbert Sobolev
energy space `H¹(Q_L)` with weak conormal Dirichlet-to-Neumann (DtN) pairing on the 3D cube
`Q_L = (-L/2, L/2]³` (with zero globally `C²` Dirichlet solvability hypotheses):

1. `exists_unique_weakAnisoDirichletLift_and_corner_trace`: Lax–Milgram weak `H¹(Q_L)` Dirichlet
   solvability for every continuous uniformly elliptic conductivity `A` and every `G ∈ H¹(Q_L)`,
   explicitly witnessed on the upper-corner squared-distance trace `‖x - (L/2, L/2, L/2)‖²`.
2. `hasEqualWeakH1AnisoDtN_pushforward`: Tartar boundary-fixing diffeomorphism gauge invariance
   `Λ_{Φ_* A} = Λ_A` in the weak `H¹(Q_L)` conormal DtN pairing (non-vacuity witness).
3. `rough_holder_aniso_bdry_determination_3D_H1`: rough `C^{0,α}` 3D anisotropic boundary value
   determination `A₁(p₀) = A₂(p₀)` from `HasEqualWeakH1AnisoDtN`.
4. `real_analytic_anisotropic_calderon_bdryNormal_3D_H1`: Lee–Uhlmann (1989) / Kohn–Vogelius (1984)
   global real-analytic 3D anisotropic Calderón uniqueness in boundary normal gauge from
   `HasEqualWeakH1AnisoDtN`.
5. `real_analytic_anisotropic_calderon_up_to_diffeo_3D_H1`: global real-analytic 3D anisotropic
   Calderón uniqueness up to boundary-fixing diffeomorphism from `HasEqualWeakH1AnisoDtN`.
6. `kohn_vogelius_piecewise_analytic_aniso_3D_H1`: Kohn–Vogelius piecewise real-analytic background
   and jump-inclusion recovery from `HasEqualWeakH1AnisoDtN`.
7. `traceRev3_gauge_and_norm_bridge_3D`: exact 3D trace-reversal bijection, Pythagorean Frobenius
   identity, and spatial gauge-to-potential equivalence `traceRev3 (Dv + Dvᵀ - (div v) I₃) = -2 d^s v`.
8. `linearized_aniso_calderon_exact_recon_and_stability_3D`: closed-form Sharafutdinov–Lagrange
   solenoidal reconstruction from 3 explicit harmonic CGO probe pairings and explicit Frobenius
   stability with constant `sharafutdinovConst 2 / (π⁴ ‖ξ‖⁴)`.
9. `linearized_aniso_calderon_kernel_characterization_3D`: exact two-way kernel characterization
   `ker Λ'_{I₃} = {Dv + Dvᵀ - (div v) I₃}` (Fourier gauge completeness and Saint-Venant vanishing).
10. `linearized_aniso_calderon_solenoidal_uniqueness_3D`: solenoidal `L²` uniqueness in `ker Λ'_{I₃}`.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicCalderon3DChallenge
open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace FourierTransform BigOperators Matrix

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Uniform symmetry and ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

/-- Boundary normal gauge on `S ⊆ ℝ³`: off-diagonal normal entries vanish and tangential det = 1. -/
def IsBdryNormalGauge (S : Set R3) (A : AnisoMatR 3) : Prop :=
  ∀ x ∈ S,
    A x 0 2 = 0 ∧ A x 1 2 = 0 ∧ A x 2 0 = 0 ∧ A x 2 1 = 0 ∧
    A x 0 0 * A x 1 1 - A x 0 1 ^ 2 = 1

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- `U ∈ L²(Q_L; ℝ⁴)` represents the `H¹(Q_L)` jet `(u, ∇u)` of `u : R3 → ℝ`. -/
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

/-- Hilbert Sobolev space `H¹(Q_L)` defined via distributional integration by parts against all
`C²` test functions vanishing on `∂Q_L`. -/
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the `H¹`-norm closure of `C²` functions vanishing on `∂Q_L`. -/
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

/-- Weak anisotropic energy bilinear form `∫_{Q_L} (∇U)ᵀ A (∇V) dx` on `H¹(Q_L)`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- `U ∈ H¹(Q_L)` is weakly `A`-harmonic: `∀ E ∈ H¹₀(Q_L), ∫_{Q_L} (∇U)ᵀ A (∇E) dx = 0`. -/
def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Smooth upper-corner squared-distance trace `g(x) = ‖x - (L/2, L/2, L/2)‖²` on `Q_L`, which
admits no globally `C²` harmonic extension on the cube but admits a unique weak `H¹(Q_L)` lift. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

/-- **Non-vacuous weak conormal `H¹(Q_L)` DtN equality (`Λ_{A₁} = Λ_{A₂}`):**
for every `C²` boundary data `g, h` with `H¹(Q_L)` jets `G, H`, the unique weak `A₁`- and
`A₂`-harmonic `H¹(Q_L)` Dirichlet lifts `U₁, U₂ ∈ G + H¹₀(Q_L)` satisfy
`∫_{Q_L} (∇U₁)ᵀ A₁ (∇H) dx = ∫_{Q_L} (∇U₂)ᵀ A₂ (∇H) dx`. -/
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

noncomputable def clmToMat {d : ℕ} (L : Rd d →L[ℝ] Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i
noncomputable def pushforwardMatAt {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)
noncomputable def pushforwardAniso {d : ℕ} (Ψ : Rd d → Rd d)
    (J : Rd d → Matrix (Fin d) (Fin d) ℝ) (A : AnisoMatR d) (y : Rd d) :
    Matrix (Fin d) (Fin d) ℝ :=
  pushforwardMatAt (J (Ψ y)) (A (Ψ y))
noncomputable def anisoWeakEnergy {d : ℕ} (S : Set (Rd d)) (A : AnisoMatR d)
    (u v : Rd d → ℝ) : ℝ :=
  ∫ x in S, dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))
noncomputable def anisoWeakBilin (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℝ) : ℝ :=
  anisoWeakEnergy (boxSetND b3 L) A u v
noncomputable def anisoJumpCond (A_bg : AnisoMatR 3) (c : ℝ) (D : Set R3) : AnisoMatR 3 :=
  fun x => (1 + D.indicator (fun _ => c) x) • A_bg x
noncomputable def greenHarmonic3D (z x : R3) : ℝ := ‖x - z‖⁻¹

/-- Complex-valued `m`-tensor field on `ℝᵈ` indexed by `Fin m → Fin d`. -/
abbrev SymTensor (m d : ℕ) := Rd d → (Fin m → Fin d) → ℂ

/-- Directional derivative `∂_j f(x) = Df(x)(b j)` along orthonormal basis vector `b j`. -/
def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  fderiv ℝ f x (b j)

/-- Symmetry predicate for `m`-tensors under index permutations `σ ∈ S_m`. -/
def IsSymTensor {m d : ℕ} (T : (Fin m → Fin d) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin d), T (idx ∘ σ) = T idx

/-- Tensor-power matrix action `(A^{⊗ m} T)(i₁,...,i_m) = ∑_j T(j) ∏_k A_{i_k, j_k}`. -/
def tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (T : (Fin m → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ∑ j : Fin m → Fin d, T j * ∏ k : Fin m, A (idx k) (j k)

/-- Squared Frobenius norm `‖T‖_F² = ∑_{idx} ‖T idx‖²` of an `m`-tensor on `ℝᵈ`. -/
def tensorFrobSq {m d : ℕ} (T : (Fin m → Fin d) → ℂ) : ℝ :=
  ∑ idx : Fin m → Fin d, ‖T idx‖ ^ 2

/-- Symmetric covariant derivative `d^s : Sym^m → Sym^{m+1}`. -/
def symDeriv {m d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (v : SymTensor m d) :
    SymTensor (m + 1) d :=
  fun x idx =>
    ((m + 1 : ℂ)⁻¹) *
      ∑ p : Fin (m + 1), dirDeriv b (idx p) (fun y => v y (idx ∘ p.succAbove)) x

/-- Orthogonal projection matrix onto `ξ^⊥` in `ℂ^{d × d}`: `P_{ij} = δ_{ij} - ξ̂_i ξ̂_j`. -/
def projPerpMat {d : ℕ} (ξ : Rd d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)

/-- Coordinate-free solenoidal projection `T^s = P_{ξ^⊥}^{⊗ m} T` on `m`-tensors. -/
def solProjM (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin m → Fin d) → ℂ) :
    (Fin m → Fin d) → ℂ :=
  tensorMap (projPerpMat ξ) T

/-- 3D skew-symmetric cross-product matrix `C_ξ` representing `v ↦ ξ × v`. -/
def crossMat3C (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(ξ 2 : ℂ), (ξ 1 : ℂ);
     (ξ 2 : ℂ), 0, -(ξ 0 : ℂ);
     -(ξ 1 : ℂ), (ξ 0 : ℂ), 0]

/-- 3D Saint-Venant / Kröner–Beltrami incompatibility operator `Inc_m = (C_ξ)^{⊗ m}` in Fourier space. -/
def saintVenantM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (crossMat3C ξ) T

/-- Orthonormal frame matrix `U_{ai} = (b a)_i` for an orthonormal basis `b` of `ℝ³`. -/
def frameMat (b : OrthonormalBasis (Fin 3) ℝ R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a i => (b a i : ℂ)

/-- Count of `1`-entries in a multi-index `idx : Fin m → Fin 3`. -/
def countOnes {m : ℕ} (idx : Fin m → Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin m => idx k = 1)).card

/-- Explicit closed-form Lagrange reconstruction weights for order-`m` tensor tomography. -/
def lagrangeWeight (m : ℕ) (k r : Fin (m + 1)) : ℂ :=
  ((m.choose k.1 : ℂ)⁻¹) * ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
    (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (fun j : Fin (m + 1) => (j : ℂ)) r).coeff
      k.1

/-- Closed-form reconstruction of the frame components of `solProjM m ξ T` from `m + 1` transverse probes. -/
def sharafutdinovReconFrame (m : ℕ) (vals : Fin (m + 1) → ℂ) (idx : Fin m → Fin 3) : ℂ :=
  if ∀ i : Fin m, idx i ≠ 2 then
    ∑ r : Fin (m + 1),
      lagrangeWeight m ⟨countOnes idx, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ r *
        vals r
  else 0

/-- Closed-form Sharafutdinov solenoidal reconstruction operator mapping `m + 1` transverse probe
values to the full 3D solenoidal tensor `solProjM m ξ T`. -/
def sharafutdinovRecon3D (m : ℕ) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (vals : Fin (m + 1) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (frameMat b)ᴴ (sharafutdinovReconFrame m vals)

/-- Explicit closed-form order-`m` Sharafutdinov `L²` stability constant. -/
def sharafutdinovConst (m : ℕ) : ℝ :=
  ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * ∑ r : Fin (m + 1), ‖lagrangeWeight m k r‖ ^ 2

/-- Trace of a 3D `2`-tensor `T : (Fin 2 → Fin 3) → ℂ`. -/
def tensorTrace3 (T : (Fin 2 → Fin 3) → ℂ) : ℂ :=
  ∑ k : Fin 3, T ![k, k]

/-- 3D trace-reversal linear map `T ↦ tr(T) I₃ - T` on `2`-tensors. -/
def traceRev3 (T : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then tensorTrace3 T else 0) - T idx

/-- Inverse of `traceRev3` in 3D: `S ↦ (1/2) tr(S) I₃ - S`. -/
def traceRev3Inv (S : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then (2 : ℂ)⁻¹ * tensorTrace3 S else 0) - S idx

/-- Linearized diffeomorphism gauge tensor `δA_v = Dv + Dvᵀ - (div v) I`. -/
def anisoGaugeTensor {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (v : Fin d → Rd d → ℂ) (x : Rd d) (i j : Fin d) : ℂ :=
  dirDeriv b j (v i) x + dirDeriv b i (v j) x -
    if i = j then ∑ k : Fin d, dirDeriv b k (v k) x else 0

/-- Spatial linearized diffeomorphism gauge `2`-tensor `Dv + Dvᵀ - (div v) I₃` as a `SymTensor 2 3`. -/
def anisoGaugeSym2 (v : Fin 3 → R3 → ℂ) : SymTensor 2 3 :=
  fun x idx => anisoGaugeTensor b3 v x (idx 0) (idx 1)

/-- Fourier-space linearized anisotropic diffeomorphism gauge symbol at wavevector `ξ ∈ ℝ³`. -/
def fourierAnisoGauge (ξ : R3) (w : Fin 3 → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (ξ (idx 0) : ℂ) * w (idx 1) + (ξ (idx 1) : ℂ) * w (idx 0) -
    if idx 0 = idx 1 then ∑ k : Fin 3, (ξ k : ℂ) * w k else 0

/-- Linearized 3D anisotropic Calderón DtN bilinear pairing `Λ'_{I₃}(H)[u₁, u₂]` at `A₀ = I₃`. -/
def linCalderonPair (L : ℝ) (H : SymTensor 2 3) (u₁ u₂ : R3 → ℂ) : ℂ :=
  ∫ x in boxSetND b3 L,
    ∑ i : Fin 3, ∑ j : Fin 3,
      H x ![i, j] * dirDeriv b3 i u₁ x * dirDeriv b3 j u₂ x

/-- First entire harmonic CGO plane wave `u₁(x) = exp(-i ⟨π ξ + i π ‖ξ‖ η, x⟩)`. -/
def cgoHarmWave1 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(Real.pi * ‖ξ‖) • η, x⟫ : ℝ) : ℂ)))

/-- Second entire harmonic CGO plane wave `u₂(x) = exp(-i ⟨π ξ - i π ‖ξ‖ η, x⟩)`. -/
def cgoHarmWave2 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(-(Real.pi * ‖ξ‖)) • η, x⟫ : ℝ) : ℂ)))

/-- Explicit unit orthogonal partner direction in `span(b 0, b 1)` for Sharafutdinov probe index `r`. -/
def probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (-(r : ℝ) • b 0 + b 1)


/-- **Unconditional `H¹(Q_L)` Lax–Milgram Weak Dirichlet Solver & Explicit Corner-Trace Witness:**
for every `L > 0` and every continuous uniformly elliptic symmetric conductivity `A`, every
`G ∈ H¹(Q_L)` admits a unique weak `A`-harmonic Dirichlet lift `U ∈ G + H¹₀(Q_L)`, explicitly
instantiated on the upper-corner squared-distance trace `cornerSqTrace L`. -/
theorem exists_unique_weakAnisoDirichletLift_and_corner_trace {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    (∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L) ∧
    (∃ G : H1Ambient L, IsH1Jet L (cornerSqTrace L) G ∧
      ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L) := by
  sorry

/-- **Tartar Boundary-Fixing Diffeomorphism Gauge Invariance in `H¹(Q_L)`:**
for any `C²` boundary-fixing diffeomorphism `Φ : Q_L → Q_L` with `C²` inverse `Ψ`, the pushed
anisotropic conductivity `Φ_* A` and `A` have identical weak `H¹(Q_L)` conormal DtN pairings. -/
theorem hasEqualWeakH1AnisoDtN_pushforward {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {Φ Ψ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (himg : Φ '' boxSetND b3 L = boxSetND b3 L) (hinj : Set.InjOn Φ (boxSetND b3 L))
    (hleft : ∀ x ∈ boxSetND b3 L, Ψ (Φ x) = x)
    (hright : ∀ x ∈ boxSetND b3 L, Φ (Ψ x) = x)
    (hdet : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ x).det ≠ 0)
    (hfixΦ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hfixΨ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    {Atilde : AnisoMatR 3}
    (hAtilde_eq : Atilde = pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A)
    (hAtilde_cont : ∀ i j : Fin 3, Continuous (fun x => Atilde x i j))
    (hE_tilde : IsAnisoElliptic c_min C_max Atilde) :
    HasEqualWeakH1AnisoDtN L Atilde A := by
  sorry

/-- **Non-Vacuous `H¹(Q_L)` Rough `C^{0,α}` 3D Anisotropic Boundary Determination:**
zero-smoothness Hölder boundary determination `A₁(p₀) = A₂(p₀)` from equal weak `H¹(Q_L)`
conormal DtN pairings. -/
theorem rough_holder_aniso_bdry_determination_3D_H1 {L α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  sorry

/-- **Non-Vacuous `H¹(Q_L)` Global Real-Analytic 3D Anisotropic Calderón Uniqueness (Lee–Uhlmann
1989 / Kohn–Vogelius 1984):** global real-analytic uniqueness in boundary normal gauge from equal
weak `H¹(Q_L)` conormal DtN pairings. -/
theorem real_analytic_anisotropic_calderon_bdryNormal_3D_H1 {L c_min C_max r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    ∀ x ∈ U, A₁ x = A₂ x := by
  sorry

/-- **Non-Vacuous `H¹(Q_L)` Global Real-Analytic 3D Anisotropic Calderón Uniqueness Up to
Boundary-Fixing Diffeomorphism:** pushforward-gauge uniqueness from equal weak `H¹(Q_L)` conormal
DtN pairings. -/
theorem real_analytic_anisotropic_calderon_up_to_diffeo_3D_H1
    {L c_min C_max r_g : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hΦ₁_c2 : ContDiff ℝ 2 Φ₁) (hΨ₁_c2 : ContDiff ℝ 2 Ψ₁)
    (hΦ₂_c2 : ContDiff ℝ 2 Φ₂) (hΨ₂_c2 : ContDiff ℝ 2 Ψ₂)
    (himg₁ : Φ₁ '' boxSetND b3 L = boxSetND b3 L) (hinj₁ : Set.InjOn Φ₁ (boxSetND b3 L))
    (hleft₁ : ∀ x ∈ boxSetND b3 L, Ψ₁ (Φ₁ x) = x)
    (hright₁ : ∀ x ∈ boxSetND b3 L, Φ₁ (Ψ₁ x) = x)
    (hdet₁ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₁ x).det ≠ 0)
    (hΦ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (himg₂ : Φ₂ '' boxSetND b3 L = boxSetND b3 L) (hinj₂ : Set.InjOn Φ₂ (boxSetND b3 L))
    (hleft₂ : ∀ x ∈ boxSetND b3 L, Ψ₂ (Φ₂ x) = x)
    (hright₂ : ∀ x ∈ boxSetND b3 L, Φ₂ (Ψ₂ x) = x)
    (hdet₂ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₂ x).det ≠ 0)
    (hΦ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hAtilde₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j))
    (hAtilde₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j))
    (hAtilde₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j) U)
    (hAtilde₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j) U)
    (hEtilde₁ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hEtilde₂ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    ∀ x ∈ U,
      pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x =
      pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x := by
  sorry

/-- **Non-Vacuous `H¹(Q_L)` Kohn–Vogelius Piecewise Real-Analytic + Jump-Inclusion Recovery:**
recovers real-analytic anisotropic background conductivity from equal weak `H¹(Q_L)` conormal DtN
pairings together with jump-amplitude, nested-inclusion, and Isakov exposed-inclusion uniqueness. -/
theorem kohn_vogelius_piecewise_analytic_aniso_3D_H1 {L c_min C_max C₀ r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hC_max : 0 ≤ C_max) (hC₀ : 0 ≤ C₀) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁_bg A₂_bg : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁_bg x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂_bg x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁_bg x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂_bg x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁_bg) (hE₂ : IsAnisoElliptic c_min C_max A₂_bg)
    (hA₁_b : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₁_bg x i j| ≤ C₀)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁_bg)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂_bg)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁_bg A₂_bg)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (heq_jump : anisoWeakBilin L (anisoJumpCond A₁_bg c₁ D₁) (fun x => x 0) (fun x => x 0) =
      anisoWeakBilin L (anisoJumpCond A₁_bg c₂ D₂) (fun x => x 0) (fun x => x 0)) :
    (∀ x ∈ U, A₁_bg x = A₂_bg x) ∧
    (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
    (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0) ∧
    (∀ {d₀ ε₀ M : ℝ}, 0 < d₀ → 0 < ε₀ → 0 ≤ M → ∀ {x_star ν : R3}, ‖ν‖ = 1 →
      (∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖) →
      (∀ ε, 0 < ε → ε < ε₀ → Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ →
        |anisoWeakEnergy D₁ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν)) -
          anisoWeakEnergy D₂ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν))| ≤ M) →
      False) := by
  sorry


/-- **3D Trace-Reversal Isomorphism, Pythagorean Frobenius Norm & Spatial Gauge-to-Potential Bridge:**
`traceRev3` and `traceRev3Inv` are mutual inverses satisfying
`‖traceRev3 H‖_F² = ‖H‖_F² + |tr(H)|²`, and `traceRev3` maps the linearized diffeomorphism gauge
tensor `Dv + Dvᵀ - (div v) I₃` identically to `-2 d^s v` (the potential kernel of 3D 2-tensor X-ray
tomography). -/
theorem traceRev3_gauge_and_norm_bridge_3D :
    (∀ H : (Fin 2 → Fin 3) → ℂ,
      traceRev3Inv (traceRev3 H) = H ∧
      tensorFrobSq (traceRev3 H) = tensorFrobSq H + ‖tensorTrace3 H‖ ^ 2) ∧
    (∀ (v : Fin 3 → R3 → ℂ) (x : R3),
      traceRev3 (anisoGaugeSym2 v x) =
        (-2 : ℂ) • symDeriv b3 (fun y (i : Fin 1 → Fin 3) => v (i 0) y) x) := by
  sorry

/-- **Closed-Form Solenoidal Reconstruction & Explicit Pointwise Stability in Linearized 3D
Anisotropic Calderón:**
for every `ξ ≠ 0` and orthonormal frame `b` with `b 2 = ‖ξ‖⁻¹ • ξ`, the solenoidal part
`solProjM 2 ξ (𝓕 (traceRev3 H) ξ)` is recovered identically in closed form from 3 explicit harmonic
CGO linearized DtN pairings, with explicit Frobenius stability constant
`sharafutdinovConst 2 / (π⁴ ‖ξ‖⁴)`. -/
theorem linearized_aniso_calderon_exact_recon_and_stability_3D {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND b3 L → ∀ idx, H x idx = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    sharafutdinovRecon3D 2 b
        (fun r : Fin 3 =>
          (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            linCalderonPair L H
              (cgoHarmWave1 ξ (probeOrthDir b r))
              (cgoHarmWave2 ξ (probeOrthDir b r))) =
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) ∧
    tensorFrobSq (solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ)) ≤
      (sharafutdinovConst 2 / (Real.pi ^ 4 * ‖ξ‖ ^ 4)) *
        ∑ r : Fin 3,
          ‖linCalderonPair L H
            (cgoHarmWave1 ξ (probeOrthDir b r))
            (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2 := by
  sorry

/-- **Exact Two-Way Kernel Characterization of Linearized 3D Anisotropic Calderón
(`ker Λ'_{I₃} = {Dv + Dvᵀ - (div v) I₃}`):**
every `C²` boundary-vanishing vector field `v` generates `anisoGaugeSym2 v ∈ ker Λ'_{I₃}`, and
conversely every integrable symmetric `2`-tensor `H ∈ ker Λ'_{I₃}` supported in `Q_L` has vanishing
solenoidal projection and Saint-Venant incompatibility tensor and equals `fourierAnisoGauge ξ w` at
EVERY nonzero frequency `ξ ∈ ℝ³`. -/
theorem linearized_aniso_calderon_kernel_characterization_3D {L : ℝ} (hL : 0 < L) :
    (∀ (v : Fin 3 → R3 → ℂ), (∀ i, ContDiff ℝ 2 (v i)) →
      (∀ (i j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        v i (boxPoint b3 j (L / 2) y) = 0 ∧
        v i (boxPoint b3 j (-L / 2) y) = 0) →
      ∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
      (∀ x ∈ boxSetND b3 L,
        ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₁) x = 0) →
      (∀ x ∈ boxSetND b3 L,
        ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₂) x = 0) →
      linCalderonPair L (anisoGaugeSym2 v) u₁ u₂ = 0) ∧
    (∀ (H : SymTensor 2 3),
      (∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume) →
      (∀ x : R3, IsSymTensor (H x)) →
      (∀ x : R3, x ∉ boxSetND b3 L → ∀ idx, H x idx = 0) →
      (∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
        (∀ x ∈ boxSetND b3 L,
          ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₁) x = 0) →
        (∀ x ∈ boxSetND b3 L,
          ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₂) x = 0) →
        linCalderonPair L H u₁ u₂ = 0) →
      ∀ ξ : R3, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
        saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
        ∃ w : Fin 3 → ℂ, (fun idx => 𝓕 (fun x => H x idx) ξ) = fourierAnisoGauge ξ w) := by
  sorry

/-- **Solenoidal `L²` Uniqueness for Linearized 3D Anisotropic Calderón:**
if an `L¹ ∩ L²` symmetric `2`-tensor perturbation `H` supported in `Q_L` lies in `ker Λ'_{I₃}` and
its trace-reversal `traceRev3 H` is solenoidal, then `H =ᵐ[volume] 0`. -/
theorem linearized_aniso_calderon_solenoidal_uniqueness_3D {L : ℝ} (hL : 0 < L)
    {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hH2 : ∀ idx : Fin 2 → Fin 3, MemLp (fun x => H x idx) 2 volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND b3 L → ∀ idx, H x idx = 0)
    (hker : ∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
      (∀ x ∈ boxSetND b3 L,
        ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₁) x = 0) →
      (∀ x ∈ boxSetND b3 L,
        ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₂) x = 0) →
      linCalderonPair L H u₁ u₂ = 0)
    (hsol : ∀ ξ : R3, ξ ≠ 0 →
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) =
        fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) :
    ∀ idx : Fin 2 → Fin 3, (fun x => H x idx) =ᵐ[volume] 0 := by
  sorry

end AnisotropicCalderon3DChallenge
end
