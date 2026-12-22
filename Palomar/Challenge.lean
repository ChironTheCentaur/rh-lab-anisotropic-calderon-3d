/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Non-Vacuous `H¹(Q_L)` Sobolev 3D Anisotropic Calderón Recovery and Gauge Invariance

Six self-contained Mathlib-only theorems formulated strictly in the non-vacuous Hilbert Sobolev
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
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicCalderon3DChallenge
open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace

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

end AnisotropicCalderon3DChallenge
end
