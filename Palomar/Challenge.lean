/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Challenge: 3D Anisotropic Calderón, Curved Pestov Tensor Rigidity, and Partial-Data Uniqueness

Self-contained Mathlib-only definitions and nine flagship theorems in geometric and PDE inverse
problems:

1. `AnisotropicCalderon3DChallenge.real_analytic_anisotropic_calderon_bdryNormal_3D`:
   Lee–Uhlmann (1989) / Kohn–Vogelius (1984) global real-analytic 3D anisotropic Calderón
   uniqueness in boundary normal gauge.
2. `AnisotropicCalderon3DChallenge.rough_holder_aniso_bdry_determination_3D`:
   Zero-smoothness `C^{0,α}` rough Hölder 3D anisotropic boundary value determination from equal
   weak Dirichlet energies.
3. `AnisotropicCalderon3DChallenge.pestov_identity_2D`:
   Exact 2D curved isothermal Pestov commutator identity on `[-L/2, L/2]² × S¹`.
4. `AnisotropicCalderon3DChallenge.geodesic_xray_injective_nonpos_curv_2D`:
   Unattenuated geodesic X-ray injectivity on non-positively curved conformal surfaces (`K ≤ 0`).
5. `AnisotropicCalderon3DChallenge.dksu_curved_anisotropic_calderon_3D_uniqueness`:
   Dos Santos Ferreira–Kenig–Salo–Uhlmann (2009) curved 3D CTA anisotropic Calderón conformal
   uniqueness under `K ≤ 0`.
6. `AnisotropicCalderon3DChallenge.paternain_salo_uhlmann_tensor_xray_injective_2D`:
   Paternain–Salo–Uhlmann (2013) arbitrary-order symmetric tensor X-ray injectivity under `K ≤ 0`.
7. `AnisotropicCalderon3DChallenge.pestov_uhlmann_2tensor_solenoidal_injective_2D`:
   Pestov–Uhlmann (2005) curved 2D symmetric 2-tensor solenoidal injectivity (`f = d^s_{g_μ} w`)
   under `K ≤ 0`.
8. `AnisotropicCalderon3DChallenge.mukhometov_conformal_stability_and_rigidity_3D`:
   Mukhometov (1977) nonlinear 3D conformal stability (`O(√ε)`) and global boundary rigidity in
   arbitrary curvature.
9. `AnisotropicCalderon3DChallenge.bukhgeim_uhlmann_partial_data_uniqueness_3D`:
   Bukhgeim–Uhlmann (2002) half-boundary partial-data 3D Calderón uniqueness from normal-derivative
   measurements on only the 3 front faces `Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AnisotropicCalderon3DChallenge

open MeasureTheory Metric Set _root_.InnerProductSpace Laplacian
open scoped RealInnerProductSpace

/-- `d`-dimensional Euclidean space `ℝᵈ`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- 2-dimensional Euclidean space `ℝ²`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- 3-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Standard orthonormal basis of `ℝ³`. -/
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Standard basis vectors of `ℝ²`. -/
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1

/-- Construct a point `(a, b, c) ∈ ℝ³`. -/
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]

/-- Construct a point `(a, b) ∈ ℝ²`. -/
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]

/-- Point `(y 0, y 1, z) ∈ ℝ³`. -/
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2

/-- Projection `(x, y, θ) ↦ (x, y)` onto the first two coordinates. -/
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)

/-- Projection `(x₀, x₁, x₂) ↦ (x₁, x₂)` onto the last two coordinates. -/
def yz2 (x : R3) : R2 := mk2 (x 1) (x 2)

/-- Complex-valued `d × d` conductivity tensor field on `ℝᵈ`. -/
abbrev AnisoMat (d : ℕ) := Rd d → Fin d → Fin d → ℂ

/-- Real-valued `d × d` conductivity tensor field on `ℝᵈ`. -/
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Embed a real conductivity tensor field into complex tensors. -/
def anisoRealToC (A : AnisoMatR 3) : AnisoMat 3 :=
  fun x i j => ((A x i j : ℝ) : ℂ)

/-- Uniform symmetry and ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

/-- Boundary normal gauge on `S ⊆ ℝ³`: off-diagonal normal entries vanish and tangential
determinant equals `1`. -/
def IsBdryNormalGauge (S : Set R3) (A : AnisoMatR 3) : Prop :=
  ∀ x ∈ S,
    A x 0 2 = 0 ∧ A x 1 2 = 0 ∧ A x 2 0 = 0 ∧ A x 2 1 = 0 ∧
    A x 0 0 * A x 1 1 - A x 0 1 ^ 2 = 1

/-- Measurable coordinate equivalence `(Fin d → ℝ) ≃ᵐ Rd d` induced by orthonormal basis `b`. -/
def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv

/-- Open-closed coordinate cube `(-L/2, L/2]^d`. -/
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)

/-- Point on a face of the cube obtained by inserting coordinate `t` in slot `j`. -/
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)

/-- Axis-aligned box `Q_L(b) = {x ∈ ℝᵈ | ∀ j, ⟪b j, x⟫ ∈ (-L/2, L/2]}`. -/
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}

/-- Directional derivative `∂_{b j} f(x)` for a complex-valued function on `ℝᵈ`. -/
noncomputable def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  fderiv ℝ f x (b j)

/-- Gradient coordinate vector `∇u(x)` of a real-valued function on `ℝᵈ`. -/
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Divergence-form anisotropic operator `div(A ∇u)`. -/
noncomputable def divAnisoOpND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (A : AnisoMat d) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∑ i : Fin d, dirDeriv b i (fun y => ∑ j : Fin d, A y i j * dirDeriv b j u y) x

/-- Outward anisotropic boundary flux `∫_{∂Q_L} w (A ∇u · ν)`. -/
noncomputable def boxAnisoOutwardFluxND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (A : AnisoMat (m + 1)) (w u : Rd (m + 1) → ℂ) : ℂ :=
  ∑ i : Fin (m + 1), ∫ y in boxCube m L,
    (w (boxPoint b i (L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (L / 2) y) i j *
          dirDeriv b j u (boxPoint b i (L / 2) y)) -
      w (boxPoint b i (-L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (-L / 2) y) i j *
          dirDeriv b j u (boxPoint b i (-L / 2) y)))

/-- Matching boundary trace on all six faces of `∂Q_L`. -/
def HasSameBdryTrace (L : ℝ) (u g : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = g (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = g (boxPoint b3 j (-L / 2) y)

/-- Equal classical anisotropic Dirichlet-to-Neumann maps on `Q_L` for all smooth boundary data. -/
def HasEqualAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g : R3 → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
    (∃ u₁ : R3 → ℂ, ContDiff ℝ 2 u₁ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) ∧
      HasSameBdryTrace L u₁ g) ∧
    (∃ u₂ : R3 → ℂ, ContDiff ℝ 2 u₂ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) ∧
      HasSameBdryTrace L u₂ g) ∧
    (∀ (u₁ u₂ w : R3 → ℂ), ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ → ContDiff ℝ 2 w →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) →
      HasSameBdryTrace L u₁ g → HasSameBdryTrace L u₂ g →
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₁) w u₁ =
        boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) w u₂)

/-- Weak anisotropic Dirichlet bilinear form `∫_S ∇uᵀ A ∇v`. -/
noncomputable def anisoWeakEnergy {d : ℕ} (S : Set (Rd d)) (A : AnisoMatR d)
    (u v : Rd d → ℝ) : ℝ :=
  ∫ x in S, dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))

/-- Weak anisotropic bilinear form on `Q_L`. -/
noncomputable def anisoWeakBilin (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℝ) : ℝ :=
  anisoWeakEnergy (boxSetND b3 L) A u v

/-- Real-valued function vanishing on all six faces of `∂Q_L`. -/
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Matching real-valued boundary trace on all six faces of `∂Q_L`. -/
def HasSameBdryTraceR (L : ℝ) (u v : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = v (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = v (boxPoint b3 j (-L / 2) y)

/-- Weak `A`-harmonicity against all `C²` test functions vanishing on `∂Q_L`. -/
def IsWeakAnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (u : R3 → ℝ) : Prop :=
  ∀ e : R3 → ℝ, ContDiff ℝ 2 e → VanishesBoxBdryR L e → anisoWeakBilin L A u e = 0

/-- Equal weak anisotropic Dirichlet-to-Neumann energies for all `C²` boundary traces on `∂Q_L`. -/
def HasEqualWeakAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ g : R3 → ℝ, ContDiff ℝ 2 g →
    ∃ u₁ u₂ : R3 → ℝ, ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧
      IsWeakAnisoHarmonic L A₁ u₁ ∧ IsWeakAnisoHarmonic L A₂ u₂ ∧
      HasSameBdryTraceR L u₁ g ∧ HasSameBdryTraceR L u₂ g ∧
      anisoWeakBilin L A₁ u₁ u₁ = anisoWeakBilin L A₂ u₂ u₂

/-- Real directional derivative along `b3 j` on `ℝ³`. -/
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)

/-- Real directional derivative along `e2 k` on `ℝ²`. -/
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)

/-- Exact Gaussian curvature `K = -e^{-2μ} (∂₀² μ + ∂₁² μ)` of the conformal metric
`g_μ = e^{2μ} (dx² + dy²)`. -/
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

/-- Vertical angular vector field `V = ∂_θ` on the unit sphere bundle `S M₀ ≅ Q_L² × S¹`. -/
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p

/-- Geodesic vector field `X_μ` on the unit sphere bundle of `(Q_L², e^{2μ} I₂)`. -/
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)

/-- Liouville `L²` inner product on the unit sphere bundle `S M₀` with volume `e^{2μ} dx dy dθ`. -/
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))

/-- Squared Liouville `L²` norm on `S M₀`. -/
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f

/-- Weighted Liouville quadratic form `∫∫∫ w f² e^{2μ} dx dy dθ`. -/
noncomputable def smWeightedSq (L : ℝ) (μ : R2 → ℝ) (w f : R3 → ℝ) : ℝ :=
  smInner L μ (fun p => w p * f p) f

/-- Pestov admissibility on `[-L/2, L/2]² × S¹`: `2π`-periodic in `θ` and vanishing on
`∂([-L/2, L/2]²) × S¹`. -/
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)

/-- Complex-cast square root `√(γ(x))` of a real conductivity factor. -/
noncomputable def realCondSqrt {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Curved 3D conformally transversally anisotropic (CTA) Laplace–Beltrami operator
`Δ_g v = ∂₀² v + e^{-2μ(x₁, x₂)} (∂₁² v + ∂₂² v)`. -/
noncomputable def ctaLaplacian (μ : R2 → ℝ) (v : R3 → ℂ) (x : R3) : ℂ :=
  dirDeriv b3 0 (dirDeriv b3 0 v) x +
    ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
      (dirDeriv b3 1 (dirDeriv b3 1 v) x + dirDeriv b3 2 (dirDeriv b3 2 v) x)

/-- Curved 3D CTA Liouville potential `q_c = Δ_g(√c) / √c`. -/
noncomputable def ctaPotential (μ : R2 → ℝ) (c : R3 → ℝ) (x : R3) : ℂ :=
  ctaLaplacian μ (realCondSqrt c) x / realCondSqrt c x

/-- Partial 1D Fourier transform along the Euclidean `x₀`-axis on `[-L/2, L/2]`. -/
noncomputable def partialFourierX0 (L : ℝ) (f : R3 → ℂ) (lam : ℝ) (y : R2) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2),
    Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * f (mk3 x₀ (y 0) (y 1))

/-- Vanishing on the boundary of `[-L/2, L/2]²`. -/
def VanishesBox2D (L : ℝ) (f : R2 → ℝ) : Prop :=
  (∀ y, f (mk2 (L / 2) y) = 0 ∧ f (mk2 (-L / 2) y) = 0) ∧
  (∀ x, f (mk2 x (L / 2)) = 0 ∧ f (mk2 x (-L / 2)) = 0)

/-- `k`-th angular cosine Fourier mode on `S M₀`. -/
noncomputable def fourierCosMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)

/-- `k`-th angular sine Fourier mode on `S M₀`. -/
noncomputable def fourierSinMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)

/-- Evaluation of a symmetric 2-tensor `(f₀₀, f₀₁, f₁₁)` on unit tangent vectors of `g_μ`. -/
noncomputable def twoTensorEval (μ f₀₀ f₀₁ f₁₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-2 * μ (xy2 p)) *
    (f₀₀ (xy2 p) * Real.cos (p 2) ^ 2 +
     2 * f₀₁ (xy2 p) * Real.cos (p 2) * Real.sin (p 2) +
     f₁₁ (xy2 p) * Real.sin (p 2) ^ 2)

/-- Exact Riemannian symmetric covariant derivative `d^s_{g_μ} w` of a covector field `w = (w₀, w₁)`
on `(Q_L², g_μ = e^{2μ} (dx² + dy²))`. -/
noncomputable def symCovDeriv2D (μ w₀ w₁ : R2 → ℝ) (q : R2) : ℝ × ℝ × ℝ :=
  (d2 0 w₀ q - d2 0 μ q * w₀ q + d2 1 μ q * w₁ q,
   (1 / 2) * (d2 0 w₁ q + d2 1 w₀ q) - d2 1 μ q * w₀ q - d2 0 μ q * w₁ q,
   d2 1 w₁ q + d2 0 μ q * w₀ q - d2 1 μ q * w₁ q)

/-- Mukhometov incoming boundary upper bound `h ≤ ε` on `∂_- S M₀` and `h = 0` on `∂_+ S M₀`. -/
def IsIncomingUpperBound (L ε : ℝ) (h : R3 → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
    (0 ≤ Real.cos θ → h (mk3 (L / 2) y θ) = 0) ∧
    (Real.cos θ ≤ 0 → h (mk3 (L / 2) y θ) ≤ ε) ∧
    (Real.cos θ ≤ 0 → h (mk3 (-L / 2) y θ) = 0) ∧
    (0 ≤ Real.cos θ → h (mk3 (-L / 2) y θ) ≤ ε)) ∧
  (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
    (0 ≤ Real.sin θ → h (mk3 x (L / 2) θ) = 0) ∧
    (Real.sin θ ≤ 0 → h (mk3 x (L / 2) θ) ≤ ε) ∧
    (Real.sin θ ≤ 0 → h (mk3 x (-L / 2) θ) = 0) ∧
    (0 ≤ Real.sin θ → h (mk3 x (-L / 2) θ) ≤ ε))

/-- Complex-valued function vanishing on the closed faces of `∂Q_L`. -/
def VanishesOnBoxBdry3D (L : ℝ) (u : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    u (boxPoint b3 j (L / 2) y) = 0 ∧ u (boxPoint b3 j (-L / 2) y) = 0

/-- Squared `L²` normal-derivative norm on only the 3 front faces `Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}`
(half of `∂Q_L`, zero measurements on the 3 back faces `Γ_-`). -/
noncomputable def frontFaceBdryNormSq (L : ℝ) (u : R3 → ℂ) : ℝ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L, ‖dirDeriv b3 j u (boxPoint b3 j (L / 2) y)‖ ^ 2

/-- **Global Real-Analytic 3D Anisotropic Calderón Uniqueness in Boundary Normal Gauge
(Lee–Uhlmann 1989 / Kohn–Vogelius 1984):**
if smooth uniformly elliptic `3 × 3` conductivities `A₁, A₂` are real-analytic on an open
preconnected domain `U ⊆ ℝ³` containing `B(p₀, r_g)` (`p₀ = (x₀, -L/2)` on the bottom face of
`Q_L`), lie in boundary normal gauge on `B(p₀, r_g)`, and have equal classical Dirichlet-to-Neumann
maps on `Q_L`, then `A₁ x = A₂ x` for every `x ∈ U`. -/
theorem real_analytic_anisotropic_calderon_bdryNormal_3D {L c_min C_max r_g : ℝ}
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
    (hdtn : HasEqualAnisoDtN L A₁ A₂) :
    ∀ x ∈ U, A₁ x = A₂ x := by
  sorry

/-- **Rough `C^{0,α}` 3D Anisotropic Boundary Value Determination (Zero Smoothness on `A₁, A₂`):**
if two continuous uniformly elliptic `3 × 3` conductivities `A₁, A₂` are `C^{0,α}` (`0 < α ≤ 1`) at
a boundary point `p₀ = (x₀, -L/2)` on the bottom face of `Q_L`, satisfy the boundary normal gauge
at `p₀`, and share equal weak anisotropic Dirichlet energies on `C²` boundary data
(`HasEqualWeakAnisoDtN L A₁ A₂`), then `A₁(p₀) = A₂(p₀)`. -/
theorem rough_holder_aniso_bdry_determination_3D {L α c_min C_max L_A : ℝ}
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
    (hdtn : HasEqualWeakAnisoDtN L A₁ A₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  sorry

/-- **Exact 2D Curved Isothermal Pestov Identity (Pestov 1980):**
for every `C³` conformal metric `g_μ = e^{2μ} (dx² + dy²)` on `[-L/2, L/2]²` and every `C³`
Pestov-admissible function `u` on `[-L/2, L/2]² × S¹`,
`‖X (V u)‖_μ² + ‖X u‖_μ² - ∫∫∫ K (V u)² e^{2μ} = ‖V (X u)‖_μ²`,
where `K(x, y) = -e^{-2μ(x, y)} (∂₀² μ + ∂₁² μ)` is the exact Gaussian curvature. -/
theorem pestov_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u) :
    smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
        smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) =
      smNormSq L μ (vfV (vfX μ u)) := by
  sorry

/-- **Unattenuated Geodesic X-Ray Injectivity on Non-Positively Curved Conformal Surfaces:**
if `K = -e^{-2μ} Δμ ≤ 0` on `[-L/2, L/2]²` and a `C³` Pestov-admissible function `u` solves the
geodesic transport equation `X_μ u = -f(x, y)` (independent of `θ`), then `f = 0` on
`[-L/2, L/2]²`. -/
theorem geodesic_xray_injective_nonpos_curv_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f : R2 → ℝ} (hf : Continuous f)
    (htrans : ∀ p : R3, vfX μ u p = -f (xy2 p)) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), f (mk2 x y) = 0 := by
  sorry

/-- **Curved-Manifold DKSU (2009) 3D Anisotropic Calderón Conformal Uniqueness:**
on a curved 3D CTA manifold `(Q_L, g_c = c(x)² (dx₀² + e^{2μ(x₁, x₂)} (dx₁² + dx₂²)))` whose
transversal 2D metric `g₀ = e^{2μ} I₂` has nonpositive Gaussian curvature `K ≤ 0`, if two positive
`C²` conformal factors `c₁, c₂` agree on `∂Q_L` and for every small frequency `|λ| < ε`
(`ε² D² ≤ 2`) the real and imaginary parts of `partialFourierX0 L (q₁ - q₂) λ` lie in the range of
the attenuated geodesic transport operator `X_μ + λ` on `C³` Pestov-admissible functions satisfying
the geodesic-flow Poincaré inequality with constant `D`, then `c₁ x = c₂ x` for every `x ∈ Q_L`. -/
theorem dksu_curved_anisotropic_calderon_3D_uniqueness {L D ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hεD : ε ^ 2 * D ^ 2 ≤ 2)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y))
    (hpot_trans : ∀ lam : ℝ, |lam| < ε →
      (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
        smNormSq L μ (vfV u_re) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
        smNormSq L μ u_re ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
        ∀ p : R3, vfX μ u_re p + lam * u_re p =
          -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (xy2 p)).re) ∧
      (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
        smNormSq L μ (vfV u_im) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
        smNormSq L μ u_im ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
        ∀ p : R3, vfX μ u_im p + lam * u_im p =
          -(partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (xy2 p)).im)) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  sorry

/-- **Paternain–Salo–Uhlmann (2013) Arbitrary-Order Symmetric Tensor X-Ray Injectivity (`K ≤ 0`):**
for every tensor order `m : ℕ`, every `C³` conformal surface `(Q_L², e^{2μ} I₂)` with nonpositive
Gaussian curvature `K ≤ 0` on `[-L/2, L/2]²`, and every `C³` Pestov-admissible function `u` whose
geodesic derivative `X_μ u` has angular Fourier degree `≤ m`, every angular Fourier mode of `u` of
order `k ≥ max m 1` vanishes identically on `[-L/2, L/2]²`. -/
theorem paternain_salo_uhlmann_tensor_xray_injective_2D {L : ℝ} (hL : 0 < L) (m : ℕ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hdeg : ∀ j : ℕ, m < j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode j (vfX μ u) (mk2 x y) = 0 ∧ fourierSinMode j (vfX μ u) (mk2 x y) = 0) :
    ∀ k : ℕ, max m 1 ≤ k →
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        fourierCosMode k u (mk2 x y) = 0 ∧ fourierSinMode k u (mk2 x y) = 0 := by
  sorry

/-- **Pestov–Uhlmann (2005) Curved 2D Symmetric 2-Tensor Solenoidal Injectivity (`K ≤ 0`):**
on any non-positively curved conformal surface `(Q_L², g_μ = e^{2μ} I₂)` (`K ≤ 0`), if a `C³`
Pestov-admissible function `u` solves the curved 2-tensor geodesic transport equation
`X_μ u = -f(v, v)` for a symmetric 2-tensor `f = (f₀₀, f₀₁, f₁₁)`, then `f = d^s_{g_μ} w` on
`[-L/2, L/2]²` for an explicit `C³` covector field `w = (w₀, w₁)` vanishing on `∂([-L/2, L/2]²)`. -/
theorem pestov_uhlmann_2tensor_solenoidal_injective_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f₀₀ f₀₁ f₁₁ : R2 → ℝ}
    (htrans : ∀ p : R3, vfX μ u p = -twoTensorEval μ f₀₀ f₀₁ f₁₁ p) :
    ∃ w₀ w₁ : R2 → ℝ, ContDiff ℝ 3 w₀ ∧ ContDiff ℝ 3 w₁ ∧
      VanishesBox2D L w₀ ∧ VanishesBox2D L w₁ ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        (f₀₀ (mk2 x y), f₀₁ (mk2 x y), f₁₁ (mk2 x y)) =
          symCovDeriv2D μ w₀ w₁ (mk2 x y) := by
  sorry

/-- **3D Slicewise Nonlinear Mukhometov (1977) Conformal Stability (`O(√ε)`) and Boundary Rigidity:**
for 3D `C²` conformal exponents `μ₁, μ₂ : ℝ³ → ℝ` on `[-L/2, L/2]³` (arbitrary curvature) whose 2D
slices `q ↦ μᵢ(x₀, q₀, q₁)` satisfy the Mukhometov incoming travel-time upper bound `ε ≥ 0`,
`‖e^{μ₁} - e^{μ₂}‖_{L²(Q_L³)} ≤ √(8 L² e^{μ_max} / π) √ε`, and when `ε = 0`, `μ₁ = μ₂` everywhere on
`[-L/2, L/2]³`. -/
theorem mukhometov_conformal_stability_and_rigidity_3D {L μ_min μ_max ε : ℝ}
    (hL : 0 < L) (hε : 0 ≤ ε)
    {μ₁ μ₂ : R3 → ℝ} (hμ₁ : ContDiff ℝ 2 μ₁) (hμ₂ : ContDiff ℝ 2 μ₂)
    (hμ₁_bd : ∀ x : R3, μ_min ≤ μ₁ x ∧ μ₁ x ≤ μ_max)
    (hμ₂_bd : ∀ x : R3, μ_min ≤ μ₂ x ∧ μ₂ x ≤ μ_max)
    (hslices : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2),
      let m₁ : R2 → ℝ := fun q => μ₁ (mk3 x₀ (q 0) (q 1))
      let m₂ : R2 → ℝ := fun q => μ₂ (mk3 x₀ (q 0) (q 1))
      ∃ τ₁ u₁₂ τ₂ u₂₁ : R3 → ℝ,
        ContDiff ℝ 1 τ₁ ∧ ContDiff ℝ 1 u₁₂ ∧ ContDiff ℝ 1 τ₂ ∧ ContDiff ℝ 1 u₂₁ ∧
        (∀ x y θ, τ₁ (mk3 x y (θ + 2 * Real.pi)) = τ₁ (mk3 x y θ)) ∧
        (∀ x y θ, u₁₂ (mk3 x y (θ + 2 * Real.pi)) = u₁₂ (mk3 x y θ)) ∧
        (∀ x y θ, τ₂ (mk3 x y (θ + 2 * Real.pi)) = τ₂ (mk3 x y θ)) ∧
        (∀ x y θ, u₂₁ (mk3 x y (θ + 2 * Real.pi)) = u₂₁ (mk3 x y θ)) ∧
        (∀ p : R3, vfX m₁ τ₁ p = -1) ∧
        (∀ p : R3, vfX m₁ u₁₂ p = -Real.exp (m₂ (xy2 p) - m₁ (xy2 p))) ∧
        (∀ p : R3, vfX m₂ τ₂ p = -1) ∧
        (∀ p : R3, vfX m₂ u₂₁ p = -Real.exp (m₁ (xy2 p) - m₂ (xy2 p))) ∧
        IsIncomingUpperBound L ε (fun p => τ₁ p - u₁₂ p) ∧
        IsIncomingUpperBound L ε (fun p => τ₂ p - u₂₁ p)) :
    Real.sqrt (∫ x₀ in (-L / 2)..(L / 2), ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2) ≤
      Real.sqrt (8 * L ^ 2 * Real.exp μ_max / Real.pi) * Real.sqrt ε ∧
    (ε = 0 → ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ x₁ ∈ Set.Icc (-L / 2) (L / 2),
      ∀ x₂ ∈ Set.Icc (-L / 2) (L / 2), μ₁ (mk3 x₀ x₁ x₂) = μ₂ (mk3 x₀ x₁ x₂)) := by
  sorry

/-- **Bukhgeim–Uhlmann (2002) Half-Boundary Partial-Data 3D Calderón Uniqueness:**
for any `L > 0` and any two continuous bounded potentials `q₁, q₂ : ℝ³ → ℂ` on `Q_L = (-L/2, L/2]³`
(with `q₂ - q₁` supported in `Q_L` and `C¹`), if the half-boundary Dirichlet-to-Neumann normal
derivatives on only the 3 front faces `Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}` agree (`frontFaceBdryNormSq = 0`)
for a `C²` CGO solution family probing every positive-octant unit direction `ω` orthogonal to
frequencies in `closedBall (mk3 1 (-1) 0) (1/2)`, then `q₁ x = q₂ x` for every `x ∈ Q_L`. -/
theorem bukhgeim_uhlmann_partial_data_uniqueness_3D
    {L c M_q M_d C_u C_v C_r : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hMq : 0 ≤ M_q) (hMd : 0 < M_d)
    (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hCr : 0 ≤ C_r)
    {q₁ q₂ : R3 → ℂ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_bd : ∀ x ∈ boxSetND b3 L, ‖q₁ x‖ ≤ M_q)
    (hqd_bd : ∀ x ∈ boxSetND b3 L, ‖q₂ x - q₁ x‖ ≤ M_d)
    (hdiff_c1 : ContDiff ℝ 1 (fun x => q₂ x - q₁ x))
    (hdiff_supp : ∀ x : R3, x ∉ boxSetND b3 L → q₂ x - q₁ x = 0)
    (hcgo : ∀ (ζ ω : R3), ζ ∈ Metric.closedBall (mk3 1 (-1) 0) (1 / 2) →
      ‖ω‖ = 1 → (∀ j : Fin 3, (1 / 20 : ℝ) ≤ ω j) → ⟪ω, ζ⟫ = 0 →
      ∀ (τ : ℝ), max 1 (max (c * L * Real.sqrt 3) (2 * M_q / Real.sqrt c)) ≤ τ →
        ∃ (u₁ u₂ v₁ r : R3 → ℂ),
          ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧ ContDiff ℝ 2 v₁ ∧ Continuous r ∧
          (∀ x ∈ boxSetND b3 L, -laplacian u₁ x + q₁ x * u₁ x = 0) ∧
          (∀ x ∈ boxSetND b3 L, -laplacian u₂ x + q₂ x * u₂ x = 0) ∧
          (∀ x ∈ boxSetND b3 L, -laplacian v₁ x + q₁ x * v₁ x = 0) ∧
          VanishesOnBoxBdry3D L (fun x => u₁ x - u₂ x) ∧
          (∀ x ∈ boxSetND b3 L, ‖u₂ x‖ ≤ C_u * Real.exp (-τ * ⟪ω, x⟫)) ∧
          (∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
            ‖v₁ (boxPoint b3 j s y)‖ ≤ C_v * Real.exp (τ * ⟪ω, boxPoint b3 j s y⟫)) ∧
          (∀ x ∈ boxSetND b3 L, u₂ x * v₁ x =
            Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) * (1 + r x)) ∧
          (∀ x ∈ boxSetND b3 L, ‖r x‖ ≤ C_r / τ) ∧
          frontFaceBdryNormSq L (fun x => u₁ x - u₂ x) = 0) :
    ∀ x ∈ boxSetND b3 L, q₁ x = q₂ x := by
  sorry

end AnisotropicCalderon3DChallenge

end
