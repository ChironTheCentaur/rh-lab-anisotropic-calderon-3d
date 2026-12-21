/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Challenge: 3D Anisotropic Calderón and Curved 2D Pestov Tensor Rigidity

Self-contained Mathlib-only statements for six landmark theorems:
1. Lee–Uhlmann (1989) / Kohn–Vogelius (1984) global real-analytic 3D anisotropic Calderón uniqueness.
2. Rough `C^{0,α}` 3D anisotropic boundary value determination from weak Dirichlet energies.
3. Exact 2D curved isothermal Pestov identity.
4. Mukhometov–Romanov unattenuated geodesic X-ray injectivity under `K ≤ 0`.
5. Paternain–Salo–Uhlmann (2013) arbitrary-order symmetric tensor X-ray injectivity under `K ≤ 0`.
6. Pestov–Uhlmann (2005) curved 2D symmetric 2-tensor solenoidal injectivity (`f = d^s_{g_μ} w`).
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicCalderon3DChallenge
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
abbrev AnisoMat (d : ℕ) := Rd d → Fin d → Fin d → ℂ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ
def anisoRealToC (A : AnisoMatR 3) : AnisoMat 3 := fun x i j => ((A x i j : ℝ) : ℂ)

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
noncomputable def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ := fderiv ℝ f x (b j)
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
noncomputable def divAnisoOpND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (A : AnisoMat d) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∑ i : Fin d, dirDeriv b i (fun y => ∑ j : Fin d, A y i j * dirDeriv b j u y) x
noncomputable def boxAnisoOutwardFluxND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (A : AnisoMat (m + 1)) (w u : Rd (m + 1) → ℂ) : ℂ :=
  ∑ i : Fin (m + 1), ∫ y in boxCube m L,
    (w (boxPoint b i (L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (L / 2) y) i j * dirDeriv b j u (boxPoint b i (L / 2) y)) -
      w (boxPoint b i (-L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (-L / 2) y) i j * dirDeriv b j u (boxPoint b i (-L / 2) y)))
def HasSameBdryTrace (L : ℝ) (u g : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = g (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = g (boxPoint b3 j (-L / 2) y)

/-- Equal classical anisotropic Dirichlet-to-Neumann maps on `Q_L` for all smooth boundary traces. -/
def HasEqualAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g : R3 → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
    (∃ u₁ : R3 → ℂ, ContDiff ℝ 2 u₁ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) ∧ HasSameBdryTrace L u₁ g) ∧
    (∃ u₂ : R3 → ℂ, ContDiff ℝ 2 u₂ ∧
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) ∧ HasSameBdryTrace L u₂ g) ∧
    (∀ (u₁ u₂ w : R3 → ℂ), ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ → ContDiff ℝ 2 w →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₁) u₁ x = 0) →
      (∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC A₂) u₂ x = 0) →
      HasSameBdryTrace L u₁ g → HasSameBdryTrace L u₂ g →
      boxAnisoOutwardFluxND b3 L (anisoRealToC A₁) w u₁ = boxAnisoOutwardFluxND b3 L (anisoRealToC A₂) w u₂)

noncomputable def anisoWeakEnergy {d : ℕ} (S : Set (Rd d)) (A : AnisoMatR d) (u v : Rd d → ℝ) : ℝ :=
  ∫ x in S, dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))
noncomputable def anisoWeakBilin (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℝ) : ℝ :=
  anisoWeakEnergy (boxSetND b3 L) A u v
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0
def HasSameBdryTraceR (L : ℝ) (u v : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    u (boxPoint b3 j (L / 2) y) = v (boxPoint b3 j (L / 2) y) ∧
    u (boxPoint b3 j (-L / 2) y) = v (boxPoint b3 j (-L / 2) y)
def IsWeakAnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (u : R3 → ℝ) : Prop :=
  ∀ e : R3 → ℝ, ContDiff ℝ 2 e → VanishesBoxBdryR L e → anisoWeakBilin L A u e = 0

/-- Equal weak anisotropic Dirichlet-to-Neumann energies for all `C²` boundary traces on `∂Q_L`. -/
def HasEqualWeakAnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ g : R3 → ℝ, ContDiff ℝ 2 g →
    ∃ u₁ u₂ : R3 → ℝ, ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧
      IsWeakAnisoHarmonic L A₁ u₁ ∧ IsWeakAnisoHarmonic L A₂ u₂ ∧
      HasSameBdryTraceR L u₁ g ∧ HasSameBdryTraceR L u₂ g ∧
      anisoWeakBilin L A₁ u₁ u₁ = anisoWeakBilin L A₂ u₂ u₂

noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)

/-- Gaussian curvature `K = -e^{-2μ} (∂₀² μ + ∂₁² μ)` of `(Q_L², e^{2μ} (dx² + dy²))`. -/
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f
noncomputable def smWeightedSq (L : ℝ) (μ : R2 → ℝ) (w f : R3 → ℝ) : ℝ :=
  smInner L μ (fun p => w p * f p) f
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)
def VanishesBox2D (L : ℝ) (f : R2 → ℝ) : Prop :=
  (∀ y, f (mk2 (L / 2) y) = 0 ∧ f (mk2 (-L / 2) y) = 0) ∧
  (∀ x, f (mk2 x (L / 2)) = 0 ∧ f (mk2 x (-L / 2)) = 0)
noncomputable def fourierCosMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)
noncomputable def fourierSinMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)
noncomputable def twoTensorEval (μ f₀₀ f₀₁ f₁₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-2 * μ (xy2 p)) *
    (f₀₀ (xy2 p) * Real.cos (p 2) ^ 2 +
     2 * f₀₁ (xy2 p) * Real.cos (p 2) * Real.sin (p 2) +
     f₁₁ (xy2 p) * Real.sin (p 2) ^ 2)
noncomputable def symCovDeriv2D (μ w₀ w₁ : R2 → ℝ) (q : R2) : ℝ × ℝ × ℝ :=
  (d2 0 w₀ q - d2 0 μ q * w₀ q + d2 1 μ q * w₁ q,
   (1 / 2) * (d2 0 w₁ q + d2 1 w₀ q) - d2 1 μ q * w₀ q - d2 0 μ q * w₁ q,
   d2 1 w₁ q + d2 0 μ q * w₀ q - d2 1 μ q * w₁ q)

/-- **Lee–Uhlmann (1989) / Kohn–Vogelius (1984):** global real-analytic 3D anisotropic Calderón
uniqueness in boundary normal gauge on any open preconnected domain `U ⊇ B(p₀, r_g)`. -/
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

/-- **Rough `C^{0,α}` 3D Anisotropic Boundary Value Determination:** zero-smoothness Hölder
boundary determination `A₁(p₀) = A₂(p₀)` from equal weak anisotropic Dirichlet energies. -/
theorem rough_holder_aniso_bdry_determination_3D {L α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 - A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 - A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hdtn : HasEqualWeakAnisoDtN L A₁ A₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  sorry

/-- **Pestov (1980):** exact 2D curved isothermal Pestov identity on `[-L/2, L/2]² × S¹`. -/
theorem pestov_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u) :
    smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
        smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) =
      smNormSq L μ (vfV (vfX μ u)) := by
  sorry

/-- **Mukhometov–Romanov / Pestov:** unattenuated geodesic X-ray injectivity under `K ≤ 0`. -/
theorem geodesic_xray_injective_nonpos_curv_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f : R2 → ℝ} (hf : Continuous f) (htrans : ∀ p : R3, vfX μ u p = -f (xy2 p)) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), f (mk2 x y) = 0 := by
  sorry

/-- **Paternain–Salo–Uhlmann (2013):** arbitrary-order symmetric tensor X-ray injectivity (`K ≤ 0`). -/
theorem paternain_salo_uhlmann_tensor_xray_injective_2D {L : ℝ} (hL : 0 < L) (m : ℕ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hdeg : ∀ j : ℕ, m < j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode j (vfX μ u) (mk2 x y) = 0 ∧ fourierSinMode j (vfX μ u) (mk2 x y) = 0) :
    ∀ k : ℕ, max m 1 ≤ k → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode k u (mk2 x y) = 0 ∧ fourierSinMode k u (mk2 x y) = 0 := by
  sorry

/-- **Pestov–Uhlmann (2005):** curved 2D symmetric 2-tensor solenoidal injectivity (`f = d^s_{g_μ} w`, `K ≤ 0`). -/
theorem pestov_uhlmann_2tensor_solenoidal_injective_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f₀₀ f₀₁ f₁₁ : R2 → ℝ} (htrans : ∀ p : R3, vfX μ u p = -twoTensorEval μ f₀₀ f₀₁ f₁₁ p) :
    ∃ w₀ w₁ : R2 → ℝ, ContDiff ℝ 3 w₀ ∧ ContDiff ℝ 3 w₁ ∧
      VanishesBox2D L w₀ ∧ VanishesBox2D L w₁ ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        (f₀₀ (mk2 x y), f₀₁ (mk2 x y), f₁₁ (mk2 x y)) = symCovDeriv2D μ w₀ w₁ (mk2 x y) := by
  sorry

end AnisotropicCalderon3DChallenge
end
