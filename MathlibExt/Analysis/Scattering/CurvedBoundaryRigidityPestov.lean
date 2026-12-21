/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-!
# Curved-Manifold Boundary Rigidity via Santaló, Mukhometov & 2D Pestov Tomography

Formalizes four landmark geometric inverse-problem theorems on curved Riemannian surfaces
`(Q_L, g_μ = e^{2μ(x, y)} (dx² + dy²))` (`Q_L = [-L/2, L/2]²`) and 3D conformal slices:

1. **Isothermal Geodesic Flow, Riemannian Length & Exact Santaló Formula (`Section 1`):**
   - `confMat2`, `IsIsothermalGeodesic`, `isothermalGeodesic_speed_eq_one`,
     `isothermalGeodesic_riemCurveLen_eq`, `hasDerivAt_along_isothermalGeodesic`,
     `integral_vfX_along_isothermalGeodesic`: exact unit-speed parametrization, conformal length
     ratio `L_{g_{μ₂}}(γ) = ∫ e^{μ₂ - μ₁}`, and transport chain rule `d/dt (u ∘ (γ, θ)) = X_μ u`.
   - `geodesicBdryFlux`, `liouville_divergence_flux_2D`, `santalo_integral_identity_2D`,
     `santalo_volume_identity_2D`: exact curved-manifold Liouville divergence theorem and
     Santaló volume formula `2π ∫_{Q_L} e^{2μ} dx dy = -geodesicBdryFlux L μ τ` with ZERO
     curvature sign restriction.

2. **Global Nonlinear Mukhometov (1977) Conformal Boundary Rigidity & `O(√ε)` Stability —
   Zero Curvature Restriction (`Section 2`):**
   - `mukhometov_conformal_defect_identity_2D`: exact global nonlinear identity
     `2π ∫_{Q_L} (e^{μ₁} - e^{μ₂})² dx dy = -Φ_{μ₁}(τ₁ - u₁₂) - Φ_{μ₂}(τ₂ - u₂₁)`.
   - `IsIncomingUpperBound`, `neg_geodesicBdryFlux_le_of_incoming_bound`,
     `mukhometov_conformal_stability_2D`: explicit nonlinear `O(√ε)` stability
     `‖e^{μ₁} - e^{μ₂}‖_{L²(Q_L)} ≤ √(8 L e^{μ_max} / π) √ε` and
     `‖μ₁ - μ₂‖_{L²(Q_L)} ≤ e^{-μ_min} √(8 L e^{μ_max} / π) √ε` for arbitrary curvature sign.
   - `mukhometov_conformal_boundary_rigidity_2D`: global nonlinear conformal boundary rigidity
     (`μ₁ = μ₂` everywhere on `Q_L` when `ε = 0`).
   - `mukhometov_conformal_stability_and_rigidity_3D`: 3D slicewise conformal stability
     `O(√ε)` and uniqueness on `[-L/2, L/2]³`.

3. **Curved-Surface Pestov Tensor Tomography: Exact 1-Form Stability, Guillemin–Kazhdan Mode
   Identity, Pestov–Uhlmann 2-Tensor Rigidity & Paternain–Salo–Uhlmann All-Order `m`-Tensor
   Solenoidal Injectivity under `K ≤ 0` (`Section 3`):**
   - `oneFormEval`, `pestov_1form_exact_stability_2D` (`‖X V u‖_μ² + ‖r‖_μ² ≤ ‖V r‖_μ²` with
     exact cancellation of cross terms!), and `pestov_1form_potential_rigidity_2D`
     (`I_1 α = 0 ⟹ α = d u₀`, `u₀|_{∂Q_L} = 0`).
   - `modeEnergy2D`, `etaPlusC`, `etaPlusS`, `etaMinusC`, `etaMinusS`, `modeLift`,
     `pestov_guillemin_kazhdan_mode_identity_2D`: exact Guillemin–Kazhdan mode energy identity
     `‖η_-^{(k)}(a, b)‖² - ‖η_+^{(k)}(a, b)‖² = (k/2) ∫∫ K (a² + b²) e^{2μ} dx dy`
     for EVERY `k ≥ 1`, proved directly from `pestov_identity_2D`.
   - `etaMinus_zero_implies_zero_2D`: exact Dirichlet kernel vanishing for `η_-^{(k)}`.
   - `fourierZeroMode`, `fourierCosMode`, `fourierSinMode`, `fourier_mode_recurrence_2D`,
     `modeEnergy_etaMinus_tendsto_zero_2D`: exact `θ`-Fourier decomposition of `X u` for ANY
     `C³` Pestov-admissible function `u` (no finite-degree hypothesis!) and `O(1/k²)` mode decay.
   - `paternain_salo_uhlmann_tensor_xray_injective_2D`: Paternain–Salo–Uhlmann (2013) all-order
     `m`-tensor solenoidal geodesic X-ray injectivity under `K ≤ 0` (every Fourier mode `k ≥ m`
     of `u` vanishes identically on `Q_L`!).
   - `twoTensorEval`, `symCovDeriv2D`, `pestov_uhlmann_2tensor_solenoidal_injective_2D`: exact
     curved-surface Pestov–Uhlmann (2005) linearized boundary rigidity (`X u = -f ⟹ ∃ w ∈ C³`
     vanishing on `∂Q_L` with `f = d^s_g w`, using exact Christoffel symbols of `g = e^{2μ} I₂`).

4. **Capstone (`Section 4`):** `curved_boundary_rigidity_pestov_capstone`.

### Honest Mathematical Scope
- Global nonlinear boundary rigidity for *general* simple 2D surfaces (Pestov–Uhlmann 2005) requires
  additionally recovering the conformal class (complex structure / scattering relation up to
  diffeomorphism); the nonlinear results here recover arbitrary conformal metrics `g = e^{2μ} I₂`
  globally with zero curvature sign restriction (Mukhometov 1977), while the linearized symmetric
  2-tensor and all-order `m`-tensor results hold for arbitrary non-positively curved conformal
  surfaces `K ≤ 0` (Pestov–Uhlmann 2005; Paternain–Salo–Uhlmann 2013).
- Global nonlinear boundary rigidity in dimension `d ≥ 3` without foliation/convexity or
  conformal structure remains open in general.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

/-! ## Private calculus & integral helper lemmas -/

private lemma mk3_eq_lin (x y θ : ℝ) :
    mk3 x y θ = x • b3 0 + y • b3 1 + θ • b3 2 := by
  ext j; match j with
  | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
  | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
  | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]

private lemma mk2_eq_lin (x y : ℝ) :
    mk2 x y = x • e2 0 + y • e2 1 := by
  ext j; match j with
  | 0 => simp [mk2, e2_apply_00, e2_apply_10]
  | 1 => simp [mk2, e2_apply_01, e2_apply_11]

private lemma continuous_mk3_prod :
    Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
      fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 :=
    funext fun p => mk3_eq_lin p.1.1 p.1.2 p.2
  rw [heq]; fun_prop

private lemma continuous_mk2_prod :
    Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 :=
    funext fun p => mk2_eq_lin p.1 p.2
  rw [heq]; fun_prop

private lemma contDiff_dR' {n : ℕ} {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) (j : Fin 3) :
    ContDiff ℝ n (dR j u) := by
  have hf := hu.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp hf

private lemma contDiff_d2' {n : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (k : Fin 2) :
    ContDiff ℝ n (d2 k f) := by
  have hd := hf.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (e2 k)).contDiff.comp hd

private lemma hasDerivAt_comp_line' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact hfd.comp_hasDerivAt 0 hl

private lemma dR_add' {u v : R3 → ℝ} {p : R3} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z + v z) p = dR j u p + dR j v p := by
  unfold dR; rw [fderiv_fun_add hu hv]; rfl

private lemma dR_neg' {u : R3 → ℝ} {p : R3} (j : Fin 3) :
    dR j (fun z => -u z) p = -dR j u p := by
  unfold dR; rw [fderiv_fun_neg]; rfl

private lemma dR_mul' {u v : R3 → ℝ} {p : R3} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z * v z) p = dR j u p * v p + u p * dR j v p := by
  unfold dR
  have h := (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  change fderiv ℝ (u * v) p (b3 j) = _
  rw [h]; simp [mul_comm, add_comm]

private lemma d2_add' {u v : R2 → ℝ} {q : R2} (hu : DifferentiableAt ℝ u q)
    (hv : DifferentiableAt ℝ v q) (k : Fin 2) :
    d2 k (fun z => u z + v z) q = d2 k u q + d2 k v q := by
  unfold d2; rw [fderiv_fun_add hu hv]; rfl

private lemma d2_mul' {u v : R2 → ℝ} {q : R2} (hu : DifferentiableAt ℝ u q)
    (hv : DifferentiableAt ℝ v q) (k : Fin 2) :
    d2 k (fun z => u z * v z) q = d2 k u q * v q + u q * d2 k v q := by
  unfold d2
  have h := (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  change fderiv ℝ (u * v) q (e2 k) = _
  rw [h]; simp [mul_comm, add_comm]

private lemma d2_exp' {f : R2 → ℝ} {q : R2} (hf : DifferentiableAt ℝ f q) (k : Fin 2) :
    d2 k (fun z => Real.exp (f z)) q = d2 k f q * Real.exp (f q) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (f (q + t • e2 k)))
      (d2 k (fun z => Real.exp (f z)) q) 0 :=
    hasDerivAt_comp_line' (v := e2 k) hf.exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (f (q + t • e2 k)))
      (d2 k f q * Real.exp (f q)) 0 := by
    simpa [d2, zero_smul, add_zero, mul_comm] using (hasDerivAt_comp_line' (v := e2 k) hf).exp
  exact h1.unique h2

private lemma d2_const_mul' {f : R2 → ℝ} {q : R2} (c : ℝ) (hf : DifferentiableAt ℝ f q)
    (k : Fin 2) : d2 k (fun z => c * f z) q = c * d2 k f q := by
  unfold d2; rw [fderiv_const_mul hf c]; rfl

private lemma int_add_cont {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, (f x + g x)) = (∫ x in a..b, f x) + (∫ x in a..b, g x) :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma int_sub_cont {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, (f x - g x)) = (∫ x in a..b, f x) - (∫ x in a..b, g x) :=
  intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma cont_param_int {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ => f p.1 p.2)) (a b : ℝ) :
    Continuous (fun x : α => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hf a b

private lemma double_int_add_cont {L : ℝ} {F G : R2 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (F (mk2 x y) + G (mk2 x y))) =
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), F (mk2 x y)) +
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), G (mk2 x y)) := by
  have cF := cont_param_int (f := fun x y => F (mk2 x y)) (hF.comp continuous_mk2_prod)
    (-L / 2) (L / 2)
  have cG := cont_param_int (f := fun x y => G (mk2 x y)) (hG.comp continuous_mk2_prod)
    (-L / 2) (L / 2)
  rw [← int_add_cont cF cG]
  refine intervalIntegral.integral_congr fun x _ => int_add_cont
    ((hF.comp continuous_mk2_prod).comp ((continuous_const (y := x)).prodMk continuous_id))
    ((hG.comp continuous_mk2_prod).comp ((continuous_const (y := x)).prodMk continuous_id))

private lemma double_int_sub_cont {L : ℝ} {F G : R2 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (F (mk2 x y) - G (mk2 x y))) =
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), F (mk2 x y)) -
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), G (mk2 x y)) := by
  have cF := cont_param_int (f := fun x y => F (mk2 x y)) (hF.comp continuous_mk2_prod)
    (-L / 2) (L / 2)
  have cG := cont_param_int (f := fun x y => G (mk2 x y)) (hG.comp continuous_mk2_prod)
    (-L / 2) (L / 2)
  rw [← int_sub_cont cF cG]
  refine intervalIntegral.integral_congr fun x _ => int_sub_cont
    ((hF.comp continuous_mk2_prod).comp ((continuous_const (y := x)).prodMk continuous_id))
    ((hG.comp continuous_mk2_prod).comp ((continuous_const (y := x)).prodMk continuous_id))

private lemma hasDerivAt_sin_mul (c θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (c * t)) (c * Real.cos (c * θ)) θ := by
  have h : HasDerivAt (fun t : ℝ => c * t) c θ := by
    simpa using (hasDerivAt_id θ).const_mul c
  convert h.sin using 1; ring

private lemma hasDerivAt_cos_mul (c θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (c * t)) (-c * Real.sin (c * θ)) θ := by
  have h : HasDerivAt (fun t : ℝ => c * t) c θ := by
    simpa using (hasDerivAt_id θ).const_mul c
  convert h.cos using 1; ring

private lemma dR_xy2_comp' {f : R2 → ℝ} {p : R3} (hf : DifferentiableAt ℝ f (xy2 p)) (j : Fin 3) :
    dR j (fun z => f (xy2 z)) p =
      match j with
      | 0 => d2 0 f (xy2 p)
      | 1 => d2 1 f (xy2 p)
      | 2 => 0 := by
  have hcomp : DifferentiableAt ℝ (fun z => f (xy2 z)) p :=
    hf.comp p (contDiff_xy2.differentiable (by simp) p)
  have h1 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 j)))
      (dR j (fun z => f (xy2 z)) p) 0 :=
    hasDerivAt_comp_line' (v := b3 j) hcomp
  match j with
  | 0 =>
    have hline : (fun t : ℝ => xy2 (p + t • b3 0)) = fun t => xy2 p + t • e2 0 := by
      funext t; ext a; match a with
      | 0 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_00]
      | 1 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_01]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 0))) (d2 0 f (xy2 p)) 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 0))) = fun t => f (xy2 p + t • e2 0) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_comp_line' (v := e2 0) hf
    exact h1.unique h2
  | 1 =>
    have hline : (fun t : ℝ => xy2 (p + t • b3 1)) = fun t => xy2 p + t • e2 1 := by
      funext t; ext a; match a with
      | 0 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_10]
      | 1 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_11]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 1))) (d2 1 f (xy2 p)) 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 1))) = fun t => f (xy2 p + t • e2 1) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_comp_line' (v := e2 1) hf
    exact h1.unique h2
  | 2 =>
    have hline : (fun t : ℝ => xy2 (p + t • b3 2)) = fun _ => xy2 p := by
      funext t; ext a; match a with
      | 0 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
    have h2 : HasDerivAt (fun t : ℝ => f (xy2 (p + t • b3 2))) 0 0 := by
      rw [show (fun t : ℝ => f (xy2 (p + t • b3 2))) = fun _ => f (xy2 p) from
        congrArg (f ∘ ·) hline]
      exact hasDerivAt_const 0 _
    exact h1.unique h2

private lemma dR_cos_mul_p2 (c : ℝ) (j : Fin 3) (p : R3) :
    dR j (fun z => Real.cos (c * z 2)) p =
      if j = 2 then -c * Real.sin (c * p 2) else 0 := by
  have hc : ContDiff ℝ 1 (fun z : R3 => Real.cos (c * z 2)) :=
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (c * (p + t • b3 j) 2))
      (dR j (fun z => Real.cos (c * z 2)) p) 0 :=
    hasDerivAt_comp_line' (v := b3 j) (hc.differentiable one_ne_zero p)
  match j with
  | 0 =>
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (c * (p + t • b3 0) 2)) 0 0 := by
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.cos (c * p 2))
    simpa using h1.unique h2
  | 1 =>
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (c * (p + t • b3 1) 2)) 0 0 := by
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.cos (c * p 2))
    simpa using h1.unique h2
  | 2 =>
    have hlin : HasDerivAt (fun t : ℝ => c * (p 2 + t)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (c * (p + t • b3 2) 2))
        (-c * Real.sin (c * p 2)) 0 := by
      have heq : (fun t : ℝ => Real.cos (c * (p + t • b3 2) 2)) =
          fun t => Real.cos (c * (p 2 + t)) := funext fun t => by
        simp [b3, EuclideanSpace.basisFun_apply]
      rw [heq]
      convert hlin.cos using 1; simp; ring
    simpa using h1.unique h2

private lemma dR_sin_mul_p2 (c : ℝ) (j : Fin 3) (p : R3) :
    dR j (fun z => Real.sin (c * z 2)) p =
      if j = 2 then c * Real.cos (c * p 2) else 0 := by
  have hs : ContDiff ℝ 1 (fun z : R3 => Real.sin (c * z 2)) :=
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (c * (p + t • b3 j) 2))
      (dR j (fun z => Real.sin (c * z 2)) p) 0 :=
    hasDerivAt_comp_line' (v := b3 j) (hs.differentiable one_ne_zero p)
  match j with
  | 0 =>
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (c * (p + t • b3 0) 2)) 0 0 := by
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.sin (c * p 2))
    simpa using h1.unique h2
  | 1 =>
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (c * (p + t • b3 1) 2)) 0 0 := by
      simpa [b3, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (Real.sin (c * p 2))
    simpa using h1.unique h2
  | 2 =>
    have hlin : HasDerivAt (fun t : ℝ => c * (p 2 + t)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (c * (p + t • b3 2) 2))
        (c * Real.cos (c * p 2)) 0 := by
      have heq : (fun t : ℝ => Real.sin (c * (p + t • b3 2) 2)) =
          fun t => Real.sin (c * (p 2 + t)) := funext fun t => by
        simp [b3, EuclideanSpace.basisFun_apply]
      rw [heq]
      convert hlin.sin using 1; simp; ring
    simpa using h1.unique h2

private lemma d2_comm' {f : R2 → ℝ} (hf : ContDiff ℝ 2 f) (q : R2) :
    d2 0 (d2 1 f) q = d2 1 (d2 0 f) q := by
  have hsym := (hf.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero q
  have hcomp : ∀ k : Fin 2, fderiv ℝ (d2 k f) q =
      (ContinuousLinearMap.apply ℝ ℝ (e2 k)).comp (fderiv ℝ (fderiv ℝ f) q) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ (e2 k)).hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv
  unfold d2
  rw [show fderiv ℝ (fun x => fderiv ℝ f x (e2 1)) q = fderiv ℝ (d2 1 f) q from rfl,
    show fderiv ℝ (fun x => fderiv ℝ f x (e2 0)) q = fderiv ℝ (d2 0 f) q from rfl,
    hcomp 1, hcomp 0]
  exact hsym.eq (e2 0) (e2 1)

private lemma intervalIntegral_swap_2' {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hle : ∀ u v s t : ℝ, u ≤ v → s ≤ t →
      (∫ x in u..v, ∫ y in s..t, F x y) = ∫ y in s..t, ∫ x in u..v, F x y :=
    fun u v s t huv hst => by
      simp_rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hst]
      have hcomp : IsCompact (Set.Icc u v ×ˢ Set.Icc s t) := isCompact_Icc.prod isCompact_Icc
      have hint : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Ioc u v)).prod (volume.restrict (Set.Ioc s t))) := by
        rw [Measure.prod_restrict]
        exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle a b c d hab hcd
  · simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [hle a b d c hab hdc]
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a c d hba hcd]
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c,
      intervalIntegral.integral_neg, neg_neg]
    rw [hle b a d c hba hdc]

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero' {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) :
    ∀ x ∈ Set.Icc a b, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x / 2) (half_pos hpos)
  set u : ℝ := max a (x - δ / 2)
  set v : ℝ := min b (x + δ / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hlow : ∀ t ∈ Set.Icc u v, g x / 2 ≤ g t := fun t ht => by
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have h2 : t ≤ x + δ / 2 := le_trans ht.2 (min_le_right _ _)
      constructor <;> linarith
    have hgt := hball hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith
  have hsplit1 : (∫ t in a..b, g t) = (∫ t in a..u, g t) + ∫ t in u..b, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ t in u..b, g t) = (∫ t in u..v, g t) + ∫ t in v..b, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have h1 : 0 ≤ ∫ t in a..u, g t :=
    intervalIntegral.integral_nonneg hau fun t ht => hnn t ⟨ht.1, le_trans ht.2 (huv.le.trans hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, g t :=
    intervalIntegral.integral_nonneg hvb fun t ht => hnn t ⟨(hau.trans huv.le).trans ht.1, ht.2⟩
  have h2 : (v - u) * (g x / 2) ≤ ∫ t in u..v, g t := by
    have hc : ∫ _t in u..v, (g x / 2) = (v - u) * (g x / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
      (hg.intervalIntegrable _ _) hlow
  have h2pos : 0 < (v - u) * (g x / 2) := mul_pos (sub_pos.mpr huv) (half_pos hpos)
  linarith

private lemma eq_zero_on_square_of_double_integral_eq_zero {L : ℝ} (hL : 0 < L)
    {G : R2 → ℝ} (hG : Continuous G) (hnn : ∀ q : R2, 0 ≤ G q)
    (hint : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), G (mk2 x y) = 0) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), G (mk2 x y) = 0 := by
  have hGc : Continuous (fun p : ℝ × ℝ => G (mk2 p.1 p.2)) := hG.comp continuous_mk2_prod
  have hGx : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), G (mk2 x y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc _ _
  have hGx0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∫ y in (-L / 2)..(L / 2), G (mk2 x y) = 0 :=
    eq_zero_on_Icc_of_intervalIntegral_eq_zero' (by linarith) hGx
      (fun _ _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => hnn _) hint
  intro x hx y hy
  exact eq_zero_on_Icc_of_intervalIntegral_eq_zero' (by linarith)
    (hGc.comp ((continuous_const (y := x)).prodMk continuous_id))
    (fun _ _ => hnn _) (hGx0 x hx) y hy

/-! ## Section 1: Isothermal Geodesic Flow, Riemannian Length & Exact Santaló Identity -/

section CurvedSantaloAndGeodesicFlow

/-- 2D conformal Riemannian metric matrix `g_μ(q) = e^{2μ(q)} I₂` in isothermal coordinates. -/
noncomputable def confMat2 (μ : R2 → ℝ) : AnisoMatR 2 :=
  fun q => Real.exp (2 * μ q) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Unit-speed isothermal geodesic ODE system `(γ(t), θ(t))` on `[a, b]` for `g_μ = e^{2μ} I₂`:
`γ₀' = e^{-μ} cos θ`, `γ₁' = e^{-μ} sin θ`, `θ' = e^{-μ} (-μ_x sin θ + μ_y cos θ)`. -/
def IsIsothermalGeodesic (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiff ℝ 1 γ ∧ ContDiff ℝ 1 θ ∧
    ∀ t ∈ Set.Icc a b,
      deriv (fun s => γ s 0) t = Real.exp (-μ (γ t)) * Real.cos (θ t) ∧
      deriv (fun s => γ s 1) t = Real.exp (-μ (γ t)) * Real.sin (θ t) ∧
      deriv θ t = Real.exp (-μ (γ t)) *
        (-d2 0 μ (γ t) * Real.sin (θ t) + d2 1 μ (γ t) * Real.cos (θ t))

private lemma deriv_coord_eq {γ : ℝ → R2} (hγ : ContDiff ℝ 1 γ) (j : Fin 2) (t : ℝ) :
    deriv (fun s => γ s j) t = (deriv γ t) j := by
  have h1 : HasDerivAt (fun s => γ s j) ((deriv γ t) j) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt
  exact h1.deriv

/-- **Instantaneous Conformal Speed along an Isothermal Geodesic:**
a `g_{μ₁}`-geodesic has instantaneous `g_{μ₂}`-speed `e^{μ₂(γ(t)) - μ₁(γ(t))}` (and speed `1`
when `μ₂ = μ₁`). -/
theorem isothermalGeodesic_speed_eq {μ₁ μ₂ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} {a b : ℝ}
    (hgeo : IsIsothermalGeodesic μ₁ γ θ a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    riemSpeed (confMat2 μ₂) (γ t) (deriv γ t) = Real.exp (μ₂ (γ t) - μ₁ (γ t)) := by
  obtain ⟨hγ, _, hode⟩ := hgeo
  obtain ⟨h0, h1, _⟩ := hode t ht
  rw [deriv_coord_eq hγ 0 t] at h0
  rw [deriv_coord_eq hγ 1 t] at h1
  unfold riemSpeed confMat2
  have hquad : dotProduct (deriv γ t).ofLp
      ((Real.exp (2 * μ₂ (γ t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv γ t).ofLp) =
      Real.exp (μ₂ (γ t) - μ₁ (γ t)) ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    have hexp : Real.exp (2 * μ₂ (γ t)) * Real.exp (-μ₁ (γ t)) ^ 2 =
        Real.exp (μ₂ (γ t) - μ₁ (γ t)) ^ 2 := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    change deriv γ t 0 * (Real.exp (2 * μ₂ (γ t)) * deriv γ t 0) +
      deriv γ t 1 * (Real.exp (2 * μ₂ (γ t)) * deriv γ t 1) = _
    rw [h0, h1]
    calc Real.exp (-μ₁ (γ t)) * Real.cos (θ t) *
            (Real.exp (2 * μ₂ (γ t)) * (Real.exp (-μ₁ (γ t)) * Real.cos (θ t))) +
          Real.exp (-μ₁ (γ t)) * Real.sin (θ t) *
            (Real.exp (2 * μ₂ (γ t)) * (Real.exp (-μ₁ (γ t)) * Real.sin (θ t)))
        = Real.exp (2 * μ₂ (γ t)) * Real.exp (-μ₁ (γ t)) ^ 2 *
            (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by ring
      _ = Real.exp (μ₂ (γ t) - μ₁ (γ t)) ^ 2 := by rw [hsc, mul_one, hexp]
  rw [hquad, Real.sqrt_sq (Real.exp_pos _).le]

/-- **Unit-Speed Parametrization of Isothermal Geodesics:** `riemSpeed (confMat2 μ) = 1`. -/
theorem isothermalGeodesic_speed_eq_one {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} {a b : ℝ}
    (hgeo : IsIsothermalGeodesic μ γ θ a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    riemSpeed (confMat2 μ) (γ t) (deriv γ t) = 1 := by
  rw [isothermalGeodesic_speed_eq hgeo ht, sub_self, Real.exp_zero]

/-- **Exact Riemannian Length of a `g_{μ₁}`-Geodesic in Both `g_{μ₁}` and `g_{μ₂}`:**
`L_{g_{μ₁}}(γ) = b - a` and `L_{g_{μ₂}}(γ) = ∫_a^b e^{μ₂(γ(t)) - μ₁(γ(t))} dt`. -/
theorem isothermalGeodesic_riemCurveLen_eq {μ₁ μ₂ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hgeo : IsIsothermalGeodesic μ₁ γ θ a b) :
    riemCurveLen (confMat2 μ₁) γ a b = b - a ∧
    riemCurveLen (confMat2 μ₂) γ a b = ∫ t in a..b, Real.exp (μ₂ (γ t) - μ₁ (γ t)) := by
  constructor
  · unfold riemCurveLen
    have hcongr : ∫ t in a..b, riemSpeed (confMat2 μ₁) (γ t) (deriv γ t) =
        ∫ _t in a..b, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        exact isothermalGeodesic_speed_eq_one hgeo ht
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · unfold riemCurveLen
    exact intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact isothermalGeodesic_speed_eq hgeo ht

/-- **Exact Transport Chain Rule along an Isothermal Geodesic:**
`d/dt [u(γ₀(t), γ₁(t), θ(t))] = vfX μ u (γ₀(t), γ₁(t), θ(t))`. -/
theorem hasDerivAt_along_isothermalGeodesic {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
    {a b : ℝ} (hgeo : IsIsothermalGeodesic μ γ θ a b) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivAt (fun s => u (mk3 (γ s 0) (γ s 1) (θ s)))
      (vfX μ u (mk3 (γ t 0) (γ t 1) (θ t))) t := by
  obtain ⟨hγ, hθ, hode⟩ := hgeo
  obtain ⟨h0, h1, h2⟩ := hode t ht
  have hd0 : HasDerivAt (fun s => γ s 0) (Real.exp (-μ (γ t)) * Real.cos (θ t)) t := by
    rw [← h0]
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt
    exact h.deriv ▸ h
  have hd1 : HasDerivAt (fun s => γ s 1) (Real.exp (-μ (γ t)) * Real.sin (θ t)) t := by
    rw [← h1]
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt
    exact h.deriv ▸ h
  have hd2 : HasDerivAt θ (Real.exp (-μ (γ t)) *
      (-d2 0 μ (γ t) * Real.sin (θ t) + d2 1 μ (γ t) * Real.cos (θ t))) t := by
    rw [← h2]; exact (hθ.differentiable one_ne_zero t).hasDerivAt
  have hcurv : HasDerivAt (fun s => mk3 (γ s 0) (γ s 1) (θ s))
      ((Real.exp (-μ (γ t)) * Real.cos (θ t)) • b3 0 +
        (Real.exp (-μ (γ t)) * Real.sin (θ t)) • b3 1 +
        (Real.exp (-μ (γ t)) *
          (-d2 0 μ (γ t) * Real.sin (θ t) + d2 1 μ (γ t) * Real.cos (θ t))) • b3 2) t := by
    have heq : (fun s => mk3 (γ s 0) (γ s 1) (θ s)) =
        fun s => γ s 0 • b3 0 + γ s 1 • b3 1 + θ s • b3 2 :=
      funext fun s => mk3_eq_lin _ _ _
    rw [heq]
    exact ((hd0.smul_const (b3 0)).add (hd1.smul_const (b3 1))).add (hd2.smul_const (b3 2))
  have hcomp := (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurv
  have hval : fderiv ℝ u (mk3 (γ t 0) (γ t 1) (θ t))
        ((Real.exp (-μ (γ t)) * Real.cos (θ t)) • b3 0 +
          (Real.exp (-μ (γ t)) * Real.sin (θ t)) • b3 1 +
          (Real.exp (-μ (γ t)) *
            (-d2 0 μ (γ t) * Real.sin (θ t) + d2 1 μ (γ t) * Real.cos (θ t))) • b3 2) =
      vfX μ u (mk3 (γ t 0) (γ t 1) (θ t)) := by
    have hxy : xy2 (mk3 (γ t 0) (γ t 1) (θ t)) = γ t := by
      ext j; match j with
      | 0 => rfl
      | 1 => rfl
    simp only [map_add, map_smul, smul_eq_mul]
    unfold vfX dR
    rw [hxy, mk3_apply_2]; ring
  rwa [hval] at hcomp

/-- **Exact Fundamental Theorem along a Curved Isothermal Geodesic:**
`∫_a^b (X_μ u)(γ(t), θ(t)) dt = u(γ(b), θ(b)) - u(γ(a), θ(a))`. -/
theorem integral_vfX_along_isothermalGeodesic {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ)
    {γ : ℝ → R2} {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgeo : IsIsothermalGeodesic μ γ θ a b) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ t in a..b, vfX μ u (mk3 (γ t 0) (γ t 1) (θ t)) =
      u (mk3 (γ b 0) (γ b 1) (θ b)) - u (mk3 (γ a 0) (γ a 1) (θ a)) := by
  have ⟨hγ, hθ, _⟩ := hgeo
  have hc_curv : Continuous (fun t => mk3 (γ t 0) (γ t 1) (θ t)) := by
    have h0 : Continuous (fun t => γ t 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hγ.continuous
    have h1 : Continuous (fun t => γ t 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hγ.continuous
    exact continuous_mk3_prod.comp ((h0.prodMk h1).prodMk hθ.continuous)
  have hc_vfX : Continuous (vfX μ u) := by
    unfold vfX
    have hE : Continuous (fun p : R3 => Real.exp (-μ (xy2 p))) :=
      Real.continuous_exp.comp (hμ.continuous.comp contDiff_xy2.continuous).neg
    have hc : Continuous (fun p : R3 => Real.cos (p 2)) :=
      Real.continuous_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    have hs : Continuous (fun p : R3 => Real.sin (p 2)) :=
      Real.continuous_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    have hm0 : Continuous (fun p : R3 => d2 0 μ (xy2 p)) :=
      (contDiff_d2' (n := 0) hμ 0).continuous.comp contDiff_xy2.continuous
    have hm1 : Continuous (fun p : R3 => d2 1 μ (xy2 p)) :=
      (contDiff_d2' (n := 0) hμ 1).continuous.comp contDiff_xy2.continuous
    have hd0 : Continuous (dR 0 u) := (contDiff_dR' (n := 0) hu 0).continuous
    have hd1 : Continuous (dR 1 u) := (contDiff_dR' (n := 0) hu 1).continuous
    have hd2 : Continuous (dR 2 u) := (contDiff_dR' (n := 0) hu 2).continuous
    exact hE.mul (((hc.mul hd0).add (hs.mul hd1)).add
      (((hm0.neg.mul hs).add (hm1.mul hc)).mul hd2))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_along_isothermalGeodesic hgeo hu ht)
    ((hc_vfX.comp hc_curv).intervalIntegrable a b)

/-- Outward Liouville boundary flux of `h : S M₀ → ℝ` across `∂([-L/2, L/2]²) × S¹` for the
geodesic flow `X_μ` of `g_μ = e^{2μ} I₂`:
`∫_{∂Q_L × S¹} h · ⟨v, ν⟩_{g_μ} dS_{g_μ} dθ` =
`∫_{x=±L/2} ± h e^μ cos θ dy dθ + ∫_{y=±L/2} ± h e^μ sin θ dx dθ`. -/
noncomputable def geodesicBdryFlux (L : ℝ) (μ : R2 → ℝ) (h : R3 → ℝ) : ℝ :=
  (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    (h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
     h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ) +
  (∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    (h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
     h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ)

/-- **Exact Curved-Manifold Liouville Divergence Theorem (with Nonzero Boundary Flux):**
for EVERY `C²` conformal exponent `μ` (NO curvature sign restriction!) and EVERY `C¹` `2π`-periodic
function `h : S M₀ → ℝ`:
`∫_{Q_L} ∫_{-π}^π (X_μ h)(x, y, θ) e^{2μ(x, y)} dθ dy dx = geodesicBdryFlux L μ h`. -/
theorem liouville_divergence_flux_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : ∀ x y θ, h (mk3 x y (θ + 2 * Real.pi)) = h (mk3 x y θ)) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      vfX μ h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) = geodesicBdryFlux L μ h := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  let h0 : R3 → ℝ := fun p => h p * Real.exp (μ (xy2 p)) * Real.cos (p 2)
  let h1 : R3 → ℝ := fun p => h p * Real.exp (μ (xy2 p)) * Real.sin (p 2)
  let h2 : R3 → ℝ := fun p => h p * Real.exp (μ (xy2 p)) *
    (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))
  have hE1 : ContDiff ℝ 1 (fun p : R3 => Real.exp (μ (xy2 p))) :=
    (hμ1.comp (contDiff_xy2.of_le le_top)).exp
  have hc1 : ContDiff ℝ 1 (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs1 : ContDiff ℝ 1 (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hm0 : ContDiff ℝ 1 (fun p : R3 => d2 0 μ (xy2 p)) :=
    (contDiff_d2' hμ 0).comp (contDiff_xy2.of_le le_top)
  have hm1 : ContDiff ℝ 1 (fun p : R3 => d2 1 μ (xy2 p)) :=
    (contDiff_d2' hμ 1).comp (contDiff_xy2.of_le le_top)
  have hh0 : ContDiff ℝ 1 h0 := (hh.mul hE1).mul hc1
  have hh1 : ContDiff ℝ 1 h1 := (hh.mul hE1).mul hs1
  have hh2 : ContDiff ℝ 1 h2 := (hh.mul hE1).mul ((hm0.neg.mul hs1).add (hm1.mul hc1))
  -- Exact Liouville divergence identity pointwise:
  have hpt : ∀ p : R3, dR 0 h0 p + dR 1 h1 p + dR 2 h2 p =
      vfX μ h p * Real.exp (2 * μ (xy2 p)) := fun p => by
    have hE_d : ∀ j : Fin 3, dR j (fun z => Real.exp (μ (xy2 z))) p =
        match j with
        | 0 => d2 0 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 1 => d2 1 μ (xy2 p) * Real.exp (μ (xy2 p))
        | 2 => 0 := fun j => by
      have hd : DifferentiableAt ℝ (fun q : R2 => Real.exp (μ q)) (xy2 p) :=
        hμ1.exp.differentiable one_ne_zero (xy2 p)
      have hcomp := dR_xy2_comp' hd j
      match j with
      | 0 =>
        rw [d2_exp' (hμ1.differentiable one_ne_zero (xy2 p)) 0] at hcomp; exact hcomp
      | 1 =>
        rw [d2_exp' (hμ1.differentiable one_ne_zero (xy2 p)) 1] at hcomp; exact hcomp
      | 2 => exact hcomp
    have hhe_d : DifferentiableAt ℝ (fun z => h z * Real.exp (μ (xy2 z))) p :=
      (hh.differentiable one_ne_zero p).mul (hE1.differentiable one_ne_zero p)
    have hcos_d : ∀ j : Fin 3, dR j (fun z => Real.cos (z 2)) p =
        if j = 2 then -Real.sin (p 2) else 0 := fun j => by
      simpa using dR_cos_mul_p2 1 j p
    have hsin_d : ∀ j : Fin 3, dR j (fun z => Real.sin (z 2)) p =
        if j = 2 then Real.cos (p 2) else 0 := fun j => by
      simpa using dR_sin_mul_p2 1 j p
    have h0_eq : dR 0 h0 p =
        (dR 0 h p * Real.exp (μ (xy2 p)) +
          h p * (d2 0 μ (xy2 p) * Real.exp (μ (xy2 p)))) * Real.cos (p 2) := by
      dsimp only [h0]
      rw [dR_mul' hhe_d (hc1.differentiable one_ne_zero p) 0,
        dR_mul' (hh.differentiable one_ne_zero p) (hE1.differentiable one_ne_zero p) 0,
        hE_d 0, hcos_d 0]
      simp
    have h1_eq : dR 1 h1 p =
        (dR 1 h p * Real.exp (μ (xy2 p)) +
          h p * (d2 1 μ (xy2 p) * Real.exp (μ (xy2 p)))) * Real.sin (p 2) := by
      dsimp only [h1]
      rw [dR_mul' hhe_d (hs1.differentiable one_ne_zero p) 1,
        dR_mul' (hh.differentiable one_ne_zero p) (hE1.differentiable one_ne_zero p) 1,
        hE_d 1, hsin_d 1]
      simp
    have h2_eq : dR 2 h2 p =
        dR 2 h p * Real.exp (μ (xy2 p)) *
          (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) +
        h p * Real.exp (μ (xy2 p)) *
          (-d2 0 μ (xy2 p) * Real.cos (p 2) - d2 1 μ (xy2 p) * Real.sin (p 2)) := by
      dsimp only [h2]
      have hα_d : DifferentiableAt ℝ (fun z : R3 =>
          -d2 0 μ (xy2 z) * Real.sin (z 2) + d2 1 μ (xy2 z) * Real.cos (z 2)) p :=
        ((hm0.neg.mul hs1).add (hm1.mul hc1)).differentiable one_ne_zero p
      rw [dR_mul' hhe_d hα_d 2,
        dR_mul' (hh.differentiable one_ne_zero p) (hE1.differentiable one_ne_zero p) 2,
        hE_d 2, mul_zero, add_zero,
        dR_add' ((hm0.neg.mul hs1).differentiable one_ne_zero p)
          ((hm1.mul hc1).differentiable one_ne_zero p) 2,
        dR_mul' (hm0.neg.differentiable one_ne_zero p) (hs1.differentiable one_ne_zero p) 2,
        dR_mul' (hm1.differentiable one_ne_zero p) (hc1.differentiable one_ne_zero p) 2,
        dR_neg' 2, hcos_d 2, hsin_d 2,
        dR_xy2_comp' ((contDiff_d2' hμ 0).differentiable one_ne_zero (xy2 p)) 2,
        dR_xy2_comp' ((contDiff_d2' hμ 1).differentiable one_ne_zero (xy2 p)) 2]
      simp only [↓reduceIte]; ring
    rw [h0_eq, h1_eq, h2_eq]
    unfold vfX
    have hexp_m : Real.exp (-μ (xy2 p)) * Real.exp (2 * μ (xy2 p)) = Real.exp (μ (xy2 p)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -(dR 0 h p * Real.cos (p 2) + dR 1 h p * Real.sin (p 2) +
      dR 2 h p * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))) * hexp_m
  -- Helper: triple-integral additivity for continuous functions
  have htr_add : ∀ {F G : R3 → ℝ}, Continuous F → Continuous G →
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (F (mk3 x y θ) + G (mk3 x y θ))) =
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        F (mk3 x y θ)) +
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        G (mk3 x y θ)) := fun {F G} hF hG => by
    have hF3 : Continuous (fun p : (ℝ × ℝ) × ℝ => F (mk3 p.1.1 p.1.2 p.2)) :=
      hF.comp continuous_mk3_prod
    have hG3 : Continuous (fun p : (ℝ × ℝ) × ℝ => G (mk3 p.1.1 p.1.2 p.2)) :=
      hG.comp continuous_mk3_prod
    have cyF : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F (mk3 p.1 p.2 θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF3 _ _
    have cyG : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, G (mk3 p.1 p.2 θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG3 _ _
    have cxF : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
        ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyF _ _
    have cxG : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
        ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cyG _ _
    rw [← intervalIntegral.integral_add (cxF.intervalIntegrable _ _) (cxG.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have iyF : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, F (mk3 x y θ))
        volume (-L / 2) (L / 2) :=
      (cyF.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    have iyG : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi, G (mk3 x y θ))
        volume (-L / 2) (L / 2) :=
      (cyG.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add iyF iyG]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have iθF : IntervalIntegrable (fun θ => F (mk3 x y θ)) volume (-Real.pi) Real.pi :=
      (hF3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
    have iθG : IntervalIntegrable (fun θ => G (mk3 x y θ)) volume (-Real.pi) Real.pi :=
      (hG3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
    exact intervalIntegral.integral_add iθF iθG
  -- Evaluate the three divergence triple integrals by FTC
  have hc0 : Continuous (dR 0 h0) := (contDiff_dR' (n := 0) hh0 0).continuous
  have hc1' : Continuous (dR 1 h1) := (contDiff_dR' (n := 0) hh1 1).continuous
  have hc2 : Continuous (dR 2 h2) := (contDiff_dR' (n := 0) hh2 2).continuous
  have hi0 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        dR 0 h0 (mk3 x y θ)) =
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ := by
    have hd3 : Continuous (fun p : (ℝ × ℝ) × ℝ => dR 0 h0 (mk3 p.1.1 p.1.2 p.2)) :=
      hc0.comp continuous_mk3_prod
    have hxy : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, dR 0 h0 (mk3 p.1 p.2 θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hd3 _ _
    rw [intervalIntegral_swap_2' hxy]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hxθ : Continuous (fun p : ℝ × ℝ => dR 0 h0 (mk3 p.1 y p.2)) :=
      hd3.comp ((continuous_fst.prodMk (continuous_const (y := y))).prodMk continuous_snd)
    rw [intervalIntegral_swap_2' hxθ]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hd : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t : ℝ => h0 (mk3 t y θ)) (dR 0 h0 (mk3 x y θ)) x := fun x _ => by
      have hl : HasDerivAt (fun t : ℝ => mk3 t y θ) (b3 0) x := by
        have heq : (fun t : ℝ => mk3 t y θ) = fun t => mk3 0 y θ + t • b3 0 := by
          funext t; ext j; match j with
          | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; simpa using ((hasDerivAt_id x).smul_const (b3 0)).const_add (mk3 0 y θ)
      exact (hh0.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hl
    have hi : IntervalIntegrable (fun x => dR 0 h0 (mk3 x y θ)) volume (-L / 2) (L / 2) :=
      (hxθ.comp (continuous_id.prodMk (continuous_const (y := θ)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp only [h0]; simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2]; ring
  have hi1 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        dR 1 h1 (mk3 x y θ)) =
      ∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ := by
    have hd3 : Continuous (fun p : (ℝ × ℝ) × ℝ => dR 1 h1 (mk3 p.1.1 p.1.2 p.2)) :=
      hc1'.comp continuous_mk3_prod
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hyθ : Continuous (fun p : ℝ × ℝ => dR 1 h1 (mk3 x p.1 p.2)) :=
      hd3.comp (((continuous_const (y := x)).prodMk continuous_fst).prodMk continuous_snd)
    rw [intervalIntegral_swap_2' hyθ]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hd : ∀ y ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t : ℝ => h1 (mk3 x t θ)) (dR 1 h1 (mk3 x y θ)) y := fun y _ => by
      have hl : HasDerivAt (fun t : ℝ => mk3 x t θ) (b3 1) y := by
        have heq : (fun t : ℝ => mk3 x t θ) = fun t => mk3 x 0 θ + t • b3 1 := by
          funext t; ext j; match j with
          | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; simpa using ((hasDerivAt_id y).smul_const (b3 1)).const_add (mk3 x 0 θ)
      exact (hh1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hl
    have hi : IntervalIntegrable (fun y => dR 1 h1 (mk3 x y θ)) volume (-L / 2) (L / 2) :=
      (hyθ.comp (continuous_id.prodMk (continuous_const (y := θ)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp only [h1]; simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2]; ring
  have hi2 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        dR 2 h2 (mk3 x y θ)) = 0 := by
    have hd3 : Continuous (fun p : (ℝ × ℝ) × ℝ => dR 2 h2 (mk3 p.1.1 p.1.2 p.2)) :=
      hc2.comp continuous_mk3_prod
    have hinner : ∀ x y : ℝ, ∫ θ in (-Real.pi)..Real.pi, dR 2 h2 (mk3 x y θ) = 0 := fun x y => by
      have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ => h2 (mk3 x y t)) (dR 2 h2 (mk3 x y θ)) θ := fun θ _ => by
        have hl : HasDerivAt (fun t : ℝ => mk3 x y t) (b3 2) θ := by
          have heq : (fun t : ℝ => mk3 x y t) = fun t => mk3 x y 0 + t • b3 2 := by
            funext t; ext j; match j with
            | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          rw [heq]; simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (mk3 x y 0)
        exact (hh2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hl
      have hi : IntervalIntegrable (fun θ => dR 2 h2 (mk3 x y θ)) volume (-Real.pi) Real.pi :=
        (hd3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      have hpi : mk3 x y Real.pi = mk3 x y (-Real.pi + 2 * Real.pi) := by congr 1; ring
      dsimp only [h2]
      rw [hpi, hper x y (-Real.pi)]
      simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2,
        Real.sin_add_two_pi, Real.cos_add_two_pi, sub_self]
    simp_rw [hinner, intervalIntegral.integral_zero]
  have hcongr : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        vfX μ h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        ((dR 0 h0 (mk3 x y θ) + dR 1 h1 (mk3 x y θ)) + dR 2 h2 (mk3 x y θ)) :=
    intervalIntegral.integral_congr fun x _ =>
      intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => (hpt (mk3 x y θ)).symm
  have hc01 : Continuous (fun p : R3 => dR 0 h0 p + dR 1 h1 p) := hc0.add hc1'
  rw [hcongr, htr_add hc01 hc2, htr_add hc0 hc1', hi0, hi1, hi2, add_zero]
  rfl

/-- **Exact Curved Santaló Integral Identity:**
for ANY `C²` conformal exponent `μ`, continuous base function `w : R2 → ℝ`, and `C¹` `2π`-periodic
transport solution `u` of `X_μ u = -w(x, y)`:
`2π ∫_{Q_L} w(x, y) e^{2μ(x, y)} dx dy = -geodesicBdryFlux L μ u`. -/
theorem santalo_integral_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {w : R2 → ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ))
    (htrans : ∀ p : R3, vfX μ u p = -w (xy2 p)) :
    2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        w (mk2 x y) * Real.exp (2 * μ (mk2 x y)) =
      -geodesicBdryFlux L μ u := by
  have hdiv := liouville_divergence_flux_2D L hμ hu hper
  have hsimp : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        vfX μ u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      -(2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        w (mk2 x y) * Real.exp (2 * μ (mk2 x y))) := by
    have hpt : ∀ x y θ : ℝ, vfX μ u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
        -(w (mk2 x y) * Real.exp (2 * μ (mk2 x y))) := fun x y θ => by
      rw [htrans]; simp [xy2]
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, mul_neg,
      intervalIntegral.integral_neg]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    simp_rw [h2pi, intervalIntegral.integral_const_mul]
  linarith

/-- **Exact Curved Santaló Volume Formula (`w ≡ 1`):**
if `X_μ τ = -1` (forward exit-time function of `(Q_L, e^{2μ} I₂)`), then
`2π Area_{g_μ}(Q_L) = -geodesicBdryFlux L μ τ`. -/
theorem santalo_volume_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {τ : R3 → ℝ} (hτ : ContDiff ℝ 1 τ)
    (hper : ∀ x y θ, τ (mk3 x y (θ + 2 * Real.pi)) = τ (mk3 x y θ))
    (htrans : ∀ p : R3, vfX μ τ p = -1) :
    2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        Real.exp (2 * μ (mk2 x y)) =
      -geodesicBdryFlux L μ τ := by
  simpa only [one_mul] using
    santalo_integral_identity_2D L hμ (w := fun _ => (1 : ℝ)) hτ hper htrans

end CurvedSantaloAndGeodesicFlow

/-! ## Section 2: Global Nonlinear Mukhometov (1977) Conformal Rigidity & `O(√ε)` Stability -/

section MukhometovConformalRigidity2D

private lemma geodesicBdryFlux_sub (L : ℝ) {μ : R2 → ℝ} (hμ : Continuous μ)
    {h₁ h₂ : R3 → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    geodesicBdryFlux L μ (fun p => h₁ p - h₂ p) =
      geodesicBdryFlux L μ h₁ - geodesicBdryFlux L μ h₂ := by
  have hc_face_x : ∀ (c : ℝ) {h : R3 → ℝ}, Continuous h →
      Continuous (fun p : ℝ × ℝ => h (mk3 c p.1 p.2) * Real.exp (μ (mk2 c p.1)) * Real.cos p.2) :=
    fun c h hh =>
      ((hh.comp (continuous_mk3_prod.comp
          (((continuous_const (y := c)).prodMk continuous_fst).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          ((continuous_const (y := c)).prodMk continuous_fst))))).mul
        (Real.continuous_cos.comp continuous_snd)
  have hc_face_y : ∀ (c : ℝ) {h : R3 → ℝ}, Continuous h →
      Continuous (fun p : ℝ × ℝ => h (mk3 p.1 c p.2) * Real.exp (μ (mk2 p.1 c)) * Real.sin p.2) :=
    fun c h hh =>
      ((hh.comp (continuous_mk3_prod.comp
          ((continuous_fst.prodMk (continuous_const (y := c))).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          (continuous_fst.prodMk (continuous_const (y := c))))))).mul
        (Real.continuous_sin.comp continuous_snd)
  have hsub2 : ∀ {F₁ F₂ : ℝ → ℝ → ℝ},
      Continuous (fun p : ℝ × ℝ => F₁ p.1 p.2) → Continuous (fun p : ℝ × ℝ => F₂ p.1 p.2) →
      (∫ s in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, (F₁ s θ - F₂ s θ)) =
      (∫ s in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F₁ s θ) -
      (∫ s in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F₂ s θ) := fun {F₁ F₂} hF₁ hF₂ => by
    have c1 := cont_param_int (f := F₁) hF₁ (-Real.pi) Real.pi
    have c2 := cont_param_int (f := F₂) hF₂ (-Real.pi) Real.pi
    rw [← int_sub_cont c1 c2]
    refine intervalIntegral.integral_congr fun s _ => int_sub_cont
      (hF₁.comp ((continuous_const (y := s)).prodMk continuous_id))
      (hF₂.comp ((continuous_const (y := s)).prodMk continuous_id))
  unfold geodesicBdryFlux
  have h1 : (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        ((h₁ (mk3 (L / 2) y θ) - h₂ (mk3 (L / 2) y θ)) * Real.exp (μ (mk2 (L / 2) y)) -
         (h₁ (mk3 (-L / 2) y θ) - h₂ (mk3 (-L / 2) y θ)) * Real.exp (μ (mk2 (-L / 2) y))) *
          Real.cos θ) =
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h₁ (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h₁ (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ) -
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h₂ (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h₂ (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ) := by
    have hrw : ∀ y θ : ℝ,
        ((h₁ (mk3 (L / 2) y θ) - h₂ (mk3 (L / 2) y θ)) * Real.exp (μ (mk2 (L / 2) y)) -
         (h₁ (mk3 (-L / 2) y θ) - h₂ (mk3 (-L / 2) y θ)) * Real.exp (μ (mk2 (-L / 2) y))) *
          Real.cos θ =
        (h₁ (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h₁ (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ -
        (h₂ (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h₂ (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ :=
      fun _ _ => by ring
    simp_rw [hrw]
    have hF1 : Continuous (fun p : ℝ × ℝ =>
        (h₁ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) -
         h₁ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1))) * Real.cos p.2) := by
      have heq : (fun p : ℝ × ℝ =>
          (h₁ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) -
           h₁ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1))) * Real.cos p.2) =
          fun p => h₁ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) * Real.cos p.2 -
            h₁ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1)) * Real.cos p.2 :=
        funext fun _ => by ring
      rw [heq]; exact (hc_face_x (L / 2) hh₁).sub (hc_face_x (-L / 2) hh₁)
    have hF2 : Continuous (fun p : ℝ × ℝ =>
        (h₂ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) -
         h₂ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1))) * Real.cos p.2) := by
      have heq : (fun p : ℝ × ℝ =>
          (h₂ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) -
           h₂ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1))) * Real.cos p.2) =
          fun p => h₂ (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) * Real.cos p.2 -
            h₂ (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1)) * Real.cos p.2 :=
        funext fun _ => by ring
      rw [heq]; exact (hc_face_x (L / 2) hh₂).sub (hc_face_x (-L / 2) hh₂)
    exact hsub2 hF1 hF2
  have h2 : (∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        ((h₁ (mk3 x (L / 2) θ) - h₂ (mk3 x (L / 2) θ)) * Real.exp (μ (mk2 x (L / 2))) -
         (h₁ (mk3 x (-L / 2) θ) - h₂ (mk3 x (-L / 2) θ)) * Real.exp (μ (mk2 x (-L / 2)))) *
          Real.sin θ) =
      (∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h₁ (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h₁ (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ) -
      (∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h₂ (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h₂ (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ) := by
    have hrw : ∀ x θ : ℝ,
        ((h₁ (mk3 x (L / 2) θ) - h₂ (mk3 x (L / 2) θ)) * Real.exp (μ (mk2 x (L / 2))) -
         (h₁ (mk3 x (-L / 2) θ) - h₂ (mk3 x (-L / 2) θ)) * Real.exp (μ (mk2 x (-L / 2)))) *
          Real.sin θ =
        (h₁ (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h₁ (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ -
        (h₂ (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h₂ (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ :=
      fun _ _ => by ring
    simp_rw [hrw]
    have hF1 : Continuous (fun p : ℝ × ℝ =>
        (h₁ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) -
         h₁ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2)))) * Real.sin p.2) := by
      have heq : (fun p : ℝ × ℝ =>
          (h₁ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) -
           h₁ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2)))) * Real.sin p.2) =
          fun p => h₁ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) * Real.sin p.2 -
            h₁ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2))) * Real.sin p.2 :=
        funext fun _ => by ring
      rw [heq]; exact (hc_face_y (L / 2) hh₁).sub (hc_face_y (-L / 2) hh₁)
    have hF2 : Continuous (fun p : ℝ × ℝ =>
        (h₂ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) -
         h₂ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2)))) * Real.sin p.2) := by
      have heq : (fun p : ℝ × ℝ =>
          (h₂ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) -
           h₂ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2)))) * Real.sin p.2) =
          fun p => h₂ (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) * Real.sin p.2 -
            h₂ (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2))) * Real.sin p.2 :=
        funext fun _ => by ring
      rw [heq]; exact (hc_face_y (L / 2) hh₂).sub (hc_face_y (-L / 2) hh₂)
    exact hsub2 hF1 hF2
  rw [h1, h2]; ring

/-- **Exact Global Nonlinear Mukhometov (1977) Conformal Defect Identity (ZERO Curvature Sign):**
for ANY two `C²` conformal exponents `μ₁, μ₂` and their forward exit-time / cross-length transport
solutions `τ₁, u₁₂, τ₂, u₂₁`:
`2π ∫_{Q_L} (e^{μ₁} - e^{μ₂})² dx dy =`
`  -geodesicBdryFlux L μ₁ (τ₁ - u₁₂) - geodesicBdryFlux L μ₂ (τ₂ - u₂₁)`. -/
theorem mukhometov_conformal_defect_identity_2D (L : ℝ)
    {μ₁ μ₂ : R2 → ℝ} (hμ₁ : ContDiff ℝ 2 μ₁) (hμ₂ : ContDiff ℝ 2 μ₂)
    {τ₁ u₁₂ τ₂ u₂₁ : R3 → ℝ}
    (hτ₁ : ContDiff ℝ 1 τ₁) (hu₁₂ : ContDiff ℝ 1 u₁₂)
    (hτ₂ : ContDiff ℝ 1 τ₂) (hu₂₁ : ContDiff ℝ 1 u₂₁)
    (hper_τ₁ : ∀ x y θ, τ₁ (mk3 x y (θ + 2 * Real.pi)) = τ₁ (mk3 x y θ))
    (hper_u₁₂ : ∀ x y θ, u₁₂ (mk3 x y (θ + 2 * Real.pi)) = u₁₂ (mk3 x y θ))
    (hper_τ₂ : ∀ x y θ, τ₂ (mk3 x y (θ + 2 * Real.pi)) = τ₂ (mk3 x y θ))
    (hper_u₂₁ : ∀ x y θ, u₂₁ (mk3 x y (θ + 2 * Real.pi)) = u₂₁ (mk3 x y θ))
    (hXτ₁ : ∀ p : R3, vfX μ₁ τ₁ p = -1)
    (hXu₁₂ : ∀ p : R3, vfX μ₁ u₁₂ p = -Real.exp (μ₂ (xy2 p) - μ₁ (xy2 p)))
    (hXτ₂ : ∀ p : R3, vfX μ₂ τ₂ p = -1)
    (hXu₂₁ : ∀ p : R3, vfX μ₂ u₂₁ p = -Real.exp (μ₁ (xy2 p) - μ₂ (xy2 p))) :
    2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2 =
      -geodesicBdryFlux L μ₁ (fun p => τ₁ p - u₁₂ p) -
        geodesicBdryFlux L μ₂ (fun p => τ₂ p - u₂₁ p) := by
  have hs1 := santalo_volume_identity_2D L hμ₁ hτ₁ hper_τ₁ hXτ₁
  have hs12 := santalo_integral_identity_2D L hμ₁ (w := fun q => Real.exp (μ₂ q - μ₁ q))
    hu₁₂ hper_u₁₂ hXu₁₂
  have hs2 := santalo_volume_identity_2D L hμ₂ hτ₂ hper_τ₂ hXτ₂
  have hs21 := santalo_integral_identity_2D L hμ₂ (w := fun q => Real.exp (μ₁ q - μ₂ q))
    hu₂₁ hper_u₂₁ hXu₂₁
  have he12 : ∀ q : R2, Real.exp (μ₂ q - μ₁ q) * Real.exp (2 * μ₁ q) =
      Real.exp (μ₁ q + μ₂ q) := fun q => by rw [← Real.exp_add]; congr 1; ring
  have he21 : ∀ q : R2, Real.exp (μ₁ q - μ₂ q) * Real.exp (2 * μ₂ q) =
      Real.exp (μ₁ q + μ₂ q) := fun q => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [he12] at hs12
  simp_rw [he21] at hs21
  have hsq : ∀ q : R2, (Real.exp (μ₁ q) - Real.exp (μ₂ q)) ^ 2 =
      (Real.exp (2 * μ₁ q) - Real.exp (μ₁ q + μ₂ q)) +
        (Real.exp (2 * μ₂ q) - Real.exp (μ₁ q + μ₂ q)) := fun q => by
    have h1 : Real.exp (2 * μ₁ q) = Real.exp (μ₁ q) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * μ₂ q) = Real.exp (μ₂ q) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2, Real.exp_add]; ring
  have hcE1 : Continuous (fun q : R2 => Real.exp (2 * μ₁ q)) :=
    Real.continuous_exp.comp (continuous_const.mul hμ₁.continuous)
  have hcE2 : Continuous (fun q : R2 => Real.exp (2 * μ₂ q)) :=
    Real.continuous_exp.comp (continuous_const.mul hμ₂.continuous)
  have hcE12 : Continuous (fun q : R2 => Real.exp (μ₁ q + μ₂ q)) :=
    Real.continuous_exp.comp (hμ₁.continuous.add hμ₂.continuous)
  have hc1 : Continuous (fun q : R2 => Real.exp (2 * μ₁ q) - Real.exp (μ₁ q + μ₂ q)) :=
    hcE1.sub hcE12
  have hc2 : Continuous (fun q : R2 => Real.exp (2 * μ₂ q) - Real.exp (μ₁ q + μ₂ q)) :=
    hcE2.sub hcE12
  simp_rw [hsq]
  rw [double_int_add_cont hc1 hc2, double_int_sub_cont hcE1 hcE12, double_int_sub_cont hcE2 hcE12,
    geodesicBdryFlux_sub L hμ₁.continuous hτ₁.continuous hu₁₂.continuous,
    geodesicBdryFlux_sub L hμ₂.continuous hτ₂.continuous hu₂₁.continuous]
  linarith

/-- Incoming-boundary upper bound `h ≤ ε` on `∂_+ S M₀` and `h = 0` on the outgoing boundary
`∂_- S M₀` of `Q_L = [-L/2, L/2]²`. For `h = τ₁ - u₁₂`, this holds whenever `τ₁ = u₁₂ = 0` on
`∂_- S M₀` and `d_{g₁} - d_{g₂} ≤ ε` on `∂Q_L × ∂Q_L` (since `u₁₂ = L_{g₂}(γ₁) ≥ d_{g₂}`). -/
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

private lemma integral_max_cos_pos : ∫ θ in (-Real.pi)..Real.pi, max (Real.cos θ) 0 = 2 := by
  have hc : Continuous (fun θ => max (Real.cos θ) 0) := Real.continuous_cos.max continuous_const
  have h1 : (∫ θ in (-Real.pi)..Real.pi, max (Real.cos θ) 0) =
      (∫ θ in (-Real.pi)..(-Real.pi / 2), max (Real.cos θ) 0) +
      ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), max (Real.cos θ) 0) +
        (∫ θ in (Real.pi / 2)..Real.pi, max (Real.cos θ) 0)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hA : ∫ θ in (-Real.pi)..(-Real.pi / 2), max (Real.cos θ) 0 = 0 := by
    have h0 : ∫ θ in (-Real.pi)..(-Real.pi / 2), max (Real.cos θ) 0 =
        ∫ _θ in (-Real.pi)..(-Real.pi / 2), (0 : ℝ) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hnp : Real.cos θ ≤ 0 := by
          have : Real.cos (-θ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
            (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])
          rwa [Real.cos_neg] at this
        exact max_eq_right hnp
    rw [h0, intervalIntegral.integral_zero]
  have hC : ∫ θ in (Real.pi / 2)..Real.pi, max (Real.cos θ) 0 = 0 := by
    have h0 : ∫ θ in (Real.pi / 2)..Real.pi, max (Real.cos θ) 0 =
        ∫ _θ in (Real.pi / 2)..Real.pi, (0 : ℝ) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact max_eq_right
          (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    rw [h0, intervalIntegral.integral_zero]
  have hB : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), max (Real.cos θ) 0 = 2 := by
    have hpos : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), max (Real.cos θ) 0 =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact max_eq_left (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [hpos, integral_cos, Real.sin_pi_div_two, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  rw [h1, hA, hB, hC]; norm_num

private lemma integral_max_neg_cos : ∫ θ in (-Real.pi)..Real.pi, max (-Real.cos θ) 0 = 2 := by
  have hc : Continuous (fun θ => max (-Real.cos θ) 0) :=
    Real.continuous_cos.neg.max continuous_const
  have hsum : (∫ θ in (-Real.pi)..Real.pi, max (Real.cos θ) 0) -
      (∫ θ in (-Real.pi)..Real.pi, max (-Real.cos θ) 0) =
      ∫ θ in (-Real.pi)..Real.pi, Real.cos θ := by
    rw [← intervalIntegral.integral_sub
      ((Real.continuous_cos.max continuous_const).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rcases le_total 0 (Real.cos θ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [integral_max_cos_pos, integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi] at hsum
  linarith

private lemma integral_max_sin_pos : ∫ θ in (-Real.pi)..Real.pi, max (Real.sin θ) 0 = 2 := by
  have hc : Continuous (fun θ => max (Real.sin θ) 0) := Real.continuous_sin.max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
  have hA : ∫ θ in (-Real.pi)..0, max (Real.sin θ) 0 = 0 := by
    have h0 : ∫ θ in (-Real.pi)..0, max (Real.sin θ) 0 = ∫ _θ in (-Real.pi)..0, (0 : ℝ) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hnp : Real.sin θ ≤ 0 := by
          have : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
            (by linarith [hθ.1])
          rw [Real.sin_neg] at this; linarith
        exact max_eq_right hnp
    rw [h0, intervalIntegral.integral_zero]
  have hB : ∫ θ in (0 : ℝ)..Real.pi, max (Real.sin θ) 0 = 2 := by
    have hp : ∫ θ in (0 : ℝ)..Real.pi, max (Real.sin θ) 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        exact max_eq_left (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [hp, integral_sin, Real.cos_pi, Real.cos_zero]; norm_num
  rw [hA, hB, zero_add]

private lemma integral_max_neg_sin : ∫ θ in (-Real.pi)..Real.pi, max (-Real.sin θ) 0 = 2 := by
  have hc : Continuous (fun θ => max (-Real.sin θ) 0) :=
    Real.continuous_sin.neg.max continuous_const
  have hsum : (∫ θ in (-Real.pi)..Real.pi, max (Real.sin θ) 0) -
      (∫ θ in (-Real.pi)..Real.pi, max (-Real.sin θ) 0) =
      ∫ θ in (-Real.pi)..Real.pi, Real.sin θ := by
    rw [← intervalIntegral.integral_sub
      ((Real.continuous_sin.max continuous_const).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rcases le_total 0 (Real.sin θ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [integral_max_sin_pos, integral_sin, Real.cos_pi, Real.cos_neg, Real.cos_pi] at hsum
  linarith

/-- **Sharp Liouville Boundary Flux Upper Bound:**
if `h` vanishes on `∂_- S M₀` and `h ≤ ε` (`ε ≥ 0`) on `∂_+ S M₀`, and `μ ≤ μ_max` on `Q_L`, then
`-geodesicBdryFlux L μ h ≤ 8 * L * exp(μ_max) * ε`. -/
theorem neg_geodesicBdryFlux_le_of_incoming_bound {L μ_max ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {μ : R2 → ℝ} (hμ : Continuous μ) (hμ_hi : ∀ q : R2, μ q ≤ μ_max)
    {h : R3 → ℝ} (hh : Continuous h) (hbd : IsIncomingUpperBound L ε h) :
    -geodesicBdryFlux L μ h ≤ 8 * L * Real.exp μ_max * ε := by
  unfold geodesicBdryFlux
  have hE_hi : ∀ q : R2, Real.exp (μ q) ≤ Real.exp μ_max := fun q => Real.exp_le_exp.mpr (hμ_hi q)
  have hcx : ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      -(∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ) ≤
      4 * Real.exp μ_max * ε := fun y hy => by
    rw [← intervalIntegral.integral_neg]
    have hcont : Continuous (fun θ : ℝ =>
        -((h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
           h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ)) := by
      have hm1 : Continuous (fun θ => mk3 (L / 2) y θ) :=
        continuous_mk3_prod.comp ((continuous_const (y := (L / 2, y))).prodMk continuous_id)
      have hm2 : Continuous (fun θ => mk3 (-L / 2) y θ) :=
        continuous_mk3_prod.comp ((continuous_const (y := (-L / 2, y))).prodMk continuous_id)
      exact ((((hh.comp hm1).mul continuous_const).sub
        ((hh.comp hm2).mul continuous_const)).mul Real.continuous_cos).neg
    have hmaj : Continuous (fun θ : ℝ =>
        Real.exp μ_max * ε * (max (-Real.cos θ) 0 + max (Real.cos θ) 0)) :=
      continuous_const.mul ((Real.continuous_cos.neg.max continuous_const).add
        (Real.continuous_cos.max continuous_const))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
      (hmaj.intervalIntegrable (-Real.pi) Real.pi) fun θ hθ => by
        obtain ⟨hp0, hple, hm0, hmle⟩ := hbd.1 y hy θ hθ
        have h1 : -(h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) * Real.cos θ) ≤
            Real.exp μ_max * ε * max (-Real.cos θ) 0 := by
          rcases le_total 0 (Real.cos θ) with hc | hc
          · rw [hp0 hc, zero_mul, zero_mul, neg_zero]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hε) (le_max_right _ _)
          · have hnn : 0 ≤ -Real.cos θ := by linarith
            rw [max_eq_left hnn]
            have hE := hE_hi (mk2 (L / 2) y)
            calc -(h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) * Real.cos θ)
                = h (mk3 (L / 2) y θ) * (Real.exp (μ (mk2 (L / 2) y)) * (-Real.cos θ)) := by ring
              _ ≤ ε * (Real.exp (μ (mk2 (L / 2) y)) * (-Real.cos θ)) :=
                  mul_le_mul_of_nonneg_right (hple hc) (mul_nonneg (Real.exp_pos _).le hnn)
              _ ≤ ε * (Real.exp μ_max * (-Real.cos θ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hnn) hε
              _ = Real.exp μ_max * ε * (-Real.cos θ) := by ring
        have h2 : h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y)) * Real.cos θ ≤
            Real.exp μ_max * ε * max (Real.cos θ) 0 := by
          rcases le_total (Real.cos θ) 0 with hc | hc
          · rw [hm0 hc, zero_mul, zero_mul]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hε) (le_max_right _ _)
          · rw [max_eq_left hc]
            have hE := hE_hi (mk2 (-L / 2) y)
            calc h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y)) * Real.cos θ
                = h (mk3 (-L / 2) y θ) * (Real.exp (μ (mk2 (-L / 2) y)) * Real.cos θ) := by ring
              _ ≤ ε * (Real.exp (μ (mk2 (-L / 2) y)) * Real.cos θ) :=
                  mul_le_mul_of_nonneg_right (hmle hc) (mul_nonneg (Real.exp_pos _).le hc)
              _ ≤ ε * (Real.exp μ_max * Real.cos θ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hc) hε
              _ = Real.exp μ_max * ε * Real.cos θ := by ring
        linarith
    have hval : ∫ θ in (-Real.pi)..Real.pi,
          Real.exp μ_max * ε * (max (-Real.cos θ) 0 + max (Real.cos θ) 0) =
        4 * Real.exp μ_max * ε := by
      rw [intervalIntegral.integral_const_mul, int_add_cont (by fun_prop) (by fun_prop),
        integral_max_neg_cos, integral_max_cos_pos]
      ring
    linarith
  have hcy : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      -(∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ) ≤
      4 * Real.exp μ_max * ε := fun x hx => by
    rw [← intervalIntegral.integral_neg]
    have hcont : Continuous (fun θ : ℝ =>
        -((h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
           h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ)) := by
      have hm1 : Continuous (fun θ => mk3 x (L / 2) θ) :=
        continuous_mk3_prod.comp ((continuous_const (y := (x, L / 2))).prodMk continuous_id)
      have hm2 : Continuous (fun θ => mk3 x (-L / 2) θ) :=
        continuous_mk3_prod.comp ((continuous_const (y := (x, -L / 2))).prodMk continuous_id)
      exact ((((hh.comp hm1).mul continuous_const).sub
        ((hh.comp hm2).mul continuous_const)).mul Real.continuous_sin).neg
    have hmaj : Continuous (fun θ : ℝ =>
        Real.exp μ_max * ε * (max (-Real.sin θ) 0 + max (Real.sin θ) 0)) :=
      continuous_const.mul ((Real.continuous_sin.neg.max continuous_const).add
        (Real.continuous_sin.max continuous_const))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
      (hmaj.intervalIntegrable (-Real.pi) Real.pi) fun θ hθ => by
        obtain ⟨hp0, hple, hm0, hmle⟩ := hbd.2 x hx θ hθ
        have h1 : -(h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) * Real.sin θ) ≤
            Real.exp μ_max * ε * max (-Real.sin θ) 0 := by
          rcases le_total 0 (Real.sin θ) with hs | hs
          · rw [hp0 hs, zero_mul, zero_mul, neg_zero]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hε) (le_max_right _ _)
          · have hnn : 0 ≤ -Real.sin θ := by linarith
            rw [max_eq_left hnn]
            have hE := hE_hi (mk2 x (L / 2))
            calc -(h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) * Real.sin θ)
                = h (mk3 x (L / 2) θ) * (Real.exp (μ (mk2 x (L / 2))) * (-Real.sin θ)) := by ring
              _ ≤ ε * (Real.exp (μ (mk2 x (L / 2))) * (-Real.sin θ)) :=
                  mul_le_mul_of_nonneg_right (hple hs) (mul_nonneg (Real.exp_pos _).le hnn)
              _ ≤ ε * (Real.exp μ_max * (-Real.sin θ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hnn) hε
              _ = Real.exp μ_max * ε * (-Real.sin θ) := by ring
        have h2 : h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2))) * Real.sin θ ≤
            Real.exp μ_max * ε * max (Real.sin θ) 0 := by
          rcases le_total (Real.sin θ) 0 with hs | hs
          · rw [hm0 hs, zero_mul, zero_mul]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hε) (le_max_right _ _)
          · rw [max_eq_left hs]
            have hE := hE_hi (mk2 x (-L / 2))
            calc h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2))) * Real.sin θ
                = h (mk3 x (-L / 2) θ) * (Real.exp (μ (mk2 x (-L / 2))) * Real.sin θ) := by ring
              _ ≤ ε * (Real.exp (μ (mk2 x (-L / 2))) * Real.sin θ) :=
                  mul_le_mul_of_nonneg_right (hmle hs) (mul_nonneg (Real.exp_pos _).le hs)
              _ ≤ ε * (Real.exp μ_max * Real.sin θ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hs) hε
              _ = Real.exp μ_max * ε * Real.sin θ := by ring
        linarith
    have hval : ∫ θ in (-Real.pi)..Real.pi,
          Real.exp μ_max * ε * (max (-Real.sin θ) 0 + max (Real.sin θ) 0) =
        4 * Real.exp μ_max * ε := by
      rw [intervalIntegral.integral_const_mul, int_add_cont (by fun_prop) (by fun_prop),
        integral_max_neg_sin, integral_max_sin_pos]
      ring
    linarith
  have hFx_c : Continuous (fun p : ℝ × ℝ =>
      (h (mk3 (L / 2) p.1 p.2) * Real.exp (μ (mk2 (L / 2) p.1)) -
       h (mk3 (-L / 2) p.1 p.2) * Real.exp (μ (mk2 (-L / 2) p.1))) * Real.cos p.2) :=
    ((((hh.comp (continuous_mk3_prod.comp
          (((continuous_const (y := L / 2)).prodMk continuous_fst).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          ((continuous_const (y := L / 2)).prodMk continuous_fst))))).sub
      ((hh.comp (continuous_mk3_prod.comp
          (((continuous_const (y := -L / 2)).prodMk continuous_fst).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          ((continuous_const (y := -L / 2)).prodMk continuous_fst)))))).mul
      (Real.continuous_cos.comp continuous_snd))
  have hFy_c : Continuous (fun p : ℝ × ℝ =>
      (h (mk3 p.1 (L / 2) p.2) * Real.exp (μ (mk2 p.1 (L / 2))) -
       h (mk3 p.1 (-L / 2) p.2) * Real.exp (μ (mk2 p.1 (-L / 2)))) * Real.sin p.2) :=
    ((((hh.comp (continuous_mk3_prod.comp
          ((continuous_fst.prodMk (continuous_const (y := L / 2))).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          (continuous_fst.prodMk (continuous_const (y := L / 2))))))).sub
      ((hh.comp (continuous_mk3_prod.comp
          ((continuous_fst.prodMk (continuous_const (y := -L / 2))).prodMk continuous_snd))).mul
        (Real.continuous_exp.comp (hμ.comp (continuous_mk2_prod.comp
          (continuous_fst.prodMk (continuous_const (y := -L / 2)))))))).mul
      (Real.continuous_sin.comp continuous_snd))
  have hI1 : -(∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
         h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ) ≤
      4 * L * Real.exp μ_max * ε := by
    rw [← intervalIntegral.integral_neg]
    have hci := (cont_param_int
      (f := fun y θ => (h (mk3 (L / 2) y θ) * Real.exp (μ (mk2 (L / 2) y)) -
        h (mk3 (-L / 2) y θ) * Real.exp (μ (mk2 (-L / 2) y))) * Real.cos θ)
      hFx_c (-Real.pi) Real.pi).neg.intervalIntegrable (μ := volume) (-L / 2) (L / 2)
    calc _ ≤ ∫ _y in (-L / 2)..(L / 2), (4 * Real.exp μ_max * ε) :=
          intervalIntegral.integral_mono_on (by linarith) hci intervalIntegrable_const hcx
      _ = 4 * L * Real.exp μ_max * ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hI2 : -(∫ x in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        (h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
         h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ) ≤
      4 * L * Real.exp μ_max * ε := by
    rw [← intervalIntegral.integral_neg]
    have hci := (cont_param_int
      (f := fun x θ => (h (mk3 x (L / 2) θ) * Real.exp (μ (mk2 x (L / 2))) -
        h (mk3 x (-L / 2) θ) * Real.exp (μ (mk2 x (-L / 2)))) * Real.sin θ)
      hFy_c (-Real.pi) Real.pi).neg.intervalIntegrable (μ := volume) (-L / 2) (L / 2)
    calc _ ≤ ∫ _x in (-L / 2)..(L / 2), (4 * Real.exp μ_max * ε) :=
          intervalIntegral.integral_mono_on (by linarith) hci intervalIntegrable_const hcy
      _ = 4 * L * Real.exp μ_max * ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- **Global Nonlinear Mukhometov (1977) Conformal `O(√ε)` Stability (ZERO Curvature Restriction):**
for ANY two `C²` conformal exponents `μ_min ≤ μ₁, μ₂ ≤ μ_max` on `Q_L = [-L/2, L/2]²` with
incoming boundary travel-time defect bounded by `ε ≥ 0`,
`‖e^{μ₁} - e^{μ₂}‖_{L²(Q_L)} ≤ √(8 L e^{μ_max} / π) √ε` and
`‖μ₁ - μ₂‖_{L²(Q_L)} ≤ e^{-μ_min} √(8 L e^{μ_max} / π) √ε`. -/
theorem mukhometov_conformal_stability_2D {L μ_min μ_max ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {μ₁ μ₂ : R2 → ℝ} (hμ₁ : ContDiff ℝ 2 μ₁) (hμ₂ : ContDiff ℝ 2 μ₂)
    (hμ₁_bd : ∀ q : R2, μ_min ≤ μ₁ q ∧ μ₁ q ≤ μ_max)
    (hμ₂_bd : ∀ q : R2, μ_min ≤ μ₂ q ∧ μ₂ q ≤ μ_max)
    {τ₁ u₁₂ τ₂ u₂₁ : R3 → ℝ}
    (hτ₁ : ContDiff ℝ 1 τ₁) (hu₁₂ : ContDiff ℝ 1 u₁₂)
    (hτ₂ : ContDiff ℝ 1 τ₂) (hu₂₁ : ContDiff ℝ 1 u₂₁)
    (hper_τ₁ : ∀ x y θ, τ₁ (mk3 x y (θ + 2 * Real.pi)) = τ₁ (mk3 x y θ))
    (hper_u₁₂ : ∀ x y θ, u₁₂ (mk3 x y (θ + 2 * Real.pi)) = u₁₂ (mk3 x y θ))
    (hper_τ₂ : ∀ x y θ, τ₂ (mk3 x y (θ + 2 * Real.pi)) = τ₂ (mk3 x y θ))
    (hper_u₂₁ : ∀ x y θ, u₂₁ (mk3 x y (θ + 2 * Real.pi)) = u₂₁ (mk3 x y θ))
    (hXτ₁ : ∀ p : R3, vfX μ₁ τ₁ p = -1)
    (hXu₁₂ : ∀ p : R3, vfX μ₁ u₁₂ p = -Real.exp (μ₂ (xy2 p) - μ₁ (xy2 p)))
    (hXτ₂ : ∀ p : R3, vfX μ₂ τ₂ p = -1)
    (hXu₂₁ : ∀ p : R3, vfX μ₂ u₂₁ p = -Real.exp (μ₁ (xy2 p) - μ₂ (xy2 p)))
    (hbd₁ : IsIncomingUpperBound L ε (fun p => τ₁ p - u₁₂ p))
    (hbd₂ : IsIncomingUpperBound L ε (fun p => τ₂ p - u₂₁ p)) :
    Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2) ≤
      Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε ∧
    Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2) ≤
      Real.exp (-μ_min) * Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε := by
  have hid := mukhometov_conformal_defect_identity_2D L hμ₁ hμ₂ hτ₁ hu₁₂ hτ₂ hu₂₁
    hper_τ₁ hper_u₁₂ hper_τ₂ hper_u₂₁ hXτ₁ hXu₁₂ hXτ₂ hXu₂₁
  have hb1 := neg_geodesicBdryFlux_le_of_incoming_bound hL hε hμ₁.continuous
    (fun q => (hμ₁_bd q).2)
    (show Continuous (fun p => τ₁ p - u₁₂ p) from hτ₁.continuous.sub hu₁₂.continuous) hbd₁
  have hb2 := neg_geodesicBdryFlux_le_of_incoming_bound hL hε hμ₂.continuous
    (fun q => (hμ₂_bd q).2)
    (show Continuous (fun p => τ₂ p - u₂₁ p) from hτ₂.continuous.sub hu₂₁.continuous) hbd₂
  have hL2_exp : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2 ≤
      (8 * L * Real.exp μ_max / Real.pi) * ε := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [show (8 * L * Real.exp μ_max / Real.pi) * ε =
        (16 * L * Real.exp μ_max * ε) / (2 * Real.pi) by
      field_simp [Real.pi_ne_zero]; ring, le_div_iff₀ h2pi, mul_comm]
    linarith
  have hpart1 : Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2) ≤
      Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hL2_exp
  refine ⟨hpart1, ?_⟩
  -- Pointwise lower bound: |e^a - e^b| ≥ e^{μ_min} |a - b| via exp(t) ≥ 1 + t
  have hpt_exp : ∀ q : R2, Real.exp (2 * μ_min) * (μ₁ q - μ₂ q) ^ 2 ≤
      (Real.exp (μ₁ q) - Real.exp (μ₂ q)) ^ 2 := fun q => by
    have h1 : Real.exp μ_min * |μ₁ q - μ₂ q| ≤ |Real.exp (μ₁ q) - Real.exp (μ₂ q)| := by
      rcases le_total (μ₁ q) (μ₂ q) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos
          (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))]
        have hex : 1 + (μ₂ q - μ₁ q) ≤ Real.exp (μ₂ q - μ₁ q) := by
          linarith [Real.add_one_le_exp (μ₂ q - μ₁ q)]
        have hmul : Real.exp (μ₁ q) * (μ₂ q - μ₁ q) ≤ Real.exp (μ₂ q) - Real.exp (μ₁ q) := by
          have h2 : Real.exp (μ₁ q) * (1 + (μ₂ q - μ₁ q)) ≤
              Real.exp (μ₁ q) * Real.exp (μ₂ q - μ₁ q) :=
            mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le
          rw [← Real.exp_add, add_sub_cancel] at h2; linarith
        have h3 : Real.exp μ_min * (μ₂ q - μ₁ q) ≤ Real.exp (μ₁ q) * (μ₂ q - μ₁ q) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hμ₁_bd q).1) (sub_nonneg.mpr hle)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg
          (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
        have hex : 1 + (μ₁ q - μ₂ q) ≤ Real.exp (μ₁ q - μ₂ q) := by
          linarith [Real.add_one_le_exp (μ₁ q - μ₂ q)]
        have hmul : Real.exp (μ₂ q) * (μ₁ q - μ₂ q) ≤ Real.exp (μ₁ q) - Real.exp (μ₂ q) := by
          have h2 : Real.exp (μ₂ q) * (1 + (μ₁ q - μ₂ q)) ≤
              Real.exp (μ₂ q) * Real.exp (μ₁ q - μ₂ q) :=
            mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le
          rw [← Real.exp_add, add_sub_cancel] at h2; linarith
        have h3 : Real.exp μ_min * (μ₁ q - μ₂ q) ≤ Real.exp (μ₂ q) * (μ₁ q - μ₂ q) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hμ₂_bd q).1) (sub_nonneg.mpr hle)
        linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h1 2
    rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat] using hsq
  have hμ_c : Continuous (fun p : ℝ × ℝ =>
      Real.exp (2 * μ_min) * (μ₁ (mk2 p.1 p.2) - μ₂ (mk2 p.1 p.2)) ^ 2) :=
    continuous_const.mul (((hμ₁.continuous.comp continuous_mk2_prod).sub
      (hμ₂.continuous.comp continuous_mk2_prod)).pow 2)
  have he_c : Continuous (fun p : ℝ × ℝ =>
      (Real.exp (μ₁ (mk2 p.1 p.2)) - Real.exp (μ₂ (mk2 p.1 p.2))) ^ 2) :=
    (((Real.continuous_exp.comp (hμ₁.continuous.comp continuous_mk2_prod)).sub
      (Real.continuous_exp.comp (hμ₂.continuous.comp continuous_mk2_prod))).pow 2)
  have hmono : Real.exp (2 * μ_min) *
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2) ≤
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2 := by
    simp_rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hμ_c (-L / 2) (L / 2)).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        he_c (-L / 2) (L / 2)).intervalIntegrable _ _)
      fun x _ => intervalIntegral.integral_mono_on (by linarith)
        ((hμ_c.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
        ((he_c.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
        fun y _ => hpt_exp (mk2 x y)
  have hsq_mu : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2 ≤
      Real.exp (-2 * μ_min) * ((8 * L * Real.exp μ_max / Real.pi) * ε) := by
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hL2_exp)
      (Real.exp_pos (-2 * μ_min)).le
    have hinv : Real.exp (-2 * μ_min) * Real.exp (2 * μ_min) = 1 := by
      rw [← Real.exp_add]; simp
    calc _ = (Real.exp (-2 * μ_min) * Real.exp (2 * μ_min)) *
              ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
                (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2 := by rw [hinv, one_mul]
      _ = Real.exp (-2 * μ_min) * (Real.exp (2 * μ_min) *
              ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
                (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2) := by ring
      _ ≤ _ := hmul
  calc Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2)
      ≤ Real.sqrt (Real.exp (-2 * μ_min) * ((8 * L * Real.exp μ_max / Real.pi) * ε)) :=
        Real.sqrt_le_sqrt hsq_mu
    _ = Real.sqrt (Real.exp (-μ_min) ^ 2) *
          (Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε) := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (by positivity)]
        congr 2; rw [sq, ← Real.exp_add]; congr 1; ring
    _ = Real.exp (-μ_min) * Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε := by
        rw [Real.sqrt_sq (Real.exp_pos _).le]; ring

/-- **Global Nonlinear Mukhometov (1977) Conformal Boundary Rigidity (`ε = 0`, any curvature):**
if two `C²` conformal metrics `e^{2μ₁} I₂`, `e^{2μ₂} I₂` on `[-L/2, L/2]²` have matching incoming
boundary travel-time upper bounds (`τ₁ ≤ u₁₂` on `∂_+ S_{g₁}` and `τ₂ ≤ u₂₁` on `∂_+ S_{g₂}`),
then `μ₁(x, y) = μ₂(x, y)` for ALL `(x, y) ∈ [-L/2, L/2]²`! -/
theorem mukhometov_conformal_boundary_rigidity_2D {L μ_min μ_max : ℝ} (hL : 0 < L)
    {μ₁ μ₂ : R2 → ℝ} (hμ₁ : ContDiff ℝ 2 μ₁) (hμ₂ : ContDiff ℝ 2 μ₂)
    (hμ₁_bd : ∀ q : R2, μ_min ≤ μ₁ q ∧ μ₁ q ≤ μ_max)
    (hμ₂_bd : ∀ q : R2, μ_min ≤ μ₂ q ∧ μ₂ q ≤ μ_max)
    {τ₁ u₁₂ τ₂ u₂₁ : R3 → ℝ}
    (hτ₁ : ContDiff ℝ 1 τ₁) (hu₁₂ : ContDiff ℝ 1 u₁₂)
    (hτ₂ : ContDiff ℝ 1 τ₂) (hu₂₁ : ContDiff ℝ 1 u₂₁)
    (hper_τ₁ : ∀ x y θ, τ₁ (mk3 x y (θ + 2 * Real.pi)) = τ₁ (mk3 x y θ))
    (hper_u₁₂ : ∀ x y θ, u₁₂ (mk3 x y (θ + 2 * Real.pi)) = u₁₂ (mk3 x y θ))
    (hper_τ₂ : ∀ x y θ, τ₂ (mk3 x y (θ + 2 * Real.pi)) = τ₂ (mk3 x y θ))
    (hper_u₂₁ : ∀ x y θ, u₂₁ (mk3 x y (θ + 2 * Real.pi)) = u₂₁ (mk3 x y θ))
    (hXτ₁ : ∀ p : R3, vfX μ₁ τ₁ p = -1)
    (hXu₁₂ : ∀ p : R3, vfX μ₁ u₁₂ p = -Real.exp (μ₂ (xy2 p) - μ₁ (xy2 p)))
    (hXτ₂ : ∀ p : R3, vfX μ₂ τ₂ p = -1)
    (hXu₂₁ : ∀ p : R3, vfX μ₂ u₂₁ p = -Real.exp (μ₁ (xy2 p) - μ₂ (xy2 p)))
    (hbd₁ : IsIncomingUpperBound L 0 (fun p => τ₁ p - u₁₂ p))
    (hbd₂ : IsIncomingUpperBound L 0 (fun p => τ₂ p - u₂₁ p)) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      μ₁ (mk2 x y) = μ₂ (mk2 x y) := by
  have hstab := (mukhometov_conformal_stability_2D hL le_rfl hμ₁ hμ₂ hμ₁_bd hμ₂_bd
    hτ₁ hu₁₂ hτ₂ hu₂₁ hper_τ₁ hper_u₁₂ hper_τ₂ hper_u₂₁ hXτ₁ hXu₁₂ hXτ₂ hXu₂₁ hbd₁ hbd₂).2
  rw [Real.sqrt_zero, mul_zero] at hstab
  have hnn : 0 ≤ ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hsqrt0 : Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2) = 0 := le_antisymm hstab (Real.sqrt_nonneg _)
  have hint0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2 = 0 := by
    rw [← Real.sq_sqrt hnn, hsqrt0]; norm_num
  have hsq0 := eq_zero_on_square_of_double_integral_eq_zero hL
    ((hμ₁.continuous.sub hμ₂.continuous).pow 2) (fun _ => sq_nonneg _) hint0
  intro x hx y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq0 x hx y hy))

/-- **3D Slicewise Nonlinear Mukhometov Conformal Stability (`O(√ε)`) & Boundary Rigidity:**
for 3D conformal exponents `μ₁, μ₂ : R3 → ℝ` on `[-L/2, L/2]³` whose 2D slices
`q ↦ μ_i(mk3 x₀ (q 0) (q 1))` satisfy the Mukhometov incoming bound `ε ≥ 0` on every slice
`x₀ ∈ [-L/2, L/2]`, we obtain `‖e^{μ₁} - e^{μ₂}‖_{L²(Q_L³)} ≤ √(8 L² e^{μ_max} / π) √ε` and
(when `ε = 0`) global 3D uniqueness `μ₁ = μ₂` everywhere on `[-L/2, L/2]³`. -/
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
  have hslice_c2 : ∀ (x₀ : ℝ) {μ : R3 → ℝ}, ContDiff ℝ 2 μ →
      ContDiff ℝ 2 (fun q : R2 => μ (mk3 x₀ (q 0) (q 1))) := fun x₀ μ hμ => by
    have hlin : ContDiff ℝ 2 (fun q : R2 => mk3 x₀ (q 0) (q 1)) := by
      have heq : (fun q : R2 => mk3 x₀ (q 0) (q 1)) =
          fun q => x₀ • b3 0 + q 0 • b3 1 + q 1 • b3 2 :=
        funext fun q => mk3_eq_lin _ _ _
      rw [heq]
      exact ((contDiff_const).add
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)
    exact hμ.comp hlin
  have hslice_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2),
      ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2 ≤
      (8 * L * Real.exp μ_max / Real.pi) * ε := fun x₀ hx₀ => by
    obtain ⟨τ₁, u₁₂, τ₂, u₂₁, hτ₁, hu₁₂, hτ₂, hu₂₁, hp1, hp12, hp2, hp21,
      hX1, hX12, hX2, hX21, hb1, hb2⟩ := hslices x₀ hx₀
    have hst := (mukhometov_conformal_stability_2D hL hε (hslice_c2 x₀ hμ₁) (hslice_c2 x₀ hμ₂)
      (fun q => hμ₁_bd _) (fun q => hμ₂_bd _) hτ₁ hu₁₂ hτ₂ hu₂₁ hp1 hp12 hp2 hp21
      hX1 hX12 hX2 hX21 hb1 hb2).1
    simp only [mk2_apply_0, mk2_apply_1] at hst
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hst 2
    have hnn : 0 ≤ ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hnn, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hε] at hsq
    exact hsq
  have h3_cont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (Real.exp (μ₁ (mk3 p.1.1 p.1.2 p.2)) - Real.exp (μ₂ (mk3 p.1.1 p.1.2 p.2))) ^ 2) :=
    ((Real.continuous_exp.comp (hμ₁.continuous.comp continuous_mk3_prod)).sub
      (Real.continuous_exp.comp (hμ₂.continuous.comp continuous_mk3_prod))).pow 2
  have h2_cont : Continuous (fun p : ℝ × ℝ => ∫ x₂ in (-L / 2)..(L / 2),
      (Real.exp (μ₁ (mk3 p.1 p.2 x₂)) - Real.exp (μ₂ (mk3 p.1 p.2 x₂))) ^ 2) :=
    cont_param_int
      (f := fun (p : ℝ × ℝ) x₂ =>
        (Real.exp (μ₁ (mk3 p.1 p.2 x₂)) - Real.exp (μ₂ (mk3 p.1 p.2 x₂))) ^ 2)
      h3_cont (-L / 2) (L / 2)
  have h1_cont : Continuous (fun x₀ : ℝ => ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2),
      (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2) :=
    cont_param_int
      (f := fun x₀ x₁ => ∫ x₂ in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2)
      h2_cont (-L / 2) (L / 2)
  have h3_le : ∫ x₀ in (-L / 2)..(L / 2), ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2),
        (Real.exp (μ₁ (mk3 x₀ x₁ x₂)) - Real.exp (μ₂ (mk3 x₀ x₁ x₂))) ^ 2 ≤
      (8 * L ^ 2 * Real.exp μ_max / Real.pi) * ε := by
    calc _ ≤ ∫ _x₀ in (-L / 2)..(L / 2), ((8 * L * Real.exp μ_max / Real.pi) * ε) :=
          intervalIntegral.integral_mono_on (by linarith)
            (h1_cont.intervalIntegrable _ _) intervalIntegrable_const hslice_bd
      _ = (8 * L ^ 2 * Real.exp μ_max / Real.pi) * ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  constructor
  · rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h3_le
  · intro hε0 x₀ hx₀ x₁ hx₁ x₂ hx₂
    obtain ⟨τ₁, u₁₂, τ₂, u₂₁, hτ₁, hu₁₂, hτ₂, hu₂₁, hp1, hp12, hp2, hp21,
      hX1, hX12, hX2, hX21, hb1, hb2⟩ := hslices x₀ hx₀
    rw [hε0] at hb1 hb2
    exact mukhometov_conformal_boundary_rigidity_2D hL (hslice_c2 x₀ hμ₁) (hslice_c2 x₀ hμ₂)
      (fun q => hμ₁_bd _) (fun q => hμ₂_bd _) hτ₁ hu₁₂ hτ₂ hu₂₁ hp1 hp12 hp2 hp21
      hX1 hX12 hX2 hX21 hb1 hb2 x₁ hx₁ x₂ hx₂

end MukhometovConformalRigidity2D

/-! ## Section 3: Exact 2D Pestov Tensor Tomography — 1-Forms, Guillemin–Kazhdan Mode Identity,
    Pestov–Uhlmann 2-Tensors & Paternain–Salo–Uhlmann All-Order `m`-Tensors (`K ≤ 0`) -/

section PestovCurvedTensorXRay2D

/-! ### 3A. Curved 1-Form Exact Stability & Potential Rigidity (`K ≤ 0`) -/

/-- Evaluation of a 1-form `α = α₀ dx + α₁ dy` on unit tangent vectors `(x, y, θ) ∈ S M₀`
for `g_μ = e^{2μ} (dx² + dy²)`: `α_♯(x, y, θ) = e^{-μ(x, y)} (α₀ cos θ + α₁ sin θ)`. -/
noncomputable def oneFormEval (μ α₀ α₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (α₀ (xy2 p) * Real.cos (p 2) + α₁ (xy2 p) * Real.sin (p 2))

private lemma smNormSq_nonneg' {L : ℝ} (hL : 0 < L) (μ : R2 → ℝ) (f : R3 → ℝ) :
    0 ≤ smNormSq L μ f := by
  unfold smNormSq smInner
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ =>
        mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le

private lemma smInner_add_left' {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f₁ f₂ g : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    smInner L μ (fun p => f₁ p + f₂ p) g = smInner L μ f₁ g + smInner L μ f₂ g := by
  have hmk2 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) :=
    continuous_mk2_prod.comp continuous_fst
  have hc_w : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun q : (ℝ × ℝ) × ℝ => φ (mk3 q.1.1 q.1.2 q.2) * g (mk3 q.1.1 q.1.2 q.2) *
        Real.exp (2 * μ (mk2 q.1.1 q.1.2))) := fun hφ =>
    ((hφ.comp continuous_mk3_prod).mul (hg.comp continuous_mk3_prod)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.comp hmk2)))
  have hcy : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 p.1 p.2 θ) * g (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc_w hφ) _ _
  have hcx : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcy hφ) _ _
  unfold smInner
  rw [← intervalIntegral.integral_add ((hcx hf₁).intervalIntegrable _ _)
    ((hcx hf₂).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have iy1 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
      f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) volume (-L / 2) (L / 2) :=
    ((hcy hf₁).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
  have iy2 : IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
      f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) volume (-L / 2) (L / 2) :=
    ((hcy hf₂).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add iy1 iy2]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have iθ1 : IntervalIntegrable (fun θ =>
      f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) volume (-Real.pi) Real.pi :=
    ((hc_w hf₁).comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
  have iθ2 : IntervalIntegrable (fun θ =>
      f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) volume (-Real.pi) Real.pi :=
    ((hc_w hf₂).comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add iθ1 iθ2]
  exact intervalIntegral.integral_congr fun θ _ => by ring

private lemma smInner_symm' (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ f g = smInner L μ g f := by
  unfold smInner
  exact intervalIntegral.integral_congr fun x _ =>
    intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring

private lemma smInner_add_right' {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g₁ g₂ : R3 → ℝ} (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    smInner L μ f (fun p => g₁ p + g₂ p) = smInner L μ f g₁ + smInner L μ f g₂ := by
  rw [smInner_symm', smInner_add_left' hμ hg₁ hg₂ hf, smInner_symm', smInner_symm' L μ g₂ f]

private lemma smInner_neg_left' (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ (fun p => -f p) g = -smInner L μ f g := by
  unfold smInner
  have h : ∀ x y θ : ℝ, -f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
      -(f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun _ _ _ => by ring
  simp_rw [h, intervalIntegral.integral_neg]

private lemma smWeightedSq_nonpos_of_K {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ}
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0) (v : R3 → ℝ) :
    smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) v ≤ 0 := by
  unfold smWeightedSq smInner
  have hi_np : ∀ {a b : ℝ} {φ : ℝ → ℝ}, a ≤ b → (∀ t ∈ Set.Icc a b, φ t ≤ 0) →
      ∫ t in a..b, φ t ≤ 0 := fun {a b φ} hab hle => by
    have h : 0 ≤ ∫ t in a..b, -φ t :=
      intervalIntegral.integral_nonneg hab fun t ht => neg_nonneg.mpr (hle t ht)
    rw [intervalIntegral.integral_neg] at h; linarith
  exact hi_np (by linarith) fun x hx => hi_np (by linarith) fun y hy =>
    hi_np (by linarith [Real.pi_pos]) fun θ _ => by
      have hkx : gaussCurv2D μ (mk2 x y) ≤ 0 := hK x hx y hy
      have hsq : 0 ≤ v (mk3 x y θ) * v (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) :=
        mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
      change gaussCurv2D μ (mk2 x y) * v (mk3 x y θ) * v (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y)) ≤ 0
      nlinarith only [hkx, hsq]

private lemma vfV_oneFormEval {μ α₀ α₁ : R2 → ℝ}
    (hμ : ContDiff ℝ 1 μ) (hα₀ : ContDiff ℝ 1 α₀) (hα₁ : ContDiff ℝ 1 α₁) (p : R3) :
    vfV (oneFormEval μ α₀ α₁) p =
      Real.exp (-μ (xy2 p)) * (-α₀ (xy2 p) * Real.sin (p 2) + α₁ (xy2 p) * Real.cos (p 2)) := by
  have hE : ContDiff ℝ 1 (fun z : R3 => Real.exp (-μ (xy2 z))) :=
    ((hμ.comp (contDiff_xy2.of_le le_top)).neg).exp
  have ha0 : ContDiff ℝ 1 (fun z : R3 => α₀ (xy2 z)) := hα₀.comp (contDiff_xy2.of_le le_top)
  have ha1 : ContDiff ℝ 1 (fun z : R3 => α₁ (xy2 z)) := hα₁.comp (contDiff_xy2.of_le le_top)
  have hc : ContDiff ℝ 1 (fun z : R3 => Real.cos (z 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ 1 (fun z : R3 => Real.sin (z 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hE0 : dR 2 (fun z : R3 => Real.exp (-μ (xy2 z))) p = 0 :=
    dR_xy2_comp' (hμ.neg.exp.differentiable one_ne_zero (xy2 p)) 2
  have ha0_0 : dR 2 (fun z : R3 => α₀ (xy2 z)) p = 0 :=
    dR_xy2_comp' (hα₀.differentiable one_ne_zero (xy2 p)) 2
  have ha1_0 : dR 2 (fun z : R3 => α₁ (xy2 z)) p = 0 :=
    dR_xy2_comp' (hα₁.differentiable one_ne_zero (xy2 p)) 2
  unfold vfV oneFormEval
  rw [dR_mul' (hE.differentiable one_ne_zero p)
        (((ha0.mul hc).add (ha1.mul hs)).differentiable one_ne_zero p) 2,
      hE0, zero_mul, zero_add,
      dR_add' ((ha0.mul hc).differentiable one_ne_zero p)
        ((ha1.mul hs).differentiable one_ne_zero p) 2,
      dR_mul' (ha0.differentiable one_ne_zero p) (hc.differentiable one_ne_zero p) 2,
      dR_mul' (ha1.differentiable one_ne_zero p) (hs.differentiable one_ne_zero p) 2,
      ha0_0, ha1_0]
  have hcd : dR 2 (fun z : R3 => Real.cos (z 2)) p = -Real.sin (p 2) := by
    simpa using dR_cos_mul_p2 1 2 p
  have hsd : dR 2 (fun z : R3 => Real.sin (z 2)) p = Real.cos (p 2) := by
    simpa using dR_sin_mul_p2 1 2 p
  rw [hcd, hsd]; ring

/-- **Exact Curved 1-Form Pestov Stability (Zero Cross-Term Cancellation!):**
on ANY non-positively curved conformal surface `(Q_L, e^{2μ} I₂)` (`K ≤ 0`), for ANY `C³`
Pestov-admissible `u`, ANY `C²` 1-form `(α₀, α₁)`, and ANY `C¹` `2π`-periodic residual `r` solving
`X_μ u = -α_♯ + r`, the degree-1 identity `V² α_♯ = -α_♯` cancels all `α_♯` and cross terms
IDENTICALLY, yielding:
`‖X_μ (V u)‖_μ² + ‖r‖_μ² ≤ ‖V r‖_μ²`! -/
theorem pestov_1form_exact_stability_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hr_per : ∀ x y θ, r (mk3 x y (θ + 2 * Real.pi)) = r (mk3 x y θ))
    (htrans : ∀ p : R3, vfX μ u p = -oneFormEval μ α₀ α₁ p + r p) :
    smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ r ≤ smNormSq L μ (vfV r) := by
  have hpestov := pestov_identity_2D L hμ hu hadm
  have hK_np := smWeightedSq_nonpos_of_K hL hK (vfV u)
  let f : R3 → ℝ := fun p => -oneFormEval μ α₀ α₁ p
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hf_c2 : ContDiff ℝ 2 f := by
    have hE : ContDiff ℝ 2 (fun z : R3 => Real.exp (-μ (xy2 z))) :=
      ((hμ2.comp (contDiff_xy2.of_le le_top)).neg).exp
    have hc : ContDiff ℝ 2 (fun z : R3 => Real.cos (z 2)) :=
      (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
    have hs : ContDiff ℝ 2 (fun z : R3 => Real.sin (z 2)) :=
      (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
    exact (hE.mul (((hα₀.comp (contDiff_xy2.of_le le_top)).mul hc).add
      ((hα₁.comp (contDiff_xy2.of_le le_top)).mul hs))).neg
  have hVf_c1 : ContDiff ℝ 1 (vfV f) := contDiff_dR' (n := 1) hf_c2 2
  have hVr_c : Continuous (vfV r) := (contDiff_dR' (n := 0) hr 2).continuous
  have hf_per : ∀ x y θ, f (mk3 x y (θ + 2 * Real.pi)) = f (mk3 x y θ) := fun x y θ => by
    simp [f, oneFormEval, xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hVf_eq : ∀ p : R3, vfV f p =
      -(Real.exp (-μ (xy2 p)) * (-α₀ (xy2 p) * Real.sin (p 2) + α₁ (xy2 p) * Real.cos (p 2))) :=
    fun p => by
      dsimp only [f, vfV]
      rw [dR_neg' 2]
      exact congrArg Neg.neg (vfV_oneFormEval hμ1 (hα₀.of_le (by norm_num))
        (hα₁.of_le (by norm_num)) p)
  have hVf_per : ∀ x y θ, vfV f (mk3 x y (θ + 2 * Real.pi)) = vfV f (mk3 x y θ) := fun x y θ => by
    rw [hVf_eq, hVf_eq]; simp [xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hVVf : vfV (vfV f) = fun p => -f p := funext fun p => by
    have heq : vfV f = fun z => oneFormEval μ (fun q => -α₁ q) α₀ z := funext fun z => by
      rw [hVf_eq z]; unfold oneFormEval; ring
    rw [heq, vfV_oneFormEval hμ1 (hα₁.of_le (by norm_num)).neg (hα₀.of_le (by norm_num)) p]
    dsimp only [f]; unfold oneFormEval; ring
  have hXu_eq : vfX μ u = fun p => f p + r p := funext htrans
  have hVXu_eq : vfV (vfX μ u) = fun p => vfV f p + vfV r p := funext fun p => by
    rw [hXu_eq]; exact dR_add' (hf_c2.differentiable (by norm_num) p)
      (hr.differentiable one_ne_zero p) 2
  -- By V-skew-adjointness + V² f = -f: ⟪V f, V f⟫ = ⟪f, f⟫ and ⟪V f, V r⟫ = ⟪f, r⟫!
  have hVff : smNormSq L μ (vfV f) = smNormSq L μ f := by
    unfold smNormSq
    have hsk := smInner_V_skew L hμ1 hVf_c1 (hf_c2.of_le (by norm_num)) hVf_per hf_per
    rw [hVVf, smInner_neg_left'] at hsk
    linarith
  have hVfr : smInner L μ (vfV f) (vfV r) = smInner L μ f r := by
    have hsk := smInner_V_skew L hμ1 hVf_c1 hr hVf_per hr_per
    rw [hVVf, smInner_neg_left'] at hsk
    linarith
  have hfr_c : Continuous (fun p => f p + r p) := hf_c2.continuous.add hr.continuous
  have hVfr_c : Continuous (fun p => vfV f p + vfV r p) := hVf_c1.continuous.add hVr_c
  have hnorm_X : smNormSq L μ (vfX μ u) =
      smNormSq L μ f + 2 * smInner L μ f r + smNormSq L μ r := by
    unfold smNormSq
    rw [hXu_eq, smInner_add_left' hμ.continuous hf_c2.continuous hr.continuous hfr_c,
      smInner_add_right' hμ.continuous hf_c2.continuous hf_c2.continuous hr.continuous,
      smInner_add_right' hμ.continuous hr.continuous hf_c2.continuous hr.continuous,
      smInner_symm' L μ r f]
    ring
  have hnorm_VX : smNormSq L μ (vfV (vfX μ u)) =
      smNormSq L μ (vfV f) + 2 * smInner L μ (vfV f) (vfV r) + smNormSq L μ (vfV r) := by
    unfold smNormSq
    rw [hVXu_eq, smInner_add_left' hμ.continuous hVf_c1.continuous hVr_c hVfr_c,
      smInner_add_right' hμ.continuous hVf_c1.continuous hVf_c1.continuous hVr_c,
      smInner_add_right' hμ.continuous hVr_c hVf_c1.continuous hVr_c,
      smInner_symm' L μ (vfV r) (vfV f)]
    ring
  linarith

/-- **Curved-Surface 1-Form Potential Rigidity (`I_1 α = 0 ⟹ α = d u₀`, `K ≤ 0`):**
if `K ≤ 0` on `Q_L`, `u` is `C³` Pestov-admissible solving `X_μ u = -α_♯`, and geodesic-flow
Poincaré holds on `V u`, then `u₀(q) := -u(mk3 (q 0) (q 1) 0)` is `C³`, vanishes on `∂Q_L`, and
satisfies `α₀ = ∂_x u₀`, `α₁ = ∂_y u₀` everywhere on `[-L/2, L/2]²`! -/
theorem pestov_1form_potential_rigidity_2D {L C_P : ℝ} (hL : 0 < L) (_hCP : 0 ≤ C_P)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ C_P * smNormSq L μ (vfX μ (vfV u)))
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    (htrans : ∀ p : R3, vfX μ u p = -oneFormEval μ α₀ α₁ p) :
    let u₀ : R2 → ℝ := fun q => -u (mk3 (q 0) (q 1) 0)
    ContDiff ℝ 3 u₀ ∧
    (∀ y, u₀ (mk2 (L / 2) y) = 0 ∧ u₀ (mk2 (-L / 2) y) = 0) ∧
    (∀ x, u₀ (mk2 x (L / 2)) = 0 ∧ u₀ (mk2 x (-L / 2)) = 0) ∧
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      α₀ (mk2 x y) = d2 0 u₀ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 u₀ (mk2 x y) := by
  intro u₀
  have hst := pestov_1form_exact_stability_2D hL hμ hK hu hadm hα₀ hα₁
    (r := fun _ => (0 : ℝ)) contDiff_const (fun _ _ _ => rfl)
    (fun p => by rw [htrans p, add_zero])
  have hVr0 : smNormSq L μ (vfV (fun _ : R3 => (0 : ℝ))) = 0 := by
    unfold smNormSq smInner vfV dR
    have h0 : ∀ p : R3, fderiv ℝ (fun _ : R3 => (0 : ℝ)) p (b3 2) = 0 := fun p => by simp
    simp_rw [h0]; simp
  have hr0 : smNormSq L μ (fun _ : R3 => (0 : ℝ)) = 0 := by
    unfold smNormSq smInner; simp
  have hXVu0 : smNormSq L μ (vfX μ (vfV u)) = 0 :=
    le_antisymm (by linarith [hst, hVr0, hr0]) (smNormSq_nonneg' hL μ _)
  have hVu_norm0 : smNormSq L μ (vfV u) = 0 :=
    le_antisymm (by rw [hXVu0, mul_zero] at hpoinV; exact hpoinV) (smNormSq_nonneg' hL μ _)
  -- Deduce V u = 0 everywhere on [-L/2, L/2]² × [-π, π]
  have hVu_c : Continuous (vfV u) := (contDiff_dR' (n := 2) hu 2).continuous
  have hVu_sq_c : Continuous (fun q : R2 => ∫ θ in (-Real.pi)..Real.pi,
      vfV u (mk3 (q 0) (q 1) θ) * vfV u (mk3 (q 0) (q 1) θ) * Real.exp (2 * μ q)) := by
    have h3 : Continuous (fun p : R2 × ℝ =>
        vfV u (mk3 (p.1 0) (p.1 1) p.2) * vfV u (mk3 (p.1 0) (p.1 1) p.2) *
          Real.exp (2 * μ p.1)) := by
      have hm : Continuous (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) :=
        continuous_mk3_prod.comp
          ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp continuous_fst).prodMk
            ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp
              continuous_fst)).prodMk continuous_snd)
      exact ((hVu_c.comp hm).mul (hVu_c.comp hm)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp continuous_fst)))
    exact cont_param_int
      (f := fun (q : R2) θ =>
        vfV u (mk3 (q 0) (q 1) θ) * vfV u (mk3 (q 0) (q 1) θ) * Real.exp (2 * μ q))
      h3 (-Real.pi) Real.pi
  have hVu_xy0 := eq_zero_on_square_of_double_integral_eq_zero hL hVu_sq_c
    (fun q => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) hVu_norm0
  have hVu0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, vfV u (mk3 x y θ) = 0 := fun x hx y hy θ hθ => by
    have hθ_c : Continuous (fun t =>
        vfV u (mk3 x y t) * vfV u (mk3 x y t) * Real.exp (2 * μ (mk2 x y))) := by
      have hm : Continuous (fun t => mk3 x y t) :=
        continuous_mk3_prod.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
      exact ((hVu_c.comp hm).mul (hVu_c.comp hm)).mul continuous_const
    have hz := eq_zero_on_Icc_of_intervalIntegral_eq_zero' (by linarith [Real.pi_pos]) hθ_c
      (fun _ _ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) (hVu_xy0 x hx y hy) θ hθ
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (Real.exp_pos _).ne')
  -- u₀ ∈ C³ and vanishes on ∂Q_L
  have hlin : ContDiff ℝ 3 (fun q : R2 => mk3 (q 0) (q 1) 0) := by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) 0) =
        fun q => q 0 • b3 0 + q 1 • b3 1 + (0 : ℝ) • b3 2 :=
      funext fun q => mk3_eq_lin _ _ _
    rw [heq]
    exact (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      contDiff_const
  refine ⟨(hu.comp hlin).neg, ?_, ?_, ?_⟩
  · intro y; simp [u₀, (hadm.2.1 y 0).1, (hadm.2.1 y 0).2]
  · intro x; simp [u₀, (hadm.2.2 x 0).1, (hadm.2.2 x 0).2]
  · intro x hx y hy
    -- u(x, y, θ) is constant in θ on [-π, π]
    have hu_const : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, u (mk3 x y θ) = u (mk3 x y 0) :=
      fun θ hθ => by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
            HasDerivAt (fun s => u (mk3 x y s)) 0 t := fun t ht => by
          have ht_icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
            rcases le_total 0 θ with h0θ | hθ0
            · rw [Set.uIcc_of_le h0θ] at ht
              exact ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans hθ.2⟩
            · rw [Set.uIcc_of_ge hθ0] at ht
              exact ⟨hθ.1.trans ht.1, by linarith [Real.pi_pos, ht.2]⟩
          have hl : HasDerivAt (fun s => mk3 x y s) (b3 2) t := by
            have heq : (fun s => mk3 x y s) = fun s => mk3 x y 0 + s • b3 2 := by
              funext s; ext j; match j with
              | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            rw [heq]; simpa using ((hasDerivAt_id t).smul_const (b3 2)).const_add (mk3 x y 0)
          have hcomp := (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
          have h0 : fderiv ℝ u (mk3 x y t) (b3 2) = 0 := hVu0 x hx y hy t ht_icc
          rwa [h0] at hcomp
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at hsub
        linarith
    -- ∂_0 u₀ (mk2 x y) = -dR 0 u (mk3 x y 0), and evaluate X u = -α_♯ at θ = 0 and θ = π/2!
    have hd2_u0 : ∀ j : Fin 2, d2 j u₀ (mk2 x y) =
        -dR (match j with | 0 => 0 | 1 => 1) u (mk3 x y 0) := fun j => by
      have h1 : HasDerivAt (fun t : ℝ => u₀ (mk2 x y + t • e2 j)) (d2 j u₀ (mk2 x y)) 0 :=
        hasDerivAt_comp_line' (v := e2 j) ((hu.comp hlin).neg.differentiable (by norm_num) _)
      match j with
      | 0 =>
        have hline : (fun t : ℝ => u₀ (mk2 x y + t • e2 0)) =
            fun t => -u (mk3 x y 0 + t • b3 0) := funext fun t => by
          dsimp only [u₀]; congr 2; ext k; match k with
          | 0 => simp [mk3, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_00]
          | 1 => simp [mk3, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_01]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        have h2 : HasDerivAt (fun t : ℝ => u₀ (mk2 x y + t • e2 0)) (-dR 0 u (mk3 x y 0)) 0 := by
          rw [hline]
          exact (hasDerivAt_comp_line' (v := b3 0) (hu.differentiable (by norm_num) _)).neg
        exact h1.unique h2
      | 1 =>
        have hline : (fun t : ℝ => u₀ (mk2 x y + t • e2 1)) =
            fun t => -u (mk3 x y 0 + t • b3 1) := funext fun t => by
          dsimp only [u₀]; congr 2; ext k; match k with
          | 0 => simp [mk3, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_10]
          | 1 => simp [mk3, mk2, b3, EuclideanSpace.basisFun_apply, e2_apply_11]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        have h2 : HasDerivAt (fun t : ℝ => u₀ (mk2 x y + t • e2 1)) (-dR 1 u (mk3 x y 0)) 0 := by
          rw [hline]
          exact (hasDerivAt_comp_line' (v := b3 1) (hu.differentiable (by norm_num) _)).neg
        exact h1.unique h2
    -- Also dR 1 u (mk3 x y (π/2)) = dR 1 u (mk3 x y 0) since V (dR 1 u) = dR 1 (V u) = 0 on Q_L!
    have hd1_pi2 : dR 1 u (mk3 x y (Real.pi / 2)) = dR 1 u (mk3 x y 0) := by
      have hd1_eq : ∀ y' ∈ Set.Icc (-L / 2) (L / 2),
          u (mk3 x y' (Real.pi / 2)) = u (mk3 x y' 0) := fun y' hy' => by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt (fun s => u (mk3 x y' s)) 0 t := fun t ht => by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
          have hl : HasDerivAt (fun s => mk3 x y' s) (b3 2) t := by
            have heq : (fun s => mk3 x y' s) = fun s => mk3 x y' 0 + s • b3 2 := by
              funext s; ext j; match j with
              | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            rw [heq]; simpa using ((hasDerivAt_id t).smul_const (b3 2)).const_add (mk3 x y' 0)
          have hcomp := (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
          have h0 : fderiv ℝ u (mk3 x y' t) (b3 2) = 0 :=
            hVu0 x hx y' hy' t ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
          rwa [h0] at hcomp
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at hsub; linarith
      -- Use continuity of dR 1 u on [-L/2, L/2] and equality on the open interval (-L/2, L/2)!
      have hopen : ∀ y' ∈ Set.Ioo (-L / 2) (L / 2),
          dR 1 u (mk3 x y' (Real.pi / 2)) = dR 1 u (mk3 x y' 0) := fun y' hy' => by
        have hnhds : Set.Ioo (-L / 2) (L / 2) ∈ 𝓝 y' := isOpen_Ioo.mem_nhds hy'
        have h1 : HasDerivAt (fun s => u (mk3 x s (Real.pi / 2)))
            (dR 1 u (mk3 x y' (Real.pi / 2))) y' := by
          have hl : HasDerivAt (fun s => mk3 x s (Real.pi / 2)) (b3 1) y' := by
            have heq : (fun s => mk3 x s (Real.pi / 2)) =
                fun s => mk3 x 0 (Real.pi / 2) + s • b3 1 := by
              funext s; ext j; match j with
              | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            rw [heq]
            simpa using ((hasDerivAt_id y').smul_const (b3 1)).const_add (mk3 x 0 (Real.pi / 2))
          exact (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt y' hl
        have h2 : HasDerivAt (fun s => u (mk3 x s 0)) (dR 1 u (mk3 x y' 0)) y' := by
          have hl : HasDerivAt (fun s => mk3 x s 0) (b3 1) y' := by
            have heq : (fun s => mk3 x s 0) = fun s => mk3 x 0 0 + s • b3 1 := by
              funext s; ext j; match j with
              | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
              | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
            rw [heq]; simpa using ((hasDerivAt_id y').smul_const (b3 1)).const_add (mk3 x 0 0)
          exact (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt y' hl
        have hev : (fun s => u (mk3 x s (Real.pi / 2))) =ᶠ[𝓝 y'] (fun s => u (mk3 x s 0)) :=
          Filter.eventually_of_mem hnhds fun s hs => hd1_eq s ⟨hs.1.le, hs.2.le⟩
        exact (h1.congr_of_eventuallyEq hev.symm).unique h2
      have hclo : y ∈ closure (Set.Ioo (-L / 2) (L / 2)) := by
        rw [closure_Ioo (by linarith)]; exact hy
      have hcL : Continuous (fun s => dR 1 u (mk3 x s (Real.pi / 2))) :=
        (contDiff_dR' (n := 2) hu 1).continuous.comp
          (continuous_mk3_prod.comp (((continuous_const (y := x)).prodMk continuous_id).prodMk
            continuous_const))
      have hcR : Continuous (fun s => dR 1 u (mk3 x s 0)) :=
        (contDiff_dR' (n := 2) hu 1).continuous.comp
          (continuous_mk3_prod.comp (((continuous_const (y := x)).prodMk continuous_id).prodMk
            continuous_const))
      exact Set.EqOn.closure hopen hcL hcR hclo
    have hEne : Real.exp (-μ (mk2 x y)) ≠ 0 := (Real.exp_pos _).ne'
    constructor
    · have h0 := htrans (mk3 x y 0)
      have hV0 : dR 2 u (mk3 x y 0) = 0 :=
        hVu0 x hx y hy 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      unfold vfX oneFormEval at h0
      simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2, Real.cos_zero, Real.sin_zero,
        one_mul, zero_mul, add_zero, hV0, mul_zero] at h0
      have hcancel := mul_left_cancel₀ hEne (by linarith [h0] :
        Real.exp (-μ (mk2 x y)) * dR 0 u (mk3 x y 0) =
          Real.exp (-μ (mk2 x y)) * (-α₀ (mk2 x y)))
      rw [hd2_u0 0]; linarith
    · have hpi2 := htrans (mk3 x y (Real.pi / 2))
      have hVpi2 : dR 2 u (mk3 x y (Real.pi / 2)) = 0 :=
        hVu0 x hx y hy (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      unfold vfX oneFormEval at hpi2
      simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2, Real.cos_pi_div_two,
        Real.sin_pi_div_two, one_mul, zero_mul, zero_add, add_zero, hVpi2, mul_zero] at hpi2
      have hcancel := mul_left_cancel₀ hEne (by linarith [hpi2] :
        Real.exp (-μ (mk2 x y)) * dR 1 u (mk3 x y (Real.pi / 2)) =
          Real.exp (-μ (mk2 x y)) * (-α₁ (mk2 x y)))
      rw [hd2_u0 1, ← hd1_pi2]; linarith

/-! ### 3B. Exact Guillemin–Kazhdan Raising/Lowering Operators & Mode Energy Identity -/

/-- Weighted 2D `L²_μ` squared norm `∫∫ (a² + b²) e^{2μ} dx dy` of a Fourier mode pair `(a, b)`. -/
noncomputable def modeEnergy2D (L : ℝ) (μ a b : R2 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
    (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) * Real.exp (2 * μ (mk2 x y))

/-- Exact Guillemin–Kazhdan raising operator `η_+^{(k)}` cosine component on mode `k`. -/
noncomputable def etaPlusC (k : ℕ) (μ a b : R2 → ℝ) (q : R2) : ℝ :=
  (1 / 2) * Real.exp (-μ q) *
    (d2 0 a q - d2 1 b q - (k : ℝ) * d2 0 μ q * a q + (k : ℝ) * d2 1 μ q * b q)

/-- Exact Guillemin–Kazhdan raising operator `η_+^{(k)}` sine component on mode `k`. -/
noncomputable def etaPlusS (k : ℕ) (μ a b : R2 → ℝ) (q : R2) : ℝ :=
  (1 / 2) * Real.exp (-μ q) *
    (d2 0 b q + d2 1 a q - (k : ℝ) * d2 0 μ q * b q - (k : ℝ) * d2 1 μ q * a q)

/-- Exact Guillemin–Kazhdan lowering operator `η_-^{(k)}` cosine component on mode `k`. -/
noncomputable def etaMinusC (k : ℕ) (μ a b : R2 → ℝ) (q : R2) : ℝ :=
  (1 / 2) * Real.exp (-μ q) *
    (d2 0 a q + d2 1 b q + (k : ℝ) * d2 0 μ q * a q + (k : ℝ) * d2 1 μ q * b q)

/-- Exact Guillemin–Kazhdan lowering operator `η_-^{(k)}` sine component on mode `k`. -/
noncomputable def etaMinusS (k : ℕ) (μ a b : R2 → ℝ) (q : R2) : ℝ :=
  (1 / 2) * Real.exp (-μ q) *
    (d2 0 b q - d2 1 a q + (k : ℝ) * d2 0 μ q * b q - (k : ℝ) * d2 1 μ q * a q)

/-- Single `θ`-Fourier mode lift `a(x, y) cos(k θ) + b(x, y) sin(k θ)` on `S M₀`. -/
noncomputable def modeLift (k : ℕ) (a b : R2 → ℝ) (p : R3) : ℝ :=
  a (xy2 p) * Real.cos ((k : ℝ) * p 2) + b (xy2 p) * Real.sin ((k : ℝ) * p 2)

/-- Boundary vanishing on `∂([-L/2, L/2]²)`. -/
def VanishesBox2D (L : ℝ) (f : R2 → ℝ) : Prop :=
  (∀ y, f (mk2 (L / 2) y) = 0 ∧ f (mk2 (-L / 2) y) = 0) ∧
  (∀ x, f (mk2 x (L / 2)) = 0 ∧ f (mk2 x (-L / 2)) = 0)

private lemma integral_cos_int_mul (m : ℕ) (hm : m ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ :=
    fun θ _ => by
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 := h1.sin.div_const (m : ℝ)
      convert h2 using 1; field_simp [hmR]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hs1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
  have hs2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  rw [hs1, hs2]; ring

private lemma integral_sin_int_mul (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * θ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t => -Real.cos ((m : ℝ) * t) / (m : ℝ)) (Real.sin ((m : ℝ) * θ)) θ :=
      fun θ _ => by
        have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
        have h2 := h1.cos.neg.div_const (m : ℝ)
        convert h2 using 1; field_simp [hmR]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hc : Real.cos ((m : ℝ) * (-Real.pi)) = Real.cos ((m : ℝ) * Real.pi) := by
      rw [mul_neg, Real.cos_neg]
    rw [hc, sub_self]

private lemma integral_cos_mul_cos (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then (if m = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hpt : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (1 / 2) * Real.cos (((m + n : ℕ) : ℝ) * θ) +
      (1 / 2) * Real.cos ((((max m n - min m n : ℕ) : ℝ)) * θ) := fun θ => by
    have hdiff : (((max m n - min m n : ℕ) : ℝ)) * θ =
        |(m : ℝ) - (n : ℝ)| * θ := by
      rcases le_total m n with hmn | hnm
      · rw [max_eq_right hmn, min_eq_left hmn, Nat.cast_sub hmn,
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmn))]; ring
      · rw [max_eq_left hnm, min_eq_right hnm, Nat.cast_sub hnm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
    have hcos_abs : Real.cos (|(m : ℝ) - (n : ℝ)| * θ) =
        Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
      rcases le_total ((m : ℝ) - (n : ℝ)) 0 with h | h
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
      · rw [abs_of_nonneg h]
    rw [hdiff, hcos_abs, Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hpt]
  rw [int_add_cont
    (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, max_self, min_self, Nat.sub_self, Nat.cast_zero, zero_mul,
      Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    by_cases hm0 : m = 0
    · subst hm0; simp; ring
    · simp only [hm0, ↓reduceIte, integral_cos_int_mul (m + m) (by omega)]; ring
  · simp only [hmn, ↓reduceIte]
    have h1 : m + n ≠ 0 := by omega
    have h2 : max m n - min m n ≠ 0 := by
      rcases lt_or_gt_of_ne hmn with h | h
      · rw [max_eq_right h.le, min_eq_left h.le]; omega
      · rw [max_eq_left h.le, min_eq_right h.le]; omega
    rw [integral_cos_int_mul _ h1, integral_cos_int_mul _ h2]; ring

private lemma integral_sin_mul_sin (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if m = n ∧ m ≠ 0 then Real.pi else 0 := by
  have hpt : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      (1 / 2) * Real.cos ((((max m n - min m n : ℕ) : ℝ)) * θ) -
      (1 / 2) * Real.cos (((m + n : ℕ) : ℝ) * θ) := fun θ => by
    have hdiff : (((max m n - min m n : ℕ) : ℝ)) * θ =
        |(m : ℝ) - (n : ℝ)| * θ := by
      rcases le_total m n with hmn | hnm
      · rw [max_eq_right hmn, min_eq_left hmn, Nat.cast_sub hmn,
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmn))]; ring
      · rw [max_eq_left hnm, min_eq_right hnm, Nat.cast_sub hnm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
    have hcos_abs : Real.cos (|(m : ℝ) - (n : ℝ)| * θ) =
        Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
      rcases le_total ((m : ℝ) - (n : ℝ)) 0 with h | h
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
      · rw [abs_of_nonneg h]
    rw [hdiff, hcos_abs, Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hpt]
  rw [int_sub_cont
    (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [true_and, max_self, min_self, Nat.sub_self, Nat.cast_zero, zero_mul,
      Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [ne_eq, hm0, not_false_eq_true, ↓reduceIte,
        integral_cos_int_mul (m + m) (by omega)]; ring
  · simp only [hmn, false_and, ↓reduceIte]
    have h1 : m + n ≠ 0 := by omega
    have h2 : max m n - min m n ≠ 0 := by
      rcases lt_or_gt_of_ne hmn with h | h
      · rw [max_eq_right h.le, min_eq_left h.le]; omega
      · rw [max_eq_left h.le, min_eq_right h.le]; omega
    rw [integral_cos_int_mul _ h1, integral_cos_int_mul _ h2]; ring

private lemma integral_cos_mul_sin (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
  have hpt : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      (1 / 2) * Real.sin (((n + m : ℕ) : ℝ) * θ) +
      (1 / 2) * (if m ≤ n then Real.sin (((n - m : ℕ) : ℝ) * θ)
        else -Real.sin (((m - n : ℕ) : ℝ) * θ)) := fun θ => by
    split_ifs with hmn
    · rw [Nat.cast_add, Nat.cast_sub hmn, add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    · have hnm : n ≤ m := le_of_not_ge hmn
      rw [Nat.cast_add, Nat.cast_sub hnm, add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hpt]
  split_ifs with hmn
  · rw [int_add_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_int_mul, integral_sin_int_mul]; ring
  · rw [int_add_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_neg, integral_sin_int_mul, integral_sin_int_mul]; ring

private lemma integral_two_modes_sq (p q : ℕ) (hp : p ≠ 0) (hpq : p ≠ q) (P₁ P₂ Q₁ Q₂ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
      (P₁ * Real.cos ((p : ℝ) * θ) + P₂ * Real.sin ((p : ℝ) * θ) +
       Q₁ * Real.cos ((q : ℝ) * θ) + Q₂ * Real.sin ((q : ℝ) * θ)) ^ 2 =
      Real.pi * (P₁ ^ 2 + P₂ ^ 2) +
        (if q = 0 then 2 * Real.pi * Q₁ ^ 2 else Real.pi * (Q₁ ^ 2 + Q₂ ^ 2)) := by
  -- Expand as sum of 10 trig products and integrate term-by-term
  let cp : ℝ → ℝ := fun θ => Real.cos ((p : ℝ) * θ)
  let sp : ℝ → ℝ := fun θ => Real.sin ((p : ℝ) * θ)
  let cq : ℝ → ℝ := fun θ => Real.cos ((q : ℝ) * θ)
  let sq_ : ℝ → ℝ := fun θ => Real.sin ((q : ℝ) * θ)
  have hcp : Continuous cp := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsp : Continuous sp := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcq : Continuous cq := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsq : Continuous sq_ := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hrew : ∀ θ : ℝ,
      (P₁ * cp θ + P₂ * sp θ + Q₁ * cq θ + Q₂ * sq_ θ) ^ 2 =
      ((((((((((P₁ ^ 2 * (cp θ * cp θ) + P₂ ^ 2 * (sp θ * sp θ)) +
        Q₁ ^ 2 * (cq θ * cq θ)) + Q₂ ^ 2 * (sq_ θ * sq_ θ)) +
        (2 * P₁ * P₂) * (cp θ * sp θ)) + (2 * P₁ * Q₁) * (cp θ * cq θ)) +
        (2 * P₁ * Q₂) * (cp θ * sq_ θ)) + (2 * P₂ * Q₁) * (cq θ * sp θ)) +
        (2 * P₂ * Q₂) * (sp θ * sq_ θ)) + (2 * Q₁ * Q₂) * (cq θ * sq_ θ))) := fun _ => by ring
  change ∫ θ in (-Real.pi)..Real.pi, (P₁ * cp θ + P₂ * sp θ + Q₁ * cq θ + Q₂ * sq_ θ) ^ 2 = _
  simp_rw [hrew]
  repeat rw [int_add_cont]
  · simp_rw [intervalIntegral.integral_const_mul]
    have h1 : ∫ θ in (-Real.pi)..Real.pi, Real.cos ((p : ℝ) * θ) * Real.cos ((p : ℝ) * θ) =
        Real.pi := by rw [integral_cos_mul_cos]; simp [hp]
    have h2 : ∫ θ in (-Real.pi)..Real.pi, Real.sin ((p : ℝ) * θ) * Real.sin ((p : ℝ) * θ) =
        Real.pi := by rw [integral_sin_mul_sin]; simp [hp]
    have h3 : ∫ θ in (-Real.pi)..Real.pi, Real.cos ((q : ℝ) * θ) * Real.cos ((q : ℝ) * θ) =
        if q = 0 then 2 * Real.pi else Real.pi := by rw [integral_cos_mul_cos]; simp
    have h4 : ∫ θ in (-Real.pi)..Real.pi, Real.sin ((q : ℝ) * θ) * Real.sin ((q : ℝ) * θ) =
        if q = 0 then 0 else Real.pi := by
      rw [integral_sin_mul_sin]; by_cases hq0 : q = 0 <;> simp [hq0]
    have h5 := integral_cos_mul_sin p p
    have h6 : ∫ θ in (-Real.pi)..Real.pi, Real.cos ((p : ℝ) * θ) * Real.cos ((q : ℝ) * θ) =
        0 := by rw [integral_cos_mul_cos]; simp [hpq]
    have h7 := integral_cos_mul_sin p q
    have h8 := integral_cos_mul_sin q p
    have h9 : ∫ θ in (-Real.pi)..Real.pi, Real.sin ((p : ℝ) * θ) * Real.sin ((q : ℝ) * θ) =
        0 := by rw [integral_sin_mul_sin]; simp [hpq]
    have h10 := integral_cos_mul_sin q q
    dsimp only [cp, sp, cq, sq_]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    split_ifs <;> ring
  all_goals fun_prop

private lemma contDiff_modeLift {n : ℕ} (k : ℕ) {a b : R2 → ℝ}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (modeLift k a b) := by
  unfold modeLift
  have hc : ContDiff ℝ n (fun p : R3 => Real.cos ((k : ℝ) * p 2)) :=
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have hs : ContDiff ℝ n (fun p : R3 => Real.sin ((k : ℝ) * p 2)) :=
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  exact ((ha.comp (contDiff_xy2.of_le le_top)).mul hc).add
    ((hb.comp (contDiff_xy2.of_le le_top)).mul hs)

private lemma isPestovAdmissible_modeLift {L : ℝ} (k : ℕ) {a b : R2 → ℝ}
    (ha : VanishesBox2D L a) (hb : VanishesBox2D L b) :
    IsPestovAdmissible L (modeLift k a b) := by
  refine ⟨fun x y θ => ?_, fun y θ => ?_, fun x θ => ?_⟩
  · unfold modeLift
    have hmul : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℕ) * (2 * Real.pi) := by ring
    simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2, hmul,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · unfold modeLift
    simp only [xy2, mk3_apply_0, mk3_apply_1, (ha.1 y).1, (ha.1 y).2, (hb.1 y).1, (hb.1 y).2,
      zero_mul, add_zero, and_self]
  · unfold modeLift
    simp only [xy2, mk3_apply_0, mk3_apply_1, (ha.2 x).1, (ha.2 x).2, (hb.2 x).1, (hb.2 x).2,
      zero_mul, add_zero, and_self]

private lemma vfV_modeLift (k : ℕ) {a b : R2 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (p : R3) :
    vfV (modeLift k a b) p = modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) p := by
  have ha3 : ContDiff ℝ 1 (fun z : R3 => a (xy2 z)) := ha.comp (contDiff_xy2.of_le le_top)
  have hb3 : ContDiff ℝ 1 (fun z : R3 => b (xy2 z)) := hb.comp (contDiff_xy2.of_le le_top)
  have hc : ContDiff ℝ 1 (fun z : R3 => Real.cos ((k : ℝ) * z 2)) :=
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have hs : ContDiff ℝ 1 (fun z : R3 => Real.sin ((k : ℝ) * z 2)) :=
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  unfold vfV modeLift
  rw [dR_add' ((ha3.mul hc).differentiable one_ne_zero p)
        ((hb3.mul hs).differentiable one_ne_zero p) 2,
      dR_mul' (ha3.differentiable one_ne_zero p) (hc.differentiable one_ne_zero p) 2,
      dR_mul' (hb3.differentiable one_ne_zero p) (hs.differentiable one_ne_zero p) 2,
      dR_xy2_comp' (ha.differentiable one_ne_zero (xy2 p)) 2,
      dR_xy2_comp' (hb.differentiable one_ne_zero (xy2 p)) 2,
      dR_cos_mul_p2 (k : ℝ) 2 p, dR_sin_mul_p2 (k : ℝ) 2 p]
  simp only [↓reduceIte]; ring

/-- **Exact Geodesic Vector Field Action on a Single Fourier Mode (`X (u_k) = η_+ u_k + η_- u_k`):**
for any `k ≥ 1` and `C¹` `μ, a, b`, `vfX μ (modeLift k a b)` splits cleanly into mode `k + 1`
(`etaPlusC/S`) and mode `k - 1` (`etaMinusC/S`). -/
theorem vfX_modeLift {k : ℕ} (hk : 1 ≤ k) {μ a b : R2 → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (p : R3) :
    vfX μ (modeLift k a b) p =
      modeLift (k + 1) (etaPlusC k μ a b) (etaPlusS k μ a b) p +
      modeLift (k - 1) (etaMinusC k μ a b) (etaMinusS k μ a b) p := by
  have ha3 : ContDiff ℝ 1 (fun z : R3 => a (xy2 z)) := ha.comp (contDiff_xy2.of_le le_top)
  have hb3 : ContDiff ℝ 1 (fun z : R3 => b (xy2 z)) := hb.comp (contDiff_xy2.of_le le_top)
  have hc : ContDiff ℝ 1 (fun z : R3 => Real.cos ((k : ℝ) * z 2)) :=
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have hs : ContDiff ℝ 1 (fun z : R3 => Real.sin ((k : ℝ) * z 2)) :=
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).of_le le_top
  have hd0 : dR 0 (modeLift k a b) p =
      d2 0 a (xy2 p) * Real.cos ((k : ℝ) * p 2) + d2 0 b (xy2 p) * Real.sin ((k : ℝ) * p 2) := by
    unfold modeLift
    rw [dR_add' ((ha3.mul hc).differentiable one_ne_zero p)
          ((hb3.mul hs).differentiable one_ne_zero p) 0,
        dR_mul' (ha3.differentiable one_ne_zero p) (hc.differentiable one_ne_zero p) 0,
        dR_mul' (hb3.differentiable one_ne_zero p) (hs.differentiable one_ne_zero p) 0,
        dR_xy2_comp' (ha.differentiable one_ne_zero (xy2 p)) 0,
        dR_xy2_comp' (hb.differentiable one_ne_zero (xy2 p)) 0,
        dR_cos_mul_p2 (k : ℝ) 0 p, dR_sin_mul_p2 (k : ℝ) 0 p]
    simp
  have hd1 : dR 1 (modeLift k a b) p =
      d2 1 a (xy2 p) * Real.cos ((k : ℝ) * p 2) + d2 1 b (xy2 p) * Real.sin ((k : ℝ) * p 2) := by
    unfold modeLift
    rw [dR_add' ((ha3.mul hc).differentiable one_ne_zero p)
          ((hb3.mul hs).differentiable one_ne_zero p) 1,
        dR_mul' (ha3.differentiable one_ne_zero p) (hc.differentiable one_ne_zero p) 1,
        dR_mul' (hb3.differentiable one_ne_zero p) (hs.differentiable one_ne_zero p) 1,
        dR_xy2_comp' (ha.differentiable one_ne_zero (xy2 p)) 1,
        dR_xy2_comp' (hb.differentiable one_ne_zero (xy2 p)) 1,
        dR_cos_mul_p2 (k : ℝ) 1 p, dR_sin_mul_p2 (k : ℝ) 1 p]
    simp
  have hd2 : dR 2 (modeLift k a b) p =
      (k : ℝ) * b (xy2 p) * Real.cos ((k : ℝ) * p 2) -
        (k : ℝ) * a (xy2 p) * Real.sin ((k : ℝ) * p 2) := by
    have hv := vfV_modeLift k ha hb p
    change dR 2 (modeLift k a b) p =
      (k : ℝ) * b (xy2 p) * Real.cos ((k : ℝ) * p 2) +
        (-(k : ℝ) * a (xy2 p)) * Real.sin ((k : ℝ) * p 2) at hv
    linarith
  unfold vfX
  rw [hd0, hd1, hd2]
  unfold modeLift etaPlusC etaPlusS etaMinusC etaMinusS
  have hadd_c : Real.cos (((k + 1 : ℕ) : ℝ) * p 2) =
      Real.cos ((k : ℝ) * p 2) * Real.cos (p 2) - Real.sin ((k : ℝ) * p 2) * Real.sin (p 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]
  have hadd_s : Real.sin (((k + 1 : ℕ) : ℝ) * p 2) =
      Real.sin ((k : ℝ) * p 2) * Real.cos (p 2) + Real.cos ((k : ℝ) * p 2) * Real.sin (p 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
  have hsub_c : Real.cos (((k - 1 : ℕ) : ℝ) * p 2) =
      Real.cos ((k : ℝ) * p 2) * Real.cos (p 2) + Real.sin ((k : ℝ) * p 2) * Real.sin (p 2) := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_mul, one_mul, Real.cos_sub]
  have hsub_s : Real.sin (((k - 1 : ℕ) : ℝ) * p 2) =
      Real.sin ((k : ℝ) * p 2) * Real.cos (p 2) - Real.cos ((k : ℝ) * p 2) * Real.sin (p 2) := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_mul, one_mul, Real.sin_sub]
  rw [hadd_c, hadd_s, hsub_c, hsub_s]
  ring

/-- **EXACT GUILLEMIN–KAZHDAN (1980) / PESTOV–UHLMANN MODE ENERGY IDENTITY (ALL ORDERS `k ≥ 1`):**
for EVERY integer `k ≥ 1`, EVERY `C³` conformal exponent `μ` (ZERO curvature restriction!), and
EVERY `C³` Fourier mode pair `(a, b)` vanishing on `∂([-L/2, L/2]²)`:
`‖η_-^{(k)}(a, b)‖_{L²_μ}² - ‖η_+^{(k)}(a, b)‖_{L²_μ}² = (k / 2) ∫∫_{Q_L} K (a² + b²) e^{2μ} dx dy`!
Proved directly by plugging `u(x, y, θ) = a(x, y) cos(k θ) + b(x, y) sin(k θ)` into
`pestov_identity_2D`. -/
theorem pestov_guillemin_kazhdan_mode_identity_2D (L : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {a b : R2 → ℝ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (ha_v : VanishesBox2D L a) (hb_v : VanishesBox2D L b) :
    modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) -
        modeEnergy2D L μ (etaPlusC k μ a b) (etaPlusS k μ a b) =
      ((k : ℝ) / 2) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        gaussCurv2D μ (mk2 x y) * (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) *
          Real.exp (2 * μ (mk2 x y)) := by
  let u : R3 → ℝ := modeLift k a b
  have hu : ContDiff ℝ 3 u := contDiff_modeLift k ha hb
  have hadm : IsPestovAdmissible L u := isPestovAdmissible_modeLift k ha_v hb_v
  have hpestov := pestov_identity_2D L hμ hu hadm
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hPc_c1 : ContDiff ℝ 1 (etaPlusC k μ a b) := by
    unfold etaPlusC
    exact (contDiff_const.mul (hμ2.of_le (by norm_num)).neg.exp).mul
      ((((contDiff_d2' (n := 1) (ha.of_le (by norm_num)) 0).sub
        (contDiff_d2' (n := 1) (hb.of_le (by norm_num)) 1)).sub
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 0)).mul ha1)).add
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 1)).mul hb1))
  have hPs_c1 : ContDiff ℝ 1 (etaPlusS k μ a b) := by
    unfold etaPlusS
    exact (contDiff_const.mul (hμ2.of_le (by norm_num)).neg.exp).mul
      ((((contDiff_d2' (n := 1) (hb.of_le (by norm_num)) 0).add
        (contDiff_d2' (n := 1) (ha.of_le (by norm_num)) 1)).sub
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 0)).mul hb1)).sub
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 1)).mul ha1))
  have hMc_c1 : ContDiff ℝ 1 (etaMinusC k μ a b) := by
    unfold etaMinusC
    exact (contDiff_const.mul (hμ2.of_le (by norm_num)).neg.exp).mul
      ((((contDiff_d2' (n := 1) (ha.of_le (by norm_num)) 0).add
        (contDiff_d2' (n := 1) (hb.of_le (by norm_num)) 1)).add
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 0)).mul ha1)).add
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 1)).mul hb1))
  have hMs_c1 : ContDiff ℝ 1 (etaMinusS k μ a b) := by
    unfold etaMinusS
    exact (contDiff_const.mul (hμ2.of_le (by norm_num)).neg.exp).mul
      ((((contDiff_d2' (n := 1) (hb.of_le (by norm_num)) 0).sub
        (contDiff_d2' (n := 1) (ha.of_le (by norm_num)) 1)).add
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 0)).mul hb1)).sub
        ((contDiff_const.mul (contDiff_d2' (n := 1) hμ2 1)).mul ha1))
  -- Exact formulas for X u, X (V u), V (X u), and V u:
  have hXu : vfX μ u = fun p =>
      modeLift (k + 1) (etaPlusC k μ a b) (etaPlusS k μ a b) p +
      modeLift (k - 1) (etaMinusC k μ a b) (etaMinusS k μ a b) p :=
    funext fun p => vfX_modeLift hk ha1 hb1 p
  have hVu : vfV u = modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) :=
    funext fun p => vfV_modeLift k ha1 hb1 p
  have hXVu : vfX μ (vfV u) = fun p =>
      modeLift (k + 1) (fun q => (k : ℝ) * etaPlusS k μ a b q)
        (fun q => -(k : ℝ) * etaPlusC k μ a b q) p +
      modeLift (k - 1) (fun q => (k : ℝ) * etaMinusS k μ a b q)
        (fun q => -(k : ℝ) * etaMinusC k μ a b q) p := funext fun p => by
    rw [hVu, vfX_modeLift hk (contDiff_const.mul hb1) (contDiff_const.mul ha1) p]
    have hda : ∀ (c : ℝ) (j : Fin 2) (q : R2), d2 j (fun z => c * a z) q = c * d2 j a q :=
      fun c j q => d2_const_mul' c (ha1.differentiable one_ne_zero q) j
    have hdb : ∀ (c : ℝ) (j : Fin 2) (q : R2), d2 j (fun z => c * b z) q = c * d2 j b q :=
      fun c j q => d2_const_mul' c (hb1.differentiable one_ne_zero q) j
    unfold modeLift etaPlusC etaPlusS etaMinusC etaMinusS
    simp only [hda, hdb]; ring
  have hVXu : vfV (vfX μ u) = fun p =>
      modeLift (k + 1) (fun q => ((k + 1 : ℕ) : ℝ) * etaPlusS k μ a b q)
        (fun q => -((k + 1 : ℕ) : ℝ) * etaPlusC k μ a b q) p +
      modeLift (k - 1) (fun q => ((k - 1 : ℕ) : ℝ) * etaMinusS k μ a b q)
        (fun q => -((k - 1 : ℕ) : ℝ) * etaMinusC k μ a b q) p := funext fun p => by
    rw [hXu]
    have h1 : ContDiff ℝ 1 (modeLift (k + 1) (etaPlusC k μ a b) (etaPlusS k μ a b)) :=
      contDiff_modeLift (k + 1) hPc_c1 hPs_c1
    have h2 : ContDiff ℝ 1 (modeLift (k - 1) (etaMinusC k μ a b) (etaMinusS k μ a b)) :=
      contDiff_modeLift (k - 1) hMc_c1 hMs_c1
    unfold vfV
    rw [dR_add' (h1.differentiable one_ne_zero p) (h2.differentiable one_ne_zero p) 2]
    exact congrArg₂ HAdd.hAdd (vfV_modeLift (k + 1) hPc_c1 hPs_c1 p)
      (vfV_modeLift (k - 1) hMc_c1 hMs_c1 p)
  -- Helper: evaluate smNormSq of a sum of mode (k+1) and mode (k-1)
  have hsm_two : ∀ (P₁ P₂ Q₁ Q₂ : R2 → ℝ),
      smNormSq L μ (fun p => modeLift (k + 1) P₁ P₂ p + modeLift (k - 1) Q₁ Q₂ p) =
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (Real.pi * (P₁ (mk2 x y) ^ 2 + P₂ (mk2 x y) ^ 2) +
          (if k - 1 = 0 then 2 * Real.pi * Q₁ (mk2 x y) ^ 2
           else Real.pi * (Q₁ (mk2 x y) ^ 2 + Q₂ (mk2 x y) ^ 2))) *
          Real.exp (2 * μ (mk2 x y)) := fun P₁ P₂ Q₁ Q₂ => by
    unfold smNormSq smInner
    refine intervalIntegral.integral_congr fun x _ =>
      intervalIntegral.integral_congr fun y _ => ?_
    have hrew : ∀ θ : ℝ,
        (modeLift (k + 1) P₁ P₂ (mk3 x y θ) + modeLift (k - 1) Q₁ Q₂ (mk3 x y θ)) *
        (modeLift (k + 1) P₁ P₂ (mk3 x y θ) + modeLift (k - 1) Q₁ Q₂ (mk3 x y θ)) *
        Real.exp (2 * μ (mk2 x y)) =
        (P₁ (mk2 x y) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
         P₂ (mk2 x y) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) +
         Q₁ (mk2 x y) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) +
         Q₂ (mk2 x y) * Real.sin (((k - 1 : ℕ) : ℝ) * θ)) ^ 2 *
        Real.exp (2 * μ (mk2 x y)) := fun θ => by
      unfold modeLift; simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2]; ring
    simp_rw [hrew, intervalIntegral.integral_mul_const,
      integral_two_modes_sq (k + 1) (k - 1) (by omega) (by omega)]
  have h1 := hsm_two (etaPlusC k μ a b) (etaPlusS k μ a b) (etaMinusC k μ a b) (etaMinusS k μ a b)
  rw [← hXu] at h1
  have h2 := hsm_two (fun q => (k : ℝ) * etaPlusS k μ a b q)
    (fun q => -(k : ℝ) * etaPlusC k μ a b q)
    (fun q => (k : ℝ) * etaMinusS k μ a b q)
    (fun q => -(k : ℝ) * etaMinusC k μ a b q)
  rw [← hXVu] at h2
  have h3 := hsm_two (fun q => ((k + 1 : ℕ) : ℝ) * etaPlusS k μ a b q)
    (fun q => -((k + 1 : ℕ) : ℝ) * etaPlusC k μ a b q)
    (fun q => ((k - 1 : ℕ) : ℝ) * etaMinusS k μ a b q)
    (fun q => -((k - 1 : ℕ) : ℝ) * etaMinusC k μ a b q)
  rw [← hVXu] at h3
  have hK_eval : smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) =
      ((k : ℝ) ^ 2 * Real.pi) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        gaussCurv2D μ (mk2 x y) * (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) *
          Real.exp (2 * μ (mk2 x y)) := by
    unfold smWeightedSq smInner
    rw [hVu]
    have hθ : ∀ x y : ℝ,
        (∫ θ in (-Real.pi)..Real.pi,
          gaussCurv2D μ (xy2 (mk3 x y θ)) *
            modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) (mk3 x y θ) *
            modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y))) =
        ((k : ℝ) ^ 2 * Real.pi) * (gaussCurv2D μ (mk2 x y) *
          (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) * Real.exp (2 * μ (mk2 x y))) := fun x y => by
      have hrew : ∀ θ : ℝ,
          gaussCurv2D μ (xy2 (mk3 x y θ)) *
            modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) (mk3 x y θ) *
            modeLift k (fun q => (k : ℝ) * b q) (fun q => -(k : ℝ) * a q) (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y)) =
          (gaussCurv2D μ (mk2 x y) * Real.exp (2 * μ (mk2 x y))) *
            (((k : ℝ) * b (mk2 x y) * Real.cos ((k : ℝ) * θ) +
              (-(k : ℝ) * a (mk2 x y)) * Real.sin ((k : ℝ) * θ) +
              0 * Real.cos ((0 : ℕ) * θ) + 0 * Real.sin ((0 : ℕ) * θ)) ^ 2) := fun θ => by
        unfold modeLift; simp only [xy2, mk3_apply_0, mk3_apply_1, mk3_apply_2]; ring
      simp_rw [hrew, intervalIntegral.integral_const_mul,
        integral_two_modes_sq k 0 (by omega) (by omega)]
      simp only [↓reduceIte]; ring
    simp_rw [hθ, intervalIntegral.integral_const_mul]
  -- Combine all 4 terms by pointwise linearity on [-L/2, L/2]²!
  have hE_c : Continuous (fun q : R2 => Real.exp (2 * μ q)) :=
    Real.continuous_exp.comp (continuous_const.mul hμ.continuous)
  have hcPc : Continuous (fun q : R2 => etaPlusC k μ a b q ^ 2 * Real.exp (2 * μ q)) :=
    (hPc_c1.continuous.pow 2).mul hE_c
  have hcPs : Continuous (fun q : R2 => etaPlusS k μ a b q ^ 2 * Real.exp (2 * μ q)) :=
    (hPs_c1.continuous.pow 2).mul hE_c
  have hcMc : Continuous (fun q : R2 => etaMinusC k μ a b q ^ 2 * Real.exp (2 * μ q)) :=
    (hMc_c1.continuous.pow 2).mul hE_c
  have hcMs : Continuous (fun q : R2 => etaMinusS k μ a b q ^ 2 * Real.exp (2 * μ q)) :=
    (hMs_c1.continuous.pow 2).mul hE_c
  have hP_c : Continuous (fun q : R2 =>
      (etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
    ((hPc_c1.continuous.pow 2).add (hPs_c1.continuous.pow 2)).mul hE_c
  have hM_c : Continuous (fun q : R2 =>
      (etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
    ((hMc_c1.continuous.pow 2).add (hMs_c1.continuous.pow 2)).mul hE_c
  have hcomb : (2 * (k : ℝ) * Real.pi) *
        (modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) -
          modeEnergy2D L μ (etaPlusC k μ a b) (etaPlusS k μ a b)) =
      smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
        smNormSq L μ (vfV (vfX μ u)) := by
    rw [h1, h2, h3]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, ↓reduceIte, Nat.cast_one, Nat.cast_zero]
      have ha_c : Continuous (fun q : R2 =>
          (Real.pi * (((1 : ℝ) * etaPlusS 1 μ a b q) ^ 2 + (-(1 : ℝ) * etaPlusC 1 μ a b q) ^ 2) +
            2 * Real.pi * ((1 : ℝ) * etaMinusS 1 μ a b q) ^ 2) * Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * (((1 : ℝ) * etaPlusS 1 μ a b q) ^ 2 + (-(1 : ℝ) * etaPlusC 1 μ a b q) ^ 2) +
              2 * Real.pi * ((1 : ℝ) * etaMinusS 1 μ a b q) ^ 2) * Real.exp (2 * μ q)) =
            fun q => Real.pi * ((etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) *
                Real.exp (2 * μ q)) +
              (2 * Real.pi) * (etaMinusS 1 μ a b q ^ 2 * Real.exp (2 * μ q)) :=
          funext fun _ => by ring
        rw [heq]; exact (continuous_const.mul hP_c).add (continuous_const.mul hcMs)
      have hb_c : Continuous (fun q : R2 =>
          (Real.pi * (etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) +
            2 * Real.pi * etaMinusC 1 μ a b q ^ 2) * Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * (etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) +
              2 * Real.pi * etaMinusC 1 μ a b q ^ 2) * Real.exp (2 * μ q)) =
            fun q => Real.pi * ((etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) *
                Real.exp (2 * μ q)) +
              (2 * Real.pi) * (etaMinusC 1 μ a b q ^ 2 * Real.exp (2 * μ q)) :=
          funext fun _ => by ring
        rw [heq]; exact (continuous_const.mul hP_c).add (continuous_const.mul hcMc)
      have hc_c : Continuous (fun q : R2 =>
          (Real.pi * ((((1 + 1 : ℕ) : ℝ) * etaPlusS 1 μ a b q) ^ 2 +
            (-((1 + 1 : ℕ) : ℝ) * etaPlusC 1 μ a b q) ^ 2) +
            2 * Real.pi * ((0 : ℝ) * etaMinusS 1 μ a b q) ^ 2) * Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * ((((1 + 1 : ℕ) : ℝ) * etaPlusS 1 μ a b q) ^ 2 +
              (-((1 + 1 : ℕ) : ℝ) * etaPlusC 1 μ a b q) ^ 2) +
              2 * Real.pi * ((0 : ℝ) * etaMinusS 1 μ a b q) ^ 2) * Real.exp (2 * μ q)) =
            fun q => (4 * Real.pi) * ((etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) *
              Real.exp (2 * μ q)) := funext fun _ => by norm_num; ring
        rw [heq]; exact continuous_const.mul hP_c
      have hab_c : Continuous (fun q : R2 =>
          (Real.pi * (((1 : ℝ) * etaPlusS 1 μ a b q) ^ 2 + (-(1 : ℝ) * etaPlusC 1 μ a b q) ^ 2) +
            2 * Real.pi * ((1 : ℝ) * etaMinusS 1 μ a b q) ^ 2) * Real.exp (2 * μ q) +
          (Real.pi * (etaPlusC 1 μ a b q ^ 2 + etaPlusS 1 μ a b q ^ 2) +
            2 * Real.pi * etaMinusC 1 μ a b q ^ 2) * Real.exp (2 * μ q)) := ha_c.add hb_c
      rw [← double_int_add_cont ha_c hb_c, ← double_int_sub_cont hab_c hc_c]
      unfold modeEnergy2D
      rw [← double_int_sub_cont hM_c hP_c]
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ => by norm_num; ring
    · have hk_sub : k - 1 ≠ 0 := by omega
      simp only [hk_sub, ↓reduceIte]
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      have ha_c : Continuous (fun q : R2 =>
          (Real.pi * (((k : ℝ) * etaPlusS k μ a b q) ^ 2 + (-(k : ℝ) * etaPlusC k μ a b q) ^ 2) +
            Real.pi * (((k : ℝ) * etaMinusS k μ a b q) ^ 2 +
              (-(k : ℝ) * etaMinusC k μ a b q) ^ 2)) * Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * (((k : ℝ) * etaPlusS k μ a b q) ^ 2 + (-(k : ℝ) * etaPlusC k μ a b q) ^ 2) +
              Real.pi * (((k : ℝ) * etaMinusS k μ a b q) ^ 2 +
                (-(k : ℝ) * etaMinusC k μ a b q) ^ 2)) * Real.exp (2 * μ q)) =
            fun q => ((k : ℝ) ^ 2 * Real.pi) *
                ((etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) * Real.exp (2 * μ q)) +
              ((k : ℝ) ^ 2 * Real.pi) *
                ((etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
          funext fun _ => by ring
        rw [heq]; exact (continuous_const.mul hP_c).add (continuous_const.mul hM_c)
      have hb_c : Continuous (fun q : R2 =>
          (Real.pi * (etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) +
            Real.pi * (etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2)) *
            Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * (etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) +
              Real.pi * (etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2)) *
              Real.exp (2 * μ q)) =
            fun q => Real.pi *
                ((etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) * Real.exp (2 * μ q)) +
              Real.pi *
                ((etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
          funext fun _ => by ring
        rw [heq]; exact (continuous_const.mul hP_c).add (continuous_const.mul hM_c)
      have hc_c : Continuous (fun q : R2 =>
          (Real.pi * ((((k + 1 : ℕ) : ℝ) * etaPlusS k μ a b q) ^ 2 +
              (-((k + 1 : ℕ) : ℝ) * etaPlusC k μ a b q) ^ 2) +
            Real.pi * ((((k - 1 : ℕ) : ℝ) * etaMinusS k μ a b q) ^ 2 +
              (-((k - 1 : ℕ) : ℝ) * etaMinusC k μ a b q) ^ 2)) * Real.exp (2 * μ q)) := by
        have heq : (fun q : R2 =>
            (Real.pi * ((((k + 1 : ℕ) : ℝ) * etaPlusS k μ a b q) ^ 2 +
                (-((k + 1 : ℕ) : ℝ) * etaPlusC k μ a b q) ^ 2) +
              Real.pi * ((((k - 1 : ℕ) : ℝ) * etaMinusS k μ a b q) ^ 2 +
                (-((k - 1 : ℕ) : ℝ) * etaMinusC k μ a b q) ^ 2)) * Real.exp (2 * μ q)) =
            fun q => (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi) *
                ((etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) * Real.exp (2 * μ q)) +
              (((k - 1 : ℕ) : ℝ) ^ 2 * Real.pi) *
                ((etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
          funext fun _ => by ring
        rw [heq]; exact (continuous_const.mul hP_c).add (continuous_const.mul hM_c)
      have hab_c : Continuous (fun q : R2 =>
          (Real.pi * (((k : ℝ) * etaPlusS k μ a b q) ^ 2 + (-(k : ℝ) * etaPlusC k μ a b q) ^ 2) +
            Real.pi * (((k : ℝ) * etaMinusS k μ a b q) ^ 2 +
              (-(k : ℝ) * etaMinusC k μ a b q) ^ 2)) * Real.exp (2 * μ q) +
          (Real.pi * (etaPlusC k μ a b q ^ 2 + etaPlusS k μ a b q ^ 2) +
            Real.pi * (etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2)) *
            Real.exp (2 * μ q)) := ha_c.add hb_c
      rw [← double_int_add_cont ha_c hb_c, ← double_int_sub_cont hab_c hc_c]
      unfold modeEnergy2D
      rw [← double_int_sub_cont hM_c hP_c]
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ => by rw [hkm1, hkp1]; ring
  have h2kpi : 2 * (k : ℝ) * Real.pi ≠ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hmul : (2 * (k : ℝ) * Real.pi) *
        (modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) -
          modeEnergy2D L μ (etaPlusC k μ a b) (etaPlusS k μ a b)) =
      (2 * (k : ℝ) * Real.pi) * (((k : ℝ) / 2) *
        ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          gaussCurv2D μ (mk2 x y) * (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) *
            Real.exp (2 * μ (mk2 x y))) := by
    have hbal : smNormSq L μ (vfX μ (vfV u)) + smNormSq L μ (vfX μ u) -
        smNormSq L μ (vfV (vfX μ u)) =
        smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) := by linarith [hpestov]
    rw [hcomb, hbal, hK_eval]; ring
  exact mul_left_cancel₀ h2kpi hmul

/-- **Guillemin–Kazhdan Mode Energy Monotonicity under `K ≤ 0`:**
for EVERY `k ≥ 1`, `‖η_-^{(k)}(a, b)‖_{L²_μ}² ≤ ‖η_+^{(k)}(a, b)‖_{L²_μ}²`! -/
theorem guillemin_kazhdan_energy_mono_2D {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {a b : R2 → ℝ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (ha_v : VanishesBox2D L a) (hb_v : VanishesBox2D L b) :
    modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) ≤
      modeEnergy2D L μ (etaPlusC k μ a b) (etaPlusS k μ a b) := by
  have hid := pestov_guillemin_kazhdan_mode_identity_2D L hk hμ ha hb ha_v hb_v
  have hi_np : ∀ {a' b' : ℝ} {φ : ℝ → ℝ}, a' ≤ b' → (∀ t ∈ Set.Icc a' b', φ t ≤ 0) →
      ∫ t in a'..b', φ t ≤ 0 := fun {a' b' φ} hab hle => by
    have h : 0 ≤ ∫ t in a'..b', -φ t :=
      intervalIntegral.integral_nonneg hab fun t ht => neg_nonneg.mpr (hle t ht)
    rw [intervalIntegral.integral_neg] at h; linarith
  have hK_le : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      gaussCurv2D μ (mk2 x y) * (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) *
        Real.exp (2 * μ (mk2 x y)) ≤ 0 :=
    hi_np (by linarith) fun x hx => hi_np (by linarith) fun y hy => by
      have hkx := hK x hx y hy
      have hnn : 0 ≤ (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) * Real.exp (2 * μ (mk2 x y)) :=
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
      nlinarith only [hkx, hnn]
  have hk_nn : 0 ≤ (k : ℝ) / 2 := by positivity
  nlinarith only [hid, hK_le, hk_nn]

/-- **Dirichlet Elliptic Kernel Vanishing for `η_-^{(k)}`:**
if `a, b ∈ C²` vanish on `∂([-L/2, L/2]²)` and `‖η_-^{(k)}(a, b)‖_{L²_μ}² = 0`, then
`a(x, y) = 0` and `b(x, y) = 0` everywhere on `[-L/2, L/2]²`! -/
theorem etaMinus_zero_implies_zero_2D {L : ℝ} (hL : 0 < L) (k : ℕ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {a b : R2 → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ha_v : VanishesBox2D L a) (hb_v : VanishesBox2D L b)
    (hzero : modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) = 0) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      a (mk2 x y) = 0 ∧ b (mk2 x y) = 0 := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hMc_c : Continuous (etaMinusC k μ a b) := by
    unfold etaMinusC
    exact (continuous_const.mul (Real.continuous_exp.comp hμ.continuous.neg)).mul
      (((((contDiff_d2' (n := 1) ha 0).continuous.add
          (contDiff_d2' (n := 1) hb 1).continuous).add
        ((continuous_const.mul (contDiff_d2' (n := 1) hμ 0).continuous).mul ha.continuous)).add
        ((continuous_const.mul (contDiff_d2' (n := 1) hμ 1).continuous).mul hb.continuous)))
  have hMs_c : Continuous (etaMinusS k μ a b) := by
    unfold etaMinusS
    exact (continuous_const.mul (Real.continuous_exp.comp hμ.continuous.neg)).mul
      (((((contDiff_d2' (n := 1) hb 0).continuous.sub
          (contDiff_d2' (n := 1) ha 1).continuous).add
        ((continuous_const.mul (contDiff_d2' (n := 1) hμ 0).continuous).mul hb.continuous)).sub
        ((continuous_const.mul (contDiff_d2' (n := 1) hμ 1).continuous).mul ha.continuous)))
  have hM_c : Continuous (fun q : R2 =>
      (etaMinusC k μ a b q ^ 2 + etaMinusS k μ a b q ^ 2) * Real.exp (2 * μ q)) :=
    ((hMc_c.pow 2).add (hMs_c.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul hμ.continuous))
  have hM_sq0 := eq_zero_on_square_of_double_integral_eq_zero hL hM_c
    (fun _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le) hzero
  have hM0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      etaMinusC k μ a b (mk2 x y) = 0 ∧ etaMinusS k μ a b (mk2 x y) = 0 := fun x hx y hy => by
    have hsum := (mul_eq_zero.mp (hM_sq0 x hx y hy)).resolve_right (Real.exp_pos _).ne'
    have h1 : etaMinusC k μ a b (mk2 x y) ^ 2 = 0 := by
      nlinarith only [hsum, sq_nonneg (etaMinusC k μ a b (mk2 x y)),
        sq_nonneg (etaMinusS k μ a b (mk2 x y))]
    have h2 : etaMinusS k μ a b (mk2 x y) ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  -- Define A = e^{k μ} a, B = e^{k μ} b; they satisfy Cauchy-Riemann A_x + B_y = 0, B_x - A_y = 0!
  let A : R2 → ℝ := fun q => Real.exp ((k : ℝ) * μ q) * a q
  let B : R2 → ℝ := fun q => Real.exp ((k : ℝ) * μ q) * b q
  have hEk : ContDiff ℝ 2 (fun q : R2 => Real.exp ((k : ℝ) * μ q)) :=
    (contDiff_const.mul hμ).exp
  have hA : ContDiff ℝ 2 A := hEk.mul ha
  have hB : ContDiff ℝ 2 B := hEk.mul hb
  have hdA : ∀ (j : Fin 2) (q : R2), d2 j A q =
      Real.exp ((k : ℝ) * μ q) * (d2 j a q + (k : ℝ) * d2 j μ q * a q) := fun j q => by
    dsimp only [A]
    rw [d2_mul' (hEk.differentiable (by norm_num) q) (ha.differentiable (by norm_num) q) j,
      d2_exp' ((contDiff_const.mul hμ1).differentiable one_ne_zero q) j]
    rw [d2_const_mul' (k : ℝ) (hμ1.differentiable one_ne_zero q) j]; ring
  have hdB : ∀ (j : Fin 2) (q : R2), d2 j B q =
      Real.exp ((k : ℝ) * μ q) * (d2 j b q + (k : ℝ) * d2 j μ q * b q) := fun j q => by
    dsimp only [B]
    rw [d2_mul' (hEk.differentiable (by norm_num) q) (hb.differentiable (by norm_num) q) j,
      d2_exp' ((contDiff_const.mul hμ1).differentiable one_ne_zero q) j]
    rw [d2_const_mul' (k : ℝ) (hμ1.differentiable one_ne_zero q) j]; ring
  have hCR : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      d2 0 A (mk2 x y) + d2 1 B (mk2 x y) = 0 ∧
      d2 0 B (mk2 x y) - d2 1 A (mk2 x y) = 0 := fun x hx y hy => by
    obtain ⟨hmc, hms⟩ := hM0 x hx y hy
    unfold etaMinusC at hmc
    unfold etaMinusS at hms
    have hne : (1 / 2 : ℝ) * Real.exp (-μ (mk2 x y)) ≠ 0 := by positivity
    have h1 := (mul_eq_zero.mp hmc).resolve_left hne
    have h2 := (mul_eq_zero.mp hms).resolve_left hne
    rw [hdA 0, hdB 1, hdB 0, hdA 1]
    constructor <;> [linear_combination Real.exp ((k : ℝ) * μ (mk2 x y)) * h1;
      linear_combination Real.exp ((k : ℝ) * μ (mk2 x y)) * h2]
  -- Pointwise Green identity: |∇A|² + |∇B|² = 2 (∂_0 (B ∂_1 A) - ∂_1 (B ∂_0 A)) on Q_L!
  let F0 : R2 → ℝ := fun q => B q * d2 1 A q
  let F1 : R2 → ℝ := fun q => B q * d2 0 A q
  have hF0 : ContDiff ℝ 1 F0 := (hB.of_le (by norm_num)).mul (contDiff_d2' (n := 1) hA 1)
  have hF1 : ContDiff ℝ 1 F1 := (hB.of_le (by norm_num)).mul (contDiff_d2' (n := 1) hA 0)
  have hdiv : ∀ q : R2, d2 0 F0 q - d2 1 F1 q =
      d2 0 B q * d2 1 A q - d2 1 B q * d2 0 A q := fun q => by
    dsimp only [F0, F1]
    rw [d2_mul' (hB.differentiable (by norm_num) q)
          ((contDiff_d2' (n := 1) hA 1).differentiable one_ne_zero q) 0,
        d2_mul' (hB.differentiable (by norm_num) q)
          ((contDiff_d2' (n := 1) hA 0).differentiable one_ne_zero q) 1,
        d2_comm' hA q]
    ring
  have hI0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), d2 0 F0 (mk2 x y) = 0 := by
    have hc := (contDiff_d2' (n := 0) hF0 0).continuous.comp continuous_mk2_prod
    rw [intervalIntegral_swap_2' hc]
    have hinner : ∀ y : ℝ, ∫ x in (-L / 2)..(L / 2), d2 0 F0 (mk2 x y) = 0 := fun y => by
      have hd : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
          HasDerivAt (fun t => F0 (mk2 t y)) (d2 0 F0 (mk2 x y)) x := fun x _ => by
        have hl : HasDerivAt (fun t => mk2 t y) (e2 0) x := by
          have heq : (fun t => mk2 t y) = fun t => mk2 0 y + t • e2 0 := by
            funext t; ext j; match j with
            | 0 => simp [mk2, e2_apply_00]
            | 1 => simp [mk2, e2_apply_01]
          rw [heq]; simpa using ((hasDerivAt_id x).smul_const (e2 0)).const_add (mk2 0 y)
        exact (hF0.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hl
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable _ _)]
      dsimp only [F0, B]; simp [(hb_v.1 y).1, (hb_v.1 y).2]
    simp_rw [hinner, intervalIntegral.integral_zero]
  have hI1 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), d2 1 F1 (mk2 x y) = 0 := by
    have hc := (contDiff_d2' (n := 0) hF1 1).continuous.comp continuous_mk2_prod
    have hinner : ∀ x : ℝ, ∫ y in (-L / 2)..(L / 2), d2 1 F1 (mk2 x y) = 0 := fun x => by
      have hd : ∀ y ∈ Set.uIcc (-L / 2) (L / 2),
          HasDerivAt (fun t => F1 (mk2 x t)) (d2 1 F1 (mk2 x y)) y := fun y _ => by
        have hl : HasDerivAt (fun t => mk2 x t) (e2 1) y := by
          have heq : (fun t => mk2 x t) = fun t => mk2 x 0 + t • e2 1 := by
            funext t; ext j; match j with
            | 0 => simp [mk2, e2_apply_10]
            | 1 => simp [mk2, e2_apply_11]
          rw [heq]; simpa using ((hasDerivAt_id y).smul_const (e2 1)).const_add (mk2 x 0)
        exact (hF1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hl
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)]
      dsimp only [F1, B]; simp [(hb_v.2 x).1, (hb_v.2 x).2]
    simp_rw [hinner, intervalIntegral.integral_zero]
  have hgrad0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      (d2 0 A (mk2 x y) ^ 2 + d2 1 A (mk2 x y) ^ 2 +
        d2 0 B (mk2 x y) ^ 2 + d2 1 B (mk2 x y) ^ 2) = 0 := by
    have hcongr : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (d2 0 A (mk2 x y) ^ 2 + d2 1 A (mk2 x y) ^ 2 +
            d2 0 B (mk2 x y) ^ 2 + d2 1 B (mk2 x y) ^ 2)) =
        2 * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (d2 0 F0 (mk2 x y) - d2 1 F1 (mk2 x y)) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx =>
        intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx hy
      obtain ⟨h1, h2⟩ := hCR x hx y hy
      rw [hdiv (mk2 x y)]
      nlinarith only [h1, h2]
    have hsplit : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (d2 0 F0 (mk2 x y) - d2 1 F1 (mk2 x y)) =
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), d2 0 F0 (mk2 x y)) -
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), d2 1 F1 (mk2 x y)) :=
      double_int_sub_cont (contDiff_d2' (n := 0) hF0 0).continuous
        (contDiff_d2' (n := 0) hF1 1).continuous
    rw [hcongr, hsplit, hI0, hI1]; ring
  have hgrad_c : Continuous (fun q : R2 =>
      d2 0 A q ^ 2 + d2 1 A q ^ 2 + d2 0 B q ^ 2 + d2 1 B q ^ 2) :=
    ((((contDiff_d2' (n := 1) hA 0).continuous.pow 2).add
      ((contDiff_d2' (n := 1) hA 1).continuous.pow 2)).add
      ((contDiff_d2' (n := 1) hB 0).continuous.pow 2)).add
      ((contDiff_d2' (n := 1) hB 1).continuous.pow 2)
  have hgrad_pt := eq_zero_on_square_of_double_integral_eq_zero hL hgrad_c
    (fun _ => by positivity) hgrad0
  -- Integrate ∂_0 A = 0 and ∂_0 B = 0 from x = -L/2 (where A = B = 0)!
  intro x hx y hy
  have hA0 : A (mk2 x y) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (-L / 2) x, HasDerivAt (fun s => A (mk2 s y)) 0 t := fun t ht => by
      rw [Set.uIcc_of_le hx.1] at ht
      have ht_icc : t ∈ Set.Icc (-L / 2) (L / 2) := ⟨ht.1, ht.2.trans hx.2⟩
      have hl : HasDerivAt (fun s => mk2 s y) (e2 0) t := by
        have heq : (fun s => mk2 s y) = fun s => mk2 0 y + s • e2 0 := by
          funext s; ext j; match j with
          | 0 => simp [mk2, e2_apply_00]
          | 1 => simp [mk2, e2_apply_01]
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 0)).const_add (mk2 0 y)
      have hcomp := (hA.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
      have h0 : d2 0 A (mk2 t y) = 0 := by
        have hg := hgrad_pt t ht_icc y hy
        have hsq0 : d2 0 A (mk2 t y) ^ 2 = 0 := by
          nlinarith only [hg, sq_nonneg (d2 0 A (mk2 t y)), sq_nonneg (d2 1 A (mk2 t y)),
            sq_nonneg (d2 0 B (mk2 t y)), sq_nonneg (d2 1 B (mk2 t y))]
        exact sq_eq_zero_iff.mp hsq0
      change HasDerivAt (fun s => A (mk2 s y)) (d2 0 A (mk2 t y)) t at hcomp
      rwa [h0] at hcomp
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hsub
    have hL0 : A (mk2 (-L / 2) y) = 0 := by dsimp only [A]; simp [(ha_v.1 y).2]
    linarith
  have hB0 : B (mk2 x y) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (-L / 2) x, HasDerivAt (fun s => B (mk2 s y)) 0 t := fun t ht => by
      rw [Set.uIcc_of_le hx.1] at ht
      have ht_icc : t ∈ Set.Icc (-L / 2) (L / 2) := ⟨ht.1, ht.2.trans hx.2⟩
      have hl : HasDerivAt (fun s => mk2 s y) (e2 0) t := by
        have heq : (fun s => mk2 s y) = fun s => mk2 0 y + s • e2 0 := by
          funext s; ext j; match j with
          | 0 => simp [mk2, e2_apply_00]
          | 1 => simp [mk2, e2_apply_01]
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 0)).const_add (mk2 0 y)
      have hcomp := (hB.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
      have h0 : d2 0 B (mk2 t y) = 0 := by
        have hg := hgrad_pt t ht_icc y hy
        have hsq0 : d2 0 B (mk2 t y) ^ 2 = 0 := by
          nlinarith only [hg, sq_nonneg (d2 0 A (mk2 t y)), sq_nonneg (d2 1 A (mk2 t y)),
            sq_nonneg (d2 0 B (mk2 t y)), sq_nonneg (d2 1 B (mk2 t y))]
        exact sq_eq_zero_iff.mp hsq0
      change HasDerivAt (fun s => B (mk2 s y)) (d2 0 B (mk2 t y)) t at hcomp
      rwa [h0] at hcomp
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hsub
    have hL0 : B (mk2 (-L / 2) y) = 0 := by dsimp only [B]; simp [(hb_v.1 y).2]
    linarith
  exact ⟨(mul_eq_zero.mp hA0).resolve_left (Real.exp_pos _).ne',
    (mul_eq_zero.mp hB0).resolve_left (Real.exp_pos _).ne'⟩

/-! ### 3C. Exact `θ`-Fourier Decomposition, Paternain–Salo–Uhlmann (2013) All-Order `m`-Tensor
    Solenoidal Injectivity & Pestov–Uhlmann (2005) Curved 2D Linearized Boundary Rigidity -/

/-- Zeroth `θ`-Fourier mode `(1 / 2π) ∫_{-π}^π u(x, y, θ) dθ`. -/
noncomputable def fourierZeroMode (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ)

/-- `k`-th `θ`-Fourier cosine mode `(1 / π) ∫_{-π}^π u(x, y, θ) cos(k θ) dθ`. -/
noncomputable def fourierCosMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)

/-- `k`-th `θ`-Fourier sine mode `(1 / π) ∫_{-π}^π u(x, y, θ) sin(k θ) dθ`. -/
noncomputable def fourierSinMode (k : ℕ) (u : R3 → ℝ) (q : R2) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)

private lemma contDiff_mk3_pair :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) := by
  have heq : (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) =
      fun p => (p.1 0) • b3 0 + (p.1 1) • b3 1 + p.2 • b3 2 :=
    funext fun p => mk3_eq_lin _ _ _
  rw [heq]
  exact (((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst).smul
      contDiff_const).add
    (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst).smul
      contDiff_const)).add (contDiff_snd.smul contDiff_const))

private lemma contDiff_param_theta_integral {n : ℕ} {F : R2 → ℝ → ℝ}
    (hF : ContDiff ℝ (n : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ n (fun q : R2 => ∫ θ in (-Real.pi)..Real.pi, F q θ) := by
  have heq : (fun q : R2 => ∫ θ in (-Real.pi)..Real.pi, F q θ) =
      fun q => ∫ θ in Set.Ioc (-Real.pi) Real.pi, F q θ :=
    funext fun q => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [heq]
  have hvol : (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  exact ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self hvol hF

private lemma d2_param_theta_integral {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (j : Fin 2) (q : R2) :
    d2 j (fun z : R2 => ∫ θ in (-Real.pi)..Real.pi, u (mk3 (z 0) (z 1) θ) * w θ) q =
      ∫ θ in (-Real.pi)..Real.pi,
        dR (match j with | 0 => 0 | 1 => 1) u (mk3 (q 0) (q 1) θ) * w θ := by
  let F : R2 → ℝ → ℝ := fun z θ => u (mk3 (z 0) (z 1) θ) * w θ
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    (hu.comp (contDiff_mk3_pair.of_le le_top)).mul (hw.comp contDiff_snd)
  have heq : (fun z : R2 => ∫ θ in (-Real.pi)..Real.pi, F z θ) =
      fun z => ∫ θ in Set.Ioc (-Real.pi) Real.pi, F z θ :=
    funext fun z => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  have hvol : (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := q)
    (u := Set.univ) Filter.univ_mem isCompact_Icc hvol Set.Ioc_subset_Icc_self hF.contDiffOn
  have hf_int : IntegrableOn (fun θ => fderiv ℝ (fun z => F z θ) q)
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have hpart : (fun θ : ℝ => fderiv ℝ (fun z => F z θ) q) =
        fun θ => (fderiv ℝ (Function.uncurry F) (q, θ)).comp
          (ContinuousLinearMap.inl ℝ R2 ℝ) := funext fun θ => by
      have hpair : HasFDerivAt (fun z : R2 => (z, θ)) (ContinuousLinearMap.inl ℝ R2 ℝ) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const θ q)
      exact ((hF.differentiable one_ne_zero (q, θ)).hasFDerivAt.comp q hpair).fderiv
    have hcont : Continuous (fun θ : ℝ => fderiv ℝ (fun z => F z θ) q) := by
      rw [hpart]
      exact ((ContinuousLinearMap.compL ℝ R2 (R2 × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ R2 ℝ)).continuous.comp
        ((hF.continuous_fderiv one_ne_zero).comp
          ((continuous_const (y := q)).prodMk continuous_id))
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hval : d2 j (fun z : R2 => ∫ θ in (-Real.pi)..Real.pi, F z θ) q =
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, fderiv ℝ (fun z => F z θ) q (e2 j) := by
    unfold d2
    rw [heq, hfd.fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (e2 j)).integral_comp_comm hf_int).symm
  rw [hval, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => F (q + t • e2 j) θ)
      (fderiv ℝ (fun z => F z θ) q (e2 j)) 0 := by
    have hd : DifferentiableAt ℝ (fun z => F z θ) q :=
      ((hu.comp ((contDiff_mk3_pair.of_le le_top).comp
        (contDiff_id.prodMk contDiff_const))).mul contDiff_const).differentiable one_ne_zero q
    exact hasDerivAt_comp_line' (v := e2 j) hd
  match j with
  | 0 =>
    have hline : (fun t : ℝ => mk3 ((q + t • e2 0) 0) ((q + t • e2 0) 1) θ) =
        fun t => mk3 (q 0) (q 1) θ + t • b3 0 := funext fun t => by
      ext k; match k with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply, e2_apply_00]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply, e2_apply_01]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    have h2 : HasDerivAt (fun t : ℝ => F (q + t • e2 0) θ)
        (dR 0 u (mk3 (q 0) (q 1) θ) * w θ) 0 := by
      have hcongr : (fun t : ℝ => F (q + t • e2 0) θ) =
          fun t => u (mk3 (q 0) (q 1) θ + t • b3 0) * w θ := funext fun t => by
        dsimp only [F]; rw [congrFun hline t]
      rw [hcongr]
      exact (hasDerivAt_comp_line' (v := b3 0) (hu.differentiable one_ne_zero _)).mul_const (w θ)
    exact h1.unique h2
  | 1 =>
    have hline : (fun t : ℝ => mk3 ((q + t • e2 1) 0) ((q + t • e2 1) 1) θ) =
        fun t => mk3 (q 0) (q 1) θ + t • b3 1 := funext fun t => by
      ext k; match k with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply, e2_apply_10]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply, e2_apply_11]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    have h2 : HasDerivAt (fun t : ℝ => F (q + t • e2 1) θ)
        (dR 1 u (mk3 (q 0) (q 1) θ) * w θ) 0 := by
      have hcongr : (fun t : ℝ => F (q + t • e2 1) θ) =
          fun t => u (mk3 (q 0) (q 1) θ + t • b3 1) * w θ := funext fun t => by
        dsimp only [F]; rw [congrFun hline t]
      rw [hcongr]
      exact (hasDerivAt_comp_line' (v := b3 1) (hu.differentiable one_ne_zero _)).mul_const (w θ)
    exact h1.unique h2

private lemma contDiff_fourierCosMode {n : ℕ} (k : ℕ) {u : R3 → ℝ}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (fourierCosMode k u) := by
  unfold fourierCosMode
  refine contDiff_const.mul (contDiff_param_theta_integral (n := n) ?_)
  have hu' : ContDiff ℝ (n : ℕ∞) (fun p : R2 × ℝ => u (mk3 (p.1 0) (p.1 1) p.2)) :=
    hu.comp (contDiff_mk3_pair.of_le le_top)
  have hc' : ContDiff ℝ (n : ℕ∞) (fun p : R2 × ℝ => Real.cos ((k : ℝ) * p.2)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).of_le le_top
  exact hu'.mul hc'

private lemma contDiff_fourierSinMode {n : ℕ} (k : ℕ) {u : R3 → ℝ}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (fourierSinMode k u) := by
  unfold fourierSinMode
  refine contDiff_const.mul (contDiff_param_theta_integral (n := n) ?_)
  have hu' : ContDiff ℝ (n : ℕ∞) (fun p : R2 × ℝ => u (mk3 (p.1 0) (p.1 1) p.2)) :=
    hu.comp (contDiff_mk3_pair.of_le le_top)
  have hs' : ContDiff ℝ (n : ℕ∞) (fun p : R2 × ℝ => Real.sin ((k : ℝ) * p.2)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).of_le le_top
  exact hu'.mul hs'

private lemma d2_fourierCosMode (k : ℕ) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin 2) (q : R2) :
    d2 j (fourierCosMode k u) q =
      fourierCosMode k (dR (match j with | 0 => 0 | 1 => 1) u) q := by
  unfold fourierCosMode
  have hw : ContDiff ℝ 1 (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hd : DifferentiableAt ℝ (fun z : R2 => ∫ θ in (-Real.pi)..Real.pi,
      u (mk3 (z 0) (z 1) θ) * Real.cos ((k : ℝ) * θ)) q := by
    have hF : ContDiff ℝ (1 : ℕ∞) (Function.uncurry
        (fun (z : R2) (θ : ℝ) => u (mk3 (z 0) (z 1) θ) * Real.cos ((k : ℝ) * θ))) :=
      (hu.comp (contDiff_mk3_pair.of_le le_top)).mul (hw.comp contDiff_snd)
    exact (contDiff_param_theta_integral (n := 1) hF).differentiable one_ne_zero q
  rw [d2_const_mul' (1 / Real.pi) hd j, d2_param_theta_integral hu hw j q]

private lemma d2_fourierSinMode (k : ℕ) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin 2) (q : R2) :
    d2 j (fourierSinMode k u) q =
      fourierSinMode k (dR (match j with | 0 => 0 | 1 => 1) u) q := by
  unfold fourierSinMode
  have hw : ContDiff ℝ 1 (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hd : DifferentiableAt ℝ (fun z : R2 => ∫ θ in (-Real.pi)..Real.pi,
      u (mk3 (z 0) (z 1) θ) * Real.sin ((k : ℝ) * θ)) q := by
    have hF : ContDiff ℝ (1 : ℕ∞) (Function.uncurry
        (fun (z : R2) (θ : ℝ) => u (mk3 (z 0) (z 1) θ) * Real.sin ((k : ℝ) * θ))) :=
      (hu.comp (contDiff_mk3_pair.of_le le_top)).mul (hw.comp contDiff_snd)
    exact (contDiff_param_theta_integral (n := 1) hF).differentiable one_ne_zero q
  rw [d2_const_mul' (1 / Real.pi) hd j, d2_param_theta_integral hu hw j q]

private lemma vanishesBox2D_fourierCosMode {L : ℝ} (k : ℕ) {u : R3 → ℝ}
    (hadm : IsPestovAdmissible L u) : VanishesBox2D L (fourierCosMode k u) := by
  refine ⟨fun y => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩ <;>
    (unfold fourierCosMode; simp only [mk2_apply_0, mk2_apply_1])
  · simp [(hadm.2.1 y _).1]
  · simp [(hadm.2.1 y _).2]
  · simp [(hadm.2.2 x _).1]
  · simp [(hadm.2.2 x _).2]

private lemma vanishesBox2D_fourierSinMode {L : ℝ} (k : ℕ) {u : R3 → ℝ}
    (hadm : IsPestovAdmissible L u) : VanishesBox2D L (fourierSinMode k u) := by
  refine ⟨fun y => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩ <;>
    (unfold fourierSinMode; simp only [mk2_apply_0, mk2_apply_1])
  · simp [(hadm.2.1 y _).1]
  · simp [(hadm.2.1 y _).2]
  · simp [(hadm.2.2 x _).1]
  · simp [(hadm.2.2 x _).2]

private lemma ibp_theta_periodic {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ))
    {w w' : ℝ → ℝ} (hw : ∀ θ, HasDerivAt w (w' θ) θ) (hw'_c : Continuous w')
    (hw_per : w Real.pi = w (-Real.pi)) (q : R2) :
    ∫ θ in (-Real.pi)..Real.pi, vfV u (mk3 (q 0) (q 1) θ) * w θ =
      -∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * w' θ := by
  have hd_u : ∀ θ, HasDerivAt (fun t => u (mk3 (q 0) (q 1) t))
      (vfV u (mk3 (q 0) (q 1) θ)) θ := fun θ => by
    have hl : HasDerivAt (fun t => mk3 (q 0) (q 1) t) (b3 2) θ := by
      have heq : (fun t => mk3 (q 0) (q 1) t) = fun t => mk3 (q 0) (q 1) 0 + t • b3 2 := by
        funext t; ext j; match j with
        | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      rw [heq]; simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (mk3 (q 0) (q 1) 0)
    exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hl
  have hprod : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => u (mk3 (q 0) (q 1) t) * w t)
        (vfV u (mk3 (q 0) (q 1) θ) * w θ + u (mk3 (q 0) (q 1) θ) * w' θ) θ :=
    fun θ _ => (hd_u θ).mul (hw θ)
  have hm : Continuous (fun t => mk3 (q 0) (q 1) t) :=
    continuous_mk3_prod.comp ((continuous_const (y := (q 0, q 1))).prodMk continuous_id)
  have hw_c : Continuous w := continuous_iff_continuousAt.mpr fun θ => (hw θ).continuousAt
  have hi1 : IntervalIntegrable (fun θ => vfV u (mk3 (q 0) (q 1) θ) * w θ)
      volume (-Real.pi) Real.pi :=
    (((contDiff_dR' (n := 0) hu 2).continuous.comp hm).mul hw_c).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => u (mk3 (q 0) (q 1) θ) * w' θ)
      volume (-Real.pi) Real.pi :=
    ((hu.continuous.comp hm).mul hw'_c).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hu_pi : u (mk3 (q 0) (q 1) Real.pi) = u (mk3 (q 0) (q 1) (-Real.pi)) := by
    have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
    conv_lhs => rw [hpi]
    exact hper (q 0) (q 1) (-Real.pi)
  rw [hu_pi, hw_per, sub_self] at hftc
  linarith

/-- **Exact Zeroth Fourier Mode of `X_μ u`:**
`fourierZeroMode (vfX μ u) = etaMinusC 1 μ (fourierCosMode 1 u) (fourierSinMode 1 u)`! -/
theorem fourierZeroMode_vfX {μ : R2 → ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) (q : R2) :
    fourierZeroMode (vfX μ u) q =
      etaMinusC 1 μ (fourierCosMode 1 u) (fourierSinMode 1 u) q := by
  have hm : Continuous (fun θ => mk3 (q 0) (q 1) θ) :=
    continuous_mk3_prod.comp ((continuous_const (y := (q 0, q 1))).prodMk continuous_id)
  have hi0 : IntervalIntegrable (fun θ => Real.cos θ * dR 0 u (mk3 (q 0) (q 1) θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul
      ((contDiff_dR' (n := 0) hu 0).continuous.comp hm)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ => Real.sin θ * dR 1 u (mk3 (q 0) (q 1) θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul
      ((contDiff_dR' (n := 0) hu 1).continuous.comp hm)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ =>
      (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * dR 2 u (mk3 (q 0) (q 1) θ))
      volume (-Real.pi) Real.pi :=
    (((continuous_const.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)).mul
      ((contDiff_dR' (n := 0) hu 2).continuous.comp hm)).intervalIntegrable _ _
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, vfX μ u (mk3 (q 0) (q 1) θ) =
      Real.exp (-μ q) *
        ((∫ θ in (-Real.pi)..Real.pi, Real.cos θ * dR 0 u (mk3 (q 0) (q 1) θ)) +
         (∫ θ in (-Real.pi)..Real.pi, Real.sin θ * dR 1 u (mk3 (q 0) (q 1) θ)) +
         (∫ θ in (-Real.pi)..Real.pi,
           (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * dR 2 u (mk3 (q 0) (q 1) θ))) := by
    have hxy : ∀ θ, xy2 (mk3 (q 0) (q 1) θ) = q := fun θ => by
      ext j; match j with | 0 => rfl | 1 => rfl
    have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) =
        Real.exp (-μ q) * ((Real.cos θ * dR 0 u (mk3 (q 0) (q 1) θ) +
          Real.sin θ * dR 1 u (mk3 (q 0) (q 1) θ)) +
          (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * dR 2 u (mk3 (q 0) (q 1) θ)) :=
      fun θ => by unfold vfX; rw [hxy θ, mk3_apply_2]
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1]
  have hibp : ∫ θ in (-Real.pi)..Real.pi,
        (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * dR 2 u (mk3 (q 0) (q 1) θ) =
      d2 0 μ q * (∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.cos θ) +
      d2 1 μ q * (∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.sin θ) := by
    have hcomm : (∫ θ in (-Real.pi)..Real.pi,
          (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * dR 2 u (mk3 (q 0) (q 1) θ)) =
        ∫ θ in (-Real.pi)..Real.pi, vfV u (mk3 (q 0) (q 1) θ) *
          (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) :=
      intervalIntegral.integral_congr fun θ _ => by unfold vfV; ring
    rw [hcomm, ibp_theta_periodic hu hper
      (w := fun θ => -d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ)
      (w' := fun θ => -d2 0 μ q * Real.cos θ - d2 1 μ q * Real.sin θ)
      (fun θ => by
        have h1 := (Real.hasDerivAt_sin θ).const_mul (-d2 0 μ q)
        have h2 := (Real.hasDerivAt_cos θ).const_mul (d2 1 μ q)
        convert h1.add h2 using 1; ring)
      ((continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin))
      (by simp [Real.sin_pi, Real.sin_neg, Real.cos_neg]) q]
    have hc_u : Continuous (fun θ => u (mk3 (q 0) (q 1) θ)) := hu.continuous.comp hm
    have hrew : ∀ θ, u (mk3 (q 0) (q 1) θ) * (-d2 0 μ q * Real.cos θ - d2 1 μ q * Real.sin θ) =
        (-d2 0 μ q) * (u (mk3 (q 0) (q 1) θ) * Real.cos θ) +
        (-d2 1 μ q) * (u (mk3 (q 0) (q 1) θ) * Real.sin θ) := fun _ => by ring
    simp_rw [hrew]
    rw [int_add_cont (by exact continuous_const.mul (hc_u.mul Real.continuous_cos))
      (by exact continuous_const.mul (hc_u.mul Real.continuous_sin)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  unfold fourierZeroMode etaMinusC
  rw [hsplit, hibp, d2_fourierCosMode 1 hu 0 q, d2_fourierSinMode 1 hu 1 q]
  unfold fourierCosMode fourierSinMode
  simp only [Nat.cast_one, one_mul]
  have hc0 : (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * dR 0 u (mk3 (q 0) (q 1) θ)) =
      ∫ θ in (-Real.pi)..Real.pi, dR 0 u (mk3 (q 0) (q 1) θ) * Real.cos θ :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  have hs1 : (∫ θ in (-Real.pi)..Real.pi, Real.sin θ * dR 1 u (mk3 (q 0) (q 1) θ)) =
      ∫ θ in (-Real.pi)..Real.pi, dR 1 u (mk3 (q 0) (q 1) θ) * Real.sin θ :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  rw [hc0, hs1]; ring

/-- **Exact `(k+1)`-th Fourier Mode Recurrence of `X_μ u` for EVERY `k ≥ 1`:**
for ANY `C¹` `2π`-periodic `u`, the `(k+1)`-th cosine and sine modes of `vfX μ u` equal
`η_+^{(k)} u_k + η_-^{(k+2)} u_{k+2}` identically! -/
theorem fourier_mode_recurrence_2D {k : ℕ} (hk : 1 ≤ k) {μ : R2 → ℝ}
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) (q : R2) :
    fourierCosMode (k + 1) (vfX μ u) q =
      etaPlusC k μ (fourierCosMode k u) (fourierSinMode k u) q +
      etaMinusC (k + 2) μ (fourierCosMode (k + 2) u) (fourierSinMode (k + 2) u) q ∧
    fourierSinMode (k + 1) (vfX μ u) q =
      etaPlusS k μ (fourierCosMode k u) (fourierSinMode k u) q +
      etaMinusS (k + 2) μ (fourierCosMode (k + 2) u) (fourierSinMode (k + 2) u) q := by
  have hm : Continuous (fun θ => mk3 (q 0) (q 1) θ) :=
    continuous_mk3_prod.comp ((continuous_const (y := (q 0, q 1))).prodMk continuous_id)
  have hc_u : Continuous (fun θ => u (mk3 (q 0) (q 1) θ)) := hu.continuous.comp hm
  have hc_d0 : Continuous (fun θ => dR 0 u (mk3 (q 0) (q 1) θ)) :=
    (contDiff_dR' (n := 0) hu 0).continuous.comp hm
  have hc_d1 : Continuous (fun θ => dR 1 u (mk3 (q 0) (q 1) θ)) :=
    (contDiff_dR' (n := 0) hu 1).continuous.comp hm
  have hc_d2 : Continuous (fun θ => dR 2 u (mk3 (q 0) (q 1) θ)) :=
    (contDiff_dR' (n := 0) hu 2).continuous.comp hm
  have hxy : ∀ θ, xy2 (mk3 (q 0) (q 1) θ) = q := fun θ => by
    ext j; match j with | 0 => rfl | 1 => rfl
  have hcs : ∀ (m : ℕ), Continuous (fun θ => Real.cos ((m : ℝ) * θ)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsn : ∀ (m : ℕ), Continuous (fun θ => Real.sin ((m : ℝ) * θ)) := fun m =>
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have htrig_cc : ∀ θ : ℝ, Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      (1 / 2) * (Real.cos ((k : ℝ) * θ) + Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := fun θ => by
    have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have htrig_sc : ∀ θ : ℝ, Real.sin θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      (1 / 2) * (Real.sin (((k + 2 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ)) := fun θ => by
    have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htrig_cs : ∀ θ : ℝ, Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
      (1 / 2) * (Real.sin (((k + 2 : ℕ) : ℝ) * θ) + Real.sin ((k : ℝ) * θ)) := fun θ => by
    have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htrig_ss : ∀ θ : ℝ, Real.sin θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
      (1 / 2) * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := fun θ => by
    have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have _ := hk
  constructor
  · -- Cosine mode (k + 1):
    let w : ℝ → ℝ := fun θ =>
      (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)
    let w' : ℝ → ℝ := fun θ =>
      (1 / 2) * (-d2 0 μ q * (((k + 2 : ℕ) : ℝ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) -
          (k : ℝ) * Real.cos ((k : ℝ) * θ)) +
        d2 1 μ q * (-((k + 2 : ℕ) : ℝ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
          (k : ℝ) * Real.sin ((k : ℝ) * θ)))
    have hw_eq : ∀ θ, w θ =
        (1 / 2) * (-d2 0 μ q * (Real.sin (((k + 2 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ)) +
          d2 1 μ q * (Real.cos ((k : ℝ) * θ) + Real.cos (((k + 2 : ℕ) : ℝ) * θ))) := fun θ => by
      dsimp only [w]; linear_combination (-d2 0 μ q) * htrig_sc θ + d2 1 μ q * htrig_cc θ
    have hdw : ∀ θ, HasDerivAt w (w' θ) θ := fun θ => by
      have heq : w = fun t => (1 / 2) *
          (-d2 0 μ q * (Real.sin (((k + 2 : ℕ) : ℝ) * t) - Real.sin ((k : ℝ) * t)) +
            d2 1 μ q * (Real.cos ((k : ℝ) * t) + Real.cos (((k + 2 : ℕ) : ℝ) * t))) :=
        funext hw_eq
      rw [heq]
      have h1 := hasDerivAt_sin_mul ((k + 2 : ℕ) : ℝ) θ
      have h2 := hasDerivAt_sin_mul (k : ℝ) θ
      have h3 := hasDerivAt_cos_mul (k : ℝ) θ
      have h4 := hasDerivAt_cos_mul ((k + 2 : ℕ) : ℝ) θ
      convert ((((h1.sub h2).const_mul (-d2 0 μ q)).add
        ((h3.add h4).const_mul (d2 1 μ q))).const_mul (1 / 2 : ℝ)) using 1
      dsimp only [w']; ring
    have hw_per : w Real.pi = w (-Real.pi) := by
      dsimp only [w]
      rw [mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_pi]; ring
    have hibp := ibp_theta_periodic hu hper hdw
      (continuous_const.mul ((continuous_const.mul ((continuous_const.mul (hcs (k + 2))).sub
        (continuous_const.mul (hcs k)))).add (continuous_const.mul
        ((continuous_const.mul (hsn (k + 2))).sub (continuous_const.mul (hsn k)))))) hw_per q
    have hsplit : ∫ θ in (-Real.pi)..Real.pi,
          vfX μ u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
        Real.exp (-μ q) *
          ((1 / 2) * ((∫ θ in (-Real.pi)..Real.pi,
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)) +
            (∫ θ in (-Real.pi)..Real.pi,
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
            (∫ θ in (-Real.pi)..Real.pi,
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) -
            (∫ θ in (-Real.pi)..Real.pi,
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ))) -
          (∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * w' θ)) := by
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          Real.exp (-μ q) *
            ((1 / 2) * (((dR 0 u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ) +
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) -
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) +
              vfV u (mk3 (q 0) (q 1) θ) * w θ) := fun θ => by
        unfold vfX vfV; dsimp only [w]; rw [hxy θ, mk3_apply_2]
        linear_combination Real.exp (-μ q) * dR 0 u (mk3 (q 0) (q 1) θ) * htrig_cc θ +
          Real.exp (-μ q) * dR 1 u (mk3 (q 0) (q 1) θ) * htrig_sc θ
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      rw [int_add_cont]
      · rw [intervalIntegral.integral_const_mul, int_sub_cont]
        · rw [int_add_cont]
          · rw [int_add_cont]
            · rw [hibp]; ring
            · exact hc_d0.mul (hcs k)
            · exact hc_d0.mul (hcs (k + 2))
          · exact (hc_d0.mul (hcs k)).add (hc_d0.mul (hcs (k + 2)))
          · exact hc_d1.mul (hsn (k + 2))
        · exact ((hc_d0.mul (hcs k)).add (hc_d0.mul (hcs (k + 2)))).add (hc_d1.mul (hsn (k + 2)))
        · exact hc_d1.mul (hsn k)
      · exact continuous_const.mul ((((hc_d0.mul (hcs k)).add (hc_d0.mul (hcs (k + 2)))).add
          (hc_d1.mul (hsn (k + 2)))).sub (hc_d1.mul (hsn k)))
      · exact hc_d2.mul (((continuous_const.mul Real.continuous_sin).add
          (continuous_const.mul Real.continuous_cos)).mul (hcs (k + 1)))
    have hw'_int : ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * w' θ =
        (1 / 2) *
          (-d2 0 μ q * (((k + 2 : ℕ) : ℝ) *
              (∫ θ in (-Real.pi)..Real.pi,
                u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) -
            (k : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
              u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ))) +
          d2 1 μ q * (-((k + 2 : ℕ) : ℝ) *
              (∫ θ in (-Real.pi)..Real.pi,
                u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) -
            (k : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
              u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)))) := by
      have hrew : ∀ θ, u (mk3 (q 0) (q 1) θ) * w' θ =
          (((-d2 0 μ q * ((k + 2 : ℕ) : ℝ) / 2) *
              (u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
            (d2 0 μ q * (k : ℝ) / 2) * (u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ))) +
            (-d2 1 μ q * ((k + 2 : ℕ) : ℝ) / 2) *
              (u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ))) +
            (-d2 1 μ q * (k : ℝ) / 2) * (u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) :=
        fun θ => by dsimp only [w']; ring
      simp_rw [hrew]
      rw [int_add_cont]
      · rw [int_add_cont]
        · rw [int_add_cont]
          · simp_rw [intervalIntegral.integral_const_mul]; ring
          · exact continuous_const.mul (hc_u.mul (hcs (k + 2)))
          · exact continuous_const.mul (hc_u.mul (hcs k))
        · exact (continuous_const.mul (hc_u.mul (hcs (k + 2)))).add
            (continuous_const.mul (hc_u.mul (hcs k)))
        · exact continuous_const.mul (hc_u.mul (hsn (k + 2)))
      · exact ((continuous_const.mul (hc_u.mul (hcs (k + 2)))).add
          (continuous_const.mul (hc_u.mul (hcs k)))).add
          (continuous_const.mul (hc_u.mul (hsn (k + 2))))
      · exact continuous_const.mul (hc_u.mul (hsn k))
    unfold etaPlusC etaMinusC
    rw [d2_fourierCosMode k hu 0 q, d2_fourierSinMode k hu 1 q,
      d2_fourierCosMode (k + 2) hu 0 q, d2_fourierSinMode (k + 2) hu 1 q]
    unfold fourierCosMode fourierSinMode
    rw [hsplit, hw'_int]
    ring
  · -- Sine mode (k + 1):
    let w : ℝ → ℝ := fun θ =>
      (-d2 0 μ q * Real.sin θ + d2 1 μ q * Real.cos θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)
    let w' : ℝ → ℝ := fun θ =>
      (1 / 2) * (-d2 0 μ q * (-(k : ℝ) * Real.sin ((k : ℝ) * θ) +
          ((k + 2 : ℕ) : ℝ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) +
        d2 1 μ q * (((k + 2 : ℕ) : ℝ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
          (k : ℝ) * Real.cos ((k : ℝ) * θ)))
    have hw_eq : ∀ θ, w θ =
        (1 / 2) * (-d2 0 μ q * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
          d2 1 μ q * (Real.sin (((k + 2 : ℕ) : ℝ) * θ) + Real.sin ((k : ℝ) * θ))) := fun θ => by
      dsimp only [w]; linear_combination (-d2 0 μ q) * htrig_ss θ + d2 1 μ q * htrig_cs θ
    have hdw : ∀ θ, HasDerivAt w (w' θ) θ := fun θ => by
      have heq : w = fun t => (1 / 2) *
          (-d2 0 μ q * (Real.cos ((k : ℝ) * t) - Real.cos (((k + 2 : ℕ) : ℝ) * t)) +
            d2 1 μ q * (Real.sin (((k + 2 : ℕ) : ℝ) * t) + Real.sin ((k : ℝ) * t))) :=
        funext hw_eq
      rw [heq]
      have h1 := hasDerivAt_cos_mul (k : ℝ) θ
      have h2 := hasDerivAt_cos_mul ((k + 2 : ℕ) : ℝ) θ
      have h3 := hasDerivAt_sin_mul ((k + 2 : ℕ) : ℝ) θ
      have h4 := hasDerivAt_sin_mul (k : ℝ) θ
      convert ((((h1.sub h2).const_mul (-d2 0 μ q)).add
        ((h3.add h4).const_mul (d2 1 μ q))).const_mul (1 / 2 : ℝ)) using 1
      dsimp only [w']; ring
    have hw_per : w Real.pi = w (-Real.pi) := by
      dsimp only [w]
      have hs1 : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (k + 1)
      have hs2 : Real.sin (((k + 1 : ℕ) : ℝ) * (-Real.pi)) = 0 := by
        rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
      rw [hs1, hs2]; ring
    have hibp := ibp_theta_periodic hu hper hdw
      (continuous_const.mul ((continuous_const.mul ((continuous_const.mul (hsn k)).add
        (continuous_const.mul (hsn (k + 2))))).add (continuous_const.mul
        ((continuous_const.mul (hcs (k + 2))).add (continuous_const.mul (hcs k)))))) hw_per q
    have hsplit : ∫ θ in (-Real.pi)..Real.pi,
          vfX μ u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.exp (-μ q) *
          ((1 / 2) * ((∫ θ in (-Real.pi)..Real.pi,
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) +
            (∫ θ in (-Real.pi)..Real.pi,
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) +
            (∫ θ in (-Real.pi)..Real.pi,
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)) -
            (∫ θ in (-Real.pi)..Real.pi,
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ))) -
          (∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * w' θ)) := by
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
          Real.exp (-μ q) *
            ((1 / 2) * (((dR 0 u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ) +
              dR 0 u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) +
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)) -
              dR 1 u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
              vfV u (mk3 (q 0) (q 1) θ) * w θ) := fun θ => by
        unfold vfX vfV; dsimp only [w]; rw [hxy θ, mk3_apply_2]
        linear_combination Real.exp (-μ q) * dR 0 u (mk3 (q 0) (q 1) θ) * htrig_cs θ +
          Real.exp (-μ q) * dR 1 u (mk3 (q 0) (q 1) θ) * htrig_ss θ
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      rw [int_add_cont]
      · rw [intervalIntegral.integral_const_mul, int_sub_cont]
        · rw [int_add_cont]
          · rw [int_add_cont]
            · rw [hibp]; ring
            · exact hc_d0.mul (hsn (k + 2))
            · exact hc_d0.mul (hsn k)
          · exact (hc_d0.mul (hsn (k + 2))).add (hc_d0.mul (hsn k))
          · exact hc_d1.mul (hcs k)
        · exact ((hc_d0.mul (hsn (k + 2))).add (hc_d0.mul (hsn k))).add (hc_d1.mul (hcs k))
        · exact hc_d1.mul (hcs (k + 2))
      · exact continuous_const.mul ((((hc_d0.mul (hsn (k + 2))).add (hc_d0.mul (hsn k))).add
          (hc_d1.mul (hcs k))).sub (hc_d1.mul (hcs (k + 2))))
      · exact hc_d2.mul (((continuous_const.mul Real.continuous_sin).add
          (continuous_const.mul Real.continuous_cos)).mul (hsn (k + 1)))
    have hw'_int : ∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * w' θ =
        (1 / 2) *
          (-d2 0 μ q * (-(k : ℝ) *
              (∫ θ in (-Real.pi)..Real.pi, u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) +
            ((k + 2 : ℕ) : ℝ) *
              (∫ θ in (-Real.pi)..Real.pi,
                u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ))) +
          d2 1 μ q * (((k + 2 : ℕ) : ℝ) *
              (∫ θ in (-Real.pi)..Real.pi,
                u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
            (k : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
              u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)))) := by
      have hrew : ∀ θ, u (mk3 (q 0) (q 1) θ) * w' θ =
          (((d2 0 μ q * (k : ℝ) / 2) *
              (u (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) +
            (-d2 0 μ q * ((k + 2 : ℕ) : ℝ) / 2) *
              (u (mk3 (q 0) (q 1) θ) * Real.sin (((k + 2 : ℕ) : ℝ) * θ))) +
            (d2 1 μ q * ((k + 2 : ℕ) : ℝ) / 2) *
              (u (mk3 (q 0) (q 1) θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ))) +
            (d2 1 μ q * (k : ℝ) / 2) * (u (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)) :=
        fun θ => by dsimp only [w']; ring
      simp_rw [hrew]
      rw [int_add_cont]
      · rw [int_add_cont]
        · rw [int_add_cont]
          · simp_rw [intervalIntegral.integral_const_mul]; ring
          · exact continuous_const.mul (hc_u.mul (hsn k))
          · exact continuous_const.mul (hc_u.mul (hsn (k + 2)))
        · exact (continuous_const.mul (hc_u.mul (hsn k))).add
            (continuous_const.mul (hc_u.mul (hsn (k + 2))))
        · exact continuous_const.mul (hc_u.mul (hcs (k + 2)))
      · exact ((continuous_const.mul (hc_u.mul (hsn k))).add
          (continuous_const.mul (hc_u.mul (hsn (k + 2))))).add
          (continuous_const.mul (hc_u.mul (hcs (k + 2))))
      · exact continuous_const.mul (hc_u.mul (hcs k))
    unfold etaPlusS etaMinusS
    rw [d2_fourierSinMode k hu 0 q, d2_fourierCosMode k hu 1 q,
      d2_fourierSinMode (k + 2) hu 0 q, d2_fourierCosMode (k + 2) hu 1 q]
    unfold fourierCosMode fourierSinMode
    rw [hsplit, hw'_int]
    ring

private lemma fourierMode_ibp_decay {v : R3 → ℝ} (hv : ContDiff ℝ 1 v)
    (hper : ∀ x y θ, v (mk3 x y (θ + 2 * Real.pi)) = v (mk3 x y θ))
    {k : ℕ} (hk : 1 ≤ k) (q : R2) :
    fourierCosMode k v q = -(1 / (k : ℝ)) * fourierSinMode k (vfV v) q ∧
    fourierSinMode k v q = (1 / (k : ℝ)) * fourierCosMode k (vfV v) q := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · have h1 := ibp_theta_periodic hv hper
      (w := fun θ => Real.sin ((k : ℝ) * θ))
      (w' := fun θ => (k : ℝ) * Real.cos ((k : ℝ) * θ))
      (fun θ => hasDerivAt_sin_mul (k : ℝ) θ)
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      (by rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]) q
    have hrew : (∫ θ in (-Real.pi)..Real.pi,
          v (mk3 (q 0) (q 1) θ) * ((k : ℝ) * Real.cos ((k : ℝ) * θ))) =
        (k : ℝ) * ∫ θ in (-Real.pi)..Real.pi, v (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hrew] at h1
    unfold fourierCosMode fourierSinMode
    have hmul : (k : ℝ) * ((1 / Real.pi) *
          ∫ θ in (-Real.pi)..Real.pi, v (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ)) =
        (k : ℝ) * (-(1 / (k : ℝ)) * ((1 / Real.pi) *
          ∫ θ in (-Real.pi)..Real.pi, vfV v (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ))) := by
      field_simp [hk_ne, Real.pi_ne_zero]; linarith
    exact mul_left_cancel₀ hk_ne hmul
  · have h1 := ibp_theta_periodic hv hper
      (w := fun θ => Real.cos ((k : ℝ) * θ))
      (w' := fun θ => -(k : ℝ) * Real.sin ((k : ℝ) * θ))
      (fun θ => hasDerivAt_cos_mul (k : ℝ) θ)
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      (by rw [mul_neg, Real.cos_neg]) q
    have hrew : (∫ θ in (-Real.pi)..Real.pi,
          v (mk3 (q 0) (q 1) θ) * (-(k : ℝ) * Real.sin ((k : ℝ) * θ))) =
        -(k : ℝ) * ∫ θ in (-Real.pi)..Real.pi, v (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hrew] at h1
    unfold fourierCosMode fourierSinMode
    have hmul : (k : ℝ) * ((1 / Real.pi) *
          ∫ θ in (-Real.pi)..Real.pi, v (mk3 (q 0) (q 1) θ) * Real.sin ((k : ℝ) * θ)) =
        (k : ℝ) * ((1 / (k : ℝ)) * ((1 / Real.pi) *
          ∫ θ in (-Real.pi)..Real.pi, vfV v (mk3 (q 0) (q 1) θ) * Real.cos ((k : ℝ) * θ))) := by
      field_simp [hk_ne, Real.pi_ne_zero]; linarith
    exact mul_left_cancel₀ hk_ne hmul

private lemma periodic_dR {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) (j : Fin 3) (x y θ : ℝ) :
    dR j u (mk3 x y (θ + 2 * Real.pi)) = dR j u (mk3 x y θ) := by
  have hshift : (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) = u := funext fun p => by
    have hp : p = mk3 (p 0) (p 1) (p 2) := by
      ext k; match k with | 0 => rfl | 1 => rfl | 2 => rfl
    have hpa : p + (2 * Real.pi) • b3 2 = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
      ext k; match k with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [hpa, hper, ← hp]
  have hfd : fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)) = fderiv ℝ u (mk3 x y θ) := by
    have h1 : fderiv ℝ (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) (mk3 x y θ) =
        fderiv ℝ u (mk3 x y θ + (2 * Real.pi) • b3 2) :=
      ((hu.differentiable one_ne_zero _).hasFDerivAt.comp (mk3 x y θ)
        ((hasFDerivAt_id (mk3 x y θ)).add_const ((2 * Real.pi) • b3 2))).fderiv
    have hpa : mk3 x y θ + (2 * Real.pi) • b3 2 = mk3 x y (θ + 2 * Real.pi) := by
      ext k; match k with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [hshift, hpa] at h1; exact h1.symm
  unfold dR; rw [hfd]

/-- **Universal `O(1/k²)` Mode-Energy Decay for ANY `C²` `2π`-Periodic Function `u`:**
`modeEnergy2D L μ (η_-^{(k)} u_k) → 0` as `k → ∞` (NO finite-Fourier-degree assumption!). -/
theorem modeEnergy_etaMinus_tendsto_zero_2D {L : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ x y θ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) :
    Tendsto (fun k : ℕ => modeEnergy2D L μ
        (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u))
        (etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u)))
      atTop (𝓝 0) := by
  -- Compact uniform bounds on [-L/2, L/2]² × [-π, π]
  let K2 : Set (ℝ × ℝ) := Set.Icc (-L / 2) (L / 2) ×ˢ Set.Icc (-L / 2) (L / 2)
  let K3 : Set ((ℝ × ℝ) × ℝ) := K2 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hK2 : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
  have hK3 : IsCompact K3 := hK2.prod isCompact_Icc
  have hbd2 : ∀ {f : R2 → ℝ}, Continuous f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        |f (mk2 x y)| ≤ M := fun hf => by
    obtain ⟨M, hM⟩ := hK2.exists_bound_of_continuousOn
      ((hf.comp continuous_mk2_prod).continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun x hx y hy => ?_⟩
    exact (Real.norm_eq_abs _ ▸ hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)
  have hbd3 : ∀ {f : R3 → ℝ}, Continuous f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, |f (mk3 x y θ)| ≤ M := fun hf => by
    obtain ⟨M, hM⟩ := hK3.exists_bound_of_continuousOn
      ((hf.comp continuous_mk3_prod).continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun x hx y hy θ hθ => ?_⟩
    exact (Real.norm_eq_abs _ ▸ hM ((x, y), θ) ⟨⟨hx, hy⟩, hθ⟩).trans (le_max_left _ _)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hVu : ContDiff ℝ 1 (vfV u) := contDiff_dR' (n := 1) hu 2
  have hd0u : ContDiff ℝ 1 (dR 0 u) := contDiff_dR' (n := 1) hu 0
  have hd1u : ContDiff ℝ 1 (dR 1 u) := contDiff_dR' (n := 1) hu 1
  obtain ⟨M_e, hMe_nn, hMe⟩ := hbd2 (Real.continuous_exp.comp hμ.continuous.neg)
  obtain ⟨M_E2, hME2_nn, hME2⟩ :=
    hbd2 (Real.continuous_exp.comp (continuous_const.mul hμ.continuous))
  obtain ⟨M_μ0, hMμ0_nn, hMμ0⟩ := hbd2 (contDiff_d2' (n := 0) hμ 0).continuous
  obtain ⟨M_μ1, hMμ1_nn, hMμ1⟩ := hbd2 (contDiff_d2' (n := 0) hμ 1).continuous
  obtain ⟨M_V0, hMV0_nn, hMV0⟩ := hbd3 (contDiff_dR' (n := 0) hd0u 2).continuous
  obtain ⟨M_V1, hMV1_nn, hMV1⟩ := hbd3 (contDiff_dR' (n := 0) hd1u 2).continuous
  obtain ⟨M_VV, hMVV_nn, hMVV⟩ := hbd3 (contDiff_dR' (n := 0) hVu 2).continuous
  have hmode_bd : ∀ {v : R3 → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, |v (mk3 x y θ)| ≤ M) →
      ∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (-L / 2) (L / 2) →
      ∀ (y : ℝ), y ∈ Set.Icc (-L / 2) (L / 2) →
        |fourierCosMode k v (mk2 x y)| ≤ 2 * M ∧ |fourierSinMode k v (mk2 x y)| ≤ 2 * M :=
    fun {v M} hM hvb k x hx y hy => by
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]
      constructor
      · unfold fourierCosMode
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
        have h1 : |∫ θ in (-Real.pi)..Real.pi, v (mk3 x y θ) * Real.cos ((k : ℝ) * θ)| ≤
            M * |Real.pi - -Real.pi| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
            rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hvb x hx y hy θ ⟨hθ.1.le, hθ.2⟩) (Real.abs_cos_le_one _)
              (abs_nonneg _) hM).trans (by rw [mul_one])
        rw [hlen] at h1
        have hpi : (1 / Real.pi) * (M * (2 * Real.pi)) = 2 * M := by
          field_simp [Real.pi_ne_zero]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq hpi
      · unfold fourierSinMode
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
        have h1 : |∫ θ in (-Real.pi)..Real.pi, v (mk3 x y θ) * Real.sin ((k : ℝ) * θ)| ≤
            M * |Real.pi - -Real.pi| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
            rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hvb x hx y hy θ ⟨hθ.1.le, hθ.2⟩) (Real.abs_sin_le_one _)
              (abs_nonneg _) hM).trans (by rw [mul_one])
        rw [hlen] at h1
        have hpi : (1 / Real.pi) * (M * (2 * Real.pi)) = 2 * M := by
          field_simp [Real.pi_ne_zero]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq hpi
  -- Pointwise O(1/k) bound on etaMinusC/S for all k ≥ 1
  let C_pt : ℝ := M_e * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV)
  have hC_nn : 0 ≤ C_pt := by positivity
  have hpt_bd : ∀ {k : ℕ}, 1 ≤ k → ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        |etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y)| ≤ C_pt / (k : ℝ) ∧
        |etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y)| ≤ C_pt / (k : ℝ) :=
    fun {k} hk x hx y hy => by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hper0 := periodic_dR hu1 hper 0
      have hper1 := periodic_dR hu1 hper 1
      have hperV := periodic_dR hu1 hper 2
      have hd0a : |d2 0 (fourierCosMode k u) (mk2 x y)| ≤ 2 * M_V0 / (k : ℝ) := by
        rw [d2_fourierCosMode k hu1 0, (fourierMode_ibp_decay hd0u hper0 hk _).1,
          abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMV0_nn hMV0 k x hx y hy).2
        calc (1 / (k : ℝ)) * |fourierSinMode k (vfV (dR 0 u)) (mk2 x y)|
            ≤ (1 / (k : ℝ)) * (2 * M_V0) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_V0 / (k : ℝ) := by ring
      have hd0b : |d2 0 (fourierSinMode k u) (mk2 x y)| ≤ 2 * M_V0 / (k : ℝ) := by
        rw [d2_fourierSinMode k hu1 0, (fourierMode_ibp_decay hd0u hper0 hk _).2,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMV0_nn hMV0 k x hx y hy).1
        calc (1 / (k : ℝ)) * |fourierCosMode k (vfV (dR 0 u)) (mk2 x y)|
            ≤ (1 / (k : ℝ)) * (2 * M_V0) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_V0 / (k : ℝ) := by ring
      have hd1a : |d2 1 (fourierCosMode k u) (mk2 x y)| ≤ 2 * M_V1 / (k : ℝ) := by
        rw [d2_fourierCosMode k hu1 1, (fourierMode_ibp_decay hd1u hper1 hk _).1,
          abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMV1_nn hMV1 k x hx y hy).2
        calc (1 / (k : ℝ)) * |fourierSinMode k (vfV (dR 1 u)) (mk2 x y)|
            ≤ (1 / (k : ℝ)) * (2 * M_V1) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_V1 / (k : ℝ) := by ring
      have hd1b : |d2 1 (fourierSinMode k u) (mk2 x y)| ≤ 2 * M_V1 / (k : ℝ) := by
        rw [d2_fourierSinMode k hu1 1, (fourierMode_ibp_decay hd1u hper1 hk _).2,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMV1_nn hMV1 k x hx y hy).1
        calc (1 / (k : ℝ)) * |fourierCosMode k (vfV (dR 1 u)) (mk2 x y)|
            ≤ (1 / (k : ℝ)) * (2 * M_V1) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_V1 / (k : ℝ) := by ring
      have hka : (k : ℝ) * |fourierCosMode k u (mk2 x y)| ≤ 2 * M_VV / (k : ℝ) := by
        rw [(fourierMode_ibp_decay hu1 hper hk _).1, (fourierMode_ibp_decay hVu hperV hk _).2]
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMVV_nn hMVV k x hx y hy).1
        calc (k : ℝ) * ((1 / (k : ℝ)) * ((1 / (k : ℝ)) *
              |fourierCosMode k (vfV (vfV u)) (mk2 x y)|))
            = (1 / (k : ℝ)) * |fourierCosMode k (vfV (vfV u)) (mk2 x y)| := by
              field_simp [hk_pos.ne']
          _ ≤ (1 / (k : ℝ)) * (2 * M_VV) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_VV / (k : ℝ) := by ring
      have hkb : (k : ℝ) * |fourierSinMode k u (mk2 x y)| ≤ 2 * M_VV / (k : ℝ) := by
        rw [(fourierMode_ibp_decay hu1 hper hk _).2, (fourierMode_ibp_decay hVu hperV hk _).1]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have h := (hmode_bd hMVV_nn hMVV k x hx y hy).2
        calc (k : ℝ) * ((1 / (k : ℝ)) * ((1 / (k : ℝ)) *
              |fourierSinMode k (vfV (vfV u)) (mk2 x y)|))
            = (1 / (k : ℝ)) * |fourierSinMode k (vfV (vfV u)) (mk2 x y)| := by
              field_simp [hk_pos.ne']
          _ ≤ (1 / (k : ℝ)) * (2 * M_VV) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * M_VV / (k : ℝ) := by ring
      have he_le : Real.exp (-μ (mk2 x y)) ≤ M_e := by
        simpa [abs_of_pos (Real.exp_pos _)] using hMe x hx y hy
      have hμ0_le := hMμ0 x hx y hy
      have hμ1_le := hMμ1 x hx y hy
      constructor
      · unfold etaMinusC
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-μ (mk2 x y)))]
        have htri : |d2 0 (fourierCosMode k u) (mk2 x y) + d2 1 (fourierSinMode k u) (mk2 x y) +
              (k : ℝ) * d2 0 μ (mk2 x y) * fourierCosMode k u (mk2 x y) +
              (k : ℝ) * d2 1 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| ≤
            2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ) := by
          have ht1 : |d2 0 (fourierCosMode k u) (mk2 x y) + d2 1 (fourierSinMode k u) (mk2 x y) +
                (k : ℝ) * d2 0 μ (mk2 x y) * fourierCosMode k u (mk2 x y) +
                (k : ℝ) * d2 1 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| ≤
              |d2 0 (fourierCosMode k u) (mk2 x y)| + |d2 1 (fourierSinMode k u) (mk2 x y)| +
              |(k : ℝ) * d2 0 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| +
              |(k : ℝ) * d2 1 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
          have hm0 : |(k : ℝ) * d2 0 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| ≤
              M_μ0 * (2 * M_VV / (k : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_pos hk_pos]
            calc (k : ℝ) * |d2 0 μ (mk2 x y)| * |fourierCosMode k u (mk2 x y)|
                = |d2 0 μ (mk2 x y)| * ((k : ℝ) * |fourierCosMode k u (mk2 x y)|) := by ring
              _ ≤ M_μ0 * (2 * M_VV / (k : ℝ)) :=
                  mul_le_mul hμ0_le hka (by positivity) hMμ0_nn
          have hm1 : |(k : ℝ) * d2 1 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| ≤
              M_μ1 * (2 * M_VV / (k : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_pos hk_pos]
            calc (k : ℝ) * |d2 1 μ (mk2 x y)| * |fourierSinMode k u (mk2 x y)|
                = |d2 1 μ (mk2 x y)| * ((k : ℝ) * |fourierSinMode k u (mk2 x y)|) := by ring
              _ ≤ M_μ1 * (2 * M_VV / (k : ℝ)) :=
                  mul_le_mul hμ1_le hkb (by positivity) hMμ1_nn
          have hring : 2 * M_V0 / (k : ℝ) + 2 * M_V1 / (k : ℝ) +
              M_μ0 * (2 * M_VV / (k : ℝ)) + M_μ1 * (2 * M_VV / (k : ℝ)) =
              2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ) := by ring
          linarith
        calc (1 / 2 : ℝ) * Real.exp (-μ (mk2 x y)) * _
            ≤ (1 / 2 : ℝ) * M_e * (2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he_le (by positivity)) htri (abs_nonneg _)
                (by positivity)
          _ = C_pt / (k : ℝ) := by dsimp only [C_pt]; ring
      · unfold etaMinusS
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-μ (mk2 x y)))]
        have htri : |d2 0 (fourierSinMode k u) (mk2 x y) - d2 1 (fourierCosMode k u) (mk2 x y) +
              (k : ℝ) * d2 0 μ (mk2 x y) * fourierSinMode k u (mk2 x y) -
              (k : ℝ) * d2 1 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| ≤
            2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ) := by
          have ht1 : |d2 0 (fourierSinMode k u) (mk2 x y) - d2 1 (fourierCosMode k u) (mk2 x y) +
                (k : ℝ) * d2 0 μ (mk2 x y) * fourierSinMode k u (mk2 x y) -
                (k : ℝ) * d2 1 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| ≤
              |d2 0 (fourierSinMode k u) (mk2 x y)| + |d2 1 (fourierCosMode k u) (mk2 x y)| +
              |(k : ℝ) * d2 0 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| +
              |(k : ℝ) * d2 1 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| :=
            (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
          have hm0 : |(k : ℝ) * d2 0 μ (mk2 x y) * fourierSinMode k u (mk2 x y)| ≤
              M_μ0 * (2 * M_VV / (k : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_pos hk_pos]
            calc (k : ℝ) * |d2 0 μ (mk2 x y)| * |fourierSinMode k u (mk2 x y)|
                = |d2 0 μ (mk2 x y)| * ((k : ℝ) * |fourierSinMode k u (mk2 x y)|) := by ring
              _ ≤ M_μ0 * (2 * M_VV / (k : ℝ)) :=
                  mul_le_mul hμ0_le hkb (by positivity) hMμ0_nn
          have hm1 : |(k : ℝ) * d2 1 μ (mk2 x y) * fourierCosMode k u (mk2 x y)| ≤
              M_μ1 * (2 * M_VV / (k : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_pos hk_pos]
            calc (k : ℝ) * |d2 1 μ (mk2 x y)| * |fourierCosMode k u (mk2 x y)|
                = |d2 1 μ (mk2 x y)| * ((k : ℝ) * |fourierCosMode k u (mk2 x y)|) := by ring
              _ ≤ M_μ1 * (2 * M_VV / (k : ℝ)) :=
                  mul_le_mul hμ1_le hka (by positivity) hMμ1_nn
          have hring : 2 * M_V0 / (k : ℝ) + 2 * M_V1 / (k : ℝ) +
              M_μ0 * (2 * M_VV / (k : ℝ)) + M_μ1 * (2 * M_VV / (k : ℝ)) =
              2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ) := by ring
          linarith
        calc (1 / 2 : ℝ) * Real.exp (-μ (mk2 x y)) * _
            ≤ (1 / 2 : ℝ) * M_e * (2 * (M_V0 + M_V1 + (M_μ0 + M_μ1) * M_VV) / (k : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he_le (by positivity)) htri (abs_nonneg _)
                (by positivity)
          _ = C_pt / (k : ℝ) := by dsimp only [C_pt]; ring
  -- Integrate the O(1/k²) bound over [-L/2, L/2]² and squeeze to 0!
  have hbound : ∀ k : ℕ, 1 ≤ k →
      0 ≤ modeEnergy2D L μ (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u))
            (etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u)) ∧
      modeEnergy2D L μ (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u))
            (etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u)) ≤
        (2 * L ^ 2 * M_E2 * C_pt ^ 2) / ((k : ℝ) ^ 2) := fun k hk => by
    constructor
    · unfold modeEnergy2D
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
          mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
    · unfold modeEnergy2D
      have ha_c1 := contDiff_fourierCosMode (n := 1) k hu1
      have hb_c1 := contDiff_fourierSinMode (n := 1) k hu1
      have hMc_c : Continuous (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u)) := by
        unfold etaMinusC
        exact (continuous_const.mul (Real.continuous_exp.comp hμ.continuous.neg)).mul
          (((((contDiff_d2' (n := 0) ha_c1 0).continuous.add
              (contDiff_d2' (n := 0) hb_c1 1).continuous).add
            ((continuous_const.mul (contDiff_d2' (n := 0) hμ 0).continuous).mul
              ha_c1.continuous)).add
            ((continuous_const.mul (contDiff_d2' (n := 0) hμ 1).continuous).mul
              hb_c1.continuous)))
      have hMs_c : Continuous (etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u)) := by
        unfold etaMinusS
        exact (continuous_const.mul (Real.continuous_exp.comp hμ.continuous.neg)).mul
          (((((contDiff_d2' (n := 0) hb_c1 0).continuous.sub
              (contDiff_d2' (n := 0) ha_c1 1).continuous).add
            ((continuous_const.mul (contDiff_d2' (n := 0) hμ 0).continuous).mul
              hb_c1.continuous)).sub
            ((continuous_const.mul (contDiff_d2' (n := 0) hμ 1).continuous).mul
              ha_c1.continuous)))
      have hF_c : Continuous (fun p : ℝ × ℝ =>
          (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 p.1 p.2) ^ 2 +
           etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 p.1 p.2) ^ 2) *
          Real.exp (2 * μ (mk2 p.1 p.2))) :=
        (((hMc_c.comp continuous_mk2_prod).pow 2).add ((hMs_c.comp continuous_mk2_prod).pow 2)).mul
          (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp continuous_mk2_prod)))
      have hinner : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
          ∫ y in (-L / 2)..(L / 2),
            (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 +
             etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2) *
            Real.exp (2 * μ (mk2 x y)) ≤ L * (2 * M_E2 * C_pt ^ 2 / (k : ℝ) ^ 2) := fun x hx => by
        calc _ ≤ ∫ _y in (-L / 2)..(L / 2), (2 * M_E2 * C_pt ^ 2 / (k : ℝ) ^ 2) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((hF_c.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable
                  _ _) intervalIntegrable_const fun y hy => by
                obtain ⟨h1, h2⟩ := hpt_bd hk x hx y hy
                have hs1 : etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 ≤
                    (C_pt / (k : ℝ)) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                have hs2 : etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 ≤
                    (C_pt / (k : ℝ)) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
                have hE2 : Real.exp (2 * μ (mk2 x y)) ≤ M_E2 := by
                  simpa [abs_of_pos (Real.exp_pos _)] using hME2 x hx y hy
                have hsum : etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 +
                    etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 ≤
                    2 * (C_pt / (k : ℝ)) ^ 2 := by linarith
                calc _ ≤ (2 * (C_pt / (k : ℝ)) ^ 2) * M_E2 :=
                      mul_le_mul hsum hE2 (Real.exp_pos _).le (by positivity)
                  _ = 2 * M_E2 * C_pt ^ 2 / (k : ℝ) ^ 2 := by rw [div_pow]; ring
          _ = L * (2 * M_E2 * C_pt ^ 2 / (k : ℝ) ^ 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      calc _ ≤ ∫ _x in (-L / 2)..(L / 2), (L * (2 * M_E2 * C_pt ^ 2 / (k : ℝ) ^ 2)) :=
            intervalIntegral.integral_mono_on (by linarith)
              ((cont_param_int
                (f := fun x y =>
                  (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2 +
                   etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u) (mk2 x y) ^ 2) *
                  Real.exp (2 * μ (mk2 x y)))
                hF_c (-L / 2) (L / 2)).intervalIntegrable _ _)
              intervalIntegrable_const hinner
        _ = (2 * L ^ 2 * M_E2 * C_pt ^ 2) / ((k : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have htop : Tendsto (fun k : ℕ => (2 * L ^ 2 * M_E2 * C_pt ^ 2) / ((k : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hnat
  exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun k hk => (hbound k hk).1⟩)
    (eventually_atTop.mpr ⟨1, fun k hk => (hbound k hk).2⟩) htop

/-- **PATERNAIN–SALO–UHLMANN (2013, *Invent. Math.*) ALL-ORDER `m`-TENSOR SOLENOIDAL GEODESIC
X-RAY INJECTIVITY UNDER `K ≤ 0`:**
for EVERY tensor order `m : ℕ`, EVERY `C³` conformal surface `(Q_L, e^{2μ} I₂)` with non-positive
Gaussian curvature `K ≤ 0` on `[-L/2, L/2]²`, and EVERY `C³` Pestov-admissible solution `u` whose
geodesic derivative `X_μ u` has Fourier degree `≤ m` (all `θ`-Fourier modes `j > m` vanish on
`Q_L`), EVERY `θ`-Fourier mode of `u` of order `k ≥ max m 1` vanishes IDENTICALLY on
`[-L/2, L/2]²`! -/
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
  let E : ℕ → ℝ := fun k => modeEnergy2D L μ
    (etaMinusC k μ (fourierCosMode k u) (fourierSinMode k u))
    (etaMinusS k μ (fourierCosMode k u) (fourierSinMode k u))
  have hstep : ∀ j : ℕ, max m 1 ≤ j → E j ≤ E (j + 2) := fun j hj => by
    have hj1 : 1 ≤ j := (le_max_right m 1).trans hj
    have hjm : m < j + 1 := Nat.lt_succ_of_le ((le_max_left m 1).trans hj)
    have hmono := guillemin_kazhdan_energy_mono_2D hL hj1 hμ hK
      (contDiff_fourierCosMode (n := 3) j hu) (contDiff_fourierSinMode (n := 3) j hu)
      (vanishesBox2D_fourierCosMode j hadm) (vanishesBox2D_fourierSinMode j hadm)
    have heq : modeEnergy2D L μ (etaPlusC j μ (fourierCosMode j u) (fourierSinMode j u))
          (etaPlusS j μ (fourierCosMode j u) (fourierSinMode j u)) = E (j + 2) := by
      unfold E modeEnergy2D
      refine intervalIntegral.integral_congr fun x hx =>
        intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx hy
      obtain ⟨hrec_c, hrec_s⟩ := fourier_mode_recurrence_2D hj1 (hu.of_le (by norm_num))
        hadm.1 (mk2 x y)
      obtain ⟨hz_c, hz_s⟩ := hdeg (j + 1) hjm x hx y hy
      have hc : etaPlusC j μ (fourierCosMode j u) (fourierSinMode j u) (mk2 x y) =
          -etaMinusC (j + 2) μ (fourierCosMode (j + 2) u) (fourierSinMode (j + 2) u) (mk2 x y) := by
        linarith
      have hs : etaPlusS j μ (fourierCosMode j u) (fourierSinMode j u) (mk2 x y) =
          -etaMinusS (j + 2) μ (fourierCosMode (j + 2) u) (fourierSinMode (j + 2) u) (mk2 x y) := by
        linarith
      rw [hc, hs, neg_sq, neg_sq]
    exact hmono.trans_eq heq
  have hiter : ∀ k : ℕ, max m 1 ≤ k → ∀ n : ℕ, E k ≤ E (k + 2 * n) := fun k hk n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : max m 1 ≤ k + 2 * n := hk.trans (Nat.le_add_right k (2 * n))
      exact ih.trans (by
        have h := hstep (k + 2 * n) hj
        rwa [show k + 2 * n + 2 = k + 2 * (n + 1) by omega] at h)
  have htend : Tendsto E atTop (𝓝 0) :=
    modeEnergy_etaMinus_tendsto_zero_2D hL (hμ.of_le (by norm_num)) (hu.of_le (by norm_num)) hadm.1
  intro k hk
  have hsub : Tendsto (fun n : ℕ => E (k + 2 * n)) atTop (𝓝 0) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩)
  have hEk_le0 : E k ≤ 0 := ge_of_tendsto hsub (Eventually.of_forall (hiter k hk))
  have hEk_nn : 0 ≤ E k := by
    unfold E modeEnergy2D
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
  have hEk0 : E k = 0 := le_antisymm hEk_le0 hEk_nn
  exact etaMinus_zero_implies_zero_2D hL k (hμ.of_le (by norm_num))
    (contDiff_fourierCosMode (n := 2) k (hu.of_le (by norm_num)))
    (contDiff_fourierSinMode (n := 2) k (hu.of_le (by norm_num)))
    (vanishesBox2D_fourierCosMode k hadm) (vanishesBox2D_fourierSinMode k hadm) hEk0

/-- Evaluation of a symmetric 2-tensor `f = (f₀₀, f₀₁, f₁₁)` on unit tangent vectors
`(x, y, θ) ∈ S M₀` for `g_μ = e^{2μ} (dx² + dy²)`:
`f(v, v) = e^{-2μ} (f₀₀ cos² θ + 2 f₀₁ cos θ sin θ + f₁₁ sin² θ)`. -/
noncomputable def twoTensorEval (μ f₀₀ f₀₁ f₁₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-2 * μ (xy2 p)) *
    (f₀₀ (xy2 p) * Real.cos (p 2) ^ 2 +
     2 * f₀₁ (xy2 p) * Real.cos (p 2) * Real.sin (p 2) +
     f₁₁ (xy2 p) * Real.sin (p 2) ^ 2)

/-- Exact Riemannian symmetric covariant derivative `(d^s_{g_μ} w)_{00}, (d^s_{g_μ} w)_{01},
(d^s_{g_μ} w)_{11}` of a covector field `w = w₀ dx + w₁ dy` on `(Q_L, g_μ = e^{2μ} (dx² + dy²))`,
incorporating the exact Levi-Civita Christoffel symbols `Γ^0_{00} = μ_x`, `Γ^1_{00} = -μ_y`,
`Γ^0_{01} = μ_y`, `Γ^1_{01} = μ_x`, `Γ^0_{11} = -μ_x`, `Γ^1_{11} = μ_y`:
- `(d^s_g w)_{00} = ∂_x w₀ - μ_x w₀ + μ_y w₁`
- `(d^s_g w)_{01} = ½ (∂_x w₁ + ∂_y w₀) - μ_y w₀ - μ_x w₁`
- `(d^s_g w)_{11} = ∂_y w₁ + μ_x w₀ - μ_y w₁`. -/
noncomputable def symCovDeriv2D (μ w₀ w₁ : R2 → ℝ) (q : R2) : ℝ × ℝ × ℝ :=
  (d2 0 w₀ q - d2 0 μ q * w₀ q + d2 1 μ q * w₁ q,
   (1 / 2) * (d2 0 w₁ q + d2 1 w₀ q) - d2 1 μ q * w₀ q - d2 0 μ q * w₁ q,
   d2 1 w₁ q + d2 0 μ q * w₀ q - d2 1 μ q * w₁ q)

/-- **PESTOV–UHLMANN (2005) CURVED 2D SYMMETRIC 2-TENSOR SOLENOIDAL INJECTIVITY
(LINEARIZED BOUNDARY RIGIDITY UNDER `K ≤ 0`):**
on ANY non-positively curved conformal surface `(Q_L, g_μ = e^{2μ} I₂)` (`K ≤ 0`), if a `C³`
Pestov-admissible function `u` solves the curved 2-tensor geodesic transport equation
`X_μ u = -f(v, v)` for a symmetric 2-tensor `f = (f₀₀, f₀₁, f₁₁)`, then `f` is an EXACT
potential tensor `f = d^s_{g_μ} w` on `[-L/2, L/2]²` for an explicit `C³` covector field
`w = (w₀, w₁)` vanishing on `∂([-L/2, L/2]²)`! -/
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
  -- Express twoTensorEval in modes 0 and 2:
  have h2t_trig : ∀ (q : R2) (θ : ℝ),
      twoTensorEval μ f₀₀ f₀₁ f₁₁ (mk3 (q 0) (q 1) θ) =
        Real.exp (-2 * μ q) *
          (((1 / 2) * (f₀₀ q + f₁₁ q)) * Real.cos ((0 : ℕ) * θ) +
           ((1 / 2) * (f₀₀ q - f₁₁ q)) * Real.cos ((2 : ℕ) * θ) +
           f₀₁ q * Real.sin ((2 : ℕ) * θ)) := fun q θ => by
    have hxy : xy2 (mk3 (q 0) (q 1) θ) = q := by ext j; match j with | 0 => rfl | 1 => rfl
    unfold twoTensorEval
    rw [hxy, mk3_apply_2]
    have hc2 : Real.cos (((2 : ℕ) : ℝ) * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [Nat.cast_ofNat, Real.cos_two_mul']
    have hs2 : Real.sin (((2 : ℕ) : ℝ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      rw [Nat.cast_ofNat, Real.sin_two_mul]
    rw [Nat.cast_zero, zero_mul, Real.cos_zero, hc2, hs2]
    linear_combination (1 / 2) * (f₀₀ q + f₁₁ q) * Real.exp (-2 * μ q) * Real.sin_sq_add_cos_sq θ
  have hcs : ∀ (m : ℕ), Continuous (fun θ => Real.cos ((m : ℝ) * θ)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsn : ∀ (m : ℕ), Continuous (fun θ => Real.sin ((m : ℝ) * θ)) := fun m =>
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  -- Step 1: all Fourier modes j > 2 of vfX μ u vanish identically!
  have hdeg2 : ∀ j : ℕ, 2 < j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode j (vfX μ u) (mk2 x y) = 0 ∧ fourierSinMode j (vfX μ u) (mk2 x y) = 0 := by
    intro j hj x _ y _
    set q : R2 := mk2 x y
    have hj0 : 0 ≠ j := by omega
    have hj2 : 2 ≠ j := by omega
    constructor
    · unfold fourierCosMode
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.cos ((j : ℝ) * θ) =
          ((-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q))) *
              (Real.cos ((0 : ℕ) * θ) * Real.cos ((j : ℝ) * θ)) +
            (-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q))) *
              (Real.cos ((2 : ℕ) * θ) * Real.cos ((j : ℝ) * θ))) +
            (-Real.exp (-2 * μ q) * f₀₁ q) *
              (Real.cos ((j : ℝ) * θ) * Real.sin ((2 : ℕ) * θ)) := fun θ => by
        rw [htrans, h2t_trig q θ]; ring
      simp_rw [hrew]
      rw [int_add_cont]
      swap; · exact (continuous_const.mul ((hcs 0).mul (hcs j))).add
                (continuous_const.mul ((hcs 2).mul (hcs j)))
      swap; · exact continuous_const.mul ((hcs j).mul (hsn 2))
      rw [int_add_cont]
      swap; · exact continuous_const.mul ((hcs 0).mul (hcs j))
      swap; · exact continuous_const.mul ((hcs 2).mul (hcs j))
      simp_rw [intervalIntegral.integral_const_mul]
      rw [integral_cos_mul_cos 0 j, integral_cos_mul_cos 2 j, integral_cos_mul_sin j 2]
      simp [hj0, hj2]
    · unfold fourierSinMode
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.sin ((j : ℝ) * θ) =
          ((-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q))) *
              (Real.cos ((0 : ℕ) * θ) * Real.sin ((j : ℝ) * θ)) +
            (-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q))) *
              (Real.cos ((2 : ℕ) * θ) * Real.sin ((j : ℝ) * θ))) +
            (-Real.exp (-2 * μ q) * f₀₁ q) *
              (Real.sin ((2 : ℕ) * θ) * Real.sin ((j : ℝ) * θ)) := fun θ => by
        rw [htrans, h2t_trig q θ]; ring
      simp_rw [hrew]
      rw [int_add_cont]
      swap; · exact (continuous_const.mul ((hcs 0).mul (hsn j))).add
                (continuous_const.mul ((hcs 2).mul (hsn j)))
      swap; · exact continuous_const.mul ((hsn 2).mul (hsn j))
      rw [int_add_cont]
      swap; · exact continuous_const.mul ((hcs 0).mul (hsn j))
      swap; · exact continuous_const.mul ((hcs 2).mul (hsn j))
      simp_rw [intervalIntegral.integral_const_mul]
      rw [integral_cos_mul_sin 0 j, integral_cos_mul_sin 2 j, integral_sin_mul_sin 2 j]
      simp [hj2]
  -- Step 2: Paternain–Salo–Uhlmann kills all modes k ≥ 2 of u, in particular mode k = 3!
  have hmodes0 := paternain_salo_uhlmann_tensor_xray_injective_2D hL 2 hμ hK hu hadm hdeg2
  have hm3 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode 3 u (mk2 x y) = 0 ∧ fourierSinMode 3 u (mk2 x y) = 0 :=
    hmodes0 3 (by norm_num)
  -- Derivatives of a_3, b_3 also vanish on [-L/2, L/2]² (by open-square derivative + closure)!
  have hd_zero_sq : ∀ {g : R2 → ℝ}, ContDiff ℝ 1 g →
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), g (mk2 x y) = 0) →
      ∀ (j : Fin 2) (x : ℝ), x ∈ Set.Icc (-L / 2) (L / 2) →
      ∀ (y : ℝ), y ∈ Set.Icc (-L / 2) (L / 2) → d2 j g (mk2 x y) = 0 :=
    fun {g} hg hg0 j x hx y hy => by
    have hopen : ∀ p : ℝ × ℝ, p ∈ Set.Ioo (-L / 2) (L / 2) ×ˢ Set.Ioo (-L / 2) (L / 2) →
        d2 j g (mk2 p.1 p.2) = 0 := fun p hp => by
      have h1 : HasDerivAt (fun t : ℝ => g (mk2 p.1 p.2 + t • e2 j)) (d2 j g (mk2 p.1 p.2)) 0 :=
        hasDerivAt_comp_line' (v := e2 j) (hg.differentiable one_ne_zero _)
      have hnhds : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → g (mk2 p.1 p.2 + t • e2 j) = 0 := by
        let δ := min (min (p.1 - (-L / 2)) (L / 2 - p.1)) (min (p.2 - (-L / 2)) (L / 2 - p.2))
        have hδ : 0 < δ := lt_min (lt_min (by linarith [hp.1.1]) (by linarith [hp.1.2]))
          (lt_min (by linarith [hp.2.1]) (by linarith [hp.2.2]))
        refine ⟨δ, hδ, fun t ht => ?_⟩
        have hδ1 : |t| < p.1 - (-L / 2) :=
          lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
        have hδ2 : |t| < L / 2 - p.1 :=
          lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
        have hδ3 : |t| < p.2 - (-L / 2) :=
          lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
        have hδ4 : |t| < L / 2 - p.2 :=
          lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
        match j with
        | 0 =>
          have hpt : mk2 p.1 p.2 + t • e2 0 = mk2 (p.1 + t) p.2 := by
            ext k; match k with
            | 0 => simp [mk2, e2_apply_00]
            | 1 => simp [mk2, e2_apply_01]
          rw [hpt]
          exact hg0 (p.1 + t) ⟨by linarith [(abs_lt.mp hδ1).1], by linarith [(abs_lt.mp hδ2).2]⟩
            p.2 ⟨hp.2.1.le, hp.2.2.le⟩
        | 1 =>
          have hpt : mk2 p.1 p.2 + t • e2 1 = mk2 p.1 (p.2 + t) := by
            ext k; match k with
            | 0 => simp [mk2, e2_apply_10]
            | 1 => simp [mk2, e2_apply_11]
          rw [hpt]
          exact hg0 p.1 ⟨hp.1.1.le, hp.1.2.le⟩ (p.2 + t)
            ⟨by linarith [(abs_lt.mp hδ3).1], by linarith [(abs_lt.mp hδ4).2]⟩
      obtain ⟨δ, hδ, hzero⟩ := hnhds
      have h2 : HasDerivAt (fun t : ℝ => g (mk2 p.1 p.2 + t • e2 j)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht => by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact hzero t ht)
      exact h1.unique h2
    have hclo : (x, y) ∈ closure (Set.Ioo (-L / 2) (L / 2) ×ˢ Set.Ioo (-L / 2) (L / 2)) := by
      rw [closure_prod_eq, closure_Ioo (by linarith)]; exact ⟨hx, hy⟩
    exact Set.EqOn.closure hopen ((contDiff_d2' (n := 0) hg j).continuous.comp continuous_mk2_prod)
      continuous_const hclo
  have hetaM3_0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      etaMinusC 3 μ (fourierCosMode 3 u) (fourierSinMode 3 u) (mk2 x y) = 0 ∧
      etaMinusS 3 μ (fourierCosMode 3 u) (fourierSinMode 3 u) (mk2 x y) = 0 := fun x hx y hy => by
    have ha3 := contDiff_fourierCosMode (n := 1) 3 (hu.of_le (by norm_num))
    have hb3 := contDiff_fourierSinMode (n := 1) 3 (hu.of_le (by norm_num))
    have h0a := hd_zero_sq ha3 (fun x' hx' y' hy' => (hm3 x' hx' y' hy').1) 0 x hx y hy
    have h1a := hd_zero_sq ha3 (fun x' hx' y' hy' => (hm3 x' hx' y' hy').1) 1 x hx y hy
    have h0b := hd_zero_sq hb3 (fun x' hx' y' hy' => (hm3 x' hx' y' hy').2) 0 x hx y hy
    have h1b := hd_zero_sq hb3 (fun x' hx' y' hy' => (hm3 x' hx' y' hy').2) 1 x hx y hy
    obtain ⟨ha0, hb0⟩ := hm3 x hx y hy
    unfold etaMinusC etaMinusS
    rw [h0a, h1a, h0b, h1b, ha0, hb0]; norm_num
  -- Step 3: construct the explicit C³ covector potential w = (-e^μ a₁, -e^μ b₁) vanishing on ∂Q_L!
  let a₁ : R2 → ℝ := fourierCosMode 1 u
  let b₁ : R2 → ℝ := fourierSinMode 1 u
  let w₀ : R2 → ℝ := fun q => -Real.exp (μ q) * a₁ q
  let w₁ : R2 → ℝ := fun q => -Real.exp (μ q) * b₁ q
  have ha₁_c3 : ContDiff ℝ 3 a₁ := contDiff_fourierCosMode (n := 3) 1 hu
  have hb₁_c3 : ContDiff ℝ 3 b₁ := contDiff_fourierSinMode (n := 3) 1 hu
  refine ⟨w₀, w₁, hμ.exp.neg.mul ha₁_c3, hμ.exp.neg.mul hb₁_c3, ?_, ?_, ?_⟩
  · have hv := vanishesBox2D_fourierCosMode 1 hadm
    exact ⟨fun y => by simp [w₀, a₁, (hv.1 y).1, (hv.1 y).2],
      fun x => by simp [w₀, a₁, (hv.2 x).1, (hv.2 x).2]⟩
  · have hv := vanishesBox2D_fourierSinMode 1 hadm
    exact ⟨fun y => by simp [w₁, b₁, (hv.1 y).1, (hv.1 y).2],
      fun x => by simp [w₁, b₁, (hv.2 x).1, (hv.2 x).2]⟩
  · intro x hx y hy
    set q : R2 := mk2 x y
    -- Compute modes 0, 2c, 2s of vfX μ u = -twoTensorEval μ f₀₀ f₀₁ f₁₁!
    have hm0_eq : etaMinusC 1 μ a₁ b₁ q = -Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q)) := by
      rw [← fourierZeroMode_vfX (hu.of_le (by norm_num)) hadm.1 q]
      unfold fourierZeroMode
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) =
          ((-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q))) *
              (Real.cos ((0 : ℕ) * θ) * Real.cos ((0 : ℕ) * θ)) +
            (-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q))) *
              (Real.cos ((2 : ℕ) * θ) * Real.cos ((0 : ℕ) * θ))) +
            (-Real.exp (-2 * μ q) * f₀₁ q) *
              (Real.cos ((0 : ℕ) * θ) * Real.sin ((2 : ℕ) * θ)) := fun θ => by
        rw [htrans, h2t_trig q θ]; simp; ring
      simp_rw [hrew]
      rw [int_add_cont]
      swap; · exact (continuous_const.mul ((hcs 0).mul (hcs 0))).add
                (continuous_const.mul ((hcs 2).mul (hcs 0)))
      swap; · exact continuous_const.mul ((hcs 0).mul (hsn 2))
      rw [int_add_cont]
      swap; · exact continuous_const.mul ((hcs 0).mul (hcs 0))
      swap; · exact continuous_const.mul ((hcs 2).mul (hcs 0))
      simp_rw [intervalIntegral.integral_const_mul]
      rw [integral_cos_mul_cos 0 0, integral_cos_mul_cos 2 0, integral_cos_mul_sin 0 2]
      simp only [↓reduceIte, OfNat.ofNat_ne_zero]
      field_simp [Real.pi_ne_zero]; ring
    have hrec1 :=
      fourier_mode_recurrence_2D (k := 1) (μ := μ) le_rfl (hu.of_le (by norm_num)) hadm.1 q
    obtain ⟨hm3c, hm3s⟩ := hetaM3_0 x hx y hy
    have hm2c_eq : etaPlusC 1 μ a₁ b₁ q = -Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q)) := by
      have h1 : fourierCosMode 2 (vfX μ u) q = etaPlusC 1 μ a₁ b₁ q := by
        have hr := hrec1.1; rw [hm3c, add_zero] at hr; exact hr
      rw [← h1]; unfold fourierCosMode
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.cos ((2 : ℕ) * θ) =
          ((-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q))) *
              (Real.cos ((0 : ℕ) * θ) * Real.cos ((2 : ℕ) * θ)) +
            (-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q))) *
              (Real.cos ((2 : ℕ) * θ) * Real.cos ((2 : ℕ) * θ))) +
            (-Real.exp (-2 * μ q) * f₀₁ q) *
              (Real.cos ((2 : ℕ) * θ) * Real.sin ((2 : ℕ) * θ)) := fun θ => by
        rw [htrans, h2t_trig q θ]; ring
      simp_rw [hrew]
      rw [int_add_cont]
      swap; · exact (continuous_const.mul ((hcs 0).mul (hcs 2))).add
                (continuous_const.mul ((hcs 2).mul (hcs 2)))
      swap; · exact continuous_const.mul ((hcs 2).mul (hsn 2))
      rw [int_add_cont]
      swap; · exact continuous_const.mul ((hcs 0).mul (hcs 2))
      swap; · exact continuous_const.mul ((hcs 2).mul (hcs 2))
      simp_rw [intervalIntegral.integral_const_mul]
      rw [integral_cos_mul_cos 0 2, integral_cos_mul_cos 2 2, integral_cos_mul_sin 2 2]
      simp only [OfNat.zero_ne_ofNat, ↓reduceIte, OfNat.ofNat_ne_zero]
      field_simp [Real.pi_ne_zero]; ring
    have hm2s_eq : etaPlusS 1 μ a₁ b₁ q = -Real.exp (-2 * μ q) * f₀₁ q := by
      have h1 : fourierSinMode 2 (vfX μ u) q = etaPlusS 1 μ a₁ b₁ q := by
        have hr := hrec1.2; rw [hm3s, add_zero] at hr; exact hr
      rw [← h1]; unfold fourierSinMode
      have hrew : ∀ θ, vfX μ u (mk3 (q 0) (q 1) θ) * Real.sin ((2 : ℕ) * θ) =
          ((-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q + f₁₁ q))) *
              (Real.cos ((0 : ℕ) * θ) * Real.sin ((2 : ℕ) * θ)) +
            (-Real.exp (-2 * μ q) * ((1 / 2) * (f₀₀ q - f₁₁ q))) *
              (Real.cos ((2 : ℕ) * θ) * Real.sin ((2 : ℕ) * θ))) +
            (-Real.exp (-2 * μ q) * f₀₁ q) *
              (Real.sin ((2 : ℕ) * θ) * Real.sin ((2 : ℕ) * θ)) := fun θ => by
        rw [htrans, h2t_trig q θ]; ring
      simp_rw [hrew]
      rw [int_add_cont]
      swap; · exact (continuous_const.mul ((hcs 0).mul (hsn 2))).add
                (continuous_const.mul ((hcs 2).mul (hsn 2)))
      swap; · exact continuous_const.mul ((hsn 2).mul (hsn 2))
      rw [int_add_cont]
      swap; · exact continuous_const.mul ((hcs 0).mul (hsn 2))
      swap; · exact continuous_const.mul ((hcs 2).mul (hsn 2))
      simp_rw [intervalIntegral.integral_const_mul]
      have hs22 : ∫ θ in (-Real.pi)..Real.pi,
          Real.sin (((2 : ℕ) : ℝ) * θ) * Real.sin (((2 : ℕ) : ℝ) * θ) = Real.pi := by
        rw [integral_sin_mul_sin]; norm_num
      rw [integral_cos_mul_sin 0 2, integral_cos_mul_sin 2 2, hs22]
      field_simp [Real.pi_ne_zero]; ring
    -- Compute d2 j w₀, d2 j w₁ and verify (f₀₀, f₀₁, f₁₁) = symCovDeriv2D μ w₀ w₁!
    have hdw0 : ∀ j : Fin 2, d2 j w₀ q = -Real.exp (μ q) * (d2 j a₁ q + d2 j μ q * a₁ q) :=
      fun j => by
        dsimp only [w₀]
        have heq : (fun z => -Real.exp (μ z) * a₁ z) = fun z => (-Real.exp (μ z)) * a₁ z := rfl
        rw [heq, d2_mul' (hμ.exp.neg.differentiable (by norm_num) q)
          (ha₁_c3.differentiable (by norm_num) q) j]
        have hneg : d2 j (fun z => -Real.exp (μ z)) q = -d2 j μ q * Real.exp (μ q) := by
          unfold d2; rw [fderiv_fun_neg]; simp only [neg_apply]
          have := d2_exp' (hμ.differentiable (by norm_num) q) j
          unfold d2 at this; rw [this]; ring
        rw [hneg]; ring
    have hdw1 : ∀ j : Fin 2, d2 j w₁ q = -Real.exp (μ q) * (d2 j b₁ q + d2 j μ q * b₁ q) :=
      fun j => by
        dsimp only [w₁]
        have heq : (fun z => -Real.exp (μ z) * b₁ z) = fun z => (-Real.exp (μ z)) * b₁ z := rfl
        rw [heq, d2_mul' (hμ.exp.neg.differentiable (by norm_num) q)
          (hb₁_c3.differentiable (by norm_num) q) j]
        have hneg : d2 j (fun z => -Real.exp (μ z)) q = -d2 j μ q * Real.exp (μ q) := by
          unfold d2; rw [fderiv_fun_neg]; simp only [neg_apply]
          have := d2_exp' (hμ.differentiable (by norm_num) q) j
          unfold d2 at this; rw [this]; ring
        rw [hneg]; ring
    have hexp_mul : Real.exp (2 * μ q) * Real.exp (-2 * μ q) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp_m1 : Real.exp (2 * μ q) * Real.exp (-μ q) = Real.exp (μ q) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold etaMinusC at hm0_eq
    unfold etaPlusC at hm2c_eq
    unfold etaPlusS at hm2s_eq
    simp only [Nat.cast_one, one_mul] at hm0_eq hm2c_eq hm2s_eq
    have hsum_f : -(f₀₀ q + f₁₁ q) =
        Real.exp (μ q) * (d2 0 a₁ q + d2 1 b₁ q + d2 0 μ q * a₁ q + d2 1 μ q * b₁ q) := by
      have h := congrArg (fun t => 2 * Real.exp (2 * μ q) * t) hm0_eq
      linear_combination -h + (f₀₀ q + f₁₁ q) * hexp_mul +
        (d2 0 a₁ q + d2 1 b₁ q + d2 0 μ q * a₁ q + d2 1 μ q * b₁ q) * hexp_m1
    have hdiff_f : -(f₀₀ q - f₁₁ q) =
        Real.exp (μ q) * (d2 0 a₁ q - d2 1 b₁ q - d2 0 μ q * a₁ q + d2 1 μ q * b₁ q) := by
      have h := congrArg (fun t => 2 * Real.exp (2 * μ q) * t) hm2c_eq
      linear_combination -h + (f₀₀ q - f₁₁ q) * hexp_mul +
        (d2 0 a₁ q - d2 1 b₁ q - d2 0 μ q * a₁ q + d2 1 μ q * b₁ q) * hexp_m1
    have h01_f : -f₀₁ q =
        (1 / 2) * Real.exp (μ q) * (d2 0 b₁ q + d2 1 a₁ q - d2 0 μ q * b₁ q - d2 1 μ q * a₁ q) := by
      have h := congrArg (fun t => Real.exp (2 * μ q) * t) hm2s_eq
      linear_combination -h + f₀₁ q * hexp_mul +
        ((1 / 2) * (d2 0 b₁ q + d2 1 a₁ q - d2 0 μ q * b₁ q - d2 1 μ q * a₁ q)) * hexp_m1
    unfold symCovDeriv2D
    rw [hdw0 0, hdw0 1, hdw1 0, hdw1 1]
    dsimp only [w₀, w₁]
    refine Prod.ext (by linarith [hsum_f, hdiff_f])
      (Prod.ext (by linarith [h01_f]) (by linarith [hsum_f, hdiff_f]))

end PestovCurvedTensorXRay2D

/-! ## Section 4: Capstone — Curved Boundary Rigidity & Exact 2D Pestov Tensor Tomography -/

/-- **Capstone Theorem (`this module`): Curved-Manifold Boundary Rigidity via Santaló, Mukhometov &
Exact 2D Pestov Tensor Tomography:**
packages all four curved-manifold geometric inverse-problem pillars into a single verified
zero-axiom theorem:
1. **Exact Curved Santaló Volume Formula (`santalo_volume_identity_2D`)** — zero curvature sign.
2. **Global Nonlinear Mukhometov (1977) Conformal `O(√ε)` Stability & Boundary Rigidity
   (`mukhometov_conformal_stability_2D`, `mukhometov_conformal_boundary_rigidity_2D`)** — zero
   curvature sign!
3. **Guillemin–Kazhdan Mode Energy Identity** (`pestov_guillemin_kazhdan_mode_identity_2D`)
   for ALL orders `k ≥ 1`.
4. **Paternain–Salo–Uhlmann (2013) All-Order `m`-Tensor Solenoidal Geodesic X-Ray Injectivity
   (`paternain_salo_uhlmann_tensor_xray_injective_2D`)** and **Pestov–Uhlmann (2005) Curved 2D
   2-Tensor Linearized Boundary Rigidity (`pestov_uhlmann_2tensor_solenoidal_injective_2D`)**
   under `K ≤ 0`! -/
theorem curved_boundary_rigidity_pestov_capstone :
    -- 1. Exact Curved Santaló Volume Identity (zero curvature restriction)
    (∀ (L : ℝ) (μ : R2 → ℝ), ContDiff ℝ 2 μ →
      ∀ (τ : R3 → ℝ), ContDiff ℝ 1 τ →
        (∀ x y θ, τ (mk3 x y (θ + 2 * Real.pi)) = τ (mk3 x y θ)) →
        (∀ p : R3, vfX μ τ p = -1) →
        2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          Real.exp (2 * μ (mk2 x y)) = -geodesicBdryFlux L μ τ) ∧
    -- 2. Global Nonlinear Mukhometov Conformal O(√ε) Stability & Rigidity (zero curvature sign!)
    (∀ (L μ_min μ_max ε : ℝ), 0 < L → 0 ≤ ε →
      ∀ (μ₁ μ₂ : R2 → ℝ), ContDiff ℝ 2 μ₁ → ContDiff ℝ 2 μ₂ →
        (∀ q : R2, μ_min ≤ μ₁ q ∧ μ₁ q ≤ μ_max) →
        (∀ q : R2, μ_min ≤ μ₂ q ∧ μ₂ q ≤ μ_max) →
        ∀ (τ₁ u₁₂ τ₂ u₂₁ : R3 → ℝ),
          ContDiff ℝ 1 τ₁ → ContDiff ℝ 1 u₁₂ → ContDiff ℝ 1 τ₂ → ContDiff ℝ 1 u₂₁ →
          (∀ x y θ, τ₁ (mk3 x y (θ + 2 * Real.pi)) = τ₁ (mk3 x y θ)) →
          (∀ x y θ, u₁₂ (mk3 x y (θ + 2 * Real.pi)) = u₁₂ (mk3 x y θ)) →
          (∀ x y θ, τ₂ (mk3 x y (θ + 2 * Real.pi)) = τ₂ (mk3 x y θ)) →
          (∀ x y θ, u₂₁ (mk3 x y (θ + 2 * Real.pi)) = u₂₁ (mk3 x y θ)) →
          (∀ p : R3, vfX μ₁ τ₁ p = -1) →
          (∀ p : R3, vfX μ₁ u₁₂ p = -Real.exp (μ₂ (xy2 p) - μ₁ (xy2 p))) →
          (∀ p : R3, vfX μ₂ τ₂ p = -1) →
          (∀ p : R3, vfX μ₂ u₂₁ p = -Real.exp (μ₁ (xy2 p) - μ₂ (xy2 p))) →
          IsIncomingUpperBound L ε (fun p => τ₁ p - u₁₂ p) →
          IsIncomingUpperBound L ε (fun p => τ₂ p - u₂₁ p) →
          Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
              (Real.exp (μ₁ (mk2 x y)) - Real.exp (μ₂ (mk2 x y))) ^ 2) ≤
            Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε ∧
          Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
              (μ₁ (mk2 x y) - μ₂ (mk2 x y)) ^ 2) ≤
            Real.exp (-μ_min) * Real.sqrt (8 * L * Real.exp μ_max / Real.pi) * Real.sqrt ε) ∧
    -- 3. Exact Guillemin–Kazhdan Mode Energy Identity for ALL k ≥ 1
    (∀ (L : ℝ) (k : ℕ), 1 ≤ k → ∀ (μ : R2 → ℝ), ContDiff ℝ 3 μ →
      ∀ (a b : R2 → ℝ), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
        VanishesBox2D L a → VanishesBox2D L b →
        modeEnergy2D L μ (etaMinusC k μ a b) (etaMinusS k μ a b) -
            modeEnergy2D L μ (etaPlusC k μ a b) (etaPlusS k μ a b) =
          ((k : ℝ) / 2) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
            gaussCurv2D μ (mk2 x y) * (a (mk2 x y) ^ 2 + b (mk2 x y) ^ 2) *
              Real.exp (2 * μ (mk2 x y))) ∧
    -- 4. Paternain–Salo–Uhlmann All-Order m-Tensor + Pestov–Uhlmann 2-Tensor Rigidity (K ≤ 0)
    ((∀ (L : ℝ), 0 < L → ∀ (m : ℕ) (μ : R2 → ℝ), ContDiff ℝ 3 μ →
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ (u : R3 → ℝ), ContDiff ℝ 3 u → IsPestovAdmissible L u →
        (∀ j : ℕ, m < j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
          fourierCosMode j (vfX μ u) (mk2 x y) = 0 ∧ fourierSinMode j (vfX μ u) (mk2 x y) = 0) →
        ∀ k : ℕ, max m 1 ≤ k →
          ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
            fourierCosMode k u (mk2 x y) = 0 ∧ fourierSinMode k u (mk2 x y) = 0) ∧
     (∀ (L : ℝ), 0 < L → ∀ (μ : R2 → ℝ), ContDiff ℝ 3 μ →
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ (u : R3 → ℝ), ContDiff ℝ 3 u → IsPestovAdmissible L u →
        ∀ (f₀₀ f₀₁ f₁₁ : R2 → ℝ),
          (∀ p : R3, vfX μ u p = -twoTensorEval μ f₀₀ f₀₁ f₁₁ p) →
          ∃ w₀ w₁ : R2 → ℝ, ContDiff ℝ 3 w₀ ∧ ContDiff ℝ 3 w₁ ∧
            VanishesBox2D L w₀ ∧ VanishesBox2D L w₁ ∧
            ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
              (f₀₀ (mk2 x y), f₀₁ (mk2 x y), f₁₁ (mk2 x y)) =
                symCovDeriv2D μ w₀ w₁ (mk2 x y))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro L μ hμ τ hτ hper hX
    exact santalo_volume_identity_2D L hμ hτ hper hX
  · intro L μ_min μ_max ε hL hε μ₁ μ₂ hμ₁ hμ₂ hb1 hb2 τ₁ u₁₂ τ₂ u₂₁ hτ₁ hu₁₂ hτ₂ hu₂₁
      hp1 hp12 hp2 hp21 hX1 hX12 hX2 hX21 hd1 hd2
    exact mukhometov_conformal_stability_2D hL hε hμ₁ hμ₂ hb1 hb2 hτ₁ hu₁₂ hτ₂ hu₂₁
      hp1 hp12 hp2 hp21 hX1 hX12 hX2 hX21 hd1 hd2
  · intro L k hk μ hμ a b ha hb hav hbv
    exact pestov_guillemin_kazhdan_mode_identity_2D L hk hμ ha hb hav hbv
  · intro L hL m μ hμ hK u hu hadm hdeg
    exact paternain_salo_uhlmann_tensor_xray_injective_2D hL m hμ hK hu hadm hdeg
  · intro L hL μ hμ hK u hu hadm f₀₀ f₀₁ f₁₁ htr
    exact pestov_uhlmann_2tensor_solenoidal_injective_2D hL hμ hK hu hadm htr

end MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
