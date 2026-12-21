/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

/-!
# Rotated Cuboid Single-Far-Field Hausdorff Stability (`1/6` Exponent)

Removes the axis-aligned restriction of `SingleFarFieldCuboidPerCorner3D` (AH22b, `1/8` rate):

1. **Rotated cuboids and exact Hausdorff distance:** `RotCuboid3D` (translation `origin`,
   orthogonal frame `rot`, side lengths `side`), the closed-form clamped projection
   `rotCuboidProj`, its variational inequality, convexity of `rotCuboidDistTo`, and the exact
   identity `rotCuboidHausdorffDist_eq` between the vertex formula and `Metric.hausdorffDist`.
2. **Maximizing vertex and separating half-space:** `rotCuboid_separation_3D` produces a
   vertex `x₀`, a sign-flipped frame `U = (signFlipIso3D b).trans rot` and a unit normal
   `a ≥ 0` with `d ≤ ⟪a, U⁻¹ (y - x₀)⟫` on the second cuboid.
3. **Tilted decay vector:** `tiltMu` with `μⱼ ≥ d / (11 R)`, `μ₀ μ₁ μ₂ ≥ d² / (281 R²)`
   and `⟪μ, U⁻¹ (y - x₀)⟫ ≥ d / 3`, plus the explicit orthonormal basis `tiltBasis`.
4. **Inversion:** `explicit_single_farField_rotCuboid_stability_3D` gives the explicit
   `1/6` single-logarithmic Hausdorff stability, with uniqueness and the Lippmann–Schwinger
   `totalField` instantiation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R SupportedL2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (ComplexVec3 evalR)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D
open MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D (totalField)
open MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

/-! ## Section 1: Rotated cuboids, clamped projection and exact Hausdorff distance -/

section RotCuboidGeometry

/-- An arbitrarily translated and orthogonally rotated cuboid
`origin + rot ([0, side 0] × [0, side 1] × [0, side 2])`. -/
structure RotCuboid3D where
  origin : R3
  rot : R3 ≃ₗᵢ[ℝ] R3
  side : Fin 3 → ℝ
  side_pos : ∀ j, 0 < side j

/-- Local frame coordinates `rot⁻¹ (x - origin)`. -/
def rotCuboidLocal (D : RotCuboid3D) (x : R3) : R3 := D.rot.symm (x - D.origin)

/-- Open rotated cuboid. -/
def rotCuboidSet (D : RotCuboid3D) : Set R3 :=
  {x | ∀ j : Fin 3, 0 < rotCuboidLocal D x j ∧ rotCuboidLocal D x j < D.side j}

/-- Closed rotated cuboid. -/
def rotCuboidClosure (D : RotCuboid3D) : Set R3 :=
  {x | ∀ j : Fin 3, 0 ≤ rotCuboidLocal D x j ∧ rotCuboidLocal D x j ≤ D.side j}

/-- Minimal side length. -/
def rotCuboidMinSide (D : RotCuboid3D) : ℝ := min (D.side 0) (min (D.side 1) (D.side 2))

/-- Local coordinates of the vertex selected by `b`. -/
def rotCuboidVertexLocal (D : RotCuboid3D) (b : Fin 3 → Bool) : R3 :=
  WithLp.toLp 2 fun j => if b j then D.side j else 0

/-- The vertex selected by `b`. -/
def rotCuboidVertex (D : RotCuboid3D) (b : Fin 3 → Bool) : R3 :=
  D.origin + D.rot (rotCuboidVertexLocal D b)

/-- The eight vertices. -/
def rotCuboidVertexSet (D : RotCuboid3D) : Set R3 := Set.range (rotCuboidVertex D)

/-- Closed-form clamped projection onto `rotCuboidClosure D`. -/
def rotCuboidProj (D : RotCuboid3D) (x : R3) : R3 :=
  D.origin + D.rot (WithLp.toLp 2 fun j => max 0 (min (D.side j) (rotCuboidLocal D x j)))

/-- Distance to the closed cuboid via the clamped projection. -/
def rotCuboidDistTo (D : RotCuboid3D) (x : R3) : ℝ := ‖x - rotCuboidProj D x‖

/-- Vertex formula for the Hausdorff distance of two closed rotated cuboids. -/
def rotCuboidHausdorffDist (D₁ D₂ : RotCuboid3D) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun b => rotCuboidDistTo D₂ (rotCuboidVertex D₁ b))
    (Finset.univ.sup' Finset.univ_nonempty fun b => rotCuboidDistTo D₁ (rotCuboidVertex D₂ b))

theorem rotCuboidLocal_origin_add (D : RotCuboid3D) (z : R3) :
    rotCuboidLocal D (D.origin + D.rot z) = z := by
  simp [rotCuboidLocal]

theorem origin_add_rot_rotCuboidLocal (D : RotCuboid3D) (x : R3) :
    D.origin + D.rot (rotCuboidLocal D x) = x := by
  simp [rotCuboidLocal]

theorem continuous_rotCuboidLocal (D : RotCuboid3D) : Continuous (rotCuboidLocal D) :=
  D.rot.symm.continuous.comp (continuous_id.sub continuous_const)

theorem measurableSet_rotCuboidSet (D : RotCuboid3D) : MeasurableSet (rotCuboidSet D) := by
  have heq : rotCuboidSet D = ⋂ j : Fin 3,
      {x : R3 | 0 < rotCuboidLocal D x j} ∩ {x : R3 | rotCuboidLocal D x j < D.side j} := by
    ext x; simp [rotCuboidSet]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  have hc : Continuous fun x : R3 => rotCuboidLocal D x j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_rotCuboidLocal D)
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

theorem isClosed_rotCuboidClosure (D : RotCuboid3D) : IsClosed (rotCuboidClosure D) := by
  have heq : rotCuboidClosure D = ⋂ j : Fin 3,
      {x : R3 | 0 ≤ rotCuboidLocal D x j} ∩ {x : R3 | rotCuboidLocal D x j ≤ D.side j} := by
    ext x; simp [rotCuboidClosure]
  rw [heq]
  refine isClosed_iInter fun j => ?_
  have hc : Continuous fun x : R3 => rotCuboidLocal D x j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_rotCuboidLocal D)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem rotCuboidSet_subset_closure (D : RotCuboid3D) : rotCuboidSet D ⊆ rotCuboidClosure D :=
  fun _ hx j => ⟨(hx j).1.le, (hx j).2.le⟩

theorem rotCuboidMinSide_pos (D : RotCuboid3D) : 0 < rotCuboidMinSide D :=
  lt_min (D.side_pos 0) (lt_min (D.side_pos 1) (D.side_pos 2))

theorem rotCuboidMinSide_le (D : RotCuboid3D) (j : Fin 3) : rotCuboidMinSide D ≤ D.side j := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem rotCuboidVertex_mem (D : RotCuboid3D) (b : Fin 3 → Bool) :
    rotCuboidVertex D b ∈ rotCuboidClosure D := by
  intro j
  rw [rotCuboidVertex, rotCuboidLocal_origin_add]
  by_cases hb : b j <;> simp [rotCuboidVertexLocal, hb, (D.side_pos j).le]

theorem rotCuboidVertexSet_subset (D : RotCuboid3D) :
    rotCuboidVertexSet D ⊆ rotCuboidClosure D := by
  rintro _ ⟨b, rfl⟩; exact rotCuboidVertex_mem D b

theorem rotCuboidProj_mem (D : RotCuboid3D) (x : R3) : rotCuboidProj D x ∈ rotCuboidClosure D := by
  intro j
  rw [rotCuboidProj, rotCuboidLocal_origin_add]
  exact ⟨le_max_left _ _, max_le (D.side_pos j).le (min_le_left _ _)⟩

private theorem clamp_var_ineq {h s t : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (s - max 0 (min h s)) * (t - max 0 (min h s)) ≤ 0 := by
  rcases le_total s 0 with hs | hs
  · rw [min_eq_right (hs.trans hh), max_eq_left hs]; nlinarith
  · rcases le_total s h with hsh | hsh
    · rw [min_eq_right hsh, max_eq_right hs]; simp
    · rw [min_eq_left hsh, max_eq_right hh]; nlinarith

/-- Coordinate formula for the real inner product on `R3`. -/
theorem inner_R3 (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin 3, y i * x i = _
  rw [Fin.sum_univ_three]; ring

/-- Coordinate formula for the squared norm on `R3`. -/
theorem norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Variational inequality** of the clamped projection. -/
theorem inner_sub_rotCuboidProj_le (D : RotCuboid3D) (x y : R3) (hy : y ∈ rotCuboidClosure D) :
    ⟪x - rotCuboidProj D x, y - rotCuboidProj D x⟫ ≤ 0 := by
  have hx : x - rotCuboidProj D x = D.rot (rotCuboidLocal D x -
      WithLp.toLp 2 fun j => max 0 (min (D.side j) (rotCuboidLocal D x j))) := by
    rw [rotCuboidProj, map_sub]
    have h0 := origin_add_rot_rotCuboidLocal D x
    rw [show x - (D.origin + D.rot (WithLp.toLp 2 fun j =>
        max 0 (min (D.side j) (rotCuboidLocal D x j)))) =
      (D.origin + D.rot (rotCuboidLocal D x)) - (D.origin + D.rot (WithLp.toLp 2 fun j =>
        max 0 (min (D.side j) (rotCuboidLocal D x j)))) by rw [h0]]
    abel
  have hy' : y - rotCuboidProj D x = D.rot (rotCuboidLocal D y -
      WithLp.toLp 2 fun j => max 0 (min (D.side j) (rotCuboidLocal D x j))) := by
    rw [rotCuboidProj, map_sub]
    have h0 := origin_add_rot_rotCuboidLocal D y
    rw [show y - (D.origin + D.rot (WithLp.toLp 2 fun j =>
        max 0 (min (D.side j) (rotCuboidLocal D x j)))) =
      (D.origin + D.rot (rotCuboidLocal D y)) - (D.origin + D.rot (WithLp.toLp 2 fun j =>
        max 0 (min (D.side j) (rotCuboidLocal D x j)))) by rw [h0]]
    abel
  rw [hx, hy', LinearIsometryEquiv.inner_map_map, inner_R3]
  simp only [PiLp.sub_apply]
  have h0 := clamp_var_ineq (s := rotCuboidLocal D x 0) (D.side_pos 0).le (hy 0).1 (hy 0).2
  have h1 := clamp_var_ineq (s := rotCuboidLocal D x 1) (D.side_pos 1).le (hy 1).1 (hy 1).2
  have h2 := clamp_var_ineq (s := rotCuboidLocal D x 2) (D.side_pos 2).le (hy 2).1 (hy 2).2
  linarith

/-- The clamped projection is a closest point. -/
theorem rotCuboidDistTo_le (D : RotCuboid3D) (x y : R3) (hy : y ∈ rotCuboidClosure D) :
    rotCuboidDistTo D x ≤ ‖x - y‖ := by
  have hv := inner_sub_rotCuboidProj_le D x y hy
  have hsq : ‖x - y‖ ^ 2 = ‖x - rotCuboidProj D x‖ ^ 2 -
      2 * ⟪x - rotCuboidProj D x, y - rotCuboidProj D x⟫ + ‖y - rotCuboidProj D x‖ ^ 2 := by
    rw [show x - y = (x - rotCuboidProj D x) - (y - rotCuboidProj D x) by abel]
    exact norm_sub_sq_real _ _
  unfold rotCuboidDistTo
  nlinarith [norm_nonneg (x - rotCuboidProj D x), norm_nonneg (x - y),
    sq_nonneg ‖y - rotCuboidProj D x‖]

theorem rotCuboidDistTo_eq_infDist (D : RotCuboid3D) (x : R3) :
    rotCuboidDistTo D x = infDist x (rotCuboidClosure D) := by
  apply le_antisymm
  · by_contra hlt
    obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff ⟨_, rotCuboidProj_mem D x⟩).mp (not_le.mp hlt)
    rw [dist_eq_norm] at hdy
    linarith [rotCuboidDistTo_le D x y hy]
  · rw [rotCuboidDistTo, ← dist_eq_norm]
    exact infDist_le_dist_of_mem (rotCuboidProj_mem D x)

private theorem rotCuboidLocal_combo (D : RotCuboid3D) (a b : R3) (θ : ℝ) :
    rotCuboidLocal D ((1 - θ) • a + θ • b) =
      (1 - θ) • rotCuboidLocal D a + θ • rotCuboidLocal D b := by
  simp only [rotCuboidLocal]
  rw [show (1 - θ) • a + θ • b - D.origin = (1 - θ) • (a - D.origin) + θ • (b - D.origin) by
    module, map_add, map_smul, map_smul]

/-- Convexity of the closed rotated cuboid. -/
theorem rotCuboidClosure_combo (D : RotCuboid3D) {a b : R3} (ha : a ∈ rotCuboidClosure D)
    (hb : b ∈ rotCuboidClosure D) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • a + θ • b ∈ rotCuboidClosure D := by
  intro j
  rw [rotCuboidLocal_combo]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨ha0, ha1⟩ := ha j
  obtain ⟨hb0, hb1⟩ := hb j
  constructor <;> nlinarith

/-- **Convexity of `rotCuboidDistTo`.** -/
theorem rotCuboidDistTo_convex (D : RotCuboid3D) (a b : R3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    rotCuboidDistTo D ((1 - θ) • a + θ • b) ≤
      (1 - θ) * rotCuboidDistTo D a + θ * rotCuboidDistTo D b := by
  have hmem := rotCuboidClosure_combo D (rotCuboidProj_mem D a) (rotCuboidProj_mem D b) h0 h1
  refine (rotCuboidDistTo_le D _ _ hmem).trans ?_
  rw [show (1 - θ) • a + θ • b - ((1 - θ) • rotCuboidProj D a + θ • rotCuboidProj D b) =
      (1 - θ) • (a - rotCuboidProj D a) + θ • (b - rotCuboidProj D b) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
  exact le_rfl

private theorem rotCuboid_vertex_step (D E : RotCuboid3D) (z : R3) (j₀ : Fin 3)
    (hz0 : 0 ≤ z j₀) (hz1 : z j₀ ≤ D.side j₀) :
    rotCuboidDistTo E (D.origin + D.rot z) ≤
      max (rotCuboidDistTo E
          (D.origin + D.rot (z - z j₀ • EuclideanSpace.single j₀ (1 : ℝ))))
        (rotCuboidDistTo E
          (D.origin + D.rot (z + (D.side j₀ - z j₀) • EuclideanSpace.single j₀ (1 : ℝ)))) := by
  have hs := D.side_pos j₀
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = z j₀ / D.side j₀ := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg hz0 hs.le
  have hθ1 : θ ≤ 1 := hθ ▸ (div_le_one hs).mpr hz1
  have hzθ : z j₀ = θ * D.side j₀ := by rw [hθ, div_mul_cancel₀ _ hs.ne']
  have hcomb : D.origin + D.rot z =
      (1 - θ) • (D.origin + D.rot (z - z j₀ • EuclideanSpace.single j₀ (1 : ℝ))) +
        θ • (D.origin + D.rot (z + (D.side j₀ - z j₀) • EuclideanSpace.single j₀ (1 : ℝ))) := by
    rw [hzθ]; simp only [map_sub, map_add, map_smul]; module
  rw [hcomb]
  refine (rotCuboidDistTo_convex E _ _ hθ0 hθ1).trans ?_
  set A := rotCuboidDistTo E (D.origin + D.rot (z - z j₀ • EuclideanSpace.single j₀ (1 : ℝ)))
  set B := rotCuboidDistTo E
    (D.origin + D.rot (z + (D.side j₀ - z j₀) • EuclideanSpace.single j₀ (1 : ℝ)))
  have h1 := mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr hθ1)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right A B) hθ0
  have h3 : (1 - θ) * max A B + θ * max A B = max A B := by ring
  linarith

/-- **3-step convexity:** the distance to `E` over the closed cuboid `D` is bounded by its
maximum over the eight vertices of `D`. -/
theorem rotCuboidDistTo_le_sup_vertex (D E : RotCuboid3D) {x : R3}
    (hx : x ∈ rotCuboidClosure D) :
    rotCuboidDistTo E x ≤
      Finset.univ.sup' Finset.univ_nonempty fun b => rotCuboidDistTo E (rotCuboidVertex D b) := by
  have key : ∀ m : ℕ, ∀ z : R3, (∀ j, 0 ≤ z j ∧ z j ≤ D.side j) →
      (∀ j : Fin 3, m ≤ j.val → z j = 0 ∨ z j = D.side j) →
      rotCuboidDistTo E (D.origin + D.rot z) ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun b => rotCuboidDistTo E (rotCuboidVertex D b) := by
    intro m
    induction m with
    | zero =>
      intro z _ hend
      have hz : z = rotCuboidVertexLocal D (fun j => decide (z j = D.side j)) := by
        ext j
        rcases hend j (Nat.zero_le _) with h | h
        · simp [rotCuboidVertexLocal, h, (D.side_pos j).ne]
        · simp [rotCuboidVertexLocal, h]
      rw [hz]
      exact Finset.le_sup' (fun b => rotCuboidDistTo E (rotCuboidVertex D b)) (Finset.mem_univ _)
    | succ m ih =>
      intro z hbox hend
      by_cases hm : m < 3
      · refine (rotCuboid_vertex_step D E z ⟨m, hm⟩ (hbox _).1 (hbox _).2).trans
          (max_le (ih _ ?_ ?_) (ih _ ?_ ?_))
        · intro j
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp [(D.side_pos _).le]
          · simp [hj, hbox j]
        · intro j hj
          by_cases hjj : j = ⟨m, hm⟩
          · subst hjj; left; simp
          · have hlt : m + 1 ≤ j.val := by
              have : j.val ≠ m := fun h => hjj (Fin.ext h)
              omega
            simpa [PiLp.single_apply, hjj] using hend j hlt
        · intro j
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp [(D.side_pos _).le]
          · simp [hj, hbox j]
        · intro j hj
          by_cases hjj : j = ⟨m, hm⟩
          · subst hjj; right; simp
          · have hlt : m + 1 ≤ j.val := by
              have : j.val ≠ m := fun h => hjj (Fin.ext h)
              omega
            simpa [PiLp.single_apply, hjj] using hend j hlt
      · exact ih z hbox fun j hj => absurd hj (by have := j.isLt; omega)
  have h := key 3 (rotCuboidLocal D x) hx fun j hj => absurd hj (by have := j.isLt; omega)
  rwa [origin_add_rot_rotCuboidLocal] at h

theorem rotCuboidClosure_nonempty (D : RotCuboid3D) : (rotCuboidClosure D).Nonempty :=
  ⟨_, rotCuboidVertex_mem D fun _ => false⟩

theorem rotCuboidClosure_isBounded (D : RotCuboid3D) :
    Bornology.IsBounded (rotCuboidClosure D) := by
  refine (isBounded_closedBall (x := D.origin)
    (r := D.side 0 + D.side 1 + D.side 2)).subset fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm]
  have h : ‖x - D.origin‖ = ‖rotCuboidLocal D x‖ := (D.rot.symm.norm_map _).symm
  rw [h]
  have hsq : ‖rotCuboidLocal D x‖ ^ 2 ≤ (D.side 0 + D.side 1 + D.side 2) ^ 2 := by
    rw [norm_sq_R3]
    obtain ⟨a0, a1⟩ := hx 0
    obtain ⟨b0, b1⟩ := hx 1
    obtain ⟨c0, c1⟩ := hx 2
    nlinarith
  nlinarith [norm_nonneg (rotCuboidLocal D x), D.side_pos 0, D.side_pos 1, D.side_pos 2]

theorem rotCuboid_hausdorffEDist_ne_top (D₁ D₂ : RotCuboid3D) :
    Metric.hausdorffEDist (rotCuboidClosure D₁) (rotCuboidClosure D₂) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (rotCuboidClosure_nonempty D₁)
    (rotCuboidClosure_nonempty D₂) (rotCuboidClosure_isBounded D₁)
    (rotCuboidClosure_isBounded D₂)

/-- **Exact Hausdorff distance** of two closed rotated cuboids via the vertex formula. -/
theorem rotCuboidHausdorffDist_eq (D₁ D₂ : RotCuboid3D) :
    rotCuboidHausdorffDist D₁ D₂ =
      hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂) := by
  have hne := rotCuboid_hausdorffEDist_ne_top D₁ D₂
  apply le_antisymm
  · refine max_le (Finset.sup'_le _ _ fun b _ => ?_) (Finset.sup'_le _ _ fun b _ => ?_)
    · rw [rotCuboidDistTo_eq_infDist]
      exact infDist_le_hausdorffDist_of_mem (rotCuboidVertex_mem D₁ b) hne
    · rw [rotCuboidDistTo_eq_infDist, hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem (rotCuboidVertex_mem D₂ b)
        (by rwa [Metric.hausdorffEDist_comm])
  · have hnn : 0 ≤ rotCuboidHausdorffDist D₁ D₂ :=
      le_max_of_le_left ((norm_nonneg _).trans
        (Finset.le_sup' (fun b => rotCuboidDistTo D₂ (rotCuboidVertex D₁ b))
          (Finset.mem_univ fun _ => false)))
    refine hausdorffDist_le_of_infDist hnn (fun x hx => ?_) (fun x hx => ?_)
    · rw [← rotCuboidDistTo_eq_infDist]
      exact (rotCuboidDistTo_le_sup_vertex D₁ D₂ hx).trans (le_max_left _ _)
    · rw [← rotCuboidDistTo_eq_infDist]
      exact (rotCuboidDistTo_le_sup_vertex D₂ D₁ hx).trans (le_max_right _ _)

end RotCuboidGeometry



/-! ## Section 2: Maximizing vertex, sign-flipped frame and separating half-space -/

section RotCuboidSeparation

/-- Coordinate sign flip negating the coordinates selected by `b`. -/
def rotCuboidFlip (b : Fin 3 → Bool) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun y := WithLp.toLp 2 fun i => (if b i then -1 else 1) * y i
  invFun y := WithLp.toLp 2 fun i => (if b i then -1 else 1) * y i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv y := by ext i; by_cases h : b i <;> simp [h]
  right_inv y := by ext i; by_cases h : b i <;> simp [h]
  norm_map' y := by
    have hs : ∀ i, ((if b i then (-1 : ℝ) else 1) * y i) ^ 2 = y i ^ 2 := fun i => by
      by_cases h : b i <;> simp [h]
    have hsq : ‖(WithLp.toLp 2 fun i => (if b i then (-1 : ℝ) else 1) * y i : R3)‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [norm_sq_R3, norm_sq_R3]
      change ((if b 0 then (-1 : ℝ) else 1) * y 0) ^ 2 +
        ((if b 1 then (-1 : ℝ) else 1) * y 1) ^ 2 + ((if b 2 then (-1 : ℝ) else 1) * y 2) ^ 2 = _
      rw [hs 0, hs 1, hs 2]
    change ‖(WithLp.toLp 2 fun i => (if b i then (-1 : ℝ) else 1) * y i : R3)‖ = ‖y‖
    have hrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hrt

private theorem rotCuboidFlip_symm_apply (b : Fin 3 → Bool) (y : R3) (i : Fin 3) :
    (rotCuboidFlip b).symm y i = (if b i then -1 else 1) * y i := rfl

/-- Sign-flipped frame `U = rot ∘ flip b` adapted to the vertex selected by `b`. -/
def rotCuboidVertexFrame (D : RotCuboid3D) (b : Fin 3 → Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  (rotCuboidFlip b).trans D.rot

/-- Coordinates of `x` in the sign-flipped frame at the vertex selected by `b`. -/
theorem rotCuboidVertexFrame_symm_coord (D : RotCuboid3D) (b : Fin 3 → Bool) (x : R3)
    (j : Fin 3) :
    (rotCuboidVertexFrame D b).symm (x - rotCuboidVertex D b) j =
      if b j then D.side j - rotCuboidLocal D x j else rotCuboidLocal D x j := by
  have h1 : D.rot.symm (x - rotCuboidVertex D b) =
      rotCuboidLocal D x - rotCuboidVertexLocal D b := by
    apply D.rot.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_sub, rotCuboidLocal,
      LinearIsometryEquiv.apply_symm_apply, rotCuboidVertex]
    abel
  change (rotCuboidFlip b).symm (D.rot.symm (x - rotCuboidVertex D b)) j = _
  rw [h1, rotCuboidFlip_symm_apply]
  by_cases h : b j <;> simp [h, rotCuboidVertexLocal]

/-- A vertex realizing the Hausdorff distance, with the roles of the two cuboids. -/
theorem rotCuboid_exists_max_vertex (D₁ D₂ : RotCuboid3D) :
    ∃ (E₁ E₂ : RotCuboid3D) (b : Fin 3 → Bool),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧
      rotCuboidDistTo E₂ (rotCuboidVertex E₁ b) = rotCuboidHausdorffDist D₁ D₂ ∧
      ∀ x ∈ rotCuboidClosure E₁, rotCuboidDistTo E₂ x ≤ rotCuboidHausdorffDist D₁ D₂ := by
  obtain ⟨b₁, -, hb₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun b => rotCuboidDistTo D₂ (rotCuboidVertex D₁ b)
  obtain ⟨b₂, -, hb₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun b => rotCuboidDistTo D₁ (rotCuboidVertex D₂ b)
  rcases le_total
      (Finset.univ.sup' Finset.univ_nonempty fun b => rotCuboidDistTo D₁ (rotCuboidVertex D₂ b))
      (Finset.univ.sup' Finset.univ_nonempty fun b => rotCuboidDistTo D₂ (rotCuboidVertex D₁ b))
    with h | h
  · refine ⟨D₁, D₂, b₁, Or.inl ⟨rfl, rfl⟩, ?_, fun x hx => ?_⟩
    · rw [rotCuboidHausdorffDist, max_eq_left h, hb₁]
    · rw [rotCuboidHausdorffDist, max_eq_left h]
      exact rotCuboidDistTo_le_sup_vertex D₁ D₂ hx
  · refine ⟨D₂, D₁, b₂, Or.inr ⟨rfl, rfl⟩, ?_, fun x hx => ?_⟩
    · rw [rotCuboidHausdorffDist, max_eq_right h, hb₂]
    · rw [rotCuboidHausdorffDist, max_eq_right h]
      exact rotCuboidDistTo_le_sup_vertex D₂ D₁ hx

/-- **Separating half-space at a maximizing vertex:** a vertex `x₀` of one cuboid, a
sign-flipped frame `U` and a unit normal `a ≥ 0` with `d ≤ ⟪a, U⁻¹ (y - x₀)⟫` on the other. -/
theorem rotCuboid_separation_3D {D₁ D₂ : RotCuboid3D} {R : ℝ}
    (hD1R : rotCuboidClosure D₁ ⊆ closedBall (0 : R3) R)
    (hD2R : rotCuboidClosure D₂ ⊆ closedBall (0 : R3) R)
    (hd : 0 < rotCuboidHausdorffDist D₁ D₂) :
    ∃ (E₁ E₂ : RotCuboid3D) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (a : R3),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧ ‖x₀‖ ≤ R ∧
      rotCuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
      shiftedCornerCube x₀ U (rotCuboidMinSide E₁) ⊆ rotCuboidSet E₁ ∧
      (∀ j, 0 ≤ a j) ∧ ‖a‖ = 1 ∧
      ∀ y ∈ rotCuboidClosure E₂, rotCuboidHausdorffDist D₁ D₂ ≤ ⟪a, U.symm (y - x₀)⟫ := by
  obtain ⟨E₁, E₂, b, hsw, hmax, hall⟩ := rotCuboid_exists_max_vertex D₁ D₂
  have hE1R : rotCuboidClosure E₁ ⊆ closedBall (0 : R3) R := by
    rcases hsw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  obtain ⟨H, hH⟩ : ∃ x, x = rotCuboidHausdorffDist D₁ D₂ := ⟨_, rfl⟩
  rw [← hH] at hd hmax hall ⊢
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = rotCuboidVertex E₁ b := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y, y = rotCuboidProj E₂ x₀ := ⟨_, rfl⟩
  have hnorm : ‖x₀ - y₀‖ = H := by rw [hy₀, hx₀]; exact hmax
  have hvar : ∀ y ∈ rotCuboidClosure E₂, H ^ 2 ≤ ⟪y₀ - x₀, y - x₀⟫ := by
    intro y hy
    have hv := inner_sub_rotCuboidProj_le E₂ x₀ y hy
    rw [← hy₀] at hv
    have h1 : ⟪y₀ - x₀, y - x₀⟫ = -⟪x₀ - y₀, y - y₀⟫ + ⟪x₀ - y₀, x₀ - y₀⟫ := by
      rw [show y₀ - x₀ = -(x₀ - y₀) by abel, show y - x₀ = (y - y₀) - (x₀ - y₀) by abel,
        inner_neg_left (x₀ - y₀) ((y - y₀) - (x₀ - y₀)),
        inner_sub_right (x₀ - y₀) (y - y₀) (x₀ - y₀)]
      ring
    rw [h1, real_inner_self_eq_norm_sq, hnorm]
    linarith
  have hE1 : ∀ x ∈ rotCuboidClosure E₁, 0 ≤ ⟪y₀ - x₀, x - x₀⟫ := by
    intro x hx
    have hp := hvar _ (rotCuboidProj_mem E₂ x)
    have hdx : ‖x - rotCuboidProj E₂ x‖ ≤ H := hall x hx
    have hcs := real_inner_le_norm (y₀ - x₀) (rotCuboidProj E₂ x - x)
    rw [norm_sub_rev y₀ x₀, hnorm, norm_sub_rev (rotCuboidProj E₂ x) x] at hcs
    have hsplit : ⟪y₀ - x₀, rotCuboidProj E₂ x - x⟫ =
        ⟪y₀ - x₀, rotCuboidProj E₂ x - x₀⟫ - ⟪y₀ - x₀, x - x₀⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have hHH := mul_le_mul_of_nonneg_left hdx hd.le
    nlinarith
  obtain ⟨U, hU⟩ : ∃ V, V = rotCuboidVertexFrame E₁ b := ⟨_, rfl⟩
  have hcoord : ∀ x j, U.symm (x - x₀) j =
      if b j then E₁.side j - rotCuboidLocal E₁ x j else rotCuboidLocal E₁ x j := by
    intro x j; rw [hU, hx₀]; exact rotCuboidVertexFrame_symm_coord E₁ b x j
  have hbox : ∀ w : R3, (∀ j, 0 ≤ w j ∧ w j ≤ E₁.side j) →
      x₀ + U w ∈ rotCuboidClosure E₁ := by
    intro w hw j
    have hc := hcoord (x₀ + U w) j
    rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply] at hc
    obtain ⟨hw0, hw1⟩ := hw j
    split_ifs at hc <;> constructor <;> linarith
  have hO : rotCuboidSet E₁ ⊆ shiftedOctant3D x₀ U := by
    intro x hx j
    rw [hcoord]
    obtain ⟨h0, h1⟩ := hx j
    split_ifs <;> linarith
  have hC : shiftedCornerCube x₀ U (rotCuboidMinSide E₁) ⊆ rotCuboidSet E₁ := by
    intro x hx j
    obtain ⟨h0, h1⟩ := hx j
    rw [hcoord] at h0 h1
    have hmin := rotCuboidMinSide_le E₁ j
    split_ifs at h0 h1 <;> constructor <;> linarith
  have hx0R : ‖x₀‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hE1R (by rw [hx₀]; exact rotCuboidVertex_mem E₁ b))
  refine ⟨E₁, E₂, x₀, U, H⁻¹ • U.symm (y₀ - x₀), hsw, hx0R, hO, hC, fun j => ?_, ?_,
    fun y hy => ?_⟩
  · have hw : x₀ + U (EuclideanSpace.single j (E₁.side j)) ∈ rotCuboidClosure E₁ := by
      refine hbox _ fun i => ?_
      by_cases hij : i = j
      · subst hij; simp [(E₁.side_pos i).le]
      · simp [hij, (E₁.side_pos i).le]
    have h0 := hE1 _ hw
    rw [add_sub_cancel_left] at h0
    have h1 : ⟪H⁻¹ • U.symm (y₀ - x₀), EuclideanSpace.single j (E₁.side j)⟫ =
        H⁻¹ * ⟪y₀ - x₀, U (EuclideanSpace.single j (E₁.side j))⟫ := by
      rw [real_inner_smul_left, ← LinearIsometryEquiv.inner_map_map U (U.symm (y₀ - x₀)),
        LinearIsometryEquiv.apply_symm_apply]
    rw [EuclideanSpace.inner_single_right, conj_trivial] at h1
    have h2 : 0 ≤ E₁.side j * (H⁻¹ • U.symm (y₀ - x₀)) j := by
      rw [h1]; exact mul_nonneg (inv_nonneg.mpr hd.le) h0
    nlinarith [E₁.side_pos j]
  · rw [norm_smul, LinearIsometryEquiv.norm_map, norm_sub_rev, hnorm,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  · rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_map]
    have e : H⁻¹ * H ^ 2 = H := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    have := mul_le_mul_of_nonneg_left (hvar y hy) (inv_nonneg.mpr hd.le)
    linarith

end RotCuboidSeparation

/-! ## Section 3: Tilted decay vector, explicit orthonormal basis and octant integrals -/

section TiltedDecay

/-- Tilted (unnormalized) decay vector `a + (d / (8 R)) (1, 1, 1)`. -/
def tiltVec (a : R3) (d R : ℝ) : R3 := WithLp.toLp 2 fun j => a j + d / (8 * R)

/-- Normalized tilted decay vector `μ = v / ‖v‖`. -/
def tiltMu (a : R3) (d R : ℝ) : R3 := ‖tiltVec a d R‖⁻¹ • tiltVec a d R

/-- **Tilted decay vector:** `‖μ‖ = 1`, `μⱼ ≥ d / (16 R)`, `μ₀ μ₁ μ₂ ≥ d² / (768 R²)` and
`⟪μ, w⟫ ≥ d / 8` whenever `⟪a, w⟫ ≥ d` and `‖w‖ ≤ 2 R`. -/
theorem tiltMu_props {a : R3} {d R : ℝ} (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ 2 * R)
    (ha : ∀ j, 0 ≤ a j) (ha1 : ‖a‖ = 1) :
    ‖tiltMu a d R‖ = 1 ∧ (∀ j, d / (16 * R) ≤ tiltMu a d R j) ∧
      d ^ 2 / (768 * R ^ 2) ≤ tiltMu a d R 0 * tiltMu a d R 1 * tiltMu a d R 2 ∧
      ∀ w : R3, d ≤ ⟪a, w⟫ → ‖w‖ ≤ 2 * R → d / 8 ≤ ⟪tiltMu a d R, w⟫ := by
  obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = d / (8 * R) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε4 : ε ≤ 1 / 4 := by rw [hε, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨v, hv⟩ : ∃ v : R3, v = tiltVec a d R := ⟨_, rfl⟩
  have hvj : ∀ j, v j = a j + ε := fun j => by rw [hv, hε]; rfl
  have hμ : tiltMu a d R = ‖v‖⁻¹ • v := by rw [hv]; rfl
  rw [hμ]
  have haj1 : ∀ j, a j ≤ 1 := fun j => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le a j).trans ha1.le))
  have ha2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← norm_sq_R3, ha1, one_pow]
  have hv2 : ‖v‖ ^ 2 = 1 + 2 * ε * (a 0 + a 1 + a 2) + 3 * ε ^ 2 := by
    rw [norm_sq_R3, hvj, hvj, hvj]; linear_combination ha2
  have hS0 : 0 ≤ a 0 + a 1 + a 2 := by linarith [ha 0, ha 1, ha 2]
  have hS3 : a 0 + a 1 + a 2 ≤ 3 := by linarith [haj1 0, haj1 1, haj1 2]
  have hv1 : 1 ≤ ‖v‖ := by nlinarith [norm_nonneg v, mul_nonneg hε0.le hS0, sq_nonneg ε]
  have hvle : ‖v‖ ≤ 2 := by
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_left hS3 hε0.le,
      mul_le_mul_of_nonneg_left hε4 hε0.le]
  have hvpos : 0 < ‖v‖ := by linarith
  have hμj : ∀ j, (‖v‖⁻¹ • v) j = ‖v‖⁻¹ * (a j + ε) := fun j => by
    rw [PiLp.smul_apply, smul_eq_mul, hvj]
  have hm : ∀ j, ε / 2 ≤ (‖v‖⁻¹ • v) j := fun j => by
    rw [hμj, ← div_eq_inv_mul, le_div_iff₀ hvpos]
    nlinarith [ha j, mul_le_mul_of_nonneg_left hvle hε0.le]
  have hnorm1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  refine ⟨hnorm1, fun j => ?_, ?_, fun w hw hwR => ?_⟩
  · have e : d / (16 * R) = ε / 2 := by rw [hε]; ring
    rw [e]; exact hm j
  · obtain ⟨μ, hμdef⟩ : ∃ μ : R3, μ = ‖v‖⁻¹ • v := ⟨_, rfl⟩
    rw [← hμdef] at hm hnorm1 ⊢
    have hμ2 : μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 = 1 := by rw [← norm_sq_R3, hnorm1, one_pow]
    have hp : ∀ j, 0 ≤ μ j := fun j => le_trans (by linarith) (hm j)
    have hS : 1 ≤ μ 0 + μ 1 + μ 2 := by
      nlinarith [hp 0, hp 1, hp 2, mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2),
        mul_nonneg (hp 1) (hp 2)]
    have hε2 : 0 ≤ ε / 2 := by linarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul (hm 0) (hm 1) hε2 (hp 0)) (hp 2)
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul (hm 0) (hm 2) hε2 (hp 0)) (hp 1)
    have e0 := mul_le_mul_of_nonneg_right (mul_le_mul (hm 1) (hm 2) hε2 (hp 1)) (hp 0)
    have hSε := mul_le_mul_of_nonneg_left hS (sq_nonneg ε)
    have e : d ^ 2 / (768 * R ^ 2) = ε ^ 2 / 12 := by rw [hε]; ring
    rw [e]
    nlinarith [e0, e1, e2, hSε]
  · rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hvpos]
    have hvw : ⟪v, w⟫ = ⟪a, w⟫ + ε * (w 0 + w 1 + w 2) := by
      rw [inner_R3, inner_R3, hvj, hvj, hvj]; ring
    have hwj : ∀ j, -(2 * R) ≤ w j := fun j => by
      have h1 := PiLp.norm_apply_le w j
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (w j)]
    have hεR : ε * (6 * R) = 3 * d / 4 := by
      rw [hε, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    have hsum := mul_le_mul_of_nonneg_left
      (show -(6 * R) ≤ w 0 + w 1 + w 2 by linarith [hwj 0, hwj 1, hwj 2]) hε0.le
    nlinarith [mul_le_mul_of_nonneg_left hvle (by positivity : (0 : ℝ) ≤ d / 8)]

/-- Inverse radius `(μ₀² + μ₁²)^(-1/2)` used by the tilted basis. -/
def tiltC (μ : R3) : ℝ := (Real.sqrt (μ 0 ^ 2 + μ 1 ^ 2))⁻¹

/-- First tilted basis vector `(μ₁, -μ₀, 0) / √(μ₀² + μ₁²)`, orthogonal to `μ`. -/
def tiltNu (μ : R3) : R3 := WithLp.toLp 2 ![tiltC μ * μ 1, -(tiltC μ * μ 0), 0]

/-- Third tilted basis vector `ν × μ`. -/
def tiltGamma (μ : R3) : R3 :=
  WithLp.toLp 2 ![-(tiltC μ * (μ 0 * μ 2)), -(tiltC μ * (μ 1 * μ 2)),
    tiltC μ * (μ 0 ^ 2 + μ 1 ^ 2)]

/-- Orthonormality of the explicit tilted frame `(ν, μ, ν × μ)`. -/
theorem tiltBasis_orthonormal {μ : R3} (hμ : ‖μ‖ = 1) (h01 : 0 < μ 0 ^ 2 + μ 1 ^ 2) :
    Orthonormal ℝ (![tiltNu μ, μ, tiltGamma μ] : Fin 3 → R3) := by
  have hc : tiltC μ ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2) = 1 := by
    rw [tiltC, inv_pow, Real.sq_sqrt h01.le, inv_mul_cancel₀ h01.ne']
  have hn : μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 = 1 := by rw [← norm_sq_R3, hμ, one_pow]
  have n0 : tiltNu μ 0 = tiltC μ * μ 1 := rfl
  have n1 : tiltNu μ 1 = -(tiltC μ * μ 0) := rfl
  have n2 : tiltNu μ 2 = 0 := rfl
  have g0 : tiltGamma μ 0 = -(tiltC μ * (μ 0 * μ 2)) := rfl
  have g1 : tiltGamma μ 1 = -(tiltC μ * (μ 1 * μ 2)) := rfl
  have g2 : tiltGamma μ 2 = tiltC μ * (μ 0 ^ 2 + μ 1 ^ 2) := rfl
  have hνν : ⟪tiltNu μ, tiltNu μ⟫ = 1 := by
    rw [inner_R3, n0, n1, n2]; linear_combination hc
  have hνμ : ⟪tiltNu μ, μ⟫ = 0 := by rw [inner_R3, n0, n1, n2]; ring
  have hνγ : ⟪tiltNu μ, tiltGamma μ⟫ = 0 := by
    rw [inner_R3, n0, n1, n2, g0, g1, g2]; ring
  have hμμ : ⟪μ, μ⟫ = 1 := by rw [inner_R3]; linear_combination hn
  have hμγ : ⟪μ, tiltGamma μ⟫ = 0 := by rw [inner_R3, g0, g1, g2]; ring
  have hγγ : ⟪tiltGamma μ, tiltGamma μ⟫ = 1 := by
    rw [inner_R3, g0, g1, g2]
    linear_combination (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2) * hc + hn
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  · exact hνν
  · exact hνμ
  · exact hνγ
  · rw [real_inner_comm]; exact hνμ
  · exact hμμ
  · exact hμγ
  · rw [real_inner_comm]; exact hνγ
  · rw [real_inner_comm]; exact hμγ
  · exact hγγ

/-- Explicit choice-free orthonormal basis `(ν, μ, ν × μ)` adapted to a unit vector `μ`. -/
def tiltBasis (μ : R3) (hμ : ‖μ‖ = 1) (h01 : 0 < μ 0 ^ 2 + μ 1 ^ 2) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk (tiltBasis_orthonormal hμ h01)
    (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact ((tiltBasis_orthonormal hμ h01).linearIndependent.span_eq_top_of_card_eq_finrank
        hcard).ge)

theorem tiltBasis_one (μ : R3) (hμ : ‖μ‖ = 1) (h01 : 0 < μ 0 ^ 2 + μ 1 ^ 2) :
    tiltBasis μ hμ h01 1 = μ := by simp [tiltBasis]

/-- Complex wavevector `√(τ² + k²) T₀ + i τ T₁` built from an orthonormal basis `T`. -/
def basisCgoVec (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) : ComplexVec 3 where
  re := Real.sqrt (τ ^ 2 + k ^ 2) • T 0
  im := τ • T 1

/-- CGO plane wave `exp(i ζ · x)` for `ζ = basisCgoVec T k τ`. -/
def basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) : R3 → ℂ :=
  cgoPlaneWaveND (basisCgoVec T k τ)

/-- Shifted and rotated basis CGO wave `x ↦ basisCgoWave T k τ (U⁻¹ (x - x₀))`. -/
def shiftedBasisCgoWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (T : OrthonormalBasis (Fin 3) ℝ R3)
    (k τ : ℝ) (x : R3) : ℂ :=
  basisCgoWave T k τ (U.symm (x - x₀))

/-- Laplace coefficient `τ T₁ⱼ - i √(τ² + k²) T₀ⱼ` of the `j`-th coordinate. -/
def basisCgoCoef (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) (j : Fin 3) : ℂ :=
  ((τ * T 1 j : ℝ) : ℂ) - Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) * T 0 j : ℝ) : ℂ)

theorem norm_basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) (z : R3) :
    ‖basisCgoWave T k τ z‖ = Real.exp (-(τ * ⟪T 1, z⟫)) := by
  unfold basisCgoWave cgoPlaneWaveND evalRND basisCgoVec
  rw [Complex.norm_exp]; congr 1
  have hre : (Complex.I * ((⟪Real.sqrt (τ ^ 2 + k ^ 2) • T 0, z⟫ : ℂ) +
      Complex.I * (⟪τ • T 1, z⟫ : ℂ))).re = -⟪τ • T 1, z⟫ := by
    simp [mul_add, mul_left_comm Complex.I]
  rw [hre, real_inner_smul_left]

theorem continuous_basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) :
    Continuous (basisCgoWave T k τ) := by
  have : basisCgoWave T k τ =
      fun x => Complex.exp (Complex.I * evalRCLMND (basisCgoVec T k τ) x) :=
    funext fun x => by simp [basisCgoWave, cgoPlaneWaveND]
  rw [this]
  exact Complex.continuous_exp.comp (continuous_const.mul (evalRCLMND _).continuous)

theorem basisCgoCoef_re (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) (j : Fin 3) :
    (basisCgoCoef T k τ j).re = τ * T 1 j := by simp [basisCgoCoef]

theorem basisCgoWave_eq_prod (T : OrthonormalBasis (Fin 3) ℝ R3) (k τ : ℝ) (z : R3) :
    basisCgoWave T k τ z =
      ∏ j : Fin 3, Complex.exp (-(basisCgoCoef T k τ j) * (z j : ℂ)) := by
  unfold basisCgoWave cgoPlaneWaveND evalRND basisCgoVec basisCgoCoef
  rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [real_inner_smul_left, real_inner_smul_left, inner_R3, inner_R3]
  push_cast
  linear_combination ((τ : ℂ) * ((T 1 0 : ℂ) * (z 0 : ℂ) + (T 1 1 : ℂ) * (z 1 : ℂ) +
    (T 1 2 : ℂ) * (z 2 : ℂ))) * Complex.I_sq

/-- Separable exponential octant integral `∫ ∏ⱼ exp(-cⱼ zⱼ) = ∏ⱼ 1 / cⱼ` for `Re cⱼ > 0`. -/
theorem integral_octant3D_cexp_prod (c : Fin 3 → ℂ) (hc : ∀ j, 0 < (c j).re) :
    ∫ z in octant3D, ∏ j : Fin 3, Complex.exp (-(c j) * (z j : ℂ)) = ∏ j : Fin 3, 1 / c j := by
  rw [integral_octant3D_prod (fun j t => Complex.exp (-(c j) * (t : ℂ)))]
  exact Finset.prod_congr rfl fun j _ => integral_Ioi_cexp_neg_mul (hc j)

/-- **Exact octant integral** of the basis CGO wave. -/
theorem integral_octant3D_basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hμ : ∀ j, 0 < T 1 j) :
    ∫ z in octant3D, basisCgoWave T k τ z = ∏ j : Fin 3, 1 / basisCgoCoef T k τ j :=
  (setIntegral_congr_fun measurableSet_octant3D fun z _ => basisCgoWave_eq_prod T k τ z).trans
    (integral_octant3D_cexp_prod _ fun j => by
      rw [basisCgoCoef_re]; exact mul_pos hτ (hμ j))

theorem integrableOn_octant3D_basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hμ : ∀ j, 0 < T 1 j) :
    IntegrableOn (basisCgoWave T k τ) octant3D volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_octant3D_basisCgoWave T k hτ hμ]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => one_div_ne_zero fun h => ?_
  have hre := basisCgoCoef_re T k τ j
  rw [h, Complex.zero_re] at hre
  exact (mul_pos hτ (hμ j)).ne hre

/-- **Octant integral lower bound** `1 / (3 τ³) ≤ ‖∫_{octant3D} basisCgoWave T k τ‖`. -/
theorem norm_integral_octant3D_basisCgoWave_ge (T : OrthonormalBasis (Fin 3) ℝ R3) {k τ : ℝ}
    (hτ : 0 < τ) (hkτ : |k| ≤ τ) (hμ : ∀ j, 0 < T 1 j) :
    1 / (3 * τ ^ 3) ≤ ‖∫ z in octant3D, basisCgoWave T k τ z‖ := by
  rw [integral_octant3D_basisCgoWave T k hτ hμ, Fin.prod_univ_three, norm_mul, norm_mul,
    norm_div, norm_div, norm_div, norm_one, one_div_mul_one_div, one_div_mul_one_div]
  have hcn : ∀ j, ‖basisCgoCoef T k τ j‖ ^ 2 =
      (τ * T 1 j) ^ 2 + (Real.sqrt (τ ^ 2 + k ^ 2) * T 0 j) ^ 2 := fun j => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [basisCgoCoef, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hα : Real.sqrt (τ ^ 2 + k ^ 2) ^ 2 = τ ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hk2 : k ^ 2 ≤ τ ^ 2 := by
    have := mul_le_mul hkτ hkτ (abs_nonneg k) hτ.le
    nlinarith [sq_abs k]
  have hN : ∀ j, ‖basisCgoCoef T k τ j‖ ^ 2 ≤ τ ^ 2 * (T 1 j ^ 2 + 2 * T 0 j ^ 2) :=
    fun j => by
      rw [hcn j, mul_pow, mul_pow, hα]
      nlinarith [mul_le_mul_of_nonneg_right hk2 (sq_nonneg (T 0 j))]
  have hT0 : T 0 0 ^ 2 + T 0 1 ^ 2 + T 0 2 ^ 2 = 1 := by
    rw [← norm_sq_R3, T.orthonormal.1 0, one_pow]
  have hT1 : T 1 0 ^ 2 + T 1 1 ^ 2 + T 1 2 ^ 2 = 1 := by
    rw [← norm_sq_R3, T.orthonormal.1 1, one_pow]
  have hN0 := hN 0
  have hN1 := hN 1
  have hN2 := hN 2
  obtain ⟨Y0, hY0⟩ : ∃ y, y = T 1 0 ^ 2 + 2 * T 0 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ y, y = T 1 1 ^ 2 + 2 * T 0 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ y, y = T 1 2 ^ 2 + 2 * T 0 2 ^ 2 := ⟨_, rfl⟩
  rw [← hY0] at hN0
  rw [← hY1] at hN1
  rw [← hY2] at hN2
  have hsum : Y0 + Y1 + Y2 = 3 := by rw [hY0, hY1, hY2]; linarith
  have hY0n : 0 ≤ Y0 := by rw [hY0]; positivity
  have hY1n : 0 ≤ Y1 := by rw [hY1]; positivity
  have hY2n : 0 ≤ Y2 := by rw [hY2]; positivity
  have h01 : Y0 * Y1 ≤ 9 / 4 := by
    nlinarith [sq_nonneg (Y0 - Y1), mul_nonneg (show (0 : ℝ) ≤ 3 - Y0 - Y1 by linarith)
      (show (0 : ℝ) ≤ 3 + Y0 + Y1 by linarith)]
  have hY : Y0 * Y1 * Y2 ≤ 9 := by
    have := mul_le_mul h01 (show Y2 ≤ 3 by linarith) hY2n (by norm_num)
    linarith
  have hcpos : ∀ j, 0 < ‖basisCgoCoef T k τ j‖ := fun j => by
    have h := hcn j
    have : 0 < (τ * T 1 j) ^ 2 := pow_pos (mul_pos hτ (hμ j)) 2
    nlinarith [norm_nonneg (basisCgoCoef T k τ j),
      sq_nonneg (Real.sqrt (τ ^ 2 + k ^ 2) * T 0 j)]
  obtain ⟨N, hNdef⟩ : ∃ x, x = ‖basisCgoCoef T k τ 0‖ * ‖basisCgoCoef T k τ 1‖ *
      ‖basisCgoCoef T k τ 2‖ := ⟨_, rfl⟩
  rw [← hNdef]
  have hNsq : N ^ 2 ≤ (3 * τ ^ 3) ^ 2 := by
    have hprod := mul_le_mul (mul_le_mul hN0 hN1 (sq_nonneg _)
      (mul_nonneg (sq_nonneg τ) hY0n)) hN2 (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg τ) hY0n) (mul_nonneg (sq_nonneg τ) hY1n))
    have hY' := mul_le_mul_of_nonneg_left hY (pow_nonneg hτ.le 6)
    rw [hNdef]; nlinarith [hprod, hY']
  have hNpos : 0 < N := by rw [hNdef]; exact mul_pos (mul_pos (hcpos 0) (hcpos 1)) (hcpos 2)
  have hNle : N ≤ 3 * τ ^ 3 := by nlinarith [hNsq, hNpos, pow_pos hτ 3]
  exact one_div_le_one_div_of_le hNpos hNle

/-- Real exponential octant integral `∫ exp(-s ⟪μ, z⟫) = 1 / (s³ μ₀ μ₁ μ₂)`. -/
theorem integral_octant3D_exp_neg_inner {μ : R3} (hμ : ∀ j, 0 < μ j) {s : ℝ} (hs : 0 < s) :
    ∫ z in octant3D, Real.exp (-(s * ⟪μ, z⟫)) = 1 / (s ^ 3 * (μ 0 * μ 1 * μ 2)) := by
  have hc : ∀ z : R3, ((Real.exp (-(s * ⟪μ, z⟫)) : ℝ) : ℂ) =
      ∏ j : Fin 3, Complex.exp (-((s * μ j : ℝ) : ℂ) * (z j : ℂ)) := fun z => by
    rw [Complex.ofReal_exp, Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add, inner_R3]
    congr 1
    push_cast
    ring
  have h := integral_octant3D_cexp_prod (fun j => ((s * μ j : ℝ) : ℂ)) fun j => by
    rw [Complex.ofReal_re]; exact mul_pos hs (hμ j)
  have h2 : (∫ z in octant3D, ((Real.exp (-(s * ⟪μ, z⟫)) : ℝ) : ℂ)) =
      ((1 / (s ^ 3 * (μ 0 * μ 1 * μ 2)) : ℝ) : ℂ) := by
    rw [(setIntegral_congr_fun measurableSet_octant3D fun z _ => hc z).trans h,
      Fin.prod_univ_three]
    push_cast
    ring
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

theorem integral_octant3D_norm_basisCgoWave (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hμ : ∀ j, 0 < T 1 j) :
    ∫ z in octant3D, ‖basisCgoWave T k τ z‖ = 1 / (τ ^ 3 * (T 1 0 * T 1 1 * T 1 2)) := by
  simp_rw [norm_basisCgoWave]
  exact integral_octant3D_exp_neg_inner hμ hτ

/-- Linear-weight domination `‖z‖ |w_τ(z)| ≤ (2 / (τ m)) |w_{τ/2}(z)|` on the octant. -/
theorem norm_mul_norm_basisCgoWave_le (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {τ m : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hμm : ∀ j, m ≤ T 1 j) {z : R3} (hz : z ∈ octant3D) :
    ‖z‖ * ‖basisCgoWave T k τ z‖ ≤ 2 / (τ * m) * ‖basisCgoWave T k (τ / 2) z‖ := by
  rw [norm_basisCgoWave, norm_basisCgoWave]
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪T 1, z⟫ := ⟨_, rfl⟩
  rw [← hA]
  have hz' : ∀ j, 0 < z j := hz
  have hsum : ‖z‖ ≤ z 0 + z 1 + z 2 := by
    have h2 := norm_sq_R3 z
    nlinarith [norm_nonneg z, hz' 0, hz' 1, hz' 2, mul_pos (hz' 0) (hz' 1),
      mul_pos (hz' 0) (hz' 2), mul_pos (hz' 1) (hz' 2)]
  have hmA : m * ‖z‖ ≤ A := by
    rw [hA, inner_R3]
    nlinarith [mul_le_mul_of_nonneg_right (hμm 0) (hz' 0).le,
      mul_le_mul_of_nonneg_right (hμm 1) (hz' 1).le,
      mul_le_mul_of_nonneg_right (hμm 2) (hz' 2).le, mul_le_mul_of_nonneg_left hsum hm.le]
  have hexp := Real.add_one_le_exp (τ / 2 * A)
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-(τ / 2 * A)) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hE : Real.exp (-(τ * A)) = E * E := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have hE1 : Real.exp (τ / 2 * A) * E = 1 := by
    rw [hEdef, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hAE : A * E ≤ 2 / τ := by
    rw [le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_right hexp hEpos.le]
  rw [hE, ← hEdef]
  calc ‖z‖ * (E * E) ≤ A / m * (E * E) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mpr (by linarith)) (by positivity)
    _ = A * E * E / m := by ring
    _ ≤ 2 / τ * E / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAE hEpos.le) hm.le
    _ = 2 / (τ * m) * E := by ring

/-- Volume of any subset of `closedBall 0 R` is at most `8 R³`. -/
theorem volume_real_le_of_subset_closedBall {S : Set R3} {R : ℝ} (hR : 0 < R)
    (hsub : S ⊆ closedBall (0 : R3) R) : volume.real S ≤ 8 * R ^ 3 := by
  let big : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Icc (-R) R
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hsub' : S ⊆ (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big := fun x hx => by
    refine ⟨x.ofLp, fun j _ => ?_, rfl⟩
    have hb : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
    exact abs_le.mp (calc |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x j
      _ ≤ R := hb)
  have hvol_big : volume big = ENNReal.ofReal (8 * R ^ 3) := by
    rw [show big = Set.univ.pi fun _ : Fin 3 => Set.Icc (-R) R from rfl, volume_pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_three, sub_neg_eq_add]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; ring
  have hmeas_im : MeasurableSet ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) := by
    have : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' big := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  have hpre_im : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹'
      ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) = big := by
    ext c; simp
  have hle : volume S ≤ ENNReal.ofReal (8 * R ^ 3) := by
    calc volume S
        ≤ volume ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) := measure_mono hsub'
      _ = volume big := by rw [← hmp.measure_preimage hmeas_im.nullMeasurableSet, hpre_im]
      _ = ENNReal.ofReal (8 * R ^ 3) := hvol_big
  rw [Measure.real]
  calc (volume S).toReal
      ≤ (ENNReal.ofReal (8 * R ^ 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 8 * R ^ 3 := ENNReal.toReal_ofReal (by positivity)

/-- **Tilted two-set CGO lower bound:** `c₀ / (6 τ³) ≤ ‖∫_{E₁} f₁ w - ∫_{E₂} f₂ w‖`. -/
theorem norm_integral_tilt_diff_ge {E₁ E₂ : Set R3} {R s m p δ k τ c₀ L_lip M₁ M₂ : ℝ}
    {q₀ : ℂ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} {T : OrthonormalBasis (Fin 3) ℝ R3}
    {f₁ f₂ : R3 → ℂ}
    (hR : 0 < R) (hs : 0 < s) (hm : 0 < m) (hp : 0 < p) (hδ : 0 < δ) (hτ : 0 < τ)
    (hkτ : |k| ≤ τ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hμm : ∀ j, m ≤ T 1 j) (hμp : p ≤ T 1 0 * T 1 1 * T 1 2)
    (hE1m : MeasurableSet E₁) (hE2R : E₂ ⊆ closedBall (0 : R3) R)
    (hE1O : E₁ ⊆ shiftedOctant3D x₀ U) (hE1C : shiftedCornerCube x₀ U δ ⊆ E₁)
    (hE2S : ∀ y ∈ E₂, s ≤ ⟪T 1, U.symm (y - x₀)⟫)
    (hm1 : AEStronglyMeasurable f₁ volume)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U δ, ‖f₁ x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hb1 : ∀ x ∈ E₁, ‖f₁ x‖ ≤ M₁) (hb2 : ∀ x ∈ E₂, ‖f₂ x‖ ≤ M₂)
    (hτA : 192 * (L_lip + (M₁ + c₀) / δ) ≤ c₀ * (m * p) * τ)
    (hτB : 1440 * M₂ * (8 * R ^ 3) ≤ c₀ * τ ^ 2 * s ^ 5) :
    c₀ / (6 * τ ^ 3) ≤
      ‖(∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x) -
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ := by
  have hμpos : ∀ j, 0 < T 1 j := fun j => lt_of_lt_of_le hm (hμm j)
  let e : R3 → R3 := fun y => x₀ + U y
  have hmp_aff : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x₀).comp U.measurePreserving
  have hhe : MeasurableEmbedding e :=
    (MeasurableEquiv.addLeft x₀).measurableEmbedding.comp U.toHomeomorph.measurableEmbedding
  set w : R3 → ℂ := basisCgoWave T k τ
  set g₁ : R3 → ℂ := (octant3D).indicator (fun y => E₁.indicator f₁ (e y))
  have hI1 : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
      ∫ y in octant3D, g₁ y * w y := by
    have hso : MeasurableSet (shiftedOctant3D x₀ U) :=
      measurableSet_octant3D.preimage
        (U.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
    have h2 : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
        ∫ x in shiftedOctant3D x₀ U, E₁.indicator f₁ x * shiftedBasisCgoWave x₀ U T k τ x := by
      have ha : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
          ∫ x in E₁, E₁.indicator f₁ x * shiftedBasisCgoWave x₀ U T k τ x :=
        setIntegral_congr_fun hE1m fun x hx => by rw [Set.indicator_of_mem hx]
      rw [ha]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hso.nullMeasurableSet hE1O
        (ae_of_all _ fun x hx => by rw [Set.indicator_of_notMem hx.2, zero_mul])).symm
    have hmp_rest : MeasurePreserving e (volume.restrict octant3D)
        (volume.restrict (shiftedOctant3D x₀ U)) := by
      have := hmp_aff.restrict_preimage hso
      rwa [show e ⁻¹' shiftedOctant3D x₀ U = octant3D by
        ext y; simp [e, shiftedOctant3D]] at this
    rw [h2, ← hmp_rest.integral_comp hhe]
    refine setIntegral_congr_fun measurableSet_octant3D fun y hy => ?_
    simp [g₁, w, e, shiftedBasisCgoWave, Set.indicator_of_mem hy]
  have hmeas_g1 : AEStronglyMeasurable g₁ volume :=
    ((hm1.indicator hE1m).comp_quasiMeasurePreserving
      hmp_aff.quasiMeasurePreserving).indicator measurableSet_octant3D
  have hw_int : IntegrableOn w octant3D volume := integrableOn_octant3D_basisCgoWave T k hτ hμpos
  have hw_meas : AEStronglyMeasurable w (volume.restrict octant3D) :=
    (continuous_basisCgoWave T k τ).aestronglyMeasurable.restrict
  have hnw_int : IntegrableOn (fun y => ‖w y‖) octant3D volume := hw_int.norm
  have hq0w_int := hw_int.const_mul q₀
  have hg1_bd : ∀ y ∈ octant3D, ‖g₁ y‖ ≤ M₁ := fun y hy => by
    simp only [g₁, Set.indicator_of_mem hy]
    by_cases hmem : e y ∈ E₁
    · rw [Set.indicator_of_mem hmem]; exact hb1 (e y) hmem
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hM₁
  have hg1w_int : IntegrableOn (fun y => g₁ y * w y) octant3D volume := by
    refine (hnw_int.const_mul M₁).mono' (hmeas_g1.restrict.mul hw_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg1_bd y hy) (norm_nonneg _)
  have hdiff_int : IntegrableOn (fun y => (g₁ y - q₀) * w y) octant3D volume := by
    have : (fun y => (g₁ y - q₀) * w y) = fun y => g₁ y * w y - q₀ * w y := by ext y; ring
    rw [this]; exact hg1w_int.sub hq0w_int
  have hsplit : ∫ y in octant3D, g₁ y * w y =
      (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
    calc ∫ y in octant3D, g₁ y * w y
        = ∫ y in octant3D, (q₀ * w y + (g₁ y - q₀) * w y) :=
          setIntegral_congr_fun measurableSet_octant3D fun y _ => by ring
      _ = (∫ y in octant3D, q₀ * w y) + ∫ y in octant3D, (g₁ y - q₀) * w y :=
          integral_add hq0w_int hdiff_int
      _ = (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
          rw [integral_const_mul]
  have hdn : IntegrableOn (fun y => ‖(g₁ y - q₀) * w y‖) octant3D volume := hdiff_int.norm
  have herr_split : ∫ y in octant3D, ‖(g₁ y - q₀) * w y‖ =
      (∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖) +
        ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ := by
    have hu := setIntegral_union (μ := volume) (f := fun y => ‖(g₁ y - q₀) * w y‖)
      disjoint_sdiff_self_right (measurableSet_octant3D.diff (measurableSet_cornerCube δ))
      (hdn.mono_set (cornerCube_subset_octant3D δ)) (hdn.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_cancel (cornerCube_subset_octant3D δ)] at hu
  have hhalf_int : IntegrableOn (fun y => ‖basisCgoWave T k (τ / 2) y‖) octant3D volume :=
    (integrableOn_octant3D_basisCgoWave T k (half_pos hτ) hμpos).norm
  have hlin_int : IntegrableOn (fun y => ‖y‖ * ‖w y‖) octant3D volume := by
    refine (hhalf_int.const_mul (2 / (τ * m))).mono'
      ((continuous_norm.mul (continuous_basisCgoWave T k τ).norm).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_mul_norm_basisCgoWave_le T k hτ hm hμm hy
  have hJ : ∫ y in octant3D, ‖y‖ * ‖w y‖ ≤ 16 / (τ ^ 4 * (m * p)) := by
    calc ∫ y in octant3D, ‖y‖ * ‖w y‖
        ≤ ∫ y in octant3D, 2 / (τ * m) * ‖basisCgoWave T k (τ / 2) y‖ :=
          setIntegral_mono_on hlin_int (hhalf_int.const_mul _) measurableSet_octant3D
            fun y hy => norm_mul_norm_basisCgoWave_le T k hτ hm hμm hy
      _ = 2 / (τ * m) * (1 / ((τ / 2) ^ 3 * (T 1 0 * T 1 1 * T 1 2))) := by
          rw [integral_const_mul, integral_octant3D_norm_basisCgoWave T k (half_pos hτ) hμpos]
      _ = 16 / (τ ^ 4 * (m * (T 1 0 * T 1 1 * T 1 2))) := by ring
      _ ≤ 16 / (τ ^ 4 * (m * p)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμp hm.le) (by positivity)
  have hcube_err : ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤
      L_lip * (16 / (τ ^ 4 * (m * p))) :=
    calc ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in cornerCube δ, L_lip * (‖y‖ * ‖w y‖) := by
          refine setIntegral_mono_on (hdn.mono_set (cornerCube_subset_octant3D δ))
            ((hlin_int.mono_set (cornerCube_subset_octant3D δ)).const_mul L_lip)
            (measurableSet_cornerCube δ) fun y hy => ?_
          have he_c : e y ∈ shiftedCornerCube x₀ U δ := by simp [e, shiftedCornerCube, hy]
          have hg_eq : g₁ y = f₁ (e y) := by
            simp [g₁, Set.indicator_of_mem (cornerCube_subset_octant3D δ hy),
              Set.indicator_of_mem (hE1C he_c)]
          rw [hg_eq, norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (by simpa [e, U.norm_map] using hlip (e y) he_c) (norm_nonneg _)
      _ = L_lip * ∫ y in cornerCube δ, ‖y‖ * ‖w y‖ := integral_const_mul _ _
      _ ≤ L_lip * ∫ y in octant3D, ‖y‖ * ‖w y‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hlin_int
              (ae_of_all _ fun y => mul_nonneg (norm_nonneg y) (norm_nonneg _))
              (Eventually.of_forall (cornerCube_subset_octant3D δ))) hLl
      _ ≤ L_lip * (16 / (τ ^ 4 * (m * p))) := mul_le_mul_of_nonneg_left hJ hLl
  have htail_pt : ∀ y ∈ octant3D \ cornerCube δ, ‖w y‖ ≤ δ⁻¹ * (‖y‖ * ‖w y‖) := by
    rintro y ⟨hy1, hy2⟩
    have hδy : δ ≤ ‖y‖ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hy2 fun j => ⟨hy1 j, lt_of_le_of_lt ((le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j))) hlt⟩
    calc ‖w y‖ = δ⁻¹ * (δ * ‖w y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
      _ ≤ δ⁻¹ * (‖y‖ * ‖w y‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hδy (norm_nonneg _)) (inv_nonneg.mpr hδ.le)
  have hmeas_tail : MeasurableSet (octant3D \ cornerCube δ) :=
    measurableSet_octant3D.diff (measurableSet_cornerCube δ)
  have htail_err : ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤
      (M₁ + ‖q₀‖) * (δ⁻¹ * (16 / (τ ^ 4 * (m * p)))) :=
    calc ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in octant3D \ cornerCube δ, (M₁ + ‖q₀‖) * ‖w y‖ := by
          refine setIntegral_mono_on (hdn.mono_set Set.sdiff_subset)
            ((hnw_int.mono_set Set.sdiff_subset).const_mul (M₁ + ‖q₀‖)) hmeas_tail
            fun y hy => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [norm_sub_le (g₁ y) q₀, hg1_bd y hy.1]
      _ = (M₁ + ‖q₀‖) * ∫ y in octant3D \ cornerCube δ, ‖w y‖ := integral_const_mul _ _
      _ ≤ (M₁ + ‖q₀‖) * (δ⁻¹ * (16 / (τ ^ 4 * (m * p)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∫ y in octant3D \ cornerCube δ, ‖w y‖
              ≤ ∫ y in octant3D \ cornerCube δ, δ⁻¹ * (‖y‖ * ‖w y‖) :=
                setIntegral_mono_on (hnw_int.mono_set Set.sdiff_subset)
                  ((hlin_int.mono_set Set.sdiff_subset).const_mul _) hmeas_tail htail_pt
            _ = δ⁻¹ * ∫ y in octant3D \ cornerCube δ, ‖y‖ * ‖w y‖ := integral_const_mul _ _
            _ ≤ δ⁻¹ * ∫ y in octant3D, ‖y‖ * ‖w y‖ :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_set hlin_int
                  (ae_of_all _ fun y => mul_nonneg (norm_nonneg y) (norm_nonneg _))
                  (Eventually.of_forall Set.sdiff_subset)) (inv_nonneg.mpr hδ.le)
            _ ≤ δ⁻¹ * (16 / (τ ^ 4 * (m * p))) :=
                mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hδ.le)
  have hvolE2 : volume.real E₂ ≤ 8 * R ^ 3 := volume_real_le_of_subset_closedBall hR hE2R
  have hfin2 : volume E₂ < ⊤ := (measure_mono hE2R).trans_lt measure_closedBall_lt_top
  have hdecay : Real.exp (-(τ * s)) ≤ 120 / (τ * s) ^ 5 := by
    have hy5 : 0 < (τ * s) ^ 5 / 120 := by positivity
    calc Real.exp (-(τ * s)) = (Real.exp (τ * s))⁻¹ := Real.exp_neg _
      _ ≤ ((τ * s) ^ 5 / 120)⁻¹ := inv_anti₀ hy5 (pow_five_div_120_le_exp (by positivity))
      _ = 120 / (τ * s) ^ 5 := inv_div _ _
  have hI2_le : ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤
      M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) := by
    have hpt : ∀ x ∈ E₂,
        ‖f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤ M₂ * (120 / (τ * s) ^ 5) := by
      intro x hx
      rw [norm_mul, shiftedBasisCgoWave, norm_basisCgoWave]
      refine mul_le_mul (hb2 x hx) ((Real.exp_le_exp.mpr ?_).trans hdecay) (by positivity) hM₂
      have := mul_le_mul_of_nonneg_left (hE2S x hx) hτ.le
      linarith
    exact (norm_setIntegral_le_of_norm_le_const hfin2 hpt).trans
      (mul_le_mul_of_nonneg_left hvolE2 (by positivity))
  have hA : L_lip * (16 / (τ ^ 4 * (m * p))) + (M₁ + ‖q₀‖) * (δ⁻¹ * (16 / (τ ^ 4 * (m * p)))) ≤
      ‖q₀‖ / (12 * τ ^ 3) := by
    have h1 : 192 * (L_lip + (M₁ + c₀) / δ) =
        192 * L_lip + 192 * M₁ * δ⁻¹ + 192 * c₀ * δ⁻¹ := by ring
    have hX : 0 ≤ m * p * τ - 192 * δ⁻¹ := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [mul_pos hc₀ (show 0 < 192 * δ⁻¹ - m * p * τ by linarith),
        mul_nonneg hM₁ (inv_nonneg.mpr hδ.le)]
    have hkey : 192 * (L_lip + M₁ * δ⁻¹ + ‖q₀‖ * δ⁻¹) ≤ ‖q₀‖ * (m * p * τ) := by
      nlinarith [mul_le_mul_of_nonneg_right hq₀ hX]
    rw [show L_lip * (16 / (τ ^ 4 * (m * p))) + (M₁ + ‖q₀‖) * (δ⁻¹ * (16 / (τ ^ 4 * (m * p)))) =
        16 * (L_lip + M₁ * δ⁻¹ + ‖q₀‖ * δ⁻¹) / (τ ^ 4 * (m * p)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hkey (pow_pos hτ 3).le]
  have hB : M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) ≤ ‖q₀‖ / (12 * τ ^ 3) := by
    rw [show M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) =
        120 * M₂ * (8 * R ^ 3) / (τ ^ 5 * s ^ 5) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hτB (pow_pos hτ 3).le,
      mul_le_mul_of_nonneg_right hq₀ (by positivity : (0 : ℝ) ≤ τ ^ 5 * s ^ 5)]
  have herr_tot : ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
      ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤ ‖q₀‖ / (6 * τ ^ 3) := by
    have h1 := norm_integral_le_integral_norm (fun y => (g₁ y - q₀) * w y)
      (μ := volume.restrict octant3D)
    have h6 : ‖q₀‖ / (12 * τ ^ 3) + ‖q₀‖ / (12 * τ ^ 3) = ‖q₀‖ / (6 * τ ^ 3) := by ring
    linarith
  have hmain_ge : ‖q₀‖ / (3 * τ ^ 3) ≤ ‖q₀ * ∫ y in octant3D, w y‖ := by
    rw [norm_mul]
    calc ‖q₀‖ / (3 * τ ^ 3) = ‖q₀‖ * (1 / (3 * τ ^ 3)) := by ring
      _ ≤ ‖q₀‖ * ‖∫ y in octant3D, w y‖ := mul_le_mul_of_nonneg_left
          (norm_integral_octant3D_basisCgoWave_ge T hτ hkτ hμpos) (norm_nonneg q₀)
  have hrev1 := norm_sub_norm_le (q₀ * ∫ y in octant3D, w y)
    (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
      ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x)
  have htri : ‖-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤
      ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
        ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ := by
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  rw [show (q₀ * ∫ y in octant3D, w y) -
      (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x) =
      ((q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y) -
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x by ring] at hrev1
  rw [hI1, hsplit]
  have hq_lo : c₀ / (6 * τ ^ 3) ≤ ‖q₀‖ / (6 * τ ^ 3) :=
    div_le_div_of_nonneg_right hq₀ (by positivity)
  have hhalf : ‖q₀‖ / (3 * τ ^ 3) - ‖q₀‖ / (6 * τ ^ 3) = ‖q₀‖ / (6 * τ ^ 3) := by ring
  linarith

end TiltedDecay


/-! ## Section 4: Explicit `1/6` single-log Hausdorff stability, uniqueness and LS instantiation -/

section RotCuboidStability

/-- Sharp `d⁻³` decay-rate constant for the `1/6` single-log rotated-cuboid stability theorem. -/
def rotCuboidKTau (k R h_min c₀ L_lip M₁ M₂ : ℝ) : ℝ :=
  let α := min 1 (h_min / (2 * R))
  max (max 1 (max 1 k * (2 * R) ^ 3))
    (max (4718592 * R ^ 3 * L_lip / c₀)
      (max (Real.sqrt (905969664 * R ^ 4 * (M₁ + c₀) / (c₀ * α ^ 2)))
        (Real.sqrt (754974720 * R ^ 4 * M₂ / c₀))))

/-- Explicit exponent constant `1 + 2 √3 R + 3 k R (1 + 2 / k)²` (reused from AH22b). -/
def rotCuboidKExp (k R : ℝ) : ℝ := shapeStabKExpSharp k R

/-- Explicit noise-scale constant `c₀² / (103680 π² C_PW)` (reused from AH22b). -/
def rotCuboidCMin (c₀ C_PW : ℝ) : ℝ := c₀ ^ 2 / (414720 * Real.pi ^ 2 * C_PW)

private theorem sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h
  linarith [ht]

private theorem pow_six_div_720_le_exp {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ 6 / 720 ≤ Real.exp τ := by
  have h := Real.sum_le_exp_of_nonneg hτ 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h
  have hpos : 0 ≤ 1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6 + τ ^ 4 / 24 + τ ^ 5 / 120 := by positivity
  norm_num at h
  linarith only [h, hpos]

private theorem integral_octant3D_coord_ge_norm_basisCgoWave_le
    (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {τ m δ : ℝ} (hτ : 0 < τ) (hm : 0 < m)
    (hδ : 0 < δ) (hμm : ∀ j, m ≤ T 1 j) (j₀ : Fin 3) :
    ∫ y in {y : R3 | (∀ j, 0 < y j) ∧ δ ≤ y j₀}, ‖basisCgoWave T k τ y‖ ≤
      (2 / (τ * m * δ / 2) ^ 2) * (8 / (τ ^ 3 * (T 1 0 * T 1 1 * T 1 2))) := by
  have hμpos : ∀ j, 0 < T 1 j := fun j => lt_of_lt_of_le hm (hμm j)
  set S : Set R3 := {y : R3 | (∀ j, 0 < y j) ∧ δ ≤ y j₀}
  have hSm : MeasurableSet S :=
    measurableSet_octant3D.inter
      (isClosed_le continuous_const (EuclideanSpace.proj j₀).continuous).measurableSet
  have hSsub : S ⊆ octant3D := fun _ hy => hy.1
  have hwt : IntegrableOn (fun y => ‖basisCgoWave T k τ y‖) octant3D volume :=
    (integrableOn_octant3D_basisCgoWave T k hτ hμpos).norm
  have hwh : IntegrableOn (fun y => ‖basisCgoWave T k (τ / 2) y‖) octant3D volume :=
    (integrableOn_octant3D_basisCgoWave T k (half_pos hτ) hμpos).norm
  have hdec : Real.exp (-(τ * m * δ / 2)) ≤ 2 / (τ * m * δ / 2) ^ 2 := by
    have hp : 0 < (τ * m * δ / 2) ^ 2 / 2 := by positivity
    calc Real.exp (-(τ * m * δ / 2))
        = (Real.exp (τ * m * δ / 2))⁻¹ := Real.exp_neg _
      _ ≤ ((τ * m * δ / 2) ^ 2 / 2)⁻¹ := inv_anti₀ hp (sq_div_two_le_exp (by positivity))
      _ = 2 / (τ * m * δ / 2) ^ 2 := inv_div _ _
  have hpt : ∀ y ∈ S,
      ‖basisCgoWave T k τ y‖ ≤ Real.exp (-(τ * m * δ / 2)) * ‖basisCgoWave T k (τ / 2) y‖ := by
    intro y hy
    rw [norm_basisCgoWave, norm_basisCgoWave, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum : m * δ ≤ ⟪T 1, y⟫ := by
      rw [inner_R3]
      have h0 : 0 ≤ T 1 0 * y 0 := mul_nonneg (hμpos 0).le (hy.1 0).le
      have h1 : 0 ≤ T 1 1 * y 1 := mul_nonneg (hμpos 1).le (hy.1 1).le
      have h2 : 0 ≤ T 1 2 * y 2 := mul_nonneg (hμpos 2).le (hy.1 2).le
      have hj : m * δ ≤ T 1 j₀ * y j₀ := mul_le_mul (hμm j₀) hy.2 hδ.le (hμpos j₀).le
      fin_cases j₀
      · change m * δ ≤ T 1 0 * y 0 at hj; linarith
      · change m * δ ≤ T 1 1 * y 1 at hj; linarith
      · change m * δ ≤ T 1 2 * y 2 at hj; linarith
    have hm' := mul_le_mul_of_nonneg_left hsum (half_pos hτ).le
    linarith
  calc ∫ y in S, ‖basisCgoWave T k τ y‖
      ≤ ∫ y in S, Real.exp (-(τ * m * δ / 2)) * ‖basisCgoWave T k (τ / 2) y‖ :=
        setIntegral_mono_on (hwt.mono_set hSsub) ((hwh.mono_set hSsub).const_mul _) hSm hpt
    _ = Real.exp (-(τ * m * δ / 2)) * ∫ y in S, ‖basisCgoWave T k (τ / 2) y‖ :=
        integral_const_mul _ _
    _ ≤ Real.exp (-(τ * m * δ / 2)) * ∫ y in octant3D, ‖basisCgoWave T k (τ / 2) y‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hwh (ae_of_all _ fun _ => norm_nonneg _)
            (Eventually.of_forall hSsub)) (Real.exp_pos _).le
    _ = Real.exp (-(τ * m * δ / 2)) * (8 / (τ ^ 3 * (T 1 0 * T 1 1 * T 1 2))) := by
        rw [integral_octant3D_norm_basisCgoWave T k (half_pos hτ) hμpos]; ring
    _ ≤ (2 / (τ * m * δ / 2) ^ 2) * (8 / (τ ^ 3 * (T 1 0 * T 1 1 * T 1 2))) :=
        mul_le_mul_of_nonneg_right hdec
          (div_nonneg (by norm_num) (mul_nonneg (pow_nonneg hτ.le 3)
            (mul_nonneg (mul_nonneg (hμpos 0).le (hμpos 1).le) (hμpos 2).le)))

private theorem integral_octant3D_sdiff_cornerCube_norm_le
    (T : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {τ m p δ : ℝ} (hτ : 0 < τ) (hm : 0 < m)
    (hp : 0 < p) (hδ : 0 < δ) (hμm : ∀ j, m ≤ T 1 j) (hμp : p ≤ T 1 0 * T 1 1 * T 1 2) :
    ∫ y in octant3D \ cornerCube δ, ‖basisCgoWave T k τ y‖ ≤
      192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) := by
  have hμpos : ∀ j, 0 < T 1 j := fun j => lt_of_lt_of_le hm (hμm j)
  have hnw_int : IntegrableOn (fun y => ‖basisCgoWave T k τ y‖) octant3D volume :=
    (integrableOn_octant3D_basisCgoWave T k hτ hμpos).norm
  let S : Fin 3 → Set R3 := fun j => {y : R3 | (∀ i, 0 < y i) ∧ δ ≤ y j}
  have hSsub : ∀ j, S j ⊆ octant3D := fun _ _ hy => hy.1
  have htail_sub : octant3D \ cornerCube δ ⊆ S 0 ∪ (S 1 ∪ S 2) := by
    rintro y ⟨hy1, hy2⟩
    by_contra hnone
    simp only [Set.mem_union, not_or] at hnone
    apply hy2
    intro j
    refine ⟨hy1 j, ?_⟩
    fin_cases j
    · by_contra hle; exact hnone.1 ⟨hy1, not_lt.mp hle⟩
    · by_contra hle; exact hnone.2.1 ⟨hy1, not_lt.mp hle⟩
    · by_contra hle; exact hnone.2.2 ⟨hy1, not_lt.mp hle⟩
  have hbd_j : ∀ j : Fin 3, ∫ y in S j, ‖basisCgoWave T k τ y‖ ≤
      64 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) := fun j => by
    have h1 := integral_octant3D_coord_ge_norm_basisCgoWave_le T k hτ hm hδ hμm j
    calc ∫ y in S j, ‖basisCgoWave T k τ y‖
        ≤ (2 / (τ * m * δ / 2) ^ 2) * (8 / (τ ^ 3 * (T 1 0 * T 1 1 * T 1 2))) := h1
      _ = 64 / (τ ^ 2 * m ^ 2 * δ ^ 2 * (T 1 0 * T 1 1 * T 1 2) * τ ^ 3) := by ring
      _ ≤ 64 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have := mul_le_mul_of_nonneg_left hμp (by positivity : 0 ≤ τ ^ 2 * m ^ 2 * δ ^ 2)
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hSm_j : ∀ j : Fin 3, MeasurableSet (S j) := fun j =>
    measurableSet_octant3D.inter
      ((isClosed_le continuous_const (EuclideanSpace.proj j).continuous).measurableSet)
  calc ∫ y in octant3D \ cornerCube δ, ‖basisCgoWave T k τ y‖
      ≤ ∫ y in S 0 ∪ (S 1 ∪ S 2), ‖basisCgoWave T k τ y‖ :=
        setIntegral_mono_set (hnw_int.mono_set (by
          rintro y (hy | hy | hy) <;> exact hy.1))
          (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall htail_sub)
    _ ≤ (∫ y in S 0, ‖basisCgoWave T k τ y‖) + ∫ y in S 1 ∪ S 2, ‖basisCgoWave T k τ y‖ := by
        have h := setIntegral_union (μ := volume) (f := fun y => ‖basisCgoWave T k τ y‖)
          (disjoint_sdiff_self_right (x := S 0) (y := S 1 ∪ S 2))
          (((hSm_j 1).union (hSm_j 2)).diff (hSm_j 0))
          (hnw_int.mono_set (hSsub 0))
          (hnw_int.mono_set (Set.sdiff_subset.trans (Set.union_subset (hSsub 1) (hSsub 2))))
        rw [Set.union_sdiff_self] at h
        rw [h]
        exact add_le_add_right
          (setIntegral_mono_set
            (hnw_int.mono_set (Set.union_subset (hSsub 1) (hSsub 2)))
            (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall Set.sdiff_subset)) _
    _ ≤ (∫ y in S 0, ‖basisCgoWave T k τ y‖) +
          ((∫ y in S 1, ‖basisCgoWave T k τ y‖) + ∫ y in S 2, ‖basisCgoWave T k τ y‖) := by
        refine add_le_add_right ?_ _
        have h := setIntegral_union (μ := volume) (f := fun y => ‖basisCgoWave T k τ y‖)
          (disjoint_sdiff_self_right (x := S 1) (y := S 2))
          ((hSm_j 2).diff (hSm_j 1))
          (hnw_int.mono_set (hSsub 1))
          (hnw_int.mono_set (Set.sdiff_subset.trans (hSsub 2)))
        rw [Set.union_sdiff_self] at h
        rw [h]
        exact add_le_add_right
          (setIntegral_mono_set (hnw_int.mono_set (hSsub 2))
            (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall Set.sdiff_subset)) _
    _ ≤ 192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) := by
        have hsum := add_le_add (hbd_j 0) (add_le_add (hbd_j 1) (hbd_j 2))
        exact hsum.trans_eq (by ring)

/-- **Sharp tilted two-set CGO lower bound (`d⁻³` scaling):**
uses `t² / 2 ≤ exp t` on the octant tail `octant3D \ cornerCube δ` to avoid the `1/δ` loss. -/
theorem norm_integral_tilt_diff_ge_sharp {E₁ E₂ : Set R3} {R s m p δ k τ c₀ L_lip M₁ M₂ : ℝ}
    {q₀ : ℂ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} {T : OrthonormalBasis (Fin 3) ℝ R3}
    {f₁ f₂ : R3 → ℂ}
    (hR : 0 < R) (hs : 0 < s) (hm : 0 < m) (hp : 0 < p) (hδ : 0 < δ) (hτ : 0 < τ)
    (hkτ : |k| ≤ τ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hμm : ∀ j, m ≤ T 1 j) (hμp : p ≤ T 1 0 * T 1 1 * T 1 2)
    (hE1m : MeasurableSet E₁) (hE2R : E₂ ⊆ closedBall (0 : R3) R)
    (hE1O : E₁ ⊆ shiftedOctant3D x₀ U) (hE1C : shiftedCornerCube x₀ U δ ⊆ E₁)
    (hE2S : ∀ y ∈ E₂, s ≤ ⟪T 1, U.symm (y - x₀)⟫)
    (hm1 : AEStronglyMeasurable f₁ volume)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U δ, ‖f₁ x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hb1 : ∀ x ∈ E₁, ‖f₁ x‖ ≤ M₁) (hb2 : ∀ x ∈ E₂, ‖f₂ x‖ ≤ M₂)
    (hτL : 384 * L_lip ≤ c₀ * (m * p) * τ)
    (hτT : 4608 * (M₁ + c₀) ≤ c₀ * (τ ^ 2 * m ^ 2 * δ ^ 2 * p))
    (hτB : 1440 * M₂ * (8 * R ^ 3) ≤ c₀ * τ ^ 2 * s ^ 5) :
    c₀ / (6 * τ ^ 3) ≤
      ‖(∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x) -
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ := by
  have hμpos : ∀ j, 0 < T 1 j := fun j => lt_of_lt_of_le hm (hμm j)
  let e : R3 → R3 := fun y => x₀ + U y
  have hmp_aff : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x₀).comp U.measurePreserving
  have hhe : MeasurableEmbedding e :=
    (MeasurableEquiv.addLeft x₀).measurableEmbedding.comp U.toHomeomorph.measurableEmbedding
  set w : R3 → ℂ := basisCgoWave T k τ
  set g₁ : R3 → ℂ := (octant3D).indicator (fun y => E₁.indicator f₁ (e y))
  have hI1 : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
      ∫ y in octant3D, g₁ y * w y := by
    have hso : MeasurableSet (shiftedOctant3D x₀ U) :=
      measurableSet_octant3D.preimage
        (U.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
    have h2 : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
        ∫ x in shiftedOctant3D x₀ U, E₁.indicator f₁ x * shiftedBasisCgoWave x₀ U T k τ x := by
      have ha : ∫ x in E₁, f₁ x * shiftedBasisCgoWave x₀ U T k τ x =
          ∫ x in E₁, E₁.indicator f₁ x * shiftedBasisCgoWave x₀ U T k τ x :=
        setIntegral_congr_fun hE1m fun x hx => by rw [Set.indicator_of_mem hx]
      rw [ha]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hso.nullMeasurableSet hE1O
        (ae_of_all _ fun x hx => by rw [Set.indicator_of_notMem hx.2, zero_mul])).symm
    have hmp_rest : MeasurePreserving e (volume.restrict octant3D)
        (volume.restrict (shiftedOctant3D x₀ U)) := by
      have := hmp_aff.restrict_preimage hso
      rwa [show e ⁻¹' shiftedOctant3D x₀ U = octant3D by
        ext y; simp [e, shiftedOctant3D]] at this
    rw [h2, ← hmp_rest.integral_comp hhe]
    refine setIntegral_congr_fun measurableSet_octant3D fun y hy => ?_
    simp [g₁, w, e, shiftedBasisCgoWave, Set.indicator_of_mem hy]
  have hmeas_g1 : AEStronglyMeasurable g₁ volume :=
    ((hm1.indicator hE1m).comp_quasiMeasurePreserving
      hmp_aff.quasiMeasurePreserving).indicator measurableSet_octant3D
  have hw_int : IntegrableOn w octant3D volume := integrableOn_octant3D_basisCgoWave T k hτ hμpos
  have hw_meas : AEStronglyMeasurable w (volume.restrict octant3D) :=
    (continuous_basisCgoWave T k τ).aestronglyMeasurable.restrict
  have hnw_int : IntegrableOn (fun y => ‖w y‖) octant3D volume := hw_int.norm
  have hq0w_int := hw_int.const_mul q₀
  have hg1_bd : ∀ y ∈ octant3D, ‖g₁ y‖ ≤ M₁ := fun y hy => by
    simp only [g₁, Set.indicator_of_mem hy]
    by_cases hmem : e y ∈ E₁
    · rw [Set.indicator_of_mem hmem]; exact hb1 (e y) hmem
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hM₁
  have hg1w_int : IntegrableOn (fun y => g₁ y * w y) octant3D volume := by
    refine (hnw_int.const_mul M₁).mono' (hmeas_g1.restrict.mul hw_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg1_bd y hy) (norm_nonneg _)
  have hdiff_int : IntegrableOn (fun y => (g₁ y - q₀) * w y) octant3D volume := by
    have : (fun y => (g₁ y - q₀) * w y) = fun y => g₁ y * w y - q₀ * w y := by ext y; ring
    rw [this]; exact hg1w_int.sub hq0w_int
  have hsplit : ∫ y in octant3D, g₁ y * w y =
      (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
    calc ∫ y in octant3D, g₁ y * w y
        = ∫ y in octant3D, (q₀ * w y + (g₁ y - q₀) * w y) :=
          setIntegral_congr_fun measurableSet_octant3D fun y _ => by ring
      _ = (∫ y in octant3D, q₀ * w y) + ∫ y in octant3D, (g₁ y - q₀) * w y :=
          integral_add hq0w_int hdiff_int
      _ = (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
          rw [integral_const_mul]
  have hdn : IntegrableOn (fun y => ‖(g₁ y - q₀) * w y‖) octant3D volume := hdiff_int.norm
  have herr_split : ∫ y in octant3D, ‖(g₁ y - q₀) * w y‖ =
      (∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖) +
        ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ := by
    have hu := setIntegral_union (μ := volume) (f := fun y => ‖(g₁ y - q₀) * w y‖)
      disjoint_sdiff_self_right (measurableSet_octant3D.diff (measurableSet_cornerCube δ))
      (hdn.mono_set (cornerCube_subset_octant3D δ)) (hdn.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_cancel (cornerCube_subset_octant3D δ)] at hu
  have hhalf_int : IntegrableOn (fun y => ‖basisCgoWave T k (τ / 2) y‖) octant3D volume :=
    (integrableOn_octant3D_basisCgoWave T k (half_pos hτ) hμpos).norm
  have hlin_int : IntegrableOn (fun y => ‖y‖ * ‖w y‖) octant3D volume := by
    refine (hhalf_int.const_mul (2 / (τ * m))).mono'
      ((continuous_norm.mul (continuous_basisCgoWave T k τ).norm).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_mul_norm_basisCgoWave_le T k hτ hm hμm hy
  have hJ : ∫ y in octant3D, ‖y‖ * ‖w y‖ ≤ 16 / (τ ^ 4 * (m * p)) := by
    calc ∫ y in octant3D, ‖y‖ * ‖w y‖
        ≤ ∫ y in octant3D, 2 / (τ * m) * ‖basisCgoWave T k (τ / 2) y‖ :=
          setIntegral_mono_on hlin_int (hhalf_int.const_mul _) measurableSet_octant3D
            fun y hy => norm_mul_norm_basisCgoWave_le T k hτ hm hμm hy
      _ = 2 / (τ * m) * (1 / ((τ / 2) ^ 3 * (T 1 0 * T 1 1 * T 1 2))) := by
          rw [integral_const_mul, integral_octant3D_norm_basisCgoWave T k (half_pos hτ) hμpos]
      _ = 16 / (τ ^ 4 * (m * (T 1 0 * T 1 1 * T 1 2))) := by ring
      _ ≤ 16 / (τ ^ 4 * (m * p)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμp hm.le) (by positivity)
  have hcube_err : ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤
      L_lip * (16 / (τ ^ 4 * (m * p))) :=
    calc ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in cornerCube δ, L_lip * (‖y‖ * ‖w y‖) := by
          refine setIntegral_mono_on (hdn.mono_set (cornerCube_subset_octant3D δ))
            ((hlin_int.mono_set (cornerCube_subset_octant3D δ)).const_mul L_lip)
            (measurableSet_cornerCube δ) fun y hy => ?_
          have he_c : e y ∈ shiftedCornerCube x₀ U δ := by simp [e, shiftedCornerCube, hy]
          have hg_eq : g₁ y = f₁ (e y) := by
            simp [g₁, Set.indicator_of_mem (cornerCube_subset_octant3D δ hy),
              Set.indicator_of_mem (hE1C he_c)]
          rw [hg_eq, norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (by simpa [e, U.norm_map] using hlip (e y) he_c) (norm_nonneg _)
      _ = L_lip * ∫ y in cornerCube δ, ‖y‖ * ‖w y‖ := integral_const_mul _ _
      _ ≤ L_lip * ∫ y in octant3D, ‖y‖ * ‖w y‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hlin_int
              (ae_of_all _ fun y => mul_nonneg (norm_nonneg y) (norm_nonneg _))
              (Eventually.of_forall (cornerCube_subset_octant3D δ))) hLl
      _ ≤ L_lip * (16 / (τ ^ 4 * (m * p))) := mul_le_mul_of_nonneg_left hJ hLl
  have hmeas_tail : MeasurableSet (octant3D \ cornerCube δ) :=
    measurableSet_octant3D.diff (measurableSet_cornerCube δ)
  have htail_w : ∫ y in octant3D \ cornerCube δ, ‖w y‖ ≤
      192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) :=
    integral_octant3D_sdiff_cornerCube_norm_le T k hτ hm hp hδ hμm hμp
  have htail_err : ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤
      (M₁ + ‖q₀‖) * (192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3)) :=
    calc ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in octant3D \ cornerCube δ, (M₁ + ‖q₀‖) * ‖w y‖ := by
          refine setIntegral_mono_on (hdn.mono_set Set.sdiff_subset)
            ((hnw_int.mono_set Set.sdiff_subset).const_mul (M₁ + ‖q₀‖)) hmeas_tail
            fun y hy => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [norm_sub_le (g₁ y) q₀, hg1_bd y hy.1]
      _ = (M₁ + ‖q₀‖) * ∫ y in octant3D \ cornerCube δ, ‖w y‖ := integral_const_mul _ _
      _ ≤ (M₁ + ‖q₀‖) * (192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3)) :=
          mul_le_mul_of_nonneg_left htail_w (by positivity)
  have hvolE2 : volume.real E₂ ≤ 8 * R ^ 3 := volume_real_le_of_subset_closedBall hR hE2R
  have hfin2 : volume E₂ < ⊤ := (measure_mono hE2R).trans_lt measure_closedBall_lt_top
  have hdecay : Real.exp (-(τ * s)) ≤ 120 / (τ * s) ^ 5 := by
    have hy5 : 0 < (τ * s) ^ 5 / 120 := by positivity
    calc Real.exp (-(τ * s)) = (Real.exp (τ * s))⁻¹ := Real.exp_neg _
      _ ≤ ((τ * s) ^ 5 / 120)⁻¹ := inv_anti₀ hy5 (pow_five_div_120_le_exp (by positivity))
      _ = 120 / (τ * s) ^ 5 := inv_div _ _
  have hI2_le : ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤
      M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) := by
    have hpt : ∀ x ∈ E₂,
        ‖f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤ M₂ * (120 / (τ * s) ^ 5) := by
      intro x hx
      rw [norm_mul, shiftedBasisCgoWave, norm_basisCgoWave]
      refine mul_le_mul (hb2 x hx) ((Real.exp_le_exp.mpr ?_).trans hdecay) (by positivity) hM₂
      have := mul_le_mul_of_nonneg_left (hE2S x hx) hτ.le
      linarith
    exact (norm_setIntegral_le_of_norm_le_const hfin2 hpt).trans
      (mul_le_mul_of_nonneg_left hvolE2 (by positivity))
  have hL_bd : L_lip * (16 / (τ ^ 4 * (m * p))) ≤ ‖q₀‖ / (24 * τ ^ 3) := by
    rw [show L_lip * (16 / (τ ^ 4 * (m * p))) = 16 * L_lip / (τ ^ 4 * (m * p)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hq_mp : c₀ * (m * p) * τ ≤ ‖q₀‖ * (m * p) * τ := by
      have := mul_le_mul_of_nonneg_right hq₀ (by positivity : 0 ≤ m * p)
      exact mul_le_mul_of_nonneg_right this hτ.le
    nlinarith [mul_le_mul_of_nonneg_right (hτL.trans hq_mp) (pow_pos hτ 3).le]
  have hT_bd : (M₁ + ‖q₀‖) * (192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3)) ≤
      ‖q₀‖ / (24 * τ ^ 3) := by
    rw [show (M₁ + ‖q₀‖) * (192 / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3)) =
        192 * (M₁ + ‖q₀‖) / (τ ^ 2 * m ^ 2 * δ ^ 2 * p * τ ^ 3) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hscale : c₀ * (M₁ + ‖q₀‖) ≤ (M₁ + c₀) * ‖q₀‖ := by nlinarith
    have hmul1 : 4608 * c₀ * (M₁ + ‖q₀‖) ≤ 4608 * (M₁ + c₀) * ‖q₀‖ := by linarith
    have hmul2 : 4608 * (M₁ + c₀) * ‖q₀‖ ≤ c₀ * (τ ^ 2 * m ^ 2 * δ ^ 2 * p) * ‖q₀‖ :=
      mul_le_mul_of_nonneg_right hτT (norm_nonneg q₀)
    have hcomb : 4608 * (M₁ + ‖q₀‖) ≤ ‖q₀‖ * (τ ^ 2 * m ^ 2 * δ ^ 2 * p) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcomb (pow_pos hτ 3).le]
  have hB_bd : M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) ≤ ‖q₀‖ / (12 * τ ^ 3) := by
    rw [show M₂ * (120 / (τ * s) ^ 5) * (8 * R ^ 3) =
        120 * M₂ * (8 * R ^ 3) / (τ ^ 5 * s ^ 5) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hτB (pow_pos hτ 3).le,
      mul_le_mul_of_nonneg_right hq₀ (by positivity : (0 : ℝ) ≤ τ ^ 5 * s ^ 5)]
  have herr_tot : ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
      ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤ ‖q₀‖ / (6 * τ ^ 3) := by
    have h1 := norm_integral_le_integral_norm (fun y => (g₁ y - q₀) * w y)
      (μ := volume.restrict octant3D)
    have h6 : ‖q₀‖ / (24 * τ ^ 3) + ‖q₀‖ / (24 * τ ^ 3) + ‖q₀‖ / (12 * τ ^ 3) =
        ‖q₀‖ / (6 * τ ^ 3) := by ring
    linarith
  have hmain_ge : ‖q₀‖ / (3 * τ ^ 3) ≤ ‖q₀ * ∫ y in octant3D, w y‖ := by
    rw [norm_mul]
    calc ‖q₀‖ / (3 * τ ^ 3) = ‖q₀‖ * (1 / (3 * τ ^ 3)) := by ring
      _ ≤ ‖q₀‖ * ‖∫ y in octant3D, w y‖ := mul_le_mul_of_nonneg_left
          (norm_integral_octant3D_basisCgoWave_ge T hτ hkτ hμpos) (norm_nonneg q₀)
  have hrev1 := norm_sub_norm_le (q₀ * ∫ y in octant3D, w y)
    (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
      ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x)
  have htri : ‖-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ ≤
      ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
        ‖∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x‖ := by
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have heq_sub : (q₀ * ∫ y in octant3D, w y) -
      (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x) =
      ((q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y) -
        ∫ x in E₂, f₂ x * shiftedBasisCgoWave x₀ U T k τ x := by ring
  rw [heq_sub] at hrev1
  rw [hI1, hsplit]
  have hq_lo : c₀ / (6 * τ ^ 3) ≤ ‖q₀‖ / (6 * τ ^ 3) :=
    div_le_div_of_nonneg_right hq₀ (by positivity)
  have hhalf : ‖q₀‖ / (3 * τ ^ 3) - ‖q₀‖ / (6 * τ ^ 3) = ‖q₀‖ / (6 * τ ^ 3) := by ring
  linarith

/-- Evaluates `farFieldComplexExt3D` at the complex-sphere point matching `shiftedBasisCgoWave`. -/
theorem farFieldComplexExt3D_at_basisCgo {k τ : ℝ} (hk : 0 < k)
    (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (T : OrthonormalBasis (Fin 3) ℝ R3)
    {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) :
    farFieldComplexExt3D k η u
      (sphereComplexMap (T.map U) 0
        (-(Real.pi / 2 : ℂ) - Complex.I * (Real.arsinh (τ / k) : ℂ))) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀) *
        ∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedBasisCgoWave x₀ U T k τ y := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.arsinh (τ / k) := ⟨_, rfl⟩
  let θ : ℂ := -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ)
  have hsπ : Complex.sin (-(Real.pi / 2 : ℂ)) = -1 := by
    rw [Complex.sin_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hcπ : Complex.cos (-(Real.pi / 2 : ℂ)) = 0 := by
    rw [Complex.cos_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin : Complex.sin θ = ((-(Real.sqrt (τ ^ 2 + k ^ 2) / k) : ℝ) : ℂ) := by
    have h1 : Complex.sin θ = -Complex.cos (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.sin_add, hsπ, hcπ]; ring
    rw [h1, Complex.cos_neg, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh, htdef]
    have hcosh : Real.cosh (Real.arsinh (τ / k)) = Real.sqrt (τ ^ 2 + k ^ 2) / k := by
      have hsq : Real.cosh (Real.arsinh (τ / k)) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        have := Real.cosh_sq_sub_sinh_sq (Real.arsinh (τ / k))
        rw [Real.sinh_arsinh] at this
        have : Real.cosh (Real.arsinh (τ / k)) ^ 2 = 1 + (τ / k) ^ 2 := by linarith
        rw [this]; field_simp [hk.ne']; ring
      have hrhs_sq : (Real.sqrt (τ ^ 2 + k ^ 2) / k) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
      nlinarith [Real.cosh_pos (Real.arsinh (τ / k)),
        show 0 < Real.sqrt (τ ^ 2 + k ^ 2) / k by positivity]
    rw [hcosh]; push_cast; ring
  have hcos : Complex.cos θ = -Complex.I * ((τ / k : ℝ) : ℂ) := by
    have h1 : Complex.cos θ = Complex.sin (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.cos_add, hsπ, hcπ]; ring
    rw [h1, Complex.sin_neg, mul_comm Complex.I, Complex.sin_mul_I, ← Complex.ofReal_sinh, htdef,
      Real.sinh_arsinh]; ring
  have hkz : ∀ y : R3,
      -Complex.I * (k : ℂ) * evalR (sphereComplexMap (T.map U) 0 θ) y =
        Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) y := by
    intro y
    unfold evalR sphereComplexMap complexVecOfCoords evalRND mapComplexVec3D basisCgoVec
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, Complex.zero_re, Complex.zero_im,
      hsin, hcos]
    have hb0 : (T.map U) 0 = U (T 0) := by simp
    have hb1 : (T.map U) 1 = U (T 1) := by simp
    rw [hb0, hb1]
    have hcre : (-Complex.I * ((τ / k : ℝ) : ℂ)).re = 0 := by simp
    have hcim : (-Complex.I * ((τ / k : ℝ) : ℂ)).im = -(τ / k) := by simp
    simp only [Complex.ofReal_re, Complex.ofReal_im, hcre, hcim, zero_smul, add_zero, zero_add]
    rw [show U (Real.sqrt (τ ^ 2 + k ^ 2) • T 0) =
        Real.sqrt (τ ^ 2 + k ^ 2) • U (T 0) from U.map_smul _ _,
      show U (τ • T 1) = τ • U (T 1) from U.map_smul _ _,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left]
    push_cast
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hkC]
    ring
  unfold farFieldComplexExt3D
  have hfac : ∀ y : R3,
      ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
        Complex.exp (-Complex.I * (k : ℂ) * evalR (sphereComplexMap (T.map U) 0 θ) y) =
      Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀) *
        (((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedBasisCgoWave x₀ U T k τ y) := by
    intro y
    rw [hkz y, shiftedBasisCgoWave, basisCgoWave, cgoPlaneWaveND]
    have hadd : evalRND (mapComplexVec3D U (basisCgoVec T k τ)) y =
        evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀ +
          evalRND (basisCgoVec T k τ) (U.symm (y - x₀)) := by
      have hyx : y = x₀ + (y - x₀) := by abel
      conv_lhs => rw [hyx]
      unfold evalRND mapComplexVec3D
      simp only [inner_add_right]
      have hre : ⟪U (basisCgoVec T k τ).re, y - x₀⟫ =
          ⟪(basisCgoVec T k τ).re, U.symm (y - x₀)⟫ := by
        rw [← LinearIsometryEquiv.inner_map_map U (basisCgoVec T k τ).re (U.symm (y - x₀)),
          LinearIsometryEquiv.apply_symm_apply]
      have him : ⟪U (basisCgoVec T k τ).im, y - x₀⟫ =
          ⟪(basisCgoVec T k τ).im, U.symm (y - x₀)⟫ := by
        rw [← LinearIsometryEquiv.inner_map_map U (basisCgoVec T k τ).im (U.symm (y - x₀)),
          LinearIsometryEquiv.apply_symm_apply]
      rw [hre, him]; push_cast; ring
    rw [hadd, mul_add, Complex.exp_add]; ring
  have hk2 : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (k : ℂ) ^ 2 := by push_cast; ring
  rw [hk2, mul_assoc, mul_assoc]
  congr 1
  rw [← integral_const_mul ((k : ℂ) ^ 2), ← integral_const_mul
    (Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀))]
  refine setIntegral_congr_fun hX fun y _ => ?_
  have hf := hfac y
  dsimp only [θ] at hf
  rw [htdef] at hf
  calc (k : ℂ) ^ 2 * (Complex.exp (-Complex.I * (k : ℂ) *
            evalR (sphereComplexMap (T.map U) 0
              (-(Real.pi / 2 : ℂ) - Complex.I * (Real.arsinh (τ / k) : ℂ))) y) *
          ((η : L2R 3) y * (u : R3 → ℂ) y))
      = ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          Complex.exp (-Complex.I * (k : ℂ) *
            evalR (sphereComplexMap (T.map U) 0
              (-(Real.pi / 2 : ℂ) - Complex.I * (Real.arsinh (τ / k) : ℂ))) y) := by ring
    _ = Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀) *
          ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y *
            shiftedBasisCgoWave x₀ U T k τ y) := hf

private theorem farField_basisCgo_diff_upper_bound
    {k R τ ε_ff : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} (T : OrthonormalBasis (Fin 3) ℝ R3)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hk : 0 < k) (hR : 0 < R) (hτ_ge_one : 1 ≤ τ) (hε0 : 0 < ε_ff)
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hx0 : ‖x₀‖ ≤ Real.sqrt 3 * R)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff) :
    (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) *
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y)‖ ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  obtain ⟨t, htdef⟩ : ∃ x : ℝ, x = Real.arsinh (τ / k) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [htdef]; exact Real.arsinh_pos_iff.mpr (div_pos hτ_pos hk)
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = 2 * t := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hsdef]; linarith
  obtain ⟨θ, hθdef⟩ : ∃ z : ℂ, z = -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ) := ⟨_, rfl⟩
  have hθ_im : |θ.im| = t := by
    have : θ.im = -t := by rw [hθdef]; simp
    rw [this, abs_neg, abs_of_pos ht_pos]
  have hcont := norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le k hR Subset.rfl η₁ η₂ u₁ u₂
    (T.map U) hs_pos hfar (θ := θ) (by rw [hθ_im, hsdef]; linarith)
  have hratio : |θ.im| / s = 1 / 2 := by rw [hθ_im, hsdef]; field_simp [ht_pos.ne']
  rw [hratio, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcont
  have hexp_s : Real.exp s ≤ (1 + 2 / k) ^ 2 * τ ^ 2 := by
    have h1 : Real.exp t ≤ (1 + 2 / k) * τ := by
      rw [htdef, Real.exp_arsinh]
      have hsq : Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + τ / k :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [div_nonneg hτ_pos.le hk.le]⟩
      have h2tk : 2 * τ / k = τ / k + τ / k := by ring
      have hle : τ / k + Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + 2 * τ / k := by linarith
      exact hle.trans (by
        have he : (1 + 2 / k) * τ = τ + 2 * τ / k := by ring
        rw [he]; linarith [hτ_ge_one])
    have h2 : Real.exp s = Real.exp t ^ 2 := by
      rw [hsdef, show 2 * t = ((2 : ℕ) : ℝ) * t by push_cast; ring, Real.exp_nat_mul]
    rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos t).le h1 2).trans_eq (by rw [mul_pow])
  have hcont' : ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap (T.map U) 0 θ) -
      farFieldComplexExt3D k η₂ u₂ (sphereComplexMap (T.map U) 0 θ)‖ ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) := by
    refine hcont.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0.le _))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCpos.le
    have hmul := mul_le_mul_of_nonneg_left hexp_s (by positivity : 0 ≤ 3 * k * R)
    linarith [hmul]
  have hev1 := farFieldComplexExt3D_at_basisCgo hk x₀ U T η₁ u₁ (τ := τ)
  have hev2 := farFieldComplexExt3D_at_basisCgo hk x₀ U T η₂ u₂ (τ := τ)
  rw [← htdef, ← hθdef] at hev1 hev2
  have hsub_ev : ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap (T.map U) 0 θ) -
      farFieldComplexExt3D k η₂ u₂ (sphereComplexMap (T.map U) 0 θ)‖ =
      (1 / (4 * Real.pi)) *
        ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀)‖ *
        ‖(∫ y in Metric.closedBall (0 : R3) R,
            ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
              shiftedBasisCgoWave x₀ U T k τ y) -
          (∫ y in Metric.closedBall (0 : R3) R,
            ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
              shiftedBasisCgoWave x₀ U T k τ y)‖ := by
    rw [hev1, hev2, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hexp_x0 : Real.exp (-(Real.sqrt 3 * R * τ)) ≤
      ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀)‖ := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * evalRND (mapComplexVec3D U (basisCgoVec T k τ)) x₀).re =
        -⟪U (τ • T 1), x₀⟫ := by
      unfold evalRND mapComplexVec3D basisCgoVec; simp [mul_add, mul_left_comm Complex.I]
    rw [hre]
    have hcs : |⟪U (τ • T 1), x₀⟫| ≤ Real.sqrt 3 * R * τ := by
      calc |⟪U (τ • T 1), x₀⟫|
          ≤ ‖U (τ • T 1)‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
        _ = τ * ‖x₀‖ := by
            rw [U.norm_map, norm_smul, Real.norm_of_nonneg hτ_pos.le,
              T.orthonormal.1 1, mul_one]
        _ ≤ τ * (Real.sqrt 3 * R) := mul_le_mul_of_nonneg_left hx0 hτ_pos.le
        _ = Real.sqrt 3 * R * τ := by ring
    linarith [(abs_le.mp hcs).2]
  have h4pi : 0 ≤ 1 / (4 * Real.pi) :=
    div_nonneg zero_le_one (mul_pos (by norm_num) Real.pi_pos).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_x0 h4pi)
    (norm_nonneg _)).trans (hsub_ev.symm.trans_le hcont')

private theorem rotCuboid_stability_algebraic_invert
    {d k R c₀ C_PW C_min K_exp K_tau ε_ff τ : ℝ}
    (_hk : 0 < k) (hR : 0 < R) (hc₀ : 0 < c₀) (hCPW_pos : 0 < C_PW) (hCmin_pos : 0 < C_min)
    (hKexp_pos : 0 < K_exp) (_hKtau_pos : 0 < K_tau) (hε0 : 0 < ε_ff)
    (hlog_pos : 0 < Real.log (C_min / ε_ff)) (hd_pos : 0 < d) (hτ_ge_one : 1 ≤ τ)
    (hCmin : C_min = rotCuboidCMin c₀ C_PW) (hKexp : K_exp = rotCuboidKExp k R)
    (hτdef : τ = K_tau / d ^ 3)
    (hcomb : c₀ / (24 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) * (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ)) :
    d ≤ (K_exp * K_tau ^ 2) ^ (1 / 6 : ℝ) / (Real.log (C_min / ε_ff)) ^ (1 / 6 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  set M_PW : ℝ := C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)
  have hMPW_pos : 0 < M_PW := mul_pos hCPW_pos (Real.exp_pos _)
  have hsq := pow_le_pow_left₀ (div_nonneg hc₀.le (by positivity)) hcomb 2
  have hrhs_sq : (ε_ff ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ)) ^ 2 = ε_ff * M_PW := by
    rw [mul_pow, ← Real.rpow_natCast (ε_ff ^ _), ← Real.rpow_natCast (M_PW ^ _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul hMPW_pos.le]
    norm_num
  rw [hrhs_sq] at hsq
  have hden_le : τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
      Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) ≤ 720 * Real.exp (K_exp * τ ^ 2) := by
    have hpow := pow_six_div_720_le_exp (τ := τ) hτ_pos.le
    calc τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)
        ≤ (720 * Real.exp τ) * Real.exp (2 * Real.sqrt 3 * R * τ) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hpow])
              (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 720 * Real.exp (τ + 2 * Real.sqrt 3 * R * τ + 3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) := by
          rw [mul_assoc (720 : ℝ), ← Real.exp_add, mul_assoc (720 : ℝ), ← Real.exp_add]
      _ ≤ 720 * Real.exp (K_exp * τ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [hKexp, rotCuboidKExp, shapeStabKExpSharp]
          have hτ_le_τ2 : τ ≤ τ ^ 2 := by nlinarith
          have h2 : 2 * Real.sqrt 3 * R * τ ≤ 2 * Real.sqrt 3 * R * τ ^ 2 :=
            mul_le_mul_of_nonneg_left hτ_le_τ2 (by positivity)
          have hdist : (1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 2) * τ ^ 2 =
              τ ^ 2 + 2 * Real.sqrt 3 * R * τ ^ 2 + 3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2 := by ring
          linarith only [hτ_le_τ2, h2, hdist]
  have hexp_bd : C_min / ε_ff ≤ Real.exp (K_exp * τ ^ 2) := by
    have hsq' : c₀ ^ 2 ≤ ε_ff * (576 * Real.pi ^ 2 * C_PW) *
        (τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) := by
      have hden_pos : 0 < (24 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ^ 2 :=
        sq_pos_of_pos (by positivity)
      rw [div_pow, div_le_iff₀ hden_pos] at hsq
      refine hsq.trans_eq ?_
      dsimp only [M_PW]
      rw [show (24 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ^ 2 =
          576 * Real.pi ^ 2 * τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) by
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
        have he : ((2 : ℕ) : ℝ) * (Real.sqrt 3 * R * τ) = 2 * Real.sqrt 3 * R * τ := by
          push_cast; ring
        rw [he]; ring]
      ring
    have hfac_nn : 0 ≤ ε_ff * (576 * Real.pi ^ 2 * C_PW) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hden_le hfac_nn
    have hsq'' : c₀ ^ 2 ≤ ε_ff * (414720 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by
      have hscale : ε_ff * (576 * Real.pi ^ 2 * C_PW) * (720 * Real.exp (K_exp * τ ^ 2)) =
          ε_ff * (414720 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by ring
      linarith only [hsq', hmul, hscale]
    have hdiv_pos : 0 < 414720 * Real.pi ^ 2 * C_PW * ε_ff := by positivity
    rw [hCmin, rotCuboidCMin, div_div, div_le_iff₀ hdiv_pos]
    have hcomm : Real.exp (K_exp * τ ^ 2) * (414720 * Real.pi ^ 2 * C_PW * ε_ff) =
        ε_ff * (414720 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by ring
    linarith only [hsq'', hcomm]
  have hlog_le : Real.log (C_min / ε_ff) ≤ K_exp * K_tau ^ 2 / d ^ 6 := by
    have h1 : Real.log (C_min / ε_ff) ≤ K_exp * τ ^ 2 := by
      calc Real.log (C_min / ε_ff)
          ≤ Real.log (Real.exp (K_exp * τ ^ 2)) :=
            Real.log_le_log (div_pos hCmin_pos hε0) hexp_bd
        _ = K_exp * τ ^ 2 := Real.log_exp _
    refine h1.trans_eq ?_
    rw [hτdef, div_pow, ← pow_mul]; ring
  have hd6 : d ^ 6 ≤ (K_exp * K_tau ^ 2) / Real.log (C_min / ε_ff) := by
    rw [le_div_iff₀ hlog_pos]
    have := (le_div_iff₀ (pow_pos hd_pos 6)).mp hlog_le
    linarith only [this]
  have hr := Real.rpow_le_rpow (pow_nonneg hd_pos.le 6) hd6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast d 6, ← Real.rpow_mul hd_pos.le,
    Real.div_rpow (by positivity) hlog_pos.le] at hr
  simpa using hr

private theorem restrict_rotCuboid_ind_integral {k R τ : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3}
    (T : OrthonormalBasis (Fin 3) ℝ R3) (D : RotCuboid3D)
    (η : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u : LInfR3 (Metric.closedBall (0 : R3) R))
    (hsub : rotCuboidSet D ⊆ Metric.closedBall (0 : R3) R)
    (hs : ∀ x ∉ rotCuboidSet D, (η : L2R 3) x = 0) :
    ∫ y in Metric.closedBall (0 : R3) R,
        ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) * shiftedBasisCgoWave x₀ U T k τ y =
      ∫ y in rotCuboidSet D,
        ((k : ℂ) ^ 2 * (η : L2R 3) y *
          (Metric.closedBall (0 : R3) R).indicator (u : R3 → ℂ) y) *
          shiftedBasisCgoWave x₀ U T k τ y := by
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet
    hsub (ae_of_all _ fun y hy => by simp [hs y hy.2])]
  exact setIntegral_congr_fun (measurableSet_rotCuboidSet D) fun y hy => by
    rw [Set.indicator_of_mem (hsub hy)]

private theorem rotCuboid_diff_ge_of_pair
    {E₁ E₂ : RotCuboid3D} {k R d h_min c₀ L_lip M_max τ : ℝ}
    {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} {T : OrthonormalBasis (Fin 3) ℝ R3}
    (_hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hMmax_nn : 0 ≤ M_max) (hd_pos : 0 < d) (hdR : d ≤ 2 * R)
    (hτ_pos : 0 < τ) (hkτ : |k| ≤ τ)
    (hτdef : τ = rotCuboidKTau k R h_min c₀ L_lip M_max M_max / d ^ 3)
    (hμm : ∀ j, d / (16 * R) ≤ T 1 j)
    (hμp : d ^ 2 / (768 * R ^ 2) ≤ T 1 0 * T 1 1 * T 1 2)
    (hE1R : rotCuboidClosure E₁ ⊆ Metric.closedBall (0 : R3) R)
    (hE2R : rotCuboidClosure E₂ ⊆ Metric.closedBall (0 : R3) R)
    (hE1_side : h_min ≤ rotCuboidMinSide E₁)
    (hE1O : rotCuboidSet E₁ ⊆ shiftedOctant3D x₀ U)
    (hE1C : shiftedCornerCube x₀ U (rotCuboidMinSide E₁) ⊆ rotCuboidSet E₁)
    (hE2S : ∀ y ∈ rotCuboidSet E₂, d / 8 ≤ ⟪T 1, U.symm (y - x₀)⟫)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hsupp1 : ∀ x ∉ rotCuboidSet E₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ rotCuboidSet E₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ rotCuboidSet E₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M_max)
    (hbd2 : ∀ x ∈ rotCuboidSet E₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M_max)
    (hlip : ∀ (y₀ : R3) (V : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet E₁ ⊆ shiftedOctant3D y₀ V →
      shiftedCornerCube y₀ V (min d (rotCuboidMinSide E₁)) ⊆ rotCuboidSet E₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube y₀ V (min d (rotCuboidMinSide E₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - y₀‖) :
    c₀ / (6 * τ ^ 3) ≤
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y)‖ := by
  set K_tau := rotCuboidKTau k R h_min c₀ L_lip M_max M_max
  set m : ℝ := d / (16 * R)
  set p : ℝ := d ^ 2 / (768 * R ^ 2)
  set s : ℝ := d / 8
  set δ : ℝ := min d (rotCuboidMinSide E₁)
  set α : ℝ := min 1 (h_min / (2 * R))
  have hm_pos : 0 < m := by positivity
  have hp_pos : 0 < p := by positivity
  have hs_pos : 0 < s := by positivity
  have hδ_pos : 0 < δ := lt_min hd_pos (rotCuboidMinSide_pos E₁)
  have hα_pos : 0 < α := lt_min one_pos (by positivity)
  have hαd_le_δ : α * d ≤ δ := by
    refine le_min (mul_le_of_le_one_left hd_pos.le (min_le_left _ _)) ?_
    calc α * d ≤ (h_min / (2 * R)) * (2 * R) :=
          mul_le_mul (min_le_right _ _) hdR hd_pos.le (by positivity)
      _ = h_min := div_mul_cancel₀ _ (by positivity)
      _ ≤ rotCuboidMinSide E₁ := hE1_side
  have hE1C_δ : shiftedCornerCube x₀ U δ ⊆ rotCuboidSet E₁ :=
    fun _ hx => hE1C fun j => ⟨(hx j).1, (hx j).2.trans_le (min_le_right _ _)⟩
  have hτL : 384 * L_lip ≤ c₀ * (m * p) * τ := by
    have hKL : 4718592 * R ^ 3 * L_lip / c₀ ≤ K_tau :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hmp : m * p * τ = K_tau / (12288 * R ^ 3) := by
      dsimp only [m, p]; rw [hτdef]; field_simp [hR.ne', hd_pos.ne']; ring
    rw [mul_assoc, hmp]
    have h1 := (div_le_iff₀ hc₀).mp hKL
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 12288 * R ^ 3)]
    linarith
  have hτT : 4608 * (M_max + c₀) ≤ c₀ * (τ ^ 2 * m ^ 2 * δ ^ 2 * p) := by
    have hKT : Real.sqrt (905969664 * R ^ 4 * (M_max + c₀) / (c₀ * α ^ 2)) ≤ K_tau :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKT 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hfac : K_tau ^ 2 * α ^ 2 / (196608 * R ^ 4) ≤ τ ^ 2 * m ^ 2 * δ ^ 2 * p := by
      have hδ2 : (α * d) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hαd_le_δ 2
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ τ ^ 2 * m ^ 2)) hp_pos.le
      refine le_trans ?_ h1
      exact le_of_eq (by dsimp only [m, p]; rw [hτdef]; field_simp [hR.ne', hd_pos.ne']; ring)
    have h2 := (div_le_iff₀ (by positivity : 0 < c₀ * α ^ 2)).mp hsq
    have h3 : 4608 * (M_max + c₀) ≤ c₀ * (K_tau ^ 2 * α ^ 2 / (196608 * R ^ 4)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 196608 * R ^ 4)]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hfac hc₀.le)
  have hτB : 1440 * M_max * (8 * R ^ 3) ≤ c₀ * τ ^ 2 * s ^ 5 := by
    have hKB : Real.sqrt (754974720 * R ^ 4 * M_max / c₀) ≤ K_tau :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKB 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hfac : K_tau ^ 2 / (65536 * R) ≤ τ ^ 2 * s ^ 5 := by
      have h1 : τ ^ 2 * s ^ 5 = K_tau ^ 2 / (32768 * d) := by
        dsimp only [s]; rw [hτdef]; field_simp [hd_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h2 := (div_le_iff₀ hc₀).mp hsq
    have h3 : 1440 * M_max * (8 * R ^ 3) ≤ c₀ * (K_tau ^ 2 / (65536 * R)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 65536 * R)]
      linarith
    exact h3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfac hc₀.le)
  have hm1 : AEStronglyMeasurable (fun y : R3 => (k : ℂ) ^ 2 * (η₁ : L2R 3) y *
      (Metric.closedBall (0 : R3) R).indicator (u₁ : R3 → ℂ) y) volume :=
    (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (η₁ : L2R 3))).mul
      ((aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (Lp.aestronglyMeasurable u₁))
  obtain ⟨q₀, hq₀, hlip_loc⟩ := hlip x₀ U hE1O hE1C_δ
  have hlip' : ∀ x ∈ shiftedCornerCube x₀ U δ,
      ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
        (Metric.closedBall (0 : R3) R).indicator (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖ :=
    fun x hx => by
      rw [Set.indicator_of_mem (hE1R (rotCuboidSet_subset_closure E₁ (hE1C_δ hx)))]
      exact hlip_loc x hx
  have hbd1' : ∀ x ∈ rotCuboidSet E₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
      (Metric.closedBall (0 : R3) R).indicator (u₁ : R3 → ℂ) x‖ ≤ M_max := fun x hx => by
    rw [Set.indicator_of_mem (hE1R (rotCuboidSet_subset_closure E₁ hx))]
    exact hbd1 x hx
  have hbd2' : ∀ x ∈ rotCuboidSet E₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
      (Metric.closedBall (0 : R3) R).indicator (u₂ : R3 → ℂ) x‖ ≤ M_max := fun x hx => by
    rw [Set.indicator_of_mem (hE2R (rotCuboidSet_subset_closure E₂ hx))]
    exact hbd2 x hx
  rw [restrict_rotCuboid_ind_integral T E₁ η₁ u₁
        ((rotCuboidSet_subset_closure E₁).trans hE1R) hsupp1,
    restrict_rotCuboid_ind_integral T E₂ η₂ u₂
        ((rotCuboidSet_subset_closure E₂).trans hE2R) hsupp2]
  exact norm_integral_tilt_diff_ge_sharp hR hs_pos hm_pos hp_pos hδ_pos hτ_pos
    hkτ hc₀ hq₀ hLl hMmax_nn hMmax_nn hμm hμp
    (measurableSet_rotCuboidSet E₁) ((rotCuboidSet_subset_closure E₂).trans hE2R)
    hE1O hE1C_δ hE2S hm1 hlip' hbd1' hbd2' hτL hτT hτB

private theorem rotCuboidHausdorffDist_le_two_R {D₁ D₂ : RotCuboid3D} {R : ℝ}
    (hD1R : rotCuboidClosure D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : rotCuboidClosure D₂ ⊆ Metric.closedBall (0 : R3) R) :
    rotCuboidHausdorffDist D₁ D₂ ≤ 2 * R := by
  refine max_le (Finset.sup'_le _ _ fun b _ => ?_) (Finset.sup'_le _ _ fun b _ => ?_)
  · have h1 := rotCuboidDistTo_le D₂ (rotCuboidVertex D₁ b)
      (rotCuboidVertex D₂ fun _ => false) (rotCuboidVertex_mem D₂ fun _ => false)
    have hn1 := mem_closedBall_zero_iff.mp (hD1R (rotCuboidVertex_mem D₁ b))
    have hn2 := mem_closedBall_zero_iff.mp (hD2R (rotCuboidVertex_mem D₂ fun _ => false))
    linarith [norm_sub_le (rotCuboidVertex D₁ b) (rotCuboidVertex D₂ fun _ => false)]
  · have h1 := rotCuboidDistTo_le D₁ (rotCuboidVertex D₂ b)
      (rotCuboidVertex D₁ fun _ => false) (rotCuboidVertex_mem D₁ fun _ => false)
    have hn1 := mem_closedBall_zero_iff.mp (hD2R (rotCuboidVertex_mem D₂ b))
    have hn2 := mem_closedBall_zero_iff.mp (hD1R (rotCuboidVertex_mem D₁ fun _ => false))
    linarith [norm_sub_le (rotCuboidVertex D₂ b) (rotCuboidVertex D₁ fun _ => false)]

private theorem rotCuboidKTau_ge_one (k R h_min c₀ L_lip M₁ M₂ : ℝ) :
    1 ≤ rotCuboidKTau k R h_min c₀ L_lip M₁ M₂ :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem rotCuboidKTau_ge_k (k R h_min c₀ L_lip M₁ M₂ : ℝ) :
    max 1 k * (2 * R) ^ 3 ≤ rotCuboidKTau k R h_min c₀ L_lip M₁ M₂ :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem rotCuboidKExp_pos {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 < rotCuboidKExp k R := by unfold rotCuboidKExp shapeStabKExpSharp; positivity

private theorem rotCuboidCMin_pos {c₀ C_PW : ℝ} (hc₀ : 0 < c₀) (hCPW : 0 < C_PW) :
    0 < rotCuboidCMin c₀ C_PW := by unfold rotCuboidCMin; positivity

/-- **Explicit rotated-cuboid single-far-field Hausdorff stability (3D, `1/6` single-log rate):**
eliminates the axis-aligned restriction of `SingleFarFieldCuboidPerCorner3D` (AH22b, `1/8` rate)
and proves explicit closed-form `1/6` single-logarithmic stability directly in Mathlib's
`Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂)`. -/
theorem explicit_single_farField_rotCuboid_stability_3D
    {D₁ D₂ : RotCuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hD1R : rotCuboidClosure D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : rotCuboidClosure D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ rotCuboidMinSide D₁) (hside2 : h_min ≤ rotCuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ rotCuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ rotCuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ rotCuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ rotCuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₁)) ⊆ rotCuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₂)) ⊆ rotCuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_lt : ε_ff < rotCuboidCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))) :
    Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂) ≤
      (rotCuboidKExp k R *
          rotCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2) ^ (1 / 6 : ℝ) /
        (Real.log (rotCuboidCMin c₀
          ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 6 : ℝ) := by
  obtain ⟨d, hddef⟩ : ∃ x : ℝ, x = Metric.hausdorffDist (rotCuboidClosure D₁)
    (rotCuboidClosure D₂) := ⟨_, rfl⟩
  have hdeq : rotCuboidHausdorffDist D₁ D₂ = d := hddef ▸ rotCuboidHausdorffDist_eq D₁ D₂
  obtain ⟨C_PW, hCPW⟩ : ∃ x : ℝ,
      x = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) := ⟨_, rfl⟩
  obtain ⟨C_min, hCmin⟩ : ∃ x : ℝ, x = rotCuboidCMin c₀ C_PW := ⟨_, rfl⟩
  obtain ⟨K_exp, hKexp⟩ : ∃ x : ℝ, x = rotCuboidKExp k R := ⟨_, rfl⟩
  obtain ⟨M_max, hMmax⟩ : ∃ x : ℝ, x = max M₁ M₂ := ⟨_, rfl⟩
  have hMmax_nn : 0 ≤ M_max := hM₁.trans (by rw [hMmax]; exact le_max_left _ _)
  have hCPW_pos : 0 < C_PW := hCPW.symm ▸ hCpos
  have hCmin_pos : 0 < C_min := hCmin ▸ rotCuboidCMin_pos hc₀ hCPW_pos
  obtain ⟨K_tau, hKtau⟩ : ∃ x : ℝ,
      x = rotCuboidKTau k R h_min c₀ L_lip M_max M_max := ⟨_, rfl⟩
  have hlog_pos : 0 < Real.log (C_min / ε_ff) :=
    Real.log_pos ((one_lt_div hε0).mpr (by rw [hCmin, hCPW]; exact hε_lt))
  have hKtau_ge_one : 1 ≤ K_tau := hKtau ▸ rotCuboidKTau_ge_one k R h_min c₀ L_lip M_max M_max
  have hKtau_pos : 0 < K_tau := lt_of_lt_of_le zero_lt_one hKtau_ge_one
  have hKexp_pos : 0 < K_exp := hKexp ▸ rotCuboidKExp_pos hk hR
  by_cases hd0 : d ≤ 0
  · rw [← hddef, ← hMmax, ← hKexp, ← hKtau, ← hCPW, ← hCmin]
    exact hd0.trans (div_nonneg
      (Real.rpow_nonneg (mul_nonneg hKexp_pos.le (sq_nonneg K_tau)) _)
      (Real.rpow_nonneg hlog_pos.le _))
  have hd_pos : 0 < d := not_le.mp hd0
  have hdR : d ≤ 2 * R := hdeq ▸ rotCuboidHausdorffDist_le_two_R hD1R hD2R
  obtain ⟨E₁, E₂, x₀, U, a, hsw, hx0R, hE1O, hE1C, ha_nn, ha1, hE2a⟩ :=
    rotCuboid_separation_3D hD1R hD2R (by rwa [hdeq])
  rw [hdeq] at hE2a
  have hE1R : rotCuboidClosure E₁ ⊆ Metric.closedBall (0 : R3) R := by
    rcases hsw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hE2R : rotCuboidClosure E₂ ⊆ Metric.closedBall (0 : R3) R := by
    rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hE1_side : h_min ≤ rotCuboidMinSide E₁ := by
    rcases hsw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  obtain ⟨μ, hμdef⟩ : ∃ v : R3, v = tiltMu a d R := ⟨_, rfl⟩
  obtain ⟨hμ1, hμm, hμp, hμin⟩ := tiltMu_props hR hd_pos hdR ha_nn ha1
  rw [← hμdef] at hμ1 hμm hμp hμin
  have h01 : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    have hm0 : 0 < d / (16 * R) := by positivity
    have h0 := mul_le_mul (hμm 0) (hμm 0) hm0.le (hm0.le.trans (hμm 0))
    have h1 := sq_nonneg (μ 1)
    nlinarith only [h0, h1, mul_pos hm0 hm0]
  obtain ⟨T, hT1⟩ : ∃ T : OrthonormalBasis (Fin 3) ℝ R3, T 1 = μ :=
    ⟨tiltBasis μ hμ1 h01, tiltBasis_one μ hμ1 h01⟩
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = K_tau / d ^ 3 := ⟨_, rfl⟩
  have hKtau_ge_k : max 1 k * (2 * R) ^ 3 ≤ K_tau :=
    hKtau ▸ rotCuboidKTau_ge_k k R h_min c₀ L_lip M_max M_max
  have hτ_ge_max : max 1 k ≤ τ := by
    rw [hτdef, le_div_iff₀ (pow_pos hd_pos 3)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le hdR 3) (by positivity)).trans
      hKtau_ge_k
  have hτ_ge_one : 1 ≤ τ := (le_max_left 1 k).trans hτ_ge_max
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  have hkτ : |k| ≤ τ := by rw [abs_of_pos hk]; exact (le_max_right 1 k).trans hτ_ge_max
  have hE2S : ∀ y ∈ rotCuboidSet E₂, d / 8 ≤ ⟪T 1, U.symm (y - x₀)⟫ := by
    intro y hy
    rw [hT1]
    have hyc := rotCuboidSet_subset_closure E₂ hy
    have hny : ‖U.symm (y - x₀)‖ ≤ 2 * R := by
      rw [U.symm.norm_map]
      have hn1 := mem_closedBall_zero_iff.mp (hE2R hyc)
      linarith [norm_sub_le y x₀]
    exact hμin (U.symm (y - x₀)) (hE2a y hyc) hny
  have hbd1' : ∀ x ∈ rotCuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤
      M_max := fun x hx => (hbd1 x hx).trans (hMmax ▸ le_max_left _ _)
  have hbd2' : ∀ x ∈ rotCuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤
      M_max := fun x hx => (hbd2 x hx).trans (hMmax ▸ le_max_right _ _)
  have hμm' : ∀ j, d / (16 * R) ≤ T 1 j := fun j => by rw [hT1]; exact hμm j
  have hμp' : d ^ 2 / (768 * R ^ 2) ≤ T 1 0 * T 1 1 * T 1 2 := by rw [hT1]; exact hμp
  have hτdef' : τ = rotCuboidKTau k R h_min c₀ L_lip M_max M_max / d ^ 3 := by
    rw [← hKtau]; exact hτdef
  have hdiff_ge : c₀ / (6 * τ ^ 3) ≤
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedBasisCgoWave x₀ U T k τ y)‖ := by
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hE1R hE1_side hE1O hE1C; rw [h2] at hE2R hE2S
      have hlip1' : ∀ (y₀ : R3) (V : R3 ≃ₗᵢ[ℝ] R3),
          rotCuboidSet D₁ ⊆ shiftedOctant3D y₀ V →
          shiftedCornerCube y₀ V (min d (rotCuboidMinSide D₁)) ⊆ rotCuboidSet D₁ →
          ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
            ∀ x ∈ shiftedCornerCube y₀ V (min d (rotCuboidMinSide D₁)),
              ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - y₀‖ := by
        rw [hddef]; exact hlip1
      exact rotCuboid_diff_ge_of_pair hk hR hh hc₀ hLl hMmax_nn hd_pos hdR hτ_pos hkτ hτdef'
        hμm' hμp' hE1R hE2R hE1_side hE1O hE1C hE2S η₁ η₂ u₁ u₂ hsupp1 hsupp2 hbd1' hbd2'
        hlip1'
    · rw [norm_sub_rev]
      rw [h1] at hE1R hE1_side hE1O hE1C; rw [h2] at hE2R hE2S
      have hlip2' : ∀ (y₀ : R3) (V : R3 ≃ₗᵢ[ℝ] R3),
          rotCuboidSet D₂ ⊆ shiftedOctant3D y₀ V →
          shiftedCornerCube y₀ V (min d (rotCuboidMinSide D₂)) ⊆ rotCuboidSet D₂ →
          ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
            ∀ x ∈ shiftedCornerCube y₀ V (min d (rotCuboidMinSide D₂)),
              ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - y₀‖ := by
        rw [hddef]; exact hlip2
      exact rotCuboid_diff_ge_of_pair hk hR hh hc₀ hLl hMmax_nn hd_pos hdR hτ_pos hkτ hτdef'
        hμm' hμp' hE1R hE2R hE1_side hE1O hE1C hE2S η₂ η₁ u₂ u₁ hsupp2 hsupp1 hbd2' hbd1'
        hlip2'
  have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hup := farField_basisCgo_diff_upper_bound (x₀ := x₀) (U := U) T η₁ η₂ u₁ u₂
    hk hR hτ_ge_one hε0 hCpos
    (hx0R.trans (le_mul_of_one_le_left hR.le hs3)) hfar
  have hcomb : c₀ / (24 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [hCPW]
    calc c₀ / (24 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ))
        = (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) * (c₀ / (6 * τ ^ 3)) := by
          rw [Real.exp_neg]; field_simp [Real.pi_pos.ne', hτ_pos.ne', (Real.exp_pos _).ne']; ring
      _ ≤ (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) * _ :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
      _ ≤ _ := hup
  rw [← hddef, ← hMmax, ← hKexp, ← hKtau, ← hCPW, ← hCmin]
  exact rotCuboid_stability_algebraic_invert hk hR hc₀ hCPW_pos hCmin_pos hKexp_pos hKtau_pos
    hε0 hlog_pos hd_pos hτ_ge_one hCmin hKexp hτdef hcomb

/-- **Exact uniqueness for arbitrarily rotated 3D cuboids from single far-field data on `S²`.** -/
theorem single_farField_rotCuboid_uniqueness_3D
    {D₁ D₂ : RotCuboid3D} {k R h_min c₀ L_lip M₁ M₂ : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : rotCuboidClosure D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : rotCuboidClosure D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ rotCuboidMinSide D₁) (hside2 : h_min ≤ rotCuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ rotCuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ rotCuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ rotCuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ rotCuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₁)) ⊆ rotCuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₂)) ⊆ rotCuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (heq : ∀ ω : R3, ‖ω‖ = 1 →
      farFieldAmplitude3D k η₁ u₁ ω = farFieldAmplitude3D k η₂ u₂ ω) :
    rotCuboidClosure D₁ = rotCuboidClosure D₂ := by
  set d := Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂)
  have hd0 : d = 0 := by
    by_contra hne
    have hd_pos : 0 < d := lt_of_le_of_ne Metric.hausdorffDist_nonneg (Ne.symm hne)
    obtain ⟨C_min, hCmin⟩ : ∃ x : ℝ, x = rotCuboidCMin c₀
        ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) := ⟨_, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ x : ℝ,
        x = rotCuboidKExp k R *
          rotCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2 := ⟨_, rfl⟩
    have hCmin_pos : 0 < C_min := by rw [hCmin, rotCuboidCMin]; positivity
    have hM_pos : 0 < M := by
      rw [hMdef]; unfold rotCuboidKExp shapeStabKExpSharp
      have hKtau_pos : 0 < rotCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) := by
        unfold rotCuboidKTau
        exact lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
      exact mul_pos (by positivity) (sq_pos_of_pos hKtau_pos)
    set ε : ℝ := C_min * Real.exp (-(2 * M / d ^ 6))
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < C_min := by
      have : Real.exp (-(2 * M / d ^ 6)) < 1 := Real.exp_lt_one_iff.mpr (by
        have : 0 < 2 * M / d ^ 6 := by positivity
        linarith)
      nlinarith
    have hbd := explicit_single_farField_rotCuboid_stability_3D hk hR hh hc₀ hLl hM₁ hM₂
      hD1R hD2R hside1 hside2 η₁ η₂ u₁ u₂ hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2
      (fun ω hω => by rw [heq ω hω, sub_self, norm_zero]; exact hε_pos.le) hε_pos (hCmin ▸ hε_lt)
    have hlog : Real.log (C_min / ε) = 2 * M / d ^ 6 := by
      dsimp [ε]
      rw [show C_min / (C_min * Real.exp (-(2 * M / d ^ 6))) = Real.exp (2 * M / d ^ 6) by
        rw [Real.exp_neg]; field_simp [hCmin_pos.ne', (Real.exp_pos _).ne'], Real.log_exp]
    rw [← hCmin, ← hMdef, hlog] at hbd
    have hp := pow_le_pow_left₀ hd_pos.le hbd 6
    rw [div_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    have hsimp : M / (2 * M / d ^ 6) = d ^ 6 / 2 := by field_simp [hM_pos.ne', hd_pos.ne']
    rw [hsimp] at hp
    linarith [pow_pos hd_pos 6]
  exact ((isClosed_rotCuboidClosure D₁).hausdorffDist_zero_iff_eq
    (isClosed_rotCuboidClosure D₂) (rotCuboid_hausdorffEDist_ne_top D₁ D₂)).mp hd0

/-- **Lippmann–Schwinger `totalField` instantiation** of the `1/6` single-log rotated-cuboid
shape stability theorem for any two arbitrarily translated and orthogonally rotated 3D cuboids. -/
theorem explicit_single_farField_rotCuboid_stability_3D_lippmannSchwinger
    {D₁ D₂ : RotCuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} {θ_inc : R3}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : rotCuboidClosure D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : rotCuboidClosure D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ rotCuboidMinSide D₁) (hside2 : h_min ≤ rotCuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
          ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖))
    (hsupp1 : ∀ x ∉ rotCuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ rotCuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ rotCuboidSet D₁,
      ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
        (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ rotCuboidSet D₂,
      ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
        (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₁)) ⊆ rotCuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
            (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc : R3 → ℂ) x - q₀‖ ≤
            L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      rotCuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U
        (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
          (rotCuboidMinSide D₂)) ⊆ rotCuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
            (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc : R3 → ℂ) x - q₀‖ ≤
            L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc) ω -
        farFieldAmplitude3D k η₂ (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc) ω‖ ≤
        ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_lt : ε_ff < rotCuboidCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
          ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖))) :
    Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂) ≤
      (rotCuboidKExp k R *
          rotCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2) ^ (1 / 6 : ℝ) /
        (Real.log (rotCuboidCMin c₀
          ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
              ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖)) /
          ε_ff)) ^ (1 / 6 : ℝ) :=
  explicit_single_farField_rotCuboid_stability_3D hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R
    hside1 hside2 η₁ η₂
    (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc)
    (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc)
    hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 hfar hε0 hε_lt

/-- **Wave 8 `this module` capstone:** exact vertex Hausdorff distance identity, separating half-space,
explicit `1/6` single-log Hausdorff stability, and exact closure uniqueness for arbitrarily
rotated 3D cuboids from a single far-field pattern. -/
theorem rotated_cuboid_single_farField_3D_capstone :
    (∀ D₁ D₂ : RotCuboid3D,
      rotCuboidHausdorffDist D₁ D₂ =
        Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂)) ∧
    (∀ {D₁ D₂ : RotCuboid3D} {R : ℝ},
      rotCuboidClosure D₁ ⊆ closedBall (0 : R3) R →
      rotCuboidClosure D₂ ⊆ closedBall (0 : R3) R →
      0 < rotCuboidHausdorffDist D₁ D₂ →
      ∃ (E₁ E₂ : RotCuboid3D) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (a : R3),
        ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧ ‖x₀‖ ≤ R ∧
        rotCuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
        shiftedCornerCube x₀ U (rotCuboidMinSide E₁) ⊆ rotCuboidSet E₁ ∧
        (∀ j, 0 ≤ a j) ∧ ‖a‖ = 1 ∧
        ∀ y ∈ rotCuboidClosure E₂, rotCuboidHausdorffDist D₁ D₂ ≤ ⟪a, U.symm (y - x₀)⟫) ∧
    (∀ {D₁ D₂ : RotCuboid3D} {k R h_min c₀ L_lip M₁ M₂ : ℝ}
      (_hk : 0 < k) (_hR : 0 < R) (_hh : 0 < h_min) (_hc₀ : 0 < c₀)
      (_hLl : 0 ≤ L_lip) (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
      (_hD1R : rotCuboidClosure D₁ ⊆ Metric.closedBall (0 : R3) R)
      (_hD2R : rotCuboidClosure D₂ ⊆ Metric.closedBall (0 : R3) R)
      (_hside1 : h_min ≤ rotCuboidMinSide D₁) (_hside2 : h_min ≤ rotCuboidMinSide D₂)
      (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
      (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R)),
      0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) →
      (∀ x ∉ rotCuboidSet D₁, (η₁ : L2R 3) x = 0) →
      (∀ x ∉ rotCuboidSet D₂, (η₂ : L2R 3) x = 0) →
      (∀ x ∈ rotCuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁) →
      (∀ x ∈ rotCuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂) →
      (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        rotCuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
        shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₁)) ⊆ rotCuboidSet D₁ →
        ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
          ∀ x ∈ shiftedCornerCube x₀ U
            (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
              (rotCuboidMinSide D₁)),
            ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        rotCuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
        shiftedCornerCube x₀ U
          (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
            (rotCuboidMinSide D₂)) ⊆ rotCuboidSet D₂ →
        ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
          ∀ x ∈ shiftedCornerCube x₀ U
            (min (Metric.hausdorffDist (rotCuboidClosure D₁) (rotCuboidClosure D₂))
              (rotCuboidMinSide D₂)),
            ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ ω : R3, ‖ω‖ = 1 →
        farFieldAmplitude3D k η₁ u₁ ω = farFieldAmplitude3D k η₂ u₂ ω) →
      rotCuboidClosure D₁ = rotCuboidClosure D₂) :=
  ⟨rotCuboidHausdorffDist_eq,
   fun h1 h2 hd => rotCuboid_separation_3D h1 h2 hd,
   fun hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R hs1 hs2 η₁ η₂ u₁ u₂ hC hsp1 hsp2 hb1 hb2 hl1 hl2 heq =>
     single_farField_rotCuboid_uniqueness_3D hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R hs1 hs2 η₁ η₂
       u₁ u₂ hC hsp1 hsp2 hb1 hb2 hl1 hl2 heq⟩

end RotCuboidStability

end MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D
