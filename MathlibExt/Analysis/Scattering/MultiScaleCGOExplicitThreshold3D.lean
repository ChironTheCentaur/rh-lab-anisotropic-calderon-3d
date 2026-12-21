/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

/-!
# Explicit small-noise threshold for multi-scale CGO logarithmic stability (3D, this module)

`MultiScaleCGOLogExponent3D` proves the multi-scale logarithmic `L²` stability bound

`‖1_X (η₁ - η₂)‖_{L²} ≤ multiScaleRateConst * (log (k² / (4πδ)))^{-multiScaleRateExponent m α γ}`

on `smoothClass X (2 * m + 4) M`, with
`multiScaleRateExponent m α γ = (m * α / (α + m + 1 / 2)) * (1 / (1 + γ)) ^ 2`, only for
`0 < δ < δ₀` where `∃ δ₀ > 0` is extracted from a `Filter.Eventually` statement
(`eventually_multiScale_rate_conditions`) through `nhdsGT_basis`. This file replaces that
existential by an elementary closed form.

## The ten smallness conditions and their inversion

Write `ℓ = log (k² / (4πδ))`, `β = 1 / (1 + γ)`, `t₁ = ℓ^β`, `t₂ = (b/2 · t₁)^β` and
`T = levelT b β ℓ = b/2 · t₂`, with `b = cutDecay k R L γ`, `μ = cutScale k R d γ`,
`d = (L - 2R)/8`, `c₀ = 3 (R + 2d)`, `c = 2^{m-1} c₀`, `s₀ = L k² M / π + 1`,
`κ = m / (α + m + 1/2)`. The landed proof needs `0 < ℓ`, `t₁ > 0`, `t₁ ≥ 5μ`,
`D₁ ≤ exp (b t₁ / 2)`, `t₂ > 0`, `t₂ ≥ 5μ`, `T ≥ 1`, `T ≥ 2 c s₀`,
`2 (1 + |k| + 2π T^κ) ≤ T / (2c)` and `D₂ exp (c₀ π T^κ) ≤ exp T`. Each is inverted by
elementary monotonicity:

* `multiScaleLevelBound`:
  `T* = max (max 1 (2 c s₀)) (max (8 c (1 + |k|)) (max ((16πc)^{(α+m+1/2)/(α+1/2)})
  (2 log (max D₂ 1))))`; every `T ≥ T*` satisfies the four level conditions
  (`level_conditions_of_levelBound_le`).
* `multiScaleOuterBound`: `t₂* = max (5μ) (2 T* / b)`.
* `multiScaleInnerBound`: `t₁* = max (max (5μ) (2 log (max D₁ 1) / b)) (2 t₂*^{1+γ} / b)`.
* `multiScaleLogBound`: `ℓ* = t₁*^{1+γ}`; every `ℓ ≥ ℓ*` satisfies all ten conditions
  (`multiScale_rate_conditions_of_logBound_le`).
* `multiScaleThreshold`: `δ* = k² / (4π) · exp (-ℓ*)`, so `0 < δ ≤ δ*` gives `ℓ ≥ ℓ*`
  (`logBound_le_log_dataLevel`). Positivity (`multiScaleThreshold_pos`) needs only `0 < k`.

The definitions use only `max`, `|·|`, `Real.log`, `Real.exp`, real powers, `Real.pi`,
`cutScale` and `cutDecay` (themselves `max`, real powers and `Real.exp 1`). They contain no
`Classical.choose`, no `Filter.Eventually`, no `sSup`/`sInf`/`⨆`.

## Main results

1. `norm_sub_le_multiscale_rate_of_noisy_farField_explicit`: the this module stability inequality,
   with the same constant `multiScaleRateConst m k R L M S_H α γ` and the same exponent
   `multiScaleRateExponent m α γ`, for **every** `0 < δ ≤ multiScaleClassThreshold ...`.
   `norm_sub_le_multiscale_rate_recovers_exists` recovers the this module `∃ δ₀ > 0` statement.
2. `matched_multiscale_upper_explicit` and
   `matched_multiscale_linear_in_alpha_bracket_3D_explicit`: the matched-space bracket on
   `smoothClass X (2 * m + 4) M` with the upper-bound clause at the explicit threshold (the
   Mandache lower-bound clause already had the explicit threshold
   `elemNlNoiseThresholdInv3D k R M`).
3. `norm_sub_le_multiscale_rate_two_six_tenth_explicit`: at `m = 2`, `α = 6`, `γ = 1 / 10`,
   the threshold is positive and the bound holds with exponent `2400 / 2057 > 1` for every
   `0 < δ ≤ multiScaleClassThreshold 2 k hX hR hXsub hRL M Λ 6 (1 / 10)`.
4. Capstone: `multiscale_cgo_explicit_threshold_3D_capstone`.

## Scope

* The exponent is the landed `multiScaleRateExponent m α γ = m α / ((α + m + 1/2)(1 + γ)²)`.
  It equals `2 α / ((2 α + 3)(1 + γ)²)` only at `m = 1`
  (`multiScaleRateExponent_one`); at `(m, α, γ) = (2, 6, 1/10)` it is `2400 / 2057`.
* `multiScaleThreshold` is elementary in `(m, k, R, L, M, α, γ, D₁, D₂)`. It does not depend
  on `S_H`, which enters only the rate constant. The class threshold
  `multiScaleClassThreshold` substitutes for `D₁`, `D₂` the two landed dual-Runge step constants
  `stepConst k d (shellM₁ ..) (shellM₂ ..) (shellWaveConst R L) c₁` and the same with `c₂`.
  Through `shellM₁`, `shellM₂` (`⨆` of cutoff-derivative norms), `gradientIntegral`,
  `valueIntegral` (Bochner integrals) and `classSourceMass` (operator norms, `volume X`), those
  two inputs keep the non-elementary analytic constants of `NoisyDualRunge3D`. No closed-form
  bound on them is proved here, so the class threshold is explicit relative to them.
* The two landed lemmas `exp_mul_le_omega` and `norm_sub_le_multiscale_log_fixedCuts` of
  this module are `private`. They are restated here verbatim as public lemmas
  (`exp_mul_composedModulus_le_level`, `norm_sub_le_multiscale_log_at_level`).
* The threshold is not optimized: each condition is inverted by a crude `max`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
open MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
open MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D
open MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D (L2X)

/-! ### Section 1: Elementary inversion of the smallness conditions -/

section ExplicitThreshold

/-- Explicit level bound `T*`: every `T ≥ T*` satisfies `1 ≤ T`, `s₀ ≤ T / (2c)`,
`2 (1 + |k| + 2π T^κ) ≤ T / (2c)` and `D₂ exp (c₀ π T^κ) ≤ exp T` (for `c₀ ≤ c`),
`κ = m / (α + m + 1/2)`. -/
def multiScaleLevelBound (m : ℕ) (α c s₀ k D₂ : ℝ) : ℝ :=
  max (max 1 (2 * c * s₀))
    (max (8 * c * (1 + |k|))
      (max ((16 * Real.pi * c) ^ ((α + (m : ℝ) + 1 / 2) / (α + 1 / 2)))
        (2 * Real.log (max D₂ 1))))

/-- Explicit outer-cut bound `t₂* = max (5μ) (2 T* / b)`. -/
def multiScaleOuterBound (m : ℕ) (α b μ c s₀ k D₂ : ℝ) : ℝ :=
  max (5 * μ) (2 * multiScaleLevelBound m α c s₀ k D₂ / b)

/-- Explicit inner-cut bound `t₁* = max (max (5μ) (2 log (max D₁ 1) / b)) (2 t₂*^{1+γ} / b)`. -/
def multiScaleInnerBound (m : ℕ) (α γ b μ c s₀ k D₁ D₂ : ℝ) : ℝ :=
  max (max (5 * μ) (2 * Real.log (max D₁ 1) / b))
    (2 * multiScaleOuterBound m α b μ c s₀ k D₂ ^ (1 + γ) / b)

/-- Explicit log-level bound `ℓ* = t₁*^{1+γ}`. -/
def multiScaleLogBound (m : ℕ) (α γ b μ c s₀ k D₁ D₂ : ℝ) : ℝ :=
  multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ ^ (1 + γ)

/-- `D ≤ exp x` as soon as `log (max D 1) ≤ x`. -/
theorem le_exp_of_log_max_one_le {D x : ℝ} (h : Real.log (max D 1) ≤ x) :
    D ≤ Real.exp x :=
  calc D ≤ max D 1 := le_max_left _ _
    _ = Real.exp (Real.log (max D 1)) :=
        (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr h

/-- **Level conditions from the explicit level bound.** Every `T ≥ multiScaleLevelBound`
satisfies the four `T`-conditions of `eventually_multiScale_rate_conditions`. -/
theorem level_conditions_of_levelBound_le {m : ℕ} {α c c₀ s₀ k D₂ T : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hc₀c : c₀ ≤ c)
    (hT : multiScaleLevelBound m α c s₀ k D₂ ≤ T) :
    1 ≤ T ∧ s₀ ≤ T / (2 * c) ∧
      2 * (1 + |k| + 2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤ T / (2 * c) ∧
      D₂ * Real.exp (c₀ * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) ≤
        Real.exp T := by
  unfold multiScaleLevelBound at hT
  have h1 : 1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have h2 : 2 * c * s₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have h3 : 8 * c * (1 + |k|) ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h4 : (16 * Real.pi * c) ^ ((α + (m : ℝ) + 1 / 2) / (α + 1 / 2)) ≤ T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have h5 : 2 * Real.log (max D₂ 1) ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 0 < α + (m : ℝ) + 1 / 2 := by linarith
  have hhalf : 0 < α + 1 / 2 := by linarith
  have hq : 1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2) = (α + 1 / 2) / (α + (m : ℝ) + 1 / 2) := by
    field_simp; ring
  have hq_pos : 0 < 1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2) := by rw [hq]; positivity
  have hpq : (α + (m : ℝ) + 1 / 2) / (α + 1 / 2) * (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) = 1 := by
    rw [hq]; field_simp
  have hb0 : 0 ≤ 16 * Real.pi * c := by positivity
  have hA : 16 * Real.pi * c ≤ T ^ (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) :=
    calc 16 * Real.pi * c
        = ((16 * Real.pi * c) ^ ((α + (m : ℝ) + 1 / 2) / (α + 1 / 2))) ^
            (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by
          rw [← Real.rpow_mul hb0, hpq, Real.rpow_one]
      _ ≤ T ^ (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hb0 _) h4 hq_pos.le
  have hsplit : T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) *
      T ^ (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) = T := by
    rw [← Real.rpow_add hT0, add_sub_cancel, Real.rpow_one]
  have hTk : 0 ≤ T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := Real.rpow_nonneg hT0.le _
  have hpow : 16 * Real.pi * c * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) ≤ T :=
    calc 16 * Real.pi * c * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))
        = T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) * (16 * Real.pi * c) := by ring
      _ ≤ T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) *
            T ^ (1 - (m : ℝ) / (α + (m : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hA hTk
      _ = T := hsplit
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · have hE : c₀ * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤ T / 2 := by
      have hc₀le : c₀ * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤
          c * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_right hc₀c (by positivity)
      linarith
    have hD : D₂ ≤ Real.exp (T / 2) := le_exp_of_log_max_one_le (by linarith)
    calc D₂ * Real.exp (c₀ * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))))
        ≤ Real.exp (T / 2) * Real.exp (c₀ * (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) :=
          mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
      _ ≤ Real.exp (T / 2) * Real.exp (T / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le
      _ = Real.exp T := by rw [← Real.exp_add]; ring_nf

/-- **All ten rate conditions from the explicit log-level bound.** Every
`ℓ ≥ multiScaleLogBound` satisfies the conjunction of `eventually_multiScale_rate_conditions`
(with the last condition stated for any `c₀ ≤ c`). -/
theorem multiScale_rate_conditions_of_logBound_le {m : ℕ} {α γ b μ c c₀ s₀ k D₁ D₂ ℓ : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 < α) (hc : 0 < c)
    (hc₀c : c₀ ≤ c) (hℓ : multiScaleLogBound m α γ b μ c s₀ k D₁ D₂ ≤ ℓ) :
    0 < ℓ ∧
      0 < ℓ ^ (1 / (1 + γ)) ∧
      5 ≤ ℓ ^ (1 / (1 + γ)) / μ ∧
      D₁ ≤ Real.exp (b / 2 * ℓ ^ (1 / (1 + γ))) ∧
      0 < (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) ∧
      5 ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) / μ ∧
      1 ≤ levelT b (1 / (1 + γ)) ℓ ∧
      s₀ ≤ levelT b (1 / (1 + γ)) ℓ / (2 * c) ∧
      2 * (1 + |k| + 2 * Real.pi *
        (levelT b (1 / (1 + γ)) ℓ) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤
          levelT b (1 / (1 + γ)) ℓ / (2 * c) ∧
      D₂ * Real.exp (c₀ *
        (Real.pi * (levelT b (1 / (1 + γ)) ℓ) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) ≤
          Real.exp (levelT b (1 / (1 + γ)) ℓ) := by
  have hγ1 : 0 < 1 + γ := by linarith
  have hβ : 0 < 1 / (1 + γ) := by positivity
  have hβγ : (1 + γ) * (1 / (1 + γ)) = 1 := mul_one_div_cancel hγ1.ne'
  have hinv : ∀ x : ℝ, 0 ≤ x → (x ^ (1 + γ)) ^ (1 / (1 + γ)) = x := fun x hx => by
    rw [← Real.rpow_mul hx, hβγ, Real.rpow_one]
  have hμ5 : 0 < 5 * μ := by positivity
  have ht₂s5 : 5 * μ ≤ multiScaleOuterBound m α b μ c s₀ k D₂ := le_max_left _ _
  have ht₂sT : 2 * multiScaleLevelBound m α c s₀ k D₂ / b ≤
      multiScaleOuterBound m α b μ c s₀ k D₂ := le_max_right _ _
  have ht₁s5 : 5 * μ ≤ multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have ht₁sD : 2 * Real.log (max D₁ 1) / b ≤ multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have ht₁s2 : 2 * multiScaleOuterBound m α b μ c s₀ k D₂ ^ (1 + γ) / b ≤
      multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ := le_max_right _ _
  have ht₁s0 : 0 < multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ := hμ5.trans_le ht₁s5
  have ht₂s0 : 0 < multiScaleOuterBound m α b μ c s₀ k D₂ := hμ5.trans_le ht₂s5
  have hℓ0 : 0 < ℓ := (Real.rpow_pos_of_pos ht₁s0 _).trans_le hℓ
  -- the inner cut `t₁ = ℓ^β`
  have ht₁ : multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ ≤ ℓ ^ (1 / (1 + γ)) :=
    calc multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂
        = (multiScaleInnerBound m α γ b μ c s₀ k D₁ D₂ ^ (1 + γ)) ^ (1 / (1 + γ)) :=
          (hinv _ ht₁s0.le).symm
      _ ≤ ℓ ^ (1 / (1 + γ)) := Real.rpow_le_rpow (by positivity) hℓ hβ.le
  have ht₁0 : 0 < ℓ ^ (1 / (1 + γ)) := ht₁s0.trans_le ht₁
  have hu₁ : 5 ≤ ℓ ^ (1 / (1 + γ)) / μ := by rw [le_div_iff₀ hμ]; linarith
  have hD₁ : D₁ ≤ Real.exp (b / 2 * ℓ ^ (1 / (1 + γ))) := by
    refine le_exp_of_log_max_one_le ?_
    have h := ht₁sD.trans ht₁
    rw [div_le_iff₀ hb] at h
    linarith
  -- the outer cut `t₂ = (b/2 · t₁)^β`
  have hbt₁ : multiScaleOuterBound m α b μ c s₀ k D₂ ^ (1 + γ) ≤ b / 2 * ℓ ^ (1 / (1 + γ)) := by
    have h := ht₁s2.trans ht₁
    rw [div_le_iff₀ hb] at h
    linarith
  have ht₂ : multiScaleOuterBound m α b μ c s₀ k D₂ ≤
      (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) :=
    calc multiScaleOuterBound m α b μ c s₀ k D₂
        = (multiScaleOuterBound m α b μ c s₀ k D₂ ^ (1 + γ)) ^ (1 / (1 + γ)) :=
          (hinv _ ht₂s0.le).symm
      _ ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) :=
          Real.rpow_le_rpow (by positivity) hbt₁ hβ.le
  have ht₂0 : 0 < (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) := ht₂s0.trans_le ht₂
  have hu₂ : 5 ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) / μ := by
    rw [le_div_iff₀ hμ]; linarith
  -- the level `T = b/2 · t₂`
  have hT : multiScaleLevelBound m α c s₀ k D₂ ≤ levelT b (1 / (1 + γ)) ℓ := by
    have h := ht₂sT.trans ht₂
    rw [div_le_iff₀ hb] at h
    unfold levelT
    linarith
  obtain ⟨hT1, hTs₀, hTlin, hTexp⟩ := level_conditions_of_levelBound_le hα hc hc₀c hT
  exact ⟨hℓ0, ht₁0, hu₁, hD₁, ht₂0, hu₂, hT1, hTs₀, hTlin, hTexp⟩

/-- **Explicit multi-scale small-noise threshold:**
`δ* = k² / (4π) · exp (-multiScaleLogBound ...)` with `b = cutDecay k R L γ`,
`μ = cutScale k R ((L - 2R)/8) γ`, `c = 2^{m-1} · 3 (R + 2 (L - 2R)/8)` and
`s₀ = L k² M / π + 1`. Elementary in `(m, k, R, L, M, α, γ, D₁, D₂)`. -/
def multiScaleThreshold (m : ℕ) (k R L M α γ D₁ D₂ : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) *
    Real.exp (-multiScaleLogBound m α γ (cutDecay k R L γ) (cutScale k R ((L - 2 * R) / 8) γ)
      ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))) (L * k ^ 2 * M / Real.pi + 1) k
      D₁ D₂)

/-- The explicit threshold is positive for every `k > 0` (no other hypothesis is needed). -/
theorem multiScaleThreshold_pos (m : ℕ) {k : ℝ} (hk : 0 < k) (R L M α γ D₁ D₂ : ℝ) :
    0 < multiScaleThreshold m k R L M α γ D₁ D₂ := by
  unfold multiScaleThreshold; positivity

/-- `δ ≤ k² / (4π) · exp (-ℓ*)` with `δ > 0` gives `ℓ* ≤ log (k² / (4πδ))`. -/
theorem le_log_dataLevel_of_le {k ℓs δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ)
    (hδ : δ ≤ k ^ 2 / (4 * Real.pi) * Real.exp (-ℓs)) :
    ℓs ≤ Real.log (k ^ 2 / (4 * Real.pi * δ)) := by
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
  have h : δ * Real.exp ℓs ≤ k ^ 2 / (4 * Real.pi) :=
    calc δ * Real.exp ℓs ≤ k ^ 2 / (4 * Real.pi) * Real.exp (-ℓs) * Real.exp ℓs :=
          mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le
      _ = k ^ 2 / (4 * Real.pi) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- Below the explicit threshold the data level `log (k² / (4πδ))` exceeds `ℓ*`. -/
theorem logBound_le_log_dataLevel {m : ℕ} {k R L M α γ D₁ D₂ δ : ℝ} (hk : 0 < k)
    (hδ0 : 0 < δ) (hδ : δ ≤ multiScaleThreshold m k R L M α γ D₁ D₂) :
    multiScaleLogBound m α γ (cutDecay k R L γ) (cutScale k R ((L - 2 * R) / 8) γ)
        ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))) (L * k ^ 2 * M / Real.pi + 1) k
        D₁ D₂ ≤ Real.log (k ^ 2 / (4 * Real.pi * δ)) :=
  le_log_dataLevel_of_le hk hδ0 hδ

end ExplicitThreshold

/-! ### Section 2: Explicit-threshold multi-scale stability (3D) -/

section ExplicitStability

/-- **Class threshold:** `multiScaleThreshold` at the two landed dual-Runge step constants
`D₁ = stepConst k d M₁ M₂ V_w c₁`, `D₂ = stepConst k d M₁ M₂ V_w c₂` of the class
`‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ`. -/
def multiScaleClassThreshold (m : ℕ) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (M Λ α γ : ℝ) : ℝ :=
  multiScaleThreshold m k R L M α γ
    (stepConst k ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
      (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L)
      (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))))
    (stepConst k ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
      (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L)
      (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)))

/-- The class threshold is positive for every `k > 0`. -/
theorem multiScaleClassThreshold_pos (m : ℕ) {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) (M Λ α γ : ℝ) :
    0 < multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ :=
  multiScaleThreshold_pos m hk R L M α γ _ _

/-- Public restatement of this module's private `exp_mul_le_omega`: if `ξ ≤ 2πρ`,
`Ω ≤ D₂ e^{-b t₂}`, `b t₂ = 2T` and `D₂ e^{c₀ π ρ} ≤ e^T`, then
`e^{c₀ ξ / 2} Ω ≤ ω = e^{-T}`. -/
theorem exp_mul_composedModulus_le_level {c₀ ξn ρ D₂ T b t₂ ω : ℝ}
    (hc₀ : 0 ≤ c₀) (hξ : ξn ≤ 2 * Real.pi * ρ)
    {Ω : ℝ} (hΩ0 : 0 ≤ Ω) (hΩ : Ω ≤ D₂ * Real.exp (-(b * t₂)))
    (hb2T : b * t₂ = 2 * T) (hTexp : D₂ * Real.exp (c₀ * (Real.pi * ρ)) ≤ Real.exp T)
    (hω : ω = Real.exp (-T)) :
    Real.exp (c₀ * (ξn / 2)) * Ω ≤ ω := by
  have h1 : c₀ * (ξn / 2) ≤ c₀ * (Real.pi * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) hc₀
  calc Real.exp (c₀ * (ξn / 2)) * Ω
      ≤ Real.exp (c₀ * (Real.pi * ρ)) * (D₂ * Real.exp (-(b * t₂))) :=
        mul_le_mul (Real.exp_le_exp.mpr h1) hΩ hΩ0 (Real.exp_pos _).le
    _ = (D₂ * Real.exp (c₀ * (Real.pi * ρ))) * Real.exp (-(2 * T)) := by
        rw [hb2T]; ring
    _ ≤ Real.exp T * Real.exp (-(2 * T)) :=
        mul_le_mul_of_nonneg_right hTexp (Real.exp_pos _).le
    _ = ω := by rw [hω, ← Real.exp_add]; congr 1; ring

/-- Public restatement of this module's private `norm_sub_le_multiscale_log_fixedCuts`: the
multi-scale `L²` bound at a fixed level `T = log (1 / ω)` once the level conditions hold. -/
theorem norm_sub_le_multiscale_log_at_level {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ α S_H : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (η₁ η₂ : LInfR3 X)
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M)
    (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (hΛ₁ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ)
    (hΛ₂ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2)
      volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ K₁ K₂ ω T : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hlogω : Real.log (1 / ω) = T) (hT1 : 1 ≤ T)
    (hTs₀ : L * k ^ 2 * M / Real.pi + 1 ≤
      T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))))
    (hTlin : 2 * (1 + |k| + 2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤
      T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))))
    (hΩ_bd : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M))))
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
        |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      multiScaleFourierConst m k ((2 : ℝ) ^ m - 1)
        (((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M)
        ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))) S_H *
      T ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
  have hL : 0 < L := by linarith
  have hd := shellGap_pos hRL
  have hc₀_nn : 0 ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) := by linarith [hR, hd]
  have hcm_pos : 0 < (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) :=
    mul_pos (pow_pos two_pos _) (by linarith [hR, hd])
  have hAm_nn : 0 ≤ (2 : ℝ) ^ m - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hBm_nn : 0 ≤ ((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M :=
    mul_nonneg (mul_nonneg (mul_nonneg hAm_nn (pow_nonneg hL.le 3))
      (mul_nonneg two_pos.le hM)) (richardsonProdConst_nonneg m hL k hM)
  have hpass₁ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₁
  have hpass₂ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₂
  have hmain := norm_contrastL2_le_multiscale_log_of_fourier_bound hm hX hR hXsub (η₁ - η₂)
    (k := k) hAm_nn hBm_nn hcm_pos hα hSH hω0 hω1 (by rwa [hlogω]) ?_ hsob_int hsob_le
  · rwa [hlogω] at hmain
  · intro ζ hζ
    rw [hlogω] at hζ ⊢
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hζ_norm : ‖ζ‖ ≤ T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hξ_norm : ‖(2 * Real.pi) • ζ‖ ≤
        2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      exact mul_le_mul_of_nonneg_left hζ_norm h2pi_pos.le
    have hs_ge : max (2 * (1 + |k| + ‖(2 * Real.pi) • ζ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤
        T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))) :=
      max_le (le_trans (by linarith) hTlin) hTs₀
    have hfour := norm_fourier_sub_le_multiscale_noisy_farField_passive hm hk hX hR hXsub hRL
      hη₁ hη₂ hdata
      (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hpass₁.2 hΛ₁)
      (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hpass₂.2 hΛ₂)
      hΛ₂ (toReal_eLpNorm_sub_le hXsub η₁ η₂ hpass₁.2 hpass₂.2)
      hK₁ hK₂ ((2 * Real.pi) • ζ) hs_ge
    rw [smul_smul, inv_mul_cancel₀ h2pi_pos.ne', one_smul] at hfour
    refine hfour.trans (add_le_add ?_ ?_)
    · have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
      have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
      have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
      have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) :=
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg two_pos.le hM)
      have h2MV : 0 ≤ 2 * M * boxWaveConst X L :=
        mul_nonneg (mul_nonneg two_pos.le hM) (boxWaveConst_nonneg X L)
      have hΩ_nn := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
        (shellWaveConst_nonneg R L) (mul_nonneg hCs (mul_nonneg hΛ hF))
        (mul_nonneg hCs h2MV) (abs_nonneg (4 * Real.pi * δ / k ^ 2)) K₁ K₂
      have hexp_le : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖(2 * Real.pi) • ζ‖ / 2)) ≤
          Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
            (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc₀_nn)
      have hstep : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖(2 * Real.pi) • ζ‖ / 2)) *
            composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd)
              (shellWaveConst R L)
              (classSourceMass k hX hR hXsub M Λ *
                (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M))))
              (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
              |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω :=
        (mul_le_mul_of_nonneg_right hexp_le hΩ_nn).trans hΩ_bd
      exact mul_le_mul_of_nonneg_left hstep (mul_nonneg hAm_nn (Real.exp_pos _).le)
    · have hbase_nn : 0 ≤ 1 + |k| + ‖(2 * Real.pi) • ζ‖ := by
        linarith [abs_nonneg k, norm_nonneg ((2 * Real.pi) • ζ)]
      have hden_nn :
          0 ≤ (T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))))) ^ m :=
        pow_nonneg (div_nonneg (by linarith) (by linarith)) m
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn (by linarith) _) hBm_nn) hden_nn

/-- **Multi-scale noisy plane-wave stability at an explicit threshold (3D, smooth class):**
on `η₁, η₂ ∈ smoothClass X (2 * m + 4) M` with resolvent bound `Λ` and `H^α` bound `S_H`, for
every `γ > 0` and **every** `0 < δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ`,
plane-wave far fields within `δ` yield
`‖1_X (η₁ - η₂)‖_{L²} ≤ multiScaleRateConst * (log (k²/(4πδ)))^{-multiScaleRateExponent m α γ}`.
-/
theorem norm_sub_le_multiscale_rate_of_noisy_farField_explicit {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ α S_H γ : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X)
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M) (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (hΛ₁ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ)
    (hΛ₂ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2)
      volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      multiScaleRateConst m k R L M S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-multiScaleRateExponent m α γ) := by
  have hd := shellGap_pos hRL
  obtain ⟨hμ, hμγ⟩ := cutScale_spec hk hR.le hd.le hγ
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
  have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg two_pos.le hM)
  have h2MV : 0 ≤ 2 * M * boxWaveConst X L :=
    mul_nonneg (mul_nonneg two_pos.le hM) (boxWaveConst_nonneg X L)
  have hc₀_nn : 0 ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) := by linarith [hR, hd]
  have hcm_pos : 0 < (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) :=
    mul_pos (pow_pos two_pos _) (by linarith [hR, hd])
  have hc₀c : 3 * (R + 2 * ((L - 2 * R) / 8)) ≤
      (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) :=
    le_mul_of_one_le_left hc₀_nn (one_le_pow₀ (by norm_num))
  have hℓ := logBound_le_log_dataLevel hk hδ0 hδ
  obtain ⟨hℓ0, ht₁0, hu₁, hD₁, ht₂0, hu₂, hT1, hTs₀, hTlin, hTexp⟩ :=
    multiScale_rate_conditions_of_logBound_le hb hγ hμ hα hcm_pos hc₀c hℓ
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℝ, x = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓdef] at hℓ0 ht₁0 hu₁ hD₁ ht₂0 hu₂ hT1 hTs₀ hTlin hTexp ⊢
  obtain ⟨T, hTdef⟩ : ∃ x : ℝ, x = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTdef] at hT1 hTs₀ hTlin hTexp
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓdef, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  have hlink : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) *
      Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
        ℓ ^ (1 / (1 + γ)))) ≤
      Real.exp (-((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    have hinner_nn : 0 ≤ cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ)) :=
      mul_nonneg (half_pos hb).le (Real.rpow_nonneg hℓ0.le _)
    rw [← Real.rpow_mul hinner_nn, hβγ, Real.rpow_one]
    have hdec : (L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) =
        cutDecay k R L γ := rfl
    rw [hdec]
    calc _ ≤ Real.exp (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) *
            Real.exp (-(cutDecay k R L γ * ℓ ^ (1 / (1 + γ)))) :=
          mul_le_mul_of_nonneg_right hD₁ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΩ := composedModulus_le_exp hk hR.le hm₁ hm₂ (shellWaveConst_nonneg R L)
    (mul_nonneg hCs (mul_nonneg hΛ hF))
    (c₂ := classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
    (mul_nonneg hCs h2MV) hγ hμ hμγ ht₁0 hu₁ (abs_nonneg _) hε ht₂0 hu₂ hlink
  have hΩ_nn := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (mul_nonneg hCs (mul_nonneg hΛ hF))
    (mul_nonneg hCs h2MV) (abs_nonneg (4 * Real.pi * δ / k ^ 2))
    (cutAt k (ℓ ^ (1 / (1 + γ)) / cutScale k R ((L - 2 * R) / 8) γ))
    (cutAt k ((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) /
      cutScale k R ((L - 2 * R) / 8) γ))
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTdef, levelT]; ring
  have hΩ_bd := exp_mul_composedModulus_le_level hc₀_nn (le_refl (2 * Real.pi *
      T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) hΩ_nn hΩ hb2T hTexp rfl
  have hhalf : 2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) / 2 =
      Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by ring
  rw [hhalf] at hΩ_bd
  have hmain := norm_sub_le_multiscale_log_at_level hm hk hX hR hXsub hRL hM hΛ hα hSH
    η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le hdata (le_cutAt hk hu₁) (le_cutAt hk hu₂)
    (Real.exp_pos (-T)) (Real.exp_lt_one_iff.mpr (by linarith))
    (by rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]) hT1 hTs₀ hTlin hΩ_bd
  refine hmain.trans_eq ?_
  have hθ := levelT_rpow_neg (β := 1 / (1 + γ)) (θ := (m : ℝ) * α / (α + (m : ℝ) + 1 / 2)) hb
    hℓ0.le
  rw [hTdef, hθ]
  unfold multiScaleRateConst multiScaleRateExponent
  rw [← mul_assoc]

/-- **The explicit statement recovers this module's existential one:** the threshold
`δ₀ = multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ` is a witness for
`norm_sub_le_multiscale_rate_of_noisy_farField`. -/
theorem norm_sub_le_multiscale_rate_recovers_exists {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ α S_H γ : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, δ₀ = multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ ∧
      ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M →
      η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-multiScaleRateExponent m α γ) :=
  ⟨_, multiScaleClassThreshold_pos m hk hX hR hXsub hRL M Λ α γ, rfl,
    fun η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le _ hδ0 hδδ hdata =>
      norm_sub_le_multiscale_rate_of_noisy_farField_explicit hm hk hX hR hXsub hRL hM hΛ hα hSH
        hγ η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le hδ0 hδδ.le hdata⟩

end ExplicitStability

/-! ### Section 3: Matched-space bracket at the explicit threshold -/

section MatchedSpaceExplicit

/-- **Matched-space upper bound at the explicit threshold:** on `smoothClass X (2 * m + 4) M`
the `H^{2m+4}` bound is `elemSobolevOfSmooth3D R (2 * m + 4) (2 * M)`, so the explicit bound
holds with `α = 2 * m + 4` for every `0 < δ ≤ multiScaleClassThreshold`. -/
theorem matched_multiscale_upper_explicit {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M Λ γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X)
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M) (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (hΛ₁ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ)
    (hΛ₂ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ ((2 * m + 4 : ℕ) : ℝ) γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      multiScaleRateConst m k R L M (elemSobolevOfSmooth3D R (2 * m + 4) (2 * M))
          ((2 * m + 4 : ℕ) : ℝ) γ *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^
          (-multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ) := by
  have hd_pos : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) := by positivity
  have hSH_nn : 0 ≤ elemSobolevOfSmooth3D R (2 * m + 4) (2 * M) :=
    elemSobolevOfSmooth3D_nonneg hR.le (2 * m + 4) (by linarith)
  have hdiff : η₁ - η₂ ∈ smoothClass X (2 * m + 4) (2 * M) := smoothClass_sub_mem hη₁ hη₂
  have hsob := hasSobolevBound_of_mem_smoothClass hX hR hXsub (by linarith : 0 ≤ 2 * M)
    hd_pos.le (le_refl ((2 * m + 4 : ℕ) : ℝ)) hdiff
  exact norm_sub_le_multiscale_rate_of_noisy_farField_explicit hm hk hX hR hXsub hRL hM hΛ
    hd_pos hSH_nn hγ η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob.1 hsob.2 hδ0 hδ hdata

/-- **Matched-space linear-in-`α` bracket with both thresholds explicit:** the bracket of
`matched_multiscale_linear_in_alpha_bracket_3D` on `smoothClass X (2 * m + 4) M`, with the
upper-bound clause holding for every `0 < δ ≤ multiScaleClassThreshold` (instead of
`∃ δU > 0`) and the Mandache clause for every `0 < δ ≤ elemNlNoiseThresholdInv3D k R M`. -/
theorem matched_multiscale_linear_in_alpha_bracket_3D_explicit {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : Metric.closedBall (0 : R3) ρ ⊆ X)
    {M Λ γ : ℝ} (hM : elemBumpConst3D (2 * m + 4) ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    (1 / 9 : ℝ) * ((2 * m + 4 : ℕ) : ℝ) * (1 / (1 + γ)) ^ 2 ≤
        multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ ∧
    multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ < ((2 * m + 4 : ℕ) : ℝ) * 7 / 3 ∧
    (((2 * m + 4 : ℕ) : ℝ) * 7 / 3) / multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ ≤
        21 * (1 + γ) ^ 2 ∧
    0 < multiScaleClassThreshold m k hX hR hXsub hRL M Λ ((2 * m + 4 : ℕ) : ℝ) γ ∧
    (∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M → η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ →
      δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ ((2 * m + 4 : ℕ) : ℝ) γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M (elemSobolevOfSmooth3D R (2 * m + 4) (2 * M))
            ((2 * m + 4 : ℕ) : ℝ) γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^
            (-multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ elemNlNoiseThresholdInv3D k R M →
      ∃ η₁ η₂ : LInfR3 X,
        η₁ ∈ smoothClass X (2 * m + 4) M ∧ η₂ ∈ smoothClass X (2 * m + 4) M ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
        elemNlLogConstInv3D k R ρ (2 * m + 4) M *
            (Real.log δ⁻¹) ^ (-(((2 * m + 4 : ℕ) : ℝ) * 7 / 3)) ≤
          ‖toL2 hXsub η₁ - toL2 hXsub η₂‖) := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D _)).trans_le hM
  obtain ⟨hge, hlt, hrat, -, hlo⟩ :=
    matched_multiscale_linear_in_alpha_bracket_3D hm hk hX hR hXsub hRL hρ hρ1 hball hM hΛ hγ
  exact ⟨hge, hlt, hrat, multiScaleClassThreshold_pos m hk hX hR hXsub hRL M Λ _ γ,
    fun η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ _ hδ0 hδ hdata =>
      matched_multiscale_upper_explicit hm hk hX hR hXsub hRL hM0.le hΛ hγ η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂
        hδ0 hδ hdata,
    hlo⟩

end MatchedSpaceExplicit

/-! ### Section 4: Concrete instance `m = 2`, `α = 6`, `γ = 1 / 10` -/

section ConcreteInstance

/-- **Explicit threshold at `m = 2`, `α = 6`, `γ = 1 / 10`:** the class threshold is positive,
the exponent is `2400 / 2057 > 1`, and for every
`0 < δ ≤ multiScaleClassThreshold 2 k hX hR hXsub hRL M Λ 6 (1 / 10)` the bound
`‖1_X (η₁ - η₂)‖_{L²} ≤ multiScaleRateConst * (log (k²/(4πδ)))^{-2400/2057}` holds on
`smoothClass X 8 M` with `H^6` bound `S_H`. -/
theorem norm_sub_le_multiscale_rate_two_six_tenth_explicit
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ S_H : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hSH : 0 ≤ S_H) :
    0 < multiScaleClassThreshold 2 k hX hR hXsub hRL M Λ 6 (1 / 10) ∧
    multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 ∧
    1 < multiScaleRateExponent 2 6 (1 / 10) ∧
    ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * 2 + 4) M → η₂ ∈ smoothClass X (2 * 2 + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * (6 : ℝ)) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2)
        volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * (6 : ℝ)) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ multiScaleClassThreshold 2 k hX hR hXsub hRL M Λ 6 (1 / 10) →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst 2 k R L M S_H 6 (1 / 10) *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-(2400 / 2057 : ℝ)) := by
  obtain ⟨hexp, hgt⟩ := multiScaleRateExponent_two_six_tenth
  refine ⟨multiScaleClassThreshold_pos 2 hk hX hR hXsub hRL M Λ 6 (1 / 10), hexp, hgt, ?_⟩
  intro η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδ hdata
  have h := norm_sub_le_multiscale_rate_of_noisy_farField_explicit (m := 2) (α := 6)
    (γ := 1 / 10) (by norm_num) hk hX hR hXsub hRL hM hΛ (by norm_num) hSH (by norm_num)
    η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le hδ0 hδ hdata
  rwa [hexp] at h

end ConcreteInstance

/-! ### Section 5: this module capstone -/

/-- **this module capstone (`multiscale_cgo_explicit_threshold_3D_capstone`):**
1. The elementary threshold `multiScaleThreshold m k R L M α γ D₁ D₂` is positive for all
   `k > 0` and all other real inputs.
2. On `smoothClass X (2 * m + 4) M` with resolvent bound `Λ` and `H^α` bound `S_H`, the this module
   bound with exponent `multiScaleRateExponent m α γ` holds for every
   `0 < δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ`.
3. At `m = 2`, `α = 6`, `γ = 1 / 10`: positive class threshold and exponent `2400 / 2057 > 1`.
4. On the matched space `smoothClass X (2 * m + 4) M`, the upper bound with `H^{2m+4}` bound
   `elemSobolevOfSmooth3D R (2 * m + 4) (2 * M)` holds below the positive explicit class
   threshold at `α = 2 * m + 4`. -/
theorem multiscale_cgo_explicit_threshold_3D_capstone {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {M Λ γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    (∀ (m' : ℕ) (R' L' M' α γ' D₁ D₂ : ℝ), 0 < multiScaleThreshold m' k R' L' M' α γ' D₁ D₂) ∧
    (∀ α S_H : ℝ, 0 < α → 0 ≤ S_H → ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M → η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-multiScaleRateExponent m α γ)) ∧
    (0 < multiScaleClassThreshold 2 k hX hR hXsub hRL M Λ 6 (1 / 10) ∧
      multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 ∧
      1 < multiScaleRateExponent 2 6 (1 / 10)) ∧
    (0 < multiScaleClassThreshold m k hX hR hXsub hRL M Λ ((2 * m + 4 : ℕ) : ℝ) γ ∧
      ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M → η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ →
      δ ≤ multiScaleClassThreshold m k hX hR hXsub hRL M Λ ((2 * m + 4 : ℕ) : ℝ) γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M (elemSobolevOfSmooth3D R (2 * m + 4) (2 * M))
            ((2 * m + 4 : ℕ) : ℝ) γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^
            (-multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ)) := by
  obtain ⟨hexp, hgt⟩ := multiScaleRateExponent_two_six_tenth
  exact ⟨fun m' R' L' M' α γ' D₁ D₂ => multiScaleThreshold_pos m' hk R' L' M' α γ' D₁ D₂,
    fun α S_H hα hSH η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le _ hδ0 hδ hdata =>
      norm_sub_le_multiscale_rate_of_noisy_farField_explicit hm hk hX hR hXsub hRL hM hΛ hα
        hSH hγ η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le hδ0 hδ hdata,
    ⟨multiScaleClassThreshold_pos 2 hk hX hR hXsub hRL M Λ 6 (1 / 10), hexp, hgt⟩,
    multiScaleClassThreshold_pos m hk hX hR hXsub hRL M Λ _ γ,
    fun η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ _ hδ0 hδ hdata =>
      matched_multiscale_upper_explicit hm hk hX hR hXsub hRL hM hΛ hγ η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂
        hδ0 hδ hdata⟩

end MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D
