# 3D Anisotropic Calderón, Curved Pestov Tensor Rigidity, and Partial-Data Inverse Problems (Lean 4)

Standalone Lean 4 (`v4.36.0`) / Mathlib formalization of nine landmark theorems in geometric and PDE inverse problems, together with quantitative stability, rough-conductivity, single-far-field cuboid, and 3D discrete spectral companions. Every proved theorem uses only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

## Challenge Theorems (`Palomar/Challenge.lean` & `Palomar/Solution.lean`)

1. **`real_analytic_anisotropic_calderon_bdryNormal_3D`** (Lee–Uhlmann 1989 / Kohn–Vogelius 1984):
   Global real-analytic 3D anisotropic Calderón uniqueness in boundary normal gauge on any open preconnected domain `U ⊇ B(p₀, r_g)` (proved via WKB quasimode full infinite-order boundary jet determination; boundary-fixing diffeomorphism pushforward invariance is also proved in `RealAnalyticAnisotropicCalderon3D.lean`).
2. **`rough_holder_aniso_bdry_determination_3D`** (Brown 2001 / rough Hölder):
   Zero-smoothness `C^{0,α}` (`0 < α ≤ 1`) boundary value determination `A₁(p₀) = A₂(p₀)` from equal weak anisotropic Dirichlet energies on `C²` boundary traces.
3. **`pestov_identity_2D`** (Pestov 1980):
   Exact 2D curved isothermal Pestov commutator identity `‖X (V u)‖_μ² + ‖X u‖_μ² - ∫∫∫ K (V u)² e^{2μ} = ‖V (X u)‖_μ²`.
4. **`geodesic_xray_injective_nonpos_curv_2D`** (Mukhometov–Romanov):
   Unattenuated geodesic X-ray injectivity on any non-positively curved conformal surface `(Q_L², e^{2μ} I₂)` (`K ≤ 0`).
5. **`dksu_curved_anisotropic_calderon_3D_uniqueness`** (Dos Santos Ferreira–Kenig–Salo–Uhlmann 2009):
   Curved 3D CTA anisotropic Calderón conformal uniqueness under `K ≤ 0`.
6. **`paternain_salo_uhlmann_tensor_xray_injective_2D`** (Paternain–Salo–Uhlmann 2013):
   Arbitrary-order (`∀ m : ℕ`) symmetric tensor X-ray injectivity under `K ≤ 0`.
7. **`pestov_uhlmann_2tensor_solenoidal_injective_2D`** (Pestov–Uhlmann 2005):
   Curved 2D symmetric 2-tensor solenoidal injectivity (`f = d^s_{g_μ} w` with boundary-vanishing `C³` potential `w`) under `K ≤ 0`.
8. **`mukhometov_conformal_stability_and_rigidity_3D`** (Mukhometov 1977):
   Nonlinear 3D conformal stability `‖e^{μ₁} - e^{μ₂}‖_{L²(Q_L³)} ≤ √(8 L² e^{μ_max} / π) √ε` and global boundary rigidity (`ε = 0 ⇒ μ₁ = μ₂`) in arbitrary curvature.
9. **`bukhgeim_uhlmann_partial_data_uniqueness_3D`** (Bukhgeim–Uhlmann 2002):
   Half-boundary partial-data 3D Calderón uniqueness from normal-derivative measurements on only the 3 front faces `Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}`.

## Additional Companion Modules in `AnisotropicCalderon3D`
- `ExplicitAnisotropicCalderonStability3D.lean`: explicit double-logarithmic curved CTA stability (`dksu_curved_anisotropic_double_log_stability_3D`).
- `RoughCalderonUnrestricted3D.lean`: Caro–García–Reyes rough Calderón stability & Isakov (1988) exposed discontinuous inclusion uniqueness.
- `RotatedCuboidSingleFarField3D.lean`: quantitative `1/6` single-log rotated 3D cuboid stability from a single far-field measurement.
- `MultiScaleCGOExplicitThreshold3D.lean`: explicit thresholded multiscale CGO stability bounds.
- `SpectralInjectivity3D.lean`: 3D discrete Borg–Levinson injectivity & Gabor/STFT phase retrieval on `ZMod N`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Provenance
Original work by Skyler Niedzielski under Apache-2.0 (`LICENSE`). Thirteen upstream helper modules under `MathlibExt/` are included verbatim from `facebookresearch/atlas-lean` under Apache-2.0 (`LICENSE.atlas`); see `NOTICE` for the complete list.
