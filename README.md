# 3D Anisotropic Calderón and Curved 2D Pestov Tensor Rigidity (Lean 4)

Standalone Lean 4 (`v4.36.0`) / Mathlib formalization of six landmark theorems in geometric and PDE inverse problems selected in `Palomar/Challenge.lean`, accompanied by a full 354-module library (`AnisotropicCalderon3D`) proving curved CTA stability, Mukhometov conformal rigidity, Bukhgeim–Uhlmann partial-data uniqueness, rough inclusion uniqueness, single-far-field cuboid stability, and 3D discrete spectral injectivity. Every proved theorem uses strictly Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`).

## Selected Challenge Theorems (`Palomar/Challenge.lean` & `Palomar/Solution.lean`)

1. **`real_analytic_anisotropic_calderon_bdryNormal_3D`** (Lee–Uhlmann 1989 / Kohn–Vogelius 1984):
   Global real-analytic 3D anisotropic Calderón uniqueness in boundary normal gauge on any open preconnected domain `U ⊇ B(p₀, r_g)`.
2. **`rough_holder_aniso_bdry_determination_3D`** (rough `C^{0,α}`):
   Zero-smoothness Hölder boundary determination `A₁(p₀) = A₂(p₀)` from equal weak anisotropic Dirichlet energies on `C²` boundary traces.
3. **`pestov_identity_2D`** (Pestov 1980):
   Exact 2D curved isothermal Pestov commutator identity `‖X (V u)‖_μ² + ‖X u‖_μ² - ∫∫∫ K (V u)² e^{2μ} = ‖V (X u)‖_μ²`.
4. **`geodesic_xray_injective_nonpos_curv_2D`** (Mukhometov–Romanov / Pestov):
   Unattenuated geodesic X-ray injectivity on non-positively curved conformal surfaces (`K ≤ 0`).
5. **`paternain_salo_uhlmann_tensor_xray_injective_2D`** (Paternain–Salo–Uhlmann 2013):
   Arbitrary-order (`∀ m : ℕ`) symmetric tensor X-ray injectivity under `K ≤ 0`.
6. **`pestov_uhlmann_2tensor_solenoidal_injective_2D`** (Pestov–Uhlmann 2005):
   Curved 2D symmetric 2-tensor solenoidal injectivity (`f = d^s_{g_μ} w` with boundary-vanishing `C³` covector `w`) under `K ≤ 0`.

## Additional Companion Modules in `AnisotropicCalderon3D`
- `DKSUAnisotropicCalderon3D.lean` & `ExplicitAnisotropicCalderonStability3D.lean`: curved 3D CTA conformal uniqueness and explicit double-logarithmic stability.
- `CurvedBoundaryRigidityPestov.lean`: nonlinear Mukhometov conformal stability `O(√ε)` and global boundary rigidity in 2D and slicewise 3D.
- `PartialDataCalderon3DBukhgeimUhlmann.lean`: Bukhgeim–Uhlmann half-boundary partial-data 3D Calderón uniqueness and Heck–Wang double-log stability.
- `RoughCalderonUnrestricted3D.lean`, `RotatedCuboidSingleFarField3D.lean`, `MultiScaleCGOExplicitThreshold3D.lean`, `SpectralInjectivity3D.lean`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Provenance
Original work by Skyler Niedzielski under Apache-2.0 (`LICENSE`). Thirteen upstream helper modules under `MathlibExt/` are included verbatim from `facebookresearch/atlas-lean` under Apache-2.0 (`LICENSE.atlas`); see `NOTICE` for the complete list.
