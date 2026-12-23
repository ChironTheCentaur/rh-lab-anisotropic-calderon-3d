# Non-Vacuous H^1(Q_L) Sobolev 3D Anisotropic Calderon Recovery, Gauge Invariance, and Linearized Tensor-Tomography Equivalence

Standalone Lean 4 (v4.36.0) + Mathlib formalization uniting the nonlinear H^1(Q_L) Sobolev 3D anisotropic Calderon problem with the exact algebraic, analytic, and inverse-tomographic equivalence between the linearized 3D anisotropic Calderon problem at I_3 and Sharafutdinov 3D symmetric 2-tensor X-ray tomography. The ten compared theorems establish: (1) unconditional Lax-Milgram weak A-harmonic H^1(Q_L) Dirichlet lifting witnessed on the non-C^2-solvable corner squared-distance trace; (2) Tartar boundary-fixing diffeomorphism gauge invariance Lambda_{Phi_* A} = Lambda_A in H^1(Q_L); (3) zero-smoothness C^{0,alpha} rough Holder 3D anisotropic boundary determination; (4) Lee-Uhlmann (1989) / Kohn-Vogelius (1984) global real-analytic 3D anisotropic uniqueness in boundary normal gauge and (5) up to boundary-fixing diffeomorphism; (6) Kohn-Vogelius piecewise real-analytic background and jump-inclusion recovery; (7) exact 3D trace-reversal bijection, Pythagorean Frobenius norm identity, and spatial gauge-to-potential equivalence traceRev3(Dv + Dv^T - (div v)I_3) = -2 d^s v; (8) closed-form Sharafutdinov-Lagrange solenoidal reconstruction from 3 explicit harmonic CGO pairings and explicit Frobenius stability sharafutdinovConst 2 / (pi^4 ||xi||^4); (9) exact two-way kernel characterization ker Lambda'_{I_3} = {Dv + Dv^T - (div v)I_3} (Fourier gauge completeness and Saint-Venant incompatibility vanishing); and (10) solenoidal L^2 uniqueness in ker Lambda'_{I_3}.

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `AnisotropicCalderon3DChallenge.exists_unique_weakAnisoDirichletLift_and_corner_trace`
- `AnisotropicCalderon3DChallenge.hasEqualWeakH1AnisoDtN_pushforward`
- `AnisotropicCalderon3DChallenge.rough_holder_aniso_bdry_determination_3D_H1`
- `AnisotropicCalderon3DChallenge.real_analytic_anisotropic_calderon_bdryNormal_3D_H1`
- `AnisotropicCalderon3DChallenge.real_analytic_anisotropic_calderon_up_to_diffeo_3D_H1`
- `AnisotropicCalderon3DChallenge.kohn_vogelius_piecewise_analytic_aniso_3D_H1`
- `AnisotropicCalderon3DChallenge.traceRev3_gauge_and_norm_bridge_3D`
- `AnisotropicCalderon3DChallenge.linearized_aniso_calderon_exact_recon_and_stability_3D`
- `AnisotropicCalderon3DChallenge.linearized_aniso_calderon_kernel_characterization_3D`
- `AnisotropicCalderon3DChallenge.linearized_aniso_calderon_solenoidal_uniqueness_3D`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`358` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
