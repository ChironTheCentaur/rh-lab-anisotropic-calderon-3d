# Non-Vacuous `H¹(Q_L)` Sobolev 3D Anisotropic Calderón Recovery and Gauge Invariance (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Lean 4 (`v4.36.0`) + Mathlib package, `v0.2.0` (2026-12-22).

> **AI disclosure.** The Lean proofs and verification scaffolding in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and `MathlibExt/*` is checked from scratch by the Lean 4 kernel (`#print axioms` reports strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, zero custom axioms). `Palomar/Challenge.lean` is the Palomar statement file containing six deliberate `sorry` placeholders checked against `Palomar/Solution.lean`.

## Main Formalized Theorems (`Palomar/Challenge.lean` statements; proved in `Palomar/Solution.lean`)

All six compared theorems are formulated strictly in the **non-vacuous Hilbert Sobolev energy space `H¹(Q_L)` with weak conormal Dirichlet-to-Neumann pairing** (zero globally `C²` Dirichlet solvability hypotheses on the cube `Q_L = (-L/2, L/2]³`):

1. **`exists_unique_weakAnisoDirichletLift_and_corner_trace`**: unconditional Lax–Milgram existence and uniqueness of weak `A`-harmonic `H¹(Q_L)` Dirichlet lifts for every continuous uniformly elliptic conductivity `A` and every `G ∈ H¹(Q_L)`, explicitly witnessed on the non-`C²`-solvable upper-corner squared-distance trace `g(x) = ‖x - (L/2, L/2, L/2)‖²`.
2. **`hasEqualWeakH1AnisoDtN_pushforward`**: Tartar boundary-fixing diffeomorphism gauge invariance `Λ_{Φ_* A} = Λ_A` in the weak `H¹(Q_L)` conormal DtN pairing.
3. **`rough_holder_aniso_bdry_determination_3D_H1`**: zero-smoothness `C^{0,α}` rough Hölder 3D anisotropic boundary determination `A₁(p₀) = A₂(p₀)` directly from `HasEqualWeakH1AnisoDtN`.
4. **`real_analytic_anisotropic_calderon_bdryNormal_3D_H1`**: Lee–Uhlmann (1989) / Kohn–Vogelius (1984) global real-analytic 3D anisotropic Calderón uniqueness in boundary normal gauge directly from `HasEqualWeakH1AnisoDtN`.
5. **`real_analytic_anisotropic_calderon_up_to_diffeo_3D_H1`**: global real-analytic 3D anisotropic Calderón uniqueness up to boundary-fixing diffeomorphism directly from `HasEqualWeakH1AnisoDtN`.
6. **`kohn_vogelius_piecewise_analytic_aniso_3D_H1`**: Kohn–Vogelius piecewise real-analytic background and jump-inclusion recovery directly from `HasEqualWeakH1AnisoDtN`.

Companion modules in `MathlibExt/Analysis/Scattering/` additionally prove explicit weak-`H¹` Lipschitz and `O(ε^{α/(α+2)})` Hölder boundary stability (`NonVacuousAnisotropicCalderon3D.lean`), DKSU curved 3D CTA uniqueness and double-log stability, and transport / Fourier-degree identities on a nonpositively curved conformal square (`CurvedBoundaryRigidityPestov.lean`, not among the six compared Palomar theorems).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
