/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# 3D Box Borg–Levinson Spectral Determination and Gabor STFT Phase Retrieval

This file has two independent parts.

## Part (i): boundary spectral data on the 3D box `Q_L(b)`

We work with the box `Q_L(b) = boxSetND b L ⊆ ℝ³` and the Schrödinger equation
`(-Δ + q - λ) u = 0`, written as `Δu = (q - λ) u` (`IsBoxSchrodingerSol`).

*Continuous box `Q_L` (unconditional statements about given `C²` functions):*
1. `box_schrodinger_alessandrini_identity`: for `C²` solutions `u₁, u₂` of the `q₁`, `q₂`
   equations at the same `λ ∈ ℂ`,
   `∫_{Q_L} (q₁ - q₂) u₁ u₂ = ∫_{∂Q_L} (u₂ ∂_ν u₁ - ∂_ν u₂ u₁)` (`boxBoundaryFluxND b L u₂ u₁`).
2. `box_spectral_coefficient_identity`: for a Dirichlet eigenfunction `ψ` (eigenvalue `μ`) and
   a solution `u` at `λ`, `(λ - μ) ∫ u ψ = ∫_{∂Q_L} u ∂_ν ψ`. Hence
   `box_spectral_coefficient_eq_of_boundary_data`: matching eigenvalue, matching Neumann traces
   `∂_ν ψ` and matching Dirichlet traces of `u` force equal spectral coefficients `∫ u ψ` for
   every non-spectral `λ`. This is the coefficient step of the Borg–Levinson argument.
3. `weylTitchmarshTrunc`, `weylTitchmarsh`: the truncated and full boundary spectral series
   `∑ₙ (μₙ - λ)⁻¹ (∂_ν ψₙ)(y) (∂_ν ψₙ)(y')`. `weylTitchmarsh_eq_of_boundary_spectral_data`
   shows both depend only on the boundary spectral data, and
   `tendsto_weylTitchmarshTrunc` gives convergence of truncations when the series is summable.
4. `box_alessandrini_orthogonality_of_cauchy_data`, `box_borg_levinson_fourier_mode_eq` and
   `box_borg_levinson_fourier_mode_eq_zero_of_cgo_family`: if the Cauchy data set of `q₁` is
   contained in that of `q₂` (equal DtN maps), every exact CGO pair with
   `u₁ u₂ = e^{-i ξ · x}`, or every CGO family whose Alessandrini integrals converge to the
   Fourier mode, gives `∫_{Q_L} (q₁ - q₂) e^{-i ξ · x} dx = 0`.

*Discrete / finite-mode box (`Fin N₁ × Fin N₂ × Fin N₃`, no PDE input at all):*
5. `resolvent_eq_spectralResolvent`: for `H = U diag(μ) U*` with `U` unitary and `z ∉ {μₙ}`,
   `(H - z)⁻¹ x y = ∑ₙ U x n (μₙ - z)⁻¹ conj (U y n)`. So `weyl_eq_of_boundary_spectral_data`:
   eigenvalues plus eigenvector values on an observation set `B` fix the Weyl (resolvent)
   matrix on `B × B` at every non-spectral `z`.
6. `discrete_alessandrini_identity` and `discrete_alessandrini_orthogonality_of_weyl_eq`:
   for `H_q = A + diag q` with `Aᵀ = A`, equal Weyl matrices on `B × B` give
   `∑ₓ (q₁ - q₂) u₁ u₂ = 0` for every pair of `B`-driven solutions.
7. `eq_of_forall_addChar_sum_eq_zero`: exact discrete orthogonality of the characters of the
   grid group `Fin N₁ × Fin N₂ × Fin N₃` (the DFT modes) gives `q₁ = q₂` from vanishing
   discrete Fourier modes. `discrete_box_borg_levinson_injective` combines 5–7: matching
   spectral data on `B` plus `B`-driven solution products that realise every DFT mode give
   `q₁ = q₂`. `discrete_box_borg_levinson_injective_full` discharges the product hypothesis
   for the full observation set `B = univ` (finite-mode Galerkin data), with no hypotheses
   beyond `Aᵀ = A`, the spectral decompositions, `z ∉ {μₙ}` and equal eigenvectors.

## Honest scope of Part (i)

* Proved unconditionally for the continuous box: the Green/Alessandrini boundary identity at
  complex `λ`, the spectral-coefficient identity and its boundary-data transfer, the
  spectral-series transfer, and Fourier-mode vanishing from matched Cauchy data **given** the
  CGO solutions as inputs.
* **Not** proved here: existence of CGO solutions for general `q` (Sylvester–Uhlmann), the
  eigenfunction expansion identifying `weylTitchmarsh` with the PDE DtN map, completeness of
  Dirichlet eigenfunctions, and recovery of `q₁ = q₂` in the continuum from its Fourier modes.
* Discrete: full injectivity `q₁ = q₂` is proved with zero hidden hypotheses for full-grid
  (`B = univ`) spectral data. For a proper boundary set `B ⊊ V` it is proved only under the
  explicit product-completeness hypothesis of `discrete_box_borg_levinson_injective`; the
  sparse-boundary lattice Borg–Levinson theorem is not claimed.

## Part (ii): discrete Gabor STFT phase retrieval over `ℤ/Nℤ`

With `e = ZMod.stdAddChar` (`e(a) = exp(2π i a/N)`, so `e(-(k n)) = ω_N^{k n}` for
`ω_N = exp(-2π i/N)`, see `stdAddChar_neg_mul_eq_pow`):
* `gaborSTFT g f m k = ∑ₙ f(n) conj(g(n - m)) e(-(k n))` and
  `ambig f d l = ∑ₙ f(n) conj(f(n-d)) e(-(l n))`.
* `sum_sq_norm_gaborSTFT_mul_char`: `∑ₖ |V_g f(m,k)|² e(k d) = N ∑ₙ f(n) conj(f(n-d)) g(n-d-m)
  conj(g(n-m))`, and `sum_char_mul_stftCorrelation`: the DFT in `m` of that correlation is
  `ambig f d l * conj (ambig g d l)`.
* `gabor_phase_retrieval_unique`: if `ambig g d l ≠ 0` for all `d, l` and the spectrograms of
  `f₁, f₂` agree, then `f₂ = c f₁` with `‖c‖ = 1`. No condition on `f₁` is needed
  (`f₁ = 0` forces `f₂ = 0`).
* `oddWindow N = 1 + δ₀` (`g(0) = 2`, `g(j) = 1`) has `ambig ≠ 0` everywhere for every odd `N`
  (`ambig_oddWindow_ne_zero`). For even `N` this window fails (`d = 1`, `l = N/2` gives
  `ambig = 0`; not formalised here). `gabor_phase_retrieval_oddWindow` and
  `ambig_oddWindow_three_ne_zero` give the explicit minimal witnesses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpectralInjectivity3D

open MeasureTheory Set Filter Topology Laplacian Matrix
open scoped ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-! ### Section 1: continuous 3D box — Alessandrini, spectral coefficients, Weyl series -/

section ContinuousBox

/-- `u` is a `C²` solution of `(-Δ + q - λ) u = 0` on `Q_L(b)`, i.e. `Δu = (q - λ) u`. -/
def IsBoxSchrodingerSol (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) (L : ℝ) (q : Rd 3 → ℂ)
    (lam : ℂ) (u : Rd 3 → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x ∈ boxSetND b L, laplacian u x = (q x - lam) * u x

/-- `ψ` is a Dirichlet eigenfunction of `-Δ + q` on `Q_L(b)` with eigenvalue `μ`: it solves the
equation at `λ = μ` and vanishes on all six faces of `∂Q_L(b)`. -/
def IsBoxDirichletEigen (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) (L : ℝ) (q : Rd 3 → ℂ)
    (μ : ℂ) (ψ : Rd 3 → ℂ) : Prop :=
  IsBoxSchrodingerSol b L q μ ψ ∧ ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    ψ (boxPoint b j (L / 2) y) = 0 ∧ ψ (boxPoint b j (-L / 2) y) = 0

/-- `u` and `w` have the same Cauchy data (Dirichlet and face-normal Neumann traces) on the
six faces of `∂Q_L(b)`. -/
def SameBoxCauchyData (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) (L : ℝ) (u w : Rd 3 → ℂ) :
    Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    (u (boxPoint b j (L / 2) y) = w (boxPoint b j (L / 2) y) ∧
      u (boxPoint b j (-L / 2) y) = w (boxPoint b j (-L / 2) y)) ∧
    (dirDeriv b j u (boxPoint b j (L / 2) y) = dirDeriv b j w (boxPoint b j (L / 2) y) ∧
      dirDeriv b j u (boxPoint b j (-L / 2) y) = dirDeriv b j w (boxPoint b j (-L / 2) y))

/-- Inclusion of Cauchy data sets at spectral parameter `λ`: every `q₁`-solution has a
`q₂`-solution with the same boundary Cauchy data. Equal DtN maps give this inclusion. -/
def BoxCauchyDataIncl (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) (L : ℝ) (q₁ q₂ : Rd 3 → ℂ)
    (lam : ℂ) : Prop :=
  ∀ u, IsBoxSchrodingerSol b L q₁ lam u →
    ∃ w, IsBoxSchrodingerSol b L q₂ lam w ∧ SameBoxCauchyData b L u w

/-- Fourier mode `∫_{Q_L(b)} p(x) e^{-i ξ · x} dx` of a potential (difference) `p`. -/
def boxFourierMode (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) (L : ℝ) (p : Rd 3 → ℂ)
    (ξ : Rd 3) : ℂ :=
  ∫ x in boxSetND b L, p x * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))

/-- **Box Schrödinger Alessandrini identity at complex spectral parameter `λ`:**
`∫_{Q_L} (q₁ - q₂) u₁ u₂ = ∫_{∂Q_L} (u₂ ∂_ν u₁ - ∂_ν u₂ u₁)`. -/
theorem box_schrodinger_alessandrini_identity (b : OrthonormalBasis (Fin 3) ℝ (Rd 3))
    {L : ℝ} (hL : 0 < L) {lam : ℂ} {q₁ q₂ u₁ u₂ : Rd 3 → ℂ}
    (h₁ : IsBoxSchrodingerSol b L q₁ lam u₁) (h₂ : IsBoxSchrodingerSol b L q₂ lam u₂) :
    ∫ x in boxSetND b L, (q₁ x - q₂ x) * u₁ x * u₂ x = boxBoundaryFluxND b L u₂ u₁ := by
  rw [← box_greens_second_identity_ND b hL h₂.1 h₁.1]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [h₁.2 x hx, h₂.2 x hx]
  ring

/-- The outward flux `∑ⱼ ∫ [ψ ∂ⱼ u]` vanishes when `ψ` vanishes on all faces. -/
theorem boxOutwardFluxND_eq_zero_of_dirichlet (b : OrthonormalBasis (Fin 3) ℝ (Rd 3))
    (L : ℝ) {ψ : Rd 3 → ℂ} (u : Rd 3 → ℂ)
    (hψ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ψ (boxPoint b j (L / 2) y) = 0 ∧ ψ (boxPoint b j (-L / 2) y) = 0) :
    boxOutwardFluxND b L ψ u = 0 := by
  unfold boxOutwardFluxND
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : ∀ y ∈ boxCube 2 L,
      ψ (boxPoint b j (L / 2) y) * dirDeriv b j u (boxPoint b j (L / 2) y) -
        ψ (boxPoint b j (-L / 2) y) * dirDeriv b j u (boxPoint b j (-L / 2) y) = 0 :=
    fun y hy => by rw [(hψ j y hy).1, (hψ j y hy).2]; ring
  rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) h0, integral_zero]

/-- **Spectral coefficient identity:** for a Dirichlet eigenfunction `ψ` (eigenvalue `μ`) and a
solution `u` at `λ` (same potential), `(λ - μ) ∫_{Q_L} u ψ = ∫_{∂Q_L} u ∂_ν ψ`. -/
theorem box_spectral_coefficient_identity (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) {L : ℝ}
    (hL : 0 < L) {q : Rd 3 → ℂ} {lam μ : ℂ} {u ψ : Rd 3 → ℂ}
    (hu : IsBoxSchrodingerSol b L q lam u) (hψ : IsBoxDirichletEigen b L q μ ψ) :
    (lam - μ) * ∫ x in boxSetND b L, u x * ψ x = boxOutwardFluxND b L u ψ := by
  have hG := box_greens_second_identity_ND b hL hu.1 hψ.1.1
  rw [boxBoundaryFluxND_eq_sub_outwardFlux b L hu.1 hψ.1.1,
    boxOutwardFluxND_eq_zero_of_dirichlet b L u hψ.2, sub_zero] at hG
  rw [← hG, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [hu.2 x hx, hψ.1.2 x hx]
  ring

/-- **Boundary spectral data determine spectral coefficients:** equal eigenvalue `μ`, equal
Neumann traces `∂_ν ψ₁ = ∂_ν ψ₂` and equal Dirichlet traces `u₁ = u₂` on `∂Q_L` give
`∫ u₁ ψ₁ = ∫ u₂ ψ₂` for every non-spectral `λ ≠ μ`. -/
theorem box_spectral_coefficient_eq_of_boundary_data (b : OrthonormalBasis (Fin 3) ℝ (Rd 3))
    {L : ℝ} (hL : 0 < L) {q₁ q₂ : Rd 3 → ℂ} {lam μ : ℂ} {u₁ u₂ ψ₁ ψ₂ : Rd 3 → ℂ}
    (hu₁ : IsBoxSchrodingerSol b L q₁ lam u₁) (hu₂ : IsBoxSchrodingerSol b L q₂ lam u₂)
    (hψ₁ : IsBoxDirichletEigen b L q₁ μ ψ₁) (hψ₂ : IsBoxDirichletEigen b L q₂ μ ψ₂)
    (hlam : lam ≠ μ)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u₁ (boxPoint b j (L / 2) y) = u₂ (boxPoint b j (L / 2) y) ∧
        u₁ (boxPoint b j (-L / 2) y) = u₂ (boxPoint b j (-L / 2) y))
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b j ψ₁ (boxPoint b j (L / 2) y) = dirDeriv b j ψ₂ (boxPoint b j (L / 2) y) ∧
        dirDeriv b j ψ₁ (boxPoint b j (-L / 2) y) =
          dirDeriv b j ψ₂ (boxPoint b j (-L / 2) y)) :
    ∫ x in boxSetND b L, u₁ x * ψ₁ x = ∫ x in boxSetND b L, u₂ x * ψ₂ x := by
  have h₁ := box_spectral_coefficient_identity b hL hu₁ hψ₁
  have h₂ := box_spectral_coefficient_identity b hL hu₂ hψ₂
  have hflux : boxOutwardFluxND b L u₁ ψ₁ = boxOutwardFluxND b L u₂ ψ₂ := by
    unfold boxOutwardFluxND
    refine Finset.sum_congr rfl fun j _ => ?_
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
    rw [(hD j y hy).1, (hD j y hy).2, (hN j y hy).1, (hN j y hy).2]
  exact mul_left_cancel₀ (sub_ne_zero.mpr hlam) (h₁.trans (hflux.trans h₂.symm))

/-- Truncated boundary spectral (Weyl–Titchmarsh) pairing
`∑_{n < K} (μₙ - λ)⁻¹ (∂_ν ψₙ)(y) (∂_ν ψₙ)(y')` on a boundary point type `Y`. -/
def weylTitchmarshTrunc {Y : Type*} (μ : ℕ → ℂ) (dν : ℕ → Y → ℂ) (lam : ℂ) (K : ℕ)
    (y y' : Y) : ℂ :=
  ∑ n ∈ Finset.range K, (μ n - lam)⁻¹ * dν n y * dν n y'

/-- Full boundary spectral (Weyl–Titchmarsh) series `∑ₙ (μₙ - λ)⁻¹ (∂_ν ψₙ)(y) (∂_ν ψₙ)(y')`. -/
def weylTitchmarsh {Y : Type*} (μ : ℕ → ℂ) (dν : ℕ → Y → ℂ) (lam : ℂ) (y y' : Y) : ℂ :=
  ∑' n, (μ n - lam)⁻¹ * dν n y * dν n y'

/-- **Spectral-data-to-Weyl transfer:** identical boundary spectral data give identical
truncated pairings, identical summability and identical Weyl–Titchmarsh series. -/
theorem weylTitchmarsh_eq_of_boundary_spectral_data {Y : Type*} {μ₁ μ₂ : ℕ → ℂ}
    {dν₁ dν₂ : ℕ → Y → ℂ} (hμ : ∀ n, μ₁ n = μ₂ n) (hdν : ∀ n y, dν₁ n y = dν₂ n y)
    (lam : ℂ) (y y' : Y) :
    (∀ K, weylTitchmarshTrunc μ₁ dν₁ lam K y y' = weylTitchmarshTrunc μ₂ dν₂ lam K y y') ∧
      (Summable (fun n => (μ₁ n - lam)⁻¹ * dν₁ n y * dν₁ n y') ↔
        Summable (fun n => (μ₂ n - lam)⁻¹ * dν₂ n y * dν₂ n y')) ∧
      weylTitchmarsh μ₁ dν₁ lam y y' = weylTitchmarsh μ₂ dν₂ lam y y' := by
  have hfun : (fun n => (μ₁ n - lam)⁻¹ * dν₁ n y * dν₁ n y') =
      fun n => (μ₂ n - lam)⁻¹ * dν₂ n y * dν₂ n y' := by
    funext n; rw [hμ n, hdν n y, hdν n y']
  refine ⟨fun K => ?_, by rw [hfun], ?_⟩
  · unfold weylTitchmarshTrunc
    exact Finset.sum_congr rfl fun n _ => congr_fun hfun n
  · unfold weylTitchmarsh
    rw [hfun]

/-- Truncations converge to the Weyl–Titchmarsh series whenever it is summable. -/
theorem tendsto_weylTitchmarshTrunc {Y : Type*} {μ : ℕ → ℂ} {dν : ℕ → Y → ℂ} {lam : ℂ}
    {y y' : Y} (hs : Summable (fun n => (μ n - lam)⁻¹ * dν n y * dν n y')) :
    Tendsto (fun K => weylTitchmarshTrunc μ dν lam K y y') atTop
      (𝓝 (weylTitchmarsh μ dν lam y y')) :=
  hs.hasSum.tendsto_sum_nat

/-- **Alessandrini orthogonality from matched Cauchy data:** if the `q₁`-solution `u₁` has the
same Cauchy data as some `q₂`-solution `w`, then `∫ (q₁ - q₂) u₁ u₂ = 0` for every
`q₂`-solution `u₂`. -/
theorem box_alessandrini_orthogonality_of_cauchy_data (b : OrthonormalBasis (Fin 3) ℝ (Rd 3))
    {L : ℝ} (hL : 0 < L) {lam : ℂ} {q₁ q₂ u₁ u₂ w : Rd 3 → ℂ}
    (hu₁ : IsBoxSchrodingerSol b L q₁ lam u₁) (hu₂ : IsBoxSchrodingerSol b L q₂ lam u₂)
    (hw : IsBoxSchrodingerSol b L q₂ lam w) (hC : SameBoxCauchyData b L u₁ w) :
    ∫ x in boxSetND b L, (q₁ x - q₂ x) * u₁ x * u₂ x = 0 := by
  rw [box_schrodinger_alessandrini_identity b hL hu₁ hu₂,
    boxBoundaryFluxND_eq_of_matching_cauchy_data b L (u₁ := u₂) (u₂ := u₂) (v₁ := u₁) (v₂ := w)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun j y hy => (hC j y hy).1)
      (fun j y hy => (hC j y hy).2),
    ← box_schrodinger_alessandrini_identity b hL hw hu₂]
  simp

/-- **Box Borg–Levinson Fourier-mode identity:** under Cauchy-data inclusion (equal DtN maps),
every exact CGO pair `u₁ u₂ = e^{-i ξ · x}` gives `∫_{Q_L} (q₁ - q₂) e^{-i ξ · x} = 0`. -/
theorem box_borg_levinson_fourier_mode_eq (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) {L : ℝ}
    (hL : 0 < L) {lam : ℂ} {q₁ q₂ : Rd 3 → ℂ} (hC : BoxCauchyDataIncl b L q₁ q₂ lam)
    {ξ : Rd 3} {u₁ u₂ : Rd 3 → ℂ} (hu₁ : IsBoxSchrodingerSol b L q₁ lam u₁)
    (hu₂ : IsBoxSchrodingerSol b L q₂ lam u₂)
    (hprod : ∀ x ∈ boxSetND b L, u₁ x * u₂ x = Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :
    boxFourierMode b L (fun x => q₁ x - q₂ x) ξ = 0 := by
  obtain ⟨w, hw, hCw⟩ := hC u₁ hu₁
  have h0 := box_alessandrini_orthogonality_of_cauchy_data b hL hu₁ hu₂ hw hCw
  rw [← h0]
  unfold boxFourierMode
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [mul_assoc, hprod x hx]

/-- **CGO-family version:** if a family of solution pairs has Alessandrini integrals converging
to the Fourier mode (the Sylvester–Uhlmann remainder decay, taken as input), the Fourier mode
of `q₁ - q₂` vanishes. -/
theorem box_borg_levinson_fourier_mode_eq_zero_of_cgo_family
    (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) {L : ℝ} (hL : 0 < L) {lam : ℂ}
    {q₁ q₂ : Rd 3 → ℂ} (hC : BoxCauchyDataIncl b L q₁ q₂ lam) {ξ : Rd 3} {ι : Type*}
    {l : Filter ι} [l.NeBot] (U₁ U₂ : ι → Rd 3 → ℂ)
    (hU₁ : ∀ t, IsBoxSchrodingerSol b L q₁ lam (U₁ t))
    (hU₂ : ∀ t, IsBoxSchrodingerSol b L q₂ lam (U₂ t))
    (hlim : Tendsto (fun t => ∫ x in boxSetND b L, (q₁ x - q₂ x) * U₁ t x * U₂ t x) l
      (𝓝 (boxFourierMode b L (fun x => q₁ x - q₂ x) ξ))) :
    boxFourierMode b L (fun x => q₁ x - q₂ x) ξ = 0 := by
  have h0 : (fun t => ∫ x in boxSetND b L, (q₁ x - q₂ x) * U₁ t x * U₂ t x) = fun _ => 0 := by
    funext t
    obtain ⟨w, hw, hCw⟩ := hC (U₁ t) (hU₁ t)
    exact box_alessandrini_orthogonality_of_cauchy_data b hL (hU₁ t) (hU₂ t) hw hCw
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end ContinuousBox

/-! ### Section 2: discrete / finite-mode box — spectral resolvent, Alessandrini, DFT -/

section DiscreteBox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete Schrödinger operator `H_q = A + diag q` (e.g. `A` a discrete Dirichlet Laplacian). -/
def discreteSchrodinger (A : Matrix V V ℂ) (q : V → ℂ) : Matrix V V ℂ :=
  A + diagonal q

/-- Spectral resolvent built from spectral data `(U, μ)`: `U diag((μ - z)⁻¹) U*`. -/
def spectralResolvent (U : Matrix V V ℂ) (μ : V → ℂ) (z : ℂ) : Matrix V V ℂ :=
  U * diagonal (fun n => (μ n - z)⁻¹) * star U

theorem spectralResolvent_apply (U : Matrix V V ℂ) (μ : V → ℂ) (z : ℂ) (x y : V) :
    spectralResolvent U μ z x y = ∑ n, U x n * (μ n - z)⁻¹ * star (U y n) := by
  rw [spectralResolvent, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]

/-- `(H - z) · spectralResolvent = 1` for a unitary spectral decomposition, `z ∉ {μₙ}`. -/
theorem sub_smul_one_mul_spectralResolvent {H U : Matrix V V ℂ} {μ : V → ℂ} {z : ℂ}
    (hU : star U * U = 1) (hU' : U * star U = 1) (hH : H = U * diagonal μ * star U)
    (hz : ∀ n, μ n ≠ z) :
    (H - z • (1 : Matrix V V ℂ)) * spectralResolvent U μ z = 1 := by
  have hdiag : diagonal (fun n => μ n - z) = diagonal μ - z • (1 : Matrix V V ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hsplit : H - z • (1 : Matrix V V ℂ) = U * diagonal (fun n => μ n - z) * star U := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, hH, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU']
  have hinv : (fun n => (μ n - z) * (μ n - z)⁻¹) = fun _ => (1 : ℂ) :=
    funext fun n => mul_inv_cancel₀ (sub_ne_zero.mpr (hz n))
  rw [hsplit, spectralResolvent]
  calc U * diagonal (fun n => μ n - z) * star U * (U * diagonal (fun n => (μ n - z)⁻¹) * star U)
      = U * (diagonal (fun n => μ n - z) * (star U * U) *
          diagonal (fun n => (μ n - z)⁻¹)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal, hinv, diagonal_one, Matrix.mul_one, hU']

/-- **Discrete spectral resolvent formula:** `(H - z)⁻¹ = U diag((μ - z)⁻¹) U*`. -/
theorem resolvent_eq_spectralResolvent {H U : Matrix V V ℂ} {μ : V → ℂ} {z : ℂ}
    (hU : star U * U = 1) (hU' : U * star U = 1) (hH : H = U * diagonal μ * star U)
    (hz : ∀ n, μ n ≠ z) :
    (H - z • (1 : Matrix V V ℂ))⁻¹ = spectralResolvent U μ z :=
  Matrix.inv_eq_right_inv (sub_smul_one_mul_spectralResolvent hU hU' hH hz)

/-- **Boundary spectral data fix the Weyl matrix:** equal eigenvalues and equal eigenvector
values on `B` give equal resolvent entries on `B × B` at every non-spectral `z`. -/
theorem weyl_eq_of_boundary_spectral_data {H₁ H₂ U₁ U₂ : Matrix V V ℂ} {μ : V → ℂ} {z : ℂ}
    (B : Set V) (hU₁ : star U₁ * U₁ = 1) (hU₁' : U₁ * star U₁ = 1)
    (hU₂ : star U₂ * U₂ = 1) (hU₂' : U₂ * star U₂ = 1)
    (hH₁ : H₁ = U₁ * diagonal μ * star U₁) (hH₂ : H₂ = U₂ * diagonal μ * star U₂)
    (hz : ∀ n, μ n ≠ z) (hB : ∀ b ∈ B, ∀ n, U₁ b n = U₂ b n) :
    ∀ x ∈ B, ∀ y ∈ B,
      (H₁ - z • (1 : Matrix V V ℂ))⁻¹ x y = (H₂ - z • (1 : Matrix V V ℂ))⁻¹ x y := by
  intro x hx y hy
  rw [resolvent_eq_spectralResolvent hU₁ hU₁' hH₁ hz,
    resolvent_eq_spectralResolvent hU₂ hU₂' hH₂ hz,
    spectralResolvent_apply, spectralResolvent_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [hB x hx n, hB y hy n]

omit [DecidableEq V] in
theorem dotProduct_mulVec_symm {G : Matrix V V ℂ} (hG : Gᵀ = G) (v w : V → ℂ) :
    (G *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (G *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG]

omit [Fintype V] in
theorem discreteSchrodinger_sub_transpose {A : Matrix V V ℂ} (hA : Aᵀ = A) (q : V → ℂ)
    (z : ℂ) :
    (discreteSchrodinger A q - z • (1 : Matrix V V ℂ))ᵀ =
      discreteSchrodinger A q - z • (1 : Matrix V V ℂ) := by
  simp [discreteSchrodinger, hA]

/-- **Discrete Alessandrini identity:** for `Aᵀ = A`,
`∑ₓ (q₁ - q₂) u₁ u₂ = ((H₁ - z) u₁) · u₂ - u₁ · ((H₂ - z) u₂)`. -/
theorem discrete_alessandrini_identity {A : Matrix V V ℂ} (hA : Aᵀ = A)
    (q₁ q₂ u₁ u₂ : V → ℂ) (z : ℂ) :
    ∑ x, (q₁ x - q₂ x) * u₁ x * u₂ x =
      ((discreteSchrodinger A q₁ - z • (1 : Matrix V V ℂ)) *ᵥ u₁) ⬝ᵥ u₂ -
        u₁ ⬝ᵥ ((discreteSchrodinger A q₂ - z • (1 : Matrix V V ℂ)) *ᵥ u₂) := by
  have hpt : ∀ (q u : V → ℂ) (x : V),
      ((discreteSchrodinger A q - z • (1 : Matrix V V ℂ)) *ᵥ u) x =
        (A *ᵥ u) x + q x * u x - z * u x := by
    intro q u x
    simp [discreteSchrodinger, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal,
      Matrix.smul_mulVec]
  have hsym : ∑ x, (A *ᵥ u₁) x * u₂ x = ∑ x, u₁ x * (A *ᵥ u₂) x :=
    dotProduct_mulVec_symm hA u₁ u₂
  simp only [dotProduct, hpt]
  rw [← Finset.sum_sub_distrib]
  have key : ∑ x, (((A *ᵥ u₁) x + q₁ x * u₁ x - z * u₁ x) * u₂ x -
      u₁ x * ((A *ᵥ u₂) x + q₂ x * u₂ x - z * u₂ x)) =
        ∑ x, (q₁ x - q₂ x) * u₁ x * u₂ x +
          (∑ x, (A *ᵥ u₁) x * u₂ x - ∑ x, u₁ x * (A *ᵥ u₂) x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [key, hsym, sub_self, add_zero]

/-- **Discrete Alessandrini orthogonality from matched Weyl matrices:** if the resolvents agree
on `B × B`, then `∑ₓ (q₁ - q₂) u₁ u₂ = 0` for every pair of `B`-driven solutions, i.e.
`(H_j - z) u_j` vanishes off `B`. -/
theorem discrete_alessandrini_orthogonality_of_weyl_eq (B : Set V) {A : Matrix V V ℂ}
    (hA : Aᵀ = A) {q₁ q₂ : V → ℂ} {z : ℂ}
    (h₁ : IsUnit (discreteSchrodinger A q₁ - z • (1 : Matrix V V ℂ)).det)
    (h₂ : IsUnit (discreteSchrodinger A q₂ - z • (1 : Matrix V V ℂ)).det)
    (hW : ∀ x ∈ B, ∀ y ∈ B, (discreteSchrodinger A q₁ - z • (1 : Matrix V V ℂ))⁻¹ x y =
      (discreteSchrodinger A q₂ - z • (1 : Matrix V V ℂ))⁻¹ x y)
    {u₁ u₂ : V → ℂ}
    (hf₁ : ∀ x ∉ B, ((discreteSchrodinger A q₁ - z • (1 : Matrix V V ℂ)) *ᵥ u₁) x = 0)
    (hf₂ : ∀ x ∉ B, ((discreteSchrodinger A q₂ - z • (1 : Matrix V V ℂ)) *ᵥ u₂) x = 0) :
    ∑ x, (q₁ x - q₂ x) * u₁ x * u₂ x = 0 := by
  set M₁ := discreteSchrodinger A q₁ - z • (1 : Matrix V V ℂ) with hM₁
  set M₂ := discreteSchrodinger A q₂ - z • (1 : Matrix V V ℂ) with hM₂
  set f₁ := M₁ *ᵥ u₁ with hf₁def
  set f₂ := M₂ *ᵥ u₂ with hf₂def
  have hu₁ : u₁ = M₁⁻¹ *ᵥ f₁ := by
    rw [hf₁def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h₁, Matrix.one_mulVec]
  have hu₂ : u₂ = M₂⁻¹ *ᵥ f₂ := by
    rw [hf₂def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h₂, Matrix.one_mulVec]
  have hsym : (M₁⁻¹)ᵀ = M₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hM₁, discreteSchrodinger_sub_transpose hA]
  rw [discrete_alessandrini_identity hA q₁ q₂ u₁ u₂ z, ← hM₁, ← hM₂, ← hf₁def, ← hf₂def]
  rw [hu₁, dotProduct_mulVec_symm hsym, hu₂, ← dotProduct_sub, ← Matrix.sub_mulVec]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ B
  · have hz : ((M₂⁻¹ - M₁⁻¹) *ᵥ f₂) x = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ B
      · change (M₂⁻¹ - M₁⁻¹) x y * f₂ y = 0
        rw [Matrix.sub_apply, hW x hx y hy, sub_self, zero_mul]
      · rw [hf₂ y hy, mul_zero]
    rw [hz, mul_zero]
  · rw [hf₁ x hx, zero_mul]

/-- **Exact discrete orthogonality (DFT injectivity) on a finite abelian group:** a function
orthogonal to every additive character vanishes. -/
theorem eq_of_forall_addChar_sum_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {c : G → ℂ} (h : ∀ ψ : AddChar G ℂ, ∑ x, c x * ψ x = 0) : c = 0 := by
  classical
  funext y
  have hy : ∑ ψ : AddChar G ℂ, ψ (-y) * (∑ x, c x * ψ x) = (Fintype.card G : ℂ) * c y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hx : ∀ x, ∑ ψ : AddChar G ℂ, ψ (-y) * (c x * ψ x) =
        c x * if x - y = 0 then (Fintype.card G : ℂ) else 0 := by
      intro x
      rw [← AddChar.sum_apply_eq_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hx, mul_ite, mul_zero, sub_eq_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  simp_rw [h, mul_zero, Finset.sum_const_zero] at hy
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hy.symm).resolve_left hcard

/-- The discrete 3D box grid `Fin N₁ × Fin N₂ × Fin N₃` (an additive group mod `Nᵢ`). -/
abbrev Grid3 (N₁ N₂ N₃ : ℕ) : Type := Fin N₁ × Fin N₂ × Fin N₃

/-- **Discrete 3D Fourier-mode uniqueness:** vanishing DFT modes force `q₁ = q₂` on the grid. -/
theorem discrete_box_potential_eq_of_fourier_modes {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {q₁ q₂ : Grid3 N₁ N₂ N₃ → ℂ}
    (h : ∀ ψ : AddChar (Grid3 N₁ N₂ N₃) ℂ, ∑ x, (q₁ x - q₂ x) * ψ x = 0) : q₁ = q₂ := by
  have h0 := eq_of_forall_addChar_sum_eq_zero (c := fun x => q₁ x - q₂ x) h
  funext x
  exact sub_eq_zero.mp (congr_fun h0 x)

/-- **Discrete 3D box Borg–Levinson injectivity:** matching spectral data on `B` (same
eigenvalues, same eigenvector values on `B`) plus `B`-driven solution pairs whose products
realise every DFT mode force `q₁ = q₂`. -/
theorem discrete_box_borg_levinson_injective {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {A : Matrix (Grid3 N₁ N₂ N₃) (Grid3 N₁ N₂ N₃) ℂ} (hA : Aᵀ = A)
    {q₁ q₂ : Grid3 N₁ N₂ N₃ → ℂ} {U₁ U₂ : Matrix (Grid3 N₁ N₂ N₃) (Grid3 N₁ N₂ N₃) ℂ}
    {μ : Grid3 N₁ N₂ N₃ → ℂ} {z : ℂ} (B : Set (Grid3 N₁ N₂ N₃))
    (hU₁ : star U₁ * U₁ = 1) (hU₁' : U₁ * star U₁ = 1)
    (hU₂ : star U₂ * U₂ = 1) (hU₂' : U₂ * star U₂ = 1)
    (hH₁ : discreteSchrodinger A q₁ = U₁ * diagonal μ * star U₁)
    (hH₂ : discreteSchrodinger A q₂ = U₂ * diagonal μ * star U₂)
    (hz : ∀ n, μ n ≠ z) (hdata : ∀ b ∈ B, ∀ n, U₁ b n = U₂ b n)
    (hprod : ∀ ψ : AddChar (Grid3 N₁ N₂ N₃) ℂ, ∃ u₁ u₂ : Grid3 N₁ N₂ N₃ → ℂ,
      (∀ x ∉ B, ((discreteSchrodinger A q₁ - z • (1 : Matrix _ _ ℂ)) *ᵥ u₁) x = 0) ∧
      (∀ x ∉ B, ((discreteSchrodinger A q₂ - z • (1 : Matrix _ _ ℂ)) *ᵥ u₂) x = 0) ∧
      ∀ x, u₁ x * u₂ x = ψ x) :
    q₁ = q₂ := by
  have h₁ := Matrix.isUnit_det_of_right_inverse
    (sub_smul_one_mul_spectralResolvent hU₁ hU₁' hH₁ hz)
  have h₂ := Matrix.isUnit_det_of_right_inverse
    (sub_smul_one_mul_spectralResolvent hU₂ hU₂' hH₂ hz)
  have hW := weyl_eq_of_boundary_spectral_data B hU₁ hU₁' hU₂ hU₂' hH₁ hH₂ hz hdata
  refine discrete_box_potential_eq_of_fourier_modes fun ψ => ?_
  obtain ⟨u₁, u₂, hf₁, hf₂, hp⟩ := hprod ψ
  rw [← discrete_alessandrini_orthogonality_of_weyl_eq B hA h₁ h₂ hW hf₁ hf₂]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hp x]

/-- **Full-grid (finite-mode Galerkin) discrete Borg–Levinson injectivity, zero extra
hypotheses:** equal eigenvalues and equal eigenvectors on the whole grid force `q₁ = q₂`; the
proof goes through the discrete Alessandrini identity and DFT orthogonality. -/
theorem discrete_box_borg_levinson_injective_full {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {A : Matrix (Grid3 N₁ N₂ N₃) (Grid3 N₁ N₂ N₃) ℂ} (hA : Aᵀ = A)
    {q₁ q₂ : Grid3 N₁ N₂ N₃ → ℂ} {U₁ U₂ : Matrix (Grid3 N₁ N₂ N₃) (Grid3 N₁ N₂ N₃) ℂ}
    {μ : Grid3 N₁ N₂ N₃ → ℂ} {z : ℂ}
    (hU₁ : star U₁ * U₁ = 1) (hU₁' : U₁ * star U₁ = 1)
    (hU₂ : star U₂ * U₂ = 1) (hU₂' : U₂ * star U₂ = 1)
    (hH₁ : discreteSchrodinger A q₁ = U₁ * diagonal μ * star U₁)
    (hH₂ : discreteSchrodinger A q₂ = U₂ * diagonal μ * star U₂)
    (hz : ∀ n, μ n ≠ z) (hdata : ∀ b n, U₁ b n = U₂ b n) :
    q₁ = q₂ :=
  discrete_box_borg_levinson_injective hA Set.univ hU₁ hU₁' hU₂ hU₂' hH₁ hH₂ hz
    (fun b _ n => hdata b n)
    (fun ψ => ⟨fun x => ψ x, fun _ => 1, fun x hx => absurd (Set.mem_univ x) hx,
      fun x hx => absurd (Set.mem_univ x) hx, fun _ => mul_one _⟩)

end DiscreteBox

/-! ### Section 3: discrete Gabor STFT phase retrieval over `ℤ/Nℤ` -/

section GaborPhaseRetrieval

variable {N : ℕ} [NeZero N]

/-- Full-window `N`-point discrete Gabor STFT `∑ₙ f(n) conj(g(n - m)) e(-(k n))`. -/
def gaborSTFT (g f : ZMod N → ℂ) (m k : ZMod N) : ℂ :=
  ∑ n : ZMod N, f n * conj (g (n - m)) * ZMod.stdAddChar (-(k * n))

/-- Discrete ambiguity function `∑ₙ f(n) conj(f(n - d)) e(-(l n))`. -/
def ambig (f : ZMod N → ℂ) (d l : ZMod N) : ℂ :=
  ∑ n : ZMod N, f n * conj (f (n - d)) * ZMod.stdAddChar (-(l * n))

/-- Spectrogram correlation `∑ₙ f(n) conj(f(n-d)) g(n-d-m) conj(g(n-m))`. -/
def stftCorrelation (g f : ZMod N → ℂ) (m d : ZMod N) : ℂ :=
  ∑ n : ZMod N, f n * conj (f (n - d)) * g (n - d - m) * conj (g (n - m))

theorem sum_stdAddChar_mul_eq_ite (x : ZMod N) :
    ∑ k : ZMod N, (ZMod.stdAddChar (k * x) : ℂ) = if x = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

theorem conj_stdAddChar (a : ZMod N) :
    conj (ZMod.stdAddChar a : ℂ) = ZMod.stdAddChar (-a) := by
  have h := Circle.coe_inv_eq_conj (ZMod.toCircle a)
  rw [← AddChar.map_neg_eq_inv] at h
  exact h.symm

theorem stdAddChar_neg_mul_eq_pow (k n : ZMod N) :
    (ZMod.stdAddChar (-(k * n)) : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I / N) ^ (k.val * n.val) := by
  have hkn : -(k * n) = (((-(k.val * n.val : ℕ) : ℤ)) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hkn, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sq_norm_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Spectrogram → correlation identity:**
`∑ₖ |V_g f(m,k)|² e(k d) = N ∑ₙ f(n) conj(f(n-d)) g(n-d-m) conj(g(n-m))`. -/
theorem sum_sq_norm_gaborSTFT_mul_char (g f : ZMod N → ℂ) (m d : ZMod N) :
    ∑ k : ZMod N, ((‖gaborSTFT g f m k‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (k * d) =
      (N : ℂ) * stftCorrelation g f m d := by
  have hterm : ∀ k n n' : ZMod N,
      f n * conj (g (n - m)) * (ZMod.stdAddChar (-(k * n)) : ℂ) *
          conj (f n' * conj (g (n' - m)) * (ZMod.stdAddChar (-(k * n')) : ℂ)) *
          (ZMod.stdAddChar (k * d) : ℂ) =
        f n * conj (g (n - m)) * conj (f n') * g (n' - m) *
          ZMod.stdAddChar (k * (n' - n + d)) := by
    intro k n n'
    have he : (ZMod.stdAddChar (k * (n' - n + d)) : ℂ) =
        ZMod.stdAddChar (-(k * n)) * ZMod.stdAddChar (k * n') * ZMod.stdAddChar (k * d) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [he, map_mul, map_mul, Complex.conj_conj, conj_stdAddChar, neg_neg]
    ring
  have hinner : ∀ n : ZMod N, ∑ k : ZMod N, ∑ n' : ZMod N,
      f n * conj (g (n - m)) * conj (f n') * g (n' - m) *
          (ZMod.stdAddChar (k * (n' - n + d)) : ℂ) =
        (N : ℂ) * (f n * conj (f (n - d)) * g (n - d - m) * conj (g (n - m))) := by
    intro n
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stdAddChar_mul_eq_ite, mul_ite, mul_zero]
    have hiff : ∀ n' : ZMod N, (n' - n + d = 0) ↔ (n' = n - d) := fun n' => by
      constructor
      · intro h; linear_combination h
      · intro h; rw [h]; ring
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [sq_norm_eq_mul_conj, gaborSTFT, map_sum, Finset.sum_mul_sum, Finset.sum_mul, hterm]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [stftCorrelation, Finset.mul_sum]

/-- **Correlation → ambiguity factorisation:** the DFT in `m` of the spectrogram correlation is
`ambig f d l * conj (ambig g d l)`. -/
theorem sum_char_mul_stftCorrelation (g f : ZMod N → ℂ) (d l : ZMod N) :
    ∑ m : ZMod N, (ZMod.stdAddChar (-(l * m)) : ℂ) * stftCorrelation g f m d =
      ambig f d l * conj (ambig g d l) := by
  simp_rw [stftCorrelation, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [ambig, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun m => ?_
  simp only [Equiv.subLeft_apply, map_mul, Complex.conj_conj, conj_stdAddChar, neg_neg]
  rw [show n - m - d = n - d - m by ring,
    show -(l * m) = -(l * n) + l * (n - m) by ring, AddChar.map_add_eq_mul]
  ring

/-- **Ambiguity inversion in `l`:** `∑ₗ ambig f d l · e(l n₀) = N f(n₀) conj(f(n₀ - d))`. -/
theorem sum_ambig_mul_char (f : ZMod N → ℂ) (d n₀ : ZMod N) :
    ∑ l : ZMod N, ambig f d l * ZMod.stdAddChar (l * n₀) =
      (N : ℂ) * (f n₀ * conj (f (n₀ - d))) := by
  have hterm : ∀ l n : ZMod N,
      f n * conj (f (n - d)) * (ZMod.stdAddChar (-(l * n)) : ℂ) * ZMod.stdAddChar (l * n₀) =
        f n * conj (f (n - d)) * ZMod.stdAddChar (l * (n₀ - n)) := by
    intro l n
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(l * n) + l * n₀ = l * (n₀ - n) by ring]
  simp_rw [ambig, Finset.sum_mul, hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_stdAddChar_mul_eq_ite, mul_ite, mul_zero, sub_eq_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **Global-phase lemma:** equal outer products `f₁ f₁* = f₂ f₂*` give `f₂ = c f₁`, `‖c‖ = 1`. -/
theorem exists_phase_of_outer_eq {ι : Type*} {f₁ f₂ : ι → ℂ}
    (h : ∀ n n', f₁ n * conj (f₁ n') = f₂ n * conj (f₂ n')) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n, f₂ n = c * f₁ n := by
  by_cases hz : ∀ n, f₁ n = 0
  · refine ⟨1, norm_one, fun n => ?_⟩
    have h' := h n n
    rw [hz n, zero_mul, Complex.mul_conj, eq_comm, Complex.ofReal_eq_zero,
      Complex.normSq_eq_zero] at h'
    rw [h', hz n, mul_zero]
  · simp only [not_forall] at hz
    obtain ⟨n₀, hn₀⟩ := hz
    have h0 := h n₀ n₀
    have hnorm : ‖f₂ n₀‖ = ‖f₁ n₀‖ := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq] at h0
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h0.symm
    refine ⟨f₂ n₀ / f₁ n₀, ?_, fun n => ?_⟩
    · rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hn₀)]
    · have h1 := h n n₀
      have hc : conj (f₁ n₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hn₀
      rw [div_mul_eq_mul_div, eq_div_iff hn₀]
      apply mul_right_cancel₀ hc
      linear_combination (f₂ n) * h0 - (f₂ n₀) * h1

/-- **Discrete Gabor phase retrieval, uniqueness up to global phase:** if the window ambiguity
never vanishes and the spectrograms `|V_g f₁|² = |V_g f₂|²` agree, then `f₂ = c f₁`, `‖c‖ = 1`. -/
theorem gabor_phase_retrieval_unique {g f₁ f₂ : ZMod N → ℂ} (hg : ∀ d l, ambig g d l ≠ 0)
    (h : ∀ m k, ‖gaborSTFT g f₁ m k‖ ^ 2 = ‖gaborSTFT g f₂ m k‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n, f₂ n = c * f₁ n := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hC : ∀ m d, stftCorrelation g f₁ m d = stftCorrelation g f₂ m d := by
    intro m d
    have h1 := sum_sq_norm_gaborSTFT_mul_char g f₁ m d
    have h2 := sum_sq_norm_gaborSTFT_mul_char g f₂ m d
    have hm : ∀ k, ‖gaborSTFT g f₁ m k‖ ^ 2 = ‖gaborSTFT g f₂ m k‖ ^ 2 := h m
    simp only [hm] at h1
    exact mul_left_cancel₀ hN (h1.symm.trans h2)
  have hA : ∀ d l, ambig f₁ d l = ambig f₂ d l := by
    intro d l
    have h1 := sum_char_mul_stftCorrelation g f₁ d l
    have h2 := sum_char_mul_stftCorrelation g f₂ d l
    have hm : ∀ m, stftCorrelation g f₁ m d = stftCorrelation g f₂ m d := fun m => hC m d
    simp only [hm] at h1
    exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (hg d l)) (h1.symm.trans h2)
  have hO : ∀ n n', f₁ n * conj (f₁ n') = f₂ n * conj (f₂ n') := by
    intro n n'
    have h1 := sum_ambig_mul_char f₁ (n - n') n
    have h2 := sum_ambig_mul_char f₂ (n - n') n
    have hl : ∀ l, ambig f₁ (n - n') l = ambig f₂ (n - n') l := fun l => hA (n - n') l
    simp only [hl] at h1
    rw [sub_sub_cancel] at h1 h2
    exact mul_left_cancel₀ hN (h1.symm.trans h2)
  exact exists_phase_of_outer_eq hO

/-- Explicit window `g = 1 + δ₀` (`g(0) = 2`, `g(j) = 1` otherwise). -/
def oddWindow (N : ℕ) [NeZero N] : ZMod N → ℂ := fun n => if n = 0 then 2 else 1

/-- Closed form `ambig (1 + δ₀) d l = N·[l = 0] + 1 + e(-(l d)) + [d = 0]`. -/
theorem ambig_oddWindow (d l : ZMod N) :
    ambig (oddWindow N) d l =
      (if l = 0 then (N : ℂ) else 0) + 1 + ZMod.stdAddChar (-(l * d)) +
        if d = 0 then 1 else 0 := by
  have hpt : ∀ n : ZMod N,
      oddWindow N n * conj (oddWindow N (n - d)) * (ZMod.stdAddChar (-(l * n)) : ℂ) =
        ZMod.stdAddChar (n * -l) + (if n = 0 then (ZMod.stdAddChar (-(l * n)) : ℂ) else 0) +
          (if n = d then (ZMod.stdAddChar (-(l * n)) : ℂ) else 0) +
          if n = 0 then (if d = 0 then (ZMod.stdAddChar (-(l * n)) : ℂ) else 0) else 0 := by
    intro n
    have hneg : n * -l = -(l * n) := by ring
    rw [hneg]
    by_cases h0 : n = 0 <;> by_cases hd : n = d
    · subst h0; subst hd; norm_num [oddWindow, map_ofNat]
    · subst h0
      have hd' : d ≠ 0 := fun h => hd h.symm
      norm_num [oddWindow, hd, hd']
    · subst hd; simp [oddWindow, h0, map_ofNat, two_mul]
    · have : n - d ≠ 0 := sub_ne_zero.mpr hd
      simp [oddWindow, h0, hd, this]
  rw [ambig]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_stdAddChar_mul_eq_ite]
  simp [Finset.sum_ite_eq', neg_eq_zero]

theorem stdAddChar_ne_neg_one_of_odd (hN : Odd N) (a : ZMod N) :
    (ZMod.stdAddChar a : ℂ) ≠ -1 := by
  intro h
  have h1 : (ZMod.stdAddChar a : ℂ) ^ N = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  rw [h, hN.neg_one_pow] at h1
  norm_num at h1

/-- **Explicit frame witness:** for every odd `N`, the window `1 + δ₀` has nowhere-vanishing
ambiguity function. -/
theorem ambig_oddWindow_ne_zero (hN : Odd N) (d l : ZMod N) : ambig (oddWindow N) d l ≠ 0 := by
  rw [ambig_oddWindow]
  by_cases hl : l = 0
  · subst hl
    have hval : (N : ℂ) + 1 + 1 + (if d = 0 then (1 : ℂ) else 0) =
        ((N + 2 + if d = 0 then 1 else 0 : ℕ) : ℂ) := by
      split_ifs <;> push_cast <;> ring
    simp only [ite_true, zero_mul, neg_zero, AddChar.map_zero_eq_one]
    rw [hval]
    exact Nat.cast_ne_zero.mpr (by split_ifs <;> omega)
  · simp only [hl, ite_false, zero_add]
    by_cases hd : d = 0
    · subst hd
      simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, ite_true]
      norm_num
    · simp only [hd, ite_false, add_zero]
      intro h
      exact stdAddChar_ne_neg_one_of_odd hN _ (by linear_combination h)

/-- Minimal explicit witness at `N = 3`: `g = (2, 1, 1)` has nowhere-vanishing ambiguity. -/
theorem ambig_oddWindow_three_ne_zero (d l : ZMod 3) : ambig (oddWindow 3) d l ≠ 0 :=
  ambig_oddWindow_ne_zero (by decide) d l

/-- **Phase retrieval with the explicit window, every odd `N`:** spectrograms with window
`1 + δ₀` determine `f` up to a global unimodular phase. -/
theorem gabor_phase_retrieval_oddWindow (hN : Odd N) {f₁ f₂ : ZMod N → ℂ}
    (h : ∀ m k, ‖gaborSTFT (oddWindow N) f₁ m k‖ ^ 2 = ‖gaborSTFT (oddWindow N) f₂ m k‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n, f₂ n = c * f₁ n :=
  gabor_phase_retrieval_unique (ambig_oddWindow_ne_zero hN) h

end GaborPhaseRetrieval

end MathlibExt.Analysis.Scattering.SpectralInjectivity3D
