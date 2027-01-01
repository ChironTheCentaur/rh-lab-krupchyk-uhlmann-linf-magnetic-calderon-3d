/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory Metric

namespace KrupchykUhlmannMagneticCalderon3DChallenge

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Partial derivative `∂ⱼ φ`. -/
noncomputable def pd (j : Fin 3) (φ : R3 → ℂ) (x : R3) : ℂ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- Smooth test functions with compact support inside `ball 0 R'`. -/
def IsTestIn (R' : ℝ) (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : R3) R'

/-- Smooth compactly supported test functions on `ℝ³`. -/
def IsTest (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- Bounded potentials supported in `closedBall 0 R`: `f ∈ L^∞(ℝ³)`, `f = 0` a.e. off the ball. -/
def IsBddMagPot (R : ℝ) (f : R3 → ℂ) : Prop :=
  MemLp f ⊤ volume ∧ ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0

/-- `u ∈ H¹(ball 0 R')` with weak gradient `G`: `u, Gⱼ ∈ L²(ball 0 R')` and
`∫ u ∂ⱼφ = -∫ Gⱼ φ` for every test `φ` supported in the ball. -/
def HasWeakGradIn (R' : ℝ) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  MemLp u 2 (volume.restrict (ball (0 : R3) R')) ∧
  (∀ j, MemLp (G j) 2 (volume.restrict (ball (0 : R3) R'))) ∧
  ∀ φ, IsTestIn R' φ → ∀ j, ∫ x, u x * pd j φ x = -∫ x, G j x * φ x

/-- Weak `H¹` solutions of `L_{A,q} u = ∑ⱼ (Dⱼ + Aⱼ)² u + q u = 0` in `ball 0 R'`, `D = -i∇`:
`∑ⱼ ∫ (Dⱼu + Aⱼu)(-Dⱼφ + Aⱼφ) + ∫ q u φ = 0` for every test `φ`. -/
def IsMagSol (R' : ℝ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (u : R3 → ℂ) : Prop :=
  ∃ G : Fin 3 → R3 → ℂ, HasWeakGradIn R' u G ∧ ∀ φ, IsTestIn R' φ →
    (∑ j, ∫ x, (-Complex.I * G j x + A j x * u x) * (Complex.I * pd j φ x + A j x * φ x)) +
      ∫ x, q x * u x * φ x = 0

/-- Exterior form of Cauchy-data inclusion: every solution for `(A₁, q₁)` on `ball 0 R'` agrees
a.e. on the shell `ball 0 R' \ closedBall 0 R` with a solution for `(A₂, q₂)`. -/
def ExteriorMagDataSubset (R R' : ℝ) (A₁ : Fin 3 → R3 → ℂ) (q₁ : R3 → ℂ)
    (A₂ : Fin 3 → R3 → ℂ) (q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsMagSol R' A₁ q₁ u₁ → ∃ u₂, IsMagSol R' A₂ q₂ u₂ ∧
    ∀ᵐ x ∂volume, x ∈ ball (0 : R3) R' → x ∉ closedBall (0 : R3) R → u₂ x = u₁ x

/-- `curl A₁ = curl A₂` as distributions on `ℝ³`: `∂ⱼ Wₖ = ∂ₖ Wⱼ` for `W = A₁ - A₂`. -/
def CurlEqDistr (A₁ A₂ : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ, IsTest φ → ∀ j k : Fin 3,
    ∫ x, (A₁ k x - A₂ k x) * pd j φ x = ∫ x, (A₁ j x - A₂ j x) * pd k φ x

/-- **Theorem 1 (Krupchyk–Uhlmann 2014, Theorem 1.1, `n = 3`, exterior Cauchy-data form):**
For complex `L^∞` magnetic potentials `A₁, A₂` and electric potentials `q₁, q₂` supported a.e.
in `closedBall 0 R`, and any `R' > R`: one-way exterior Cauchy-data inclusion implies
`curl A₁ = curl A₂` as distributions on `ℝ³` and `q₁ = q₂` a.e., with no smallness, no
regularity beyond `L^∞`, and no Dirichlet-eigenvalue hypothesis. -/
theorem krupchyk_uhlmann_linf_magnetic_calderon_uniqueness_3d
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    CurlEqDistr A₁ A₂ ∧ q₁ =ᵐ[volume] q₂ := by
  sorry

/-- **Theorem 2 (Exact Smooth Gauge Invariance of Weak Solutions and Exterior Cauchy Data):**
For any bounded complex potentials `(A, q)` supported a.e. in `closedBall 0 R` and any smooth
gauge potential `ψ : R3 → ℂ` with `tsupport ψ ⊆ closedBall 0 R`, setting
`A' j x = A j x + ∂ⱼ ψ x` preserves `IsBddMagPot R`, leaves exterior Cauchy data invariant in
both directions, and maps weak solutions via `u ↦ e^{-iψ} u`. -/
theorem smooth_gauge_invariance_exterior_data_3d
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {A : Fin 3 → R3 → ℂ} {q ψ : R3 → ℂ}
    (hA : ∀ j, IsBddMagPot R (A j)) (hq : IsBddMagPot R q)
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ closedBall (0 : R3) R) :
    let A' : Fin 3 → R3 → ℂ := fun j x => A j x + pd j ψ x
    (∀ j, IsBddMagPot R (A' j)) ∧
    ExteriorMagDataSubset R R' A q A' q ∧
    ExteriorMagDataSubset R R' A' q A q ∧
    ∀ u, IsMagSol R' A q u → IsMagSol R' A' q (fun x => Complex.exp (-Complex.I * ψ x) * u x) := by
  sorry

/-- **Theorem 3 (Non-Vacuity & Sharpness of Gauge Obstruction Witness):**
For every `0 < R < R'`, there exist bounded complex potentials `(A₁, q)` and `(A₂, q)` supported
a.e. in `closedBall 0 R` and a weak solution `u₂` for `(A₂, q)` such that:
(1) `A₁, A₂, q` satisfy `IsBddMagPot R`;
(2) `(A₁, q)` and `(A₂, q)` have identical exterior Cauchy data in both directions;
(3) `A₁` and `A₂` do NOT agree a.e. (proving curl-only recovery is sharp); and
(4) `u₂` is a weak solution of `L_{A₂,q} u₂ = 0` on `ball 0 R'` that is non-zero on that ball:
`¬ (u₂ =ᵐ[volume.restrict (ball (0 : R3) R')] 0)`, i.e. `u₂` is not almost everywhere zero
on `ball 0 R'` (the domain where the equation holds), not merely non-zero somewhere on `ℝ³`. -/
theorem concrete_nontrivial_gauge_pair_witness_3d
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') :
    ∃ (A₁ A₂ : Fin 3 → R3 → ℂ) (q u₂ : R3 → ℂ),
      (∀ j, IsBddMagPot R (A₁ j)) ∧ (∀ j, IsBddMagPot R (A₂ j)) ∧ IsBddMagPot R q ∧
      ExteriorMagDataSubset R R' A₁ q A₂ q ∧ ExteriorMagDataSubset R R' A₂ q A₁ q ∧
      ¬ (∀ j, A₁ j =ᵐ[volume] A₂ j) ∧
      IsMagSol R' A₂ q u₂ ∧ ¬ (u₂ =ᵐ[volume.restrict (ball (0 : R3) R')] 0) := by
  sorry

end KrupchykUhlmannMagneticCalderon3DChallenge
