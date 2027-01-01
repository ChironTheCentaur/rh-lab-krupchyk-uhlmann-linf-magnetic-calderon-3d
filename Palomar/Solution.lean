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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D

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

theorem krupchyk_uhlmann_linf_magnetic_calderon_uniqueness_3d
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    CurlEqDistr A₁ A₂ ∧ q₁ =ᵐ[volume] q₂ :=
  MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.krupchykUhlmannUniqueness3D
    R R' hR hRR' A₁ A₂ q₁ q₂ hA₁ hA₂ hq₁ hq₂ hdata

private lemma pd_eq (j : Fin 3) (φ : R3 → ℂ) (x : R3) :
    pd j φ x = MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.pd j φ x := rfl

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
  intro A'
  have hψ_test : MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.IsTest ψ :=
    ⟨hψ_cd, hψ_supp⟩
  obtain ⟨M, _, hM⟩ :=
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.exists_bound_test hψ_test
  have hψ_h1 :=
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isGlobalH1_of_test hψ_test
  have hG : MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.IsGaugePot
      R M ψ (fun j => pd j ψ) :=
    { meas := hψ_cd.continuous.stronglyMeasurable
      bound := fun x => (hM x).1
      zero := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
        not_le.mpr hx (mem_closedBall_zero_iff.mp (hψ_sub hm))
      wmeas := fun j =>
        (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.continuous_pd hψ_cd j).stronglyMeasurable
      wbound := fun j x => (hM x).2 j
      wzero := fun j x hx =>
        MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.pd_eq_zero_of_notMem_tsupport
          (fun hm => hx (hψ_sub hm)) j
      grad := hψ_h1.2.2 }
  have hGneg : MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.IsGaugePot
      R M (fun x => -ψ x) (fun j x => -pd j ψ x) :=
    { meas := hψ_cd.continuous.neg.stronglyMeasurable
      bound := fun x => by simpa using (hM x).1
      zero := fun x hx => by simp [hG.zero x hx]
      wmeas := fun j =>
        (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.continuous_pd hψ_cd j).neg.stronglyMeasurable
      wbound := fun j x => by rw [norm_neg, pd_eq]; exact (hM x).2 j
      wzero := fun j x hx => by simp [hG.wzero j x hx]
      grad := fun φ hφ k => by
        have h := hψ_h1.2.2 φ hφ k
        simp_rw [← pd_eq] at h
        have h1 : (∫ x, (-ψ x) * pd k φ x) = -(∫ x, ψ x * pd k φ x) := by
          rw [← integral_neg]; congr 1; funext x; ring
        have h2 : (∫ x, (-pd k ψ x) * φ x) = -(∫ x, pd k ψ x * φ x) := by
          rw [← integral_neg]; congr 1; funext x; ring
        simp_rw [← pd_eq]
        rw [h1, h2, h] }
  have hA' : ∀ j, IsBddMagPot R (A' j) := fun j => by
    refine ⟨(hA j).1.add (MeasureTheory.memLp_top_of_bound (hG.wmeas j).aestronglyMeasurable M
      (Filter.Eventually.of_forall (hG.wbound j))), ?_⟩
    filter_upwards [(hA j).2] with x hx hnx
    simp [A', hx hnx, hG.wzero j x hnx]
  have hsol_fwd : ∀ u, IsMagSol R' A q u →
      IsMagSol R' A' q (fun x => Complex.exp (-Complex.I * ψ x) * u x) := fun u hu =>
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isMagSol_gauge
      hG (fun j => (hA j).1) (fun j x => by simp [A']) hq.1 hu
  have hsol_bwd : ∀ u, IsMagSol R' A' q u →
      IsMagSol R' A q (fun x => Complex.exp (-Complex.I * (-ψ x)) * u x) := fun u hu =>
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isMagSol_gauge
      hGneg (fun j => (hA' j).1) (fun j x => by simp [A']) hq.1 hu
  refine ⟨hA', ?_, ?_, hsol_fwd⟩
  · intro u₁ hu₁
    refine ⟨fun x => Complex.exp (-Complex.I * ψ x) * u₁ x, hsol_fwd u₁ hu₁,
      Filter.Eventually.of_forall fun x _ hxc => ?_⟩
    have hx : R < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hxc)
    dsimp only
    rw [hG.zero x hx]; simp
  · intro u₁ hu₁
    refine ⟨fun x => Complex.exp (-Complex.I * (-ψ x)) * u₁ x, hsol_bwd u₁ hu₁,
      Filter.Eventually.of_forall fun x _ hxc => ?_⟩
    have hx : R < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hxc)
    dsimp only
    rw [hG.zero x hx]; simp

theorem concrete_nontrivial_gauge_pair_witness_3d
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') :
    ∃ (A₁ A₂ : Fin 3 → R3 → ℂ) (q u₂ : R3 → ℂ),
      (∀ j, IsBddMagPot R (A₁ j)) ∧ (∀ j, IsBddMagPot R (A₂ j)) ∧ IsBddMagPot R q ∧
      ExteriorMagDataSubset R R' A₁ q A₂ q ∧ ExteriorMagDataSubset R R' A₂ q A₁ q ∧
      ¬ (∀ j, A₁ j =ᵐ[volume] A₂ j) ∧
      IsMagSol R' A₂ q u₂ ∧ ¬ (u₂ =ᵐ[volume.restrict (ball (0 : R3) R')] 0) := by
  have hR3 : (0 : ℝ) < R / 3 := by linarith
  have hR23 : R / 3 < 2 * R / 3 := by linarith
  let ψ : R3 → ℂ := MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.cutoff hR3 hR23
  let A₁ : Fin 3 → R3 → ℂ := 0
  let q : R3 → ℂ := 0
  let A₂ : Fin 3 → R3 → ℂ := fun j x => A₁ j x + pd j ψ x
  have hA₁ : ∀ j, IsBddMagPot R (A₁ j) := fun _ =>
    ⟨MemLp.zero, Filter.Eventually.of_forall fun _ _ => rfl⟩
  have hq : IsBddMagPot R q :=
    ⟨MemLp.zero, Filter.Eventually.of_forall fun _ _ => rfl⟩
  have hψ_sub : tsupport ψ ⊆ closedBall (0 : R3) R :=
    (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.tsupport_cutoff hR3 hR23).trans
      (Metric.closedBall_subset_closedBall (by linarith))
  obtain ⟨hA₂, hdata12, hdata21, hmap⟩ :=
    smooth_gauge_invariance_exterior_data_3d hR hRR' hA₁ hq
      (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.contDiff_cutoff hR3 hR23)
      (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.hasCompactSupport_cutoff hR3 hR23)
      hψ_sub
  have hu₁ : IsMagSol R' A₁ q (fun _ => (1 : ℂ)) := by
    have hR' : (0 : ℝ) < R' := hR.trans hRR'
    have hR'1 : R' < R' + 1 := by linarith
    let χ : R3 → ℂ := MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.cutoff hR' hR'1
    haveI : IsFiniteMeasure (volume.restrict (ball (0 : R3) R')) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ⟨0, ⟨MeasureTheory.memLp_const (1 : ℂ), fun _ => MemLp.zero, fun φ hφ j => ?_⟩,
      fun φ _ => by simp [A₁, q]⟩
    have h1 := (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isGlobalH1_of_test
      ⟨MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.contDiff_cutoff hR' hR'1,
       MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.hasCompactSupport_cutoff hR' hR'1⟩).2.2
      φ ⟨hφ.1, hφ.2.1⟩ j
    change (∫ x, χ x * pd j φ x) = -∫ x, pd j χ x * φ x at h1
    have hlhs : (∫ x, (1 : ℂ) * pd j φ x) = ∫ x, χ x * pd j φ x := by
      congr 1; funext x
      by_cases hx : x ∈ tsupport φ
      · dsimp only [χ]
        rw [MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.cutoff_eq_one hR' hR'1
          (Metric.ball_subset_closedBall (hφ.2.2 hx))]
      · rw [pd_eq, MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.pd_eq_zero_of_notMem_tsupport hx j]
        ring
    have hrhs : (∫ x, pd j χ x * φ x) = 0 := by
      have hz : ∀ x, pd j χ x * φ x = 0 := fun x => by
        by_cases hx : x ∈ tsupport φ
        · dsimp only [χ]
          rw [pd_eq, MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.pd_cutoff_eq_zero hR' hR'1
            (hφ.2.2 hx), zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      simp_rw [hz]
      exact integral_zero _ _
    rw [hlhs, h1, hrhs, neg_zero]
    simp
  let u₂ : R3 → ℂ := fun x => Complex.exp (-Complex.I * ψ x) * 1
  have hu₂ : IsMagSol R' A₂ q u₂ := hmap (fun _ => 1) hu₁
  have hu2_ne : ¬ (u₂ =ᵐ[volume.restrict (ball (0 : R3) R')] 0) := by
    intro h0
    have hfalse : ∀ᵐ x ∂(volume.restrict (ball (0 : R3) R')), False := by
      filter_upwards [h0] with x hx
      have hne : u₂ x ≠ 0 := by simp [u₂, Complex.exp_ne_zero]
      exact hne hx
    have hvol : (volume : Measure R3) (ball (0 : R3) R') = 0 := by
      first
        | exact Measure.restrict_eq_zero.mp
            (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse))
        | (have hz := MeasureTheory.ae_iff.mp hfalse
           rw [Measure.restrict_apply' measurableSet_ball] at hz
           simpa using hz)
        | (have hz := MeasureTheory.ae_iff.mp hfalse
           simpa using hz)
    have hpos : (0 : ENNReal) < (volume : Measure R3) (ball (0 : R3) R') :=
      Metric.measure_ball_pos volume 0 (hR.trans hRR')
    exact hpos.ne' hvol
  have hA_ne : ¬ (∀ j, A₁ j =ᵐ[volume] A₂ j) := by
    intro h
    have hpd : ∀ j x, pd j ψ x = 0 := fun j x => by
      have hA2_eq : A₂ j = pd j ψ := funext fun y => by simp [A₂, A₁]
      have hcont : Continuous (A₂ j) := by
        rw [hA2_eq]
        exact MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.continuous_pd
          (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.contDiff_cutoff hR3 hR23) j
      have heq : A₁ j = A₂ j := (continuous_const.ae_eq_iff_eq volume hcont).mp (h j)
      have hx := congrFun heq x
      simp [A₁, A₂] at hx
      exact hx.symm
    let p : R3 := R • (EuclideanSpace.basisFun (Fin 3) ℝ) 0
    have hconst : ψ p = ψ 0 :=
      (convex_univ (𝕜 := ℝ) (E := R3)).is_const_of_fderivWithin_eq_zero
        (fun x _ => ((MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.contDiff_cutoff
          hR3 hR23).differentiable (by simp) x).differentiableWithinAt)
        (fun x _ => by
          rw [fderivWithin_univ]
          ext v
          rw [ContinuousLinearMap.zero_apply,
            MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.fderiv_apply_eq_sum]
          simp_rw [← pd_eq, hpd]
          simp)
        (Set.mem_univ _) (Set.mem_univ _)
    have hψ0 : ψ 0 = 1 :=
      MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.cutoff_eq_one hR3 hR23
        (by simp [Metric.mem_closedBall, hR3.le])
    have hnorm : ‖p‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR.le,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, mul_one]
    have hnotmem : p ∉ closedBall (0 : R3) (2 * R / 3) := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; linarith
    have hψR : ψ p = 0 :=
      MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.cutoff_eq_zero hR3 hR23 hnotmem
    rw [hψR, hψ0] at hconst
    exact zero_ne_one hconst
  exact ⟨A₁, A₂, q, u₂, hA₁, hA₂, hq, hdata12, hdata21, hA_ne, hu₂, hu2_ne⟩

end KrupchykUhlmannMagneticCalderon3DChallenge
