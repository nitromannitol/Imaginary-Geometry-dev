import IGBlueprint.Lib.N35_1Inversion
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! 35.1: from the height test and one swept ball to equality of the two fields. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical Manifold ContDiff

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {Ω : Type} [MeasurableSpace Ω]

/-- A field which vanishes on a ball around every point of the window is zero. -/
theorem fld_eq_zero_of_balls {U : Window} (D : Fld U)
    (h : ∀ p ∈ points U, ∃ r : ℝ, 0 < r ∧ Represents D (Metric.ball p r) (fun _ => 0))
    (φ : Test U) : D φ = 0 := by
  choose r hr hrep using fun p : points U => h p.1 p.2
  have hcover : tsupport (φ : ℂ → ℝ) ⊆ ⋃ p : points U, Metric.ball p.1 (r p) := by
    intro v hv
    have hvU : v ∈ points U := φ.tsupport_subset hv
    exact mem_iUnion.2 ⟨⟨v, hvU⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport (φ : ℂ → ℝ)) (fun p : points U => Metric.ball p.1 (r p))
    (fun _ => Metric.isOpen_ball) hcover
  set I := (ρ.locallyFinite.closure.finite_nonempty_inter_compact
    φ.hasCompactSupport.isCompact).toFinset with hI
  have hs : ∀ p : points U, ContDiff ℝ ∞ (ρ p) := fun p =>
    contMDiff_iff_contDiff.1 (ρ p).contMDiff
  let ψ : points U → Test U := fun p =>
    ⟨fun v => φ v * ρ p v, φ.contDiff.mul (hs p), φ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  have hsum : φ = ∑ p ∈ I, ψ p := by
    refine DFunLike.ext _ _ fun v => ?_
    have e : (∑ p ∈ I, ψ p) v = ∑ p ∈ I, φ v * ρ p v := by
      induction I using Finset.induction_on with
      | empty => rfl
      | insert p s hp ih =>
          rw [Finset.sum_insert hp, Finset.sum_insert hp, ← ih]
          rfl
    rw [e, ← Finset.mul_sum]
    by_cases hv : v ∈ tsupport (φ : ℂ → ℝ)
    · have hsub : Function.support (fun p => ρ p v) ⊆ (I : Set (points U)) := by
        intro p hp
        exact (Set.Finite.mem_toFinset _).2 ⟨v, subset_closure hp, hv⟩
      have h1 := ρ.sum_eq_one hv
      rw [finsum_eq_sum_of_support_subset _ hsub] at h1
      rw [h1, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hv, zero_mul]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 := hrep p (ψ p) (tsupport_mul_subset_right.trans (hρ p))
  simpa using h1

theorem local351 (a : ℂ) (R : ℝ) (hr : 0 < R) (w : ℕ → ℂ)
    (hw : range w = dyadicSeeds (ext351 a R))
    (A B : TreeSample (ext351 a R) Ω) (x : Ω)
    (hh : A.heightTest B w 2 x)
    (hj : ∃ j : ℤ, ∀ i, Outer351 a R (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = j)
    (hc : ∀ i, ¬ Outer351 a R (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = 0)
    (hs : ∃ (o : ℂ) (s : ℝ), 0 < s ∧ Metric.ball o s ⊆ points (ext351 a R) ∧
      (∀ i, w i ∈ Metric.ball o s → Outer351 a R (A.additional w x) i) ∧
      Represents (A.field x - B.field x) (Metric.ball o s) (fun _ => 0)) :
    A.field x = B.field x := by
  obtain ⟨o, s, hs0, hsU, hout, hzero⟩ := hs
  obtain ⟨j, hj⟩ := hj
  have hj0 : j = 0 := by
    have h1 := hh o s hs0 hsU j fun i hi => hj i (hout i hi)
    let b : ContDiffBump o := ⟨s / 4, s / 2, by positivity, by linarith⟩
    have hsub : tsupport (b.normed volume) ⊆ Metric.ball o s := by
      rw [b.tsupport_normed_eq]
      exact Metric.closedBall_subset_ball (by change s / 2 < s; linarith)
    let ψ : Test (ext351 a R) :=
      ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
        hsub.trans hsU⟩
    have h2 := h1 ψ hsub
    have h3 := hzero ψ hsub
    rw [h2] at h3
    have h4 : ∫ v, period 2 * (j : ℝ) * ψ v = period 2 * j := by
      change ∫ v, period 2 * (j : ℝ) * b.normed volume v = _
      rw [integral_const_mul, b.integral_normed, mul_one]
    have h5 : ∫ v : ℂ, (0 : ℝ) * ψ v = 0 := by simp
    rw [h4, h5] at h3
    have hp : (0 : ℝ) < period 2 := mul_pos Real.two_pi_pos chi_two_pos
    exact_mod_cast (mul_eq_zero.1 h3).resolve_left hp.ne'
  have hJ : ∀ i, (A.bankIndex w x - B.bankIndex w x) i = 0 := fun i => by
    by_cases hi : Outer351 a R (A.additional w x) i
    · rw [hj i hi, hj0]
    · exact hc i hi
  have hD : ∀ φ : Test (ext351 a R), (A.field x - B.field x) φ = 0 := by
    refine fld_eq_zero_of_balls _ fun p hp => ?_
    obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1 (ext351 a R).isOpen p hp
    refine ⟨t, ht, ?_⟩
    have h1 := hh p t ht htU 0 fun i _ => hJ i
    simpa using h1
  refine N25_2.fld_ext fun φ => ?_
  exact sub_eq_zero.1 (hD φ)

end IGBlueprint.Lib.N35_1
