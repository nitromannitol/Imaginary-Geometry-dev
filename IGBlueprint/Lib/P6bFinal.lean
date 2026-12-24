import IGBlueprint.Lib.P6bJoined
import IGBlueprint.Lib.P6bMarked
import IGBlueprint.Lib.P6bCouple
import IGBlueprint.Lib.P6bExits
import IGBlueprint.Lib.P6bDiv
import IGBlueprint.Lib.P6bGrowth
import IGBlueprint.Lib.P6bStay
import IGBlueprint.Lib.P6bCircle
import IGBlueprint.Lib.P6bMerge
import IGBlueprint.Lib.N35_1Local

/-!
The assembly.  The statement of row P6b (IG IV Theorem 1.10 at `kappa = 2`, compact complement),
with the shared statements of the other parts as hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_1 LQGMetric

variable {Ω : Type} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Equal integers on the escaping lines, equal marks on the others and one disk on which the two
fields agree give equal fields. -/
theorem local_eq (U : Window) (a : ℂ) (w : ℕ → ℂ) (A B : TreeSample U Ω) (x : Ω)
    (hh : A.heightTest B w 2 x)
    (hj : ∃ j : ℤ, ∀ i, Esc U a (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = j)
    (hc : ∀ i, ¬ Esc U a (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = 0)
    (hs : ∃ (o : ℂ) (s : ℝ), 0 < s ∧ Metric.ball o s ⊆ points U ∧
      (∀ i, w i ∈ Metric.ball o s → Esc U a (A.additional w x) i) ∧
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
    let ψ : Test U :=
      ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hsub.trans hsU⟩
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
    by_cases hi : Esc U a (A.additional w x) i
    · rw [hj i hi, hj0]
    · exact hc i hi
  have hD : ∀ φ : Test U, (A.field x - B.field x) φ = 0 := by
    refine fld_eq_zero_of_balls _ fun p hp => ?_
    obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1 U.isOpen p hp
    refine ⟨t, ht, ?_⟩
    have h1 := hh p t ht htU 0 fun i _ => hJ i
    simpa using h1
  refine N25_2.fld_ext fun φ => ?_
  exact sub_eq_zero.1 (hD φ)

/-- The two fields of a pair agree. -/
theorem diagonal (h7 : SameStmt) {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω} {z w : ℕ → ℂ}
    {A B : View U a Ω} (d : Pair P m θ z w A B) :
    A.sample.field =ᵐ[P] B.sample.field := by
  have heights := (IGBlueprint.n31_3 P m 2 θ z w A.sample d.l.1).2
    d.labels B.sample d.r.1 d.same
  filter_upwards [heights, joined exitsStmt (mergeStmt domainStmt) d, zero_of_exits exitsStmt d,
    swept (stayStmt domainStmt (growthStmt domainStmt)) h7 (divStmt domainStmt) d] with x hh hj hc hs
  exact local_eq U a w A.sample B.sample x hh hj hc hs

/-- IG IV Theorem 1.10 at `kappa = 2`, compact complement, from the statements of the other
parts. -/
theorem p6b_of (h7 : SameStmt) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m)
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U)ᶜ A → pole ∉ A → A.Nontrivial)
    (hm : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C) :
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  intro z γ hd
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ∉ points U := by
    by_contra hcon
    push Not at hcon
    exact hu.2.1 (top_unique fun v _ => hcon v)
  exact recovers_of_diagonal (a := a) ⟨hu, hK, hc, hm, ha⟩ h γ hd
    fun _ _ _ _ d => diagonal h7 d

end IGBlueprint.Lib.P6b
