import IGBlueprint.Lib.N69_1FinSta
import IGBlueprint.Lib.N69_1FinGap
import IGBlueprint.Lib.N57_1Fin

/-!
# Node 69.1: contacts near the opening, the deterministic part

`cut_contact`: a weak cut of the lift is a common point of the two banks, since each bank is connected and lies on the lift. `near_open`: if no bank visits
the boundary and the projected lift starts like a chord which has early weak cuts or visits the line early, then the contacts tend to the opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_1 (EarlyIn realClosure)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_surj Phi_mono Phi_zero Phi_one Phi_continuous)
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

local notation "𝕀" => unitInterval

variable {Z : BankPair} {X A c : Curve} {u : ℂ}

/-- **A weak cut of the lift is a contact.** -/
theorem cut_contact (h : Z.ordered X) {U : ℝ} (hU : U ∈ 𝕀) (hc : ∀ S ∈ Icc 0 U, ∀ R ∈ Icc U 1, X.run S = X.run R → X.run S = X.run U) :
    X.run U ∈ Z.contacts := by
  have key : ∀ s, X.run U ∈ (Z s).trace := fun s => by
    have hcon : IsPreconnected (Z s).trace := isPreconnected_Icc.image _ (run_cts _).continuousOn
    have cA : IsClosed (X.run '' Icc 0 U) := (isCompact_Icc.image (run_cts X)).isClosed
    have cB : IsClosed (X.run '' Icc U 1) := (isCompact_Icc.image (run_cts X)).isClosed
    have hsub : (Z s).trace ⊆ X.trace := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact (h.2.2.2.2.2.2.1 s).1 ⟨t, ht, rfl⟩
    obtain ⟨z, hz, ⟨S, hS, e1⟩, R, hR, e2⟩ := isPreconnected_closed_iff.1 hcon _ _ cA cB (fun z hz => by
      obtain ⟨t, ht, rfl⟩ := hsub hz
      rcases le_total t U with h1 | h1
      · exact Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨h1, ht.2⟩, rfl⟩)
      ⟨X.run 0, by rw [show X.run 0 = (Z s).run 1 from (h.1 s).2.2.symm]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, hU.1⟩, rfl⟩
      ⟨X.run 1, by rw [show X.run 1 = (Z s).run 0 from (h.1 s).2.1.symm]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, 1, ⟨hU.2, le_rfl⟩, rfl⟩
    rw [← hc S hS R hR (e1.trans e2.symm), e1]; exact hz
  exact ⟨key .left, key .right⟩

/-- **The projection is one-to-one near the opening.** -/
theorem inj_pole (u : ℂ) : ∃ V ∈ 𝓝 pole, ∀ x ∈ V, ∀ y ∈ V, coverDisk u x = coverDisk u y → x = y := by
  have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) (1 / π)) := ((isCompact_closedBall (0 : ℂ) (1 / π)).image OnePoint.continuous_coe).isClosed
  have hval : ∀ x ∈ (pt '' Metric.closedBall (0 : ℂ) (1 / π))ᶜ, ‖(value x)⁻¹‖ < π ∧ (x = pole ∨ (value x ≠ 0 ∧ x = pt (value x))) := fun x hx => by
    induction x using OnePoint.rec with
    | infty => refine ⟨?_, Or.inl rfl⟩; show ‖((0 : ℂ))⁻¹‖ < π; simp [Real.pi_pos]
    | coe z =>
      have h1 : 1 / π < ‖z‖ := not_le.1 fun h => hx ⟨z, by simpa using h, rfl⟩
      have h0 : 0 < ‖z‖ := lt_trans (by positivity) h1
      refine ⟨?_, Or.inr ⟨norm_pos_iff.1 h0, rfl⟩⟩
      show ‖z⁻¹‖ < π
      rw [norm_inv, inv_lt_comm₀ h0 Real.pi_pos, ← one_div]; exact h1
  have hne : ∀ x ∈ (pt '' Metric.closedBall (0 : ℂ) (1 / π))ᶜ, x ≠ pt 0 := fun x hx e => hx ⟨0, by simp [Real.pi_pos.le], e.symm⟩
  refine ⟨_, hK.isOpen_compl.mem_nhds (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e), fun x hx y hy e => ?_⟩
  obtain ⟨x1, x2⟩ := hval x hx
  obtain ⟨y1, y2⟩ := hval y hy
  unfold coverDisk at e
  rw [ite_eq_right (hne x hx), ite_eq_right (hne y hy)] at e
  have e1 := mul_left_cancel₀ (show cis (2 * u.arg) ≠ 0 from Complex.exp_ne_zero _) (OnePoint.coe_injective e)
  have im : ∀ z : ℂ, (coverTurn z).im = -(z⁻¹).re := fun z => by
    unfold coverTurn; rw [div_eq_mul_inv]; simp
  have hb : ∀ z : ℂ, ‖z⁻¹‖ < π → -π < (coverTurn z).im ∧ (coverTurn z).im ≤ π := fun z hz => by
    rw [im]; have := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz); constructor <;> linarith
  have e2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb _ x1).1 (hb _ x1).2 (hb _ y1).1 (hb _ y1).2 e1
  have e3 : value x = value y := by
    unfold coverTurn at e2
    rw [div_eq_mul_inv, div_eq_mul_inv] at e2
    exact inv_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e2)
  have hp0 : value pole = 0 := rfl
  rcases x2 with rfl | ⟨x3, x4⟩ <;> rcases y2 with rfl | ⟨y3, y4⟩
  · rfl
  · exact absurd (e3.symm.trans hp0) y3
  · exact absurd (e3.trans hp0) x3
  · rw [x4, y4, e3]

theorem real_not_half {p : Sph} (h : p ∈ realClosure) : p ∉ half := fun hp => by
  obtain ⟨z, h1, y, rfl⟩ := mem_closure_iff.1 h half N1_1.isOpen_half hp
  obtain ⟨w, hw, e⟩ := h1
  rw [OnePoint.coe_injective e] at hw
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((y : ℝ) : ℂ).im from hw))

/-- What is used of the pair, its lift and the chord. -/
structure Opn (u : ℂ) (Z : BankPair) (X c : Curve) : Prop where
  hu : u ∈ H
  enc : Z.encloses X
  cov : X.trace ⊆ Z.closed
  start : X.start = pole
  finish : X.finish = pt 0
  last : X.times (pt 0) = {1}
  inh : X.trace ⊆ closure half
  cont : ContinuousOn (coverDisk u) X.trace
  free : ∀ s, Disjoint (Z s).openTrace (frontier half)
  root : c.run 0 = pt 0
  same : agreeToSplit half pole (pt u) c ((X.map (coverDisk u)).map (diskToHalf u))
  near : Thin c.run ∨ EarlyIn realClosure c

end IGBlueprint.Lib.N69_1Fin
