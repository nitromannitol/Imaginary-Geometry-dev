import IGBlueprint.Lib.N10_7FinFker
import IGBlueprint.Lib.N10_7FinEsc
import IGBlueprint.Lib.N10_7FinOut

/-!
# Node 10.7: the scale of the first piece away from the tested end

`exists_sel`: a measurable first index. `AGate`: a scale much smaller than the marks beyond which the bank
is high. `agate_exists`: there is one when the bank is high from the first mark on and monotone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N7_3Fin

/-- **A measurable first index.** -/
theorem exists_sel {Z : Type} [MeasurableSpace Z] {Q : ℕ → Z → Prop} (hQ : ∀ n, MeasurableSet {z | Q n z}) :
    ∃ sel : Z → ℕ, Measurable sel ∧ MeasurableSet {z | ∃ n, Q n z} ∧
      ∀ z, (∃ n, Q n z) → Q (sel z) z ∧ ∀ i < sel z, ¬ Q i z := by
  have hA : MeasurableSet {z | ∃ n, Q n z} := by
    simp_rw [ofPred_exists]; exact MeasurableSet.iUnion hQ
  have hp : ∀ z, ∃ n, Q n z ∨ ¬ ∃ i, Q i z := fun z => by
    by_cases h : ∃ i, Q i z
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun z => Nat.find (hp z), measurable_find hp fun n => (hQ n).union hA.compl, hA, fun z hz => ?_⟩
  refine ⟨(Nat.find_spec (hp z)).resolve_right (not_not.2 hz), fun i hi hq => ?_⟩
  exact Nat.find_min (hp z) hi (Or.inl hq)

/-- Low points of the bank are followed by lower points only toward the origin. -/
def BankMono (s : Side) (f : SphereMap) (r : ℝ) : Prop := ∀ r', 0 < r' → r' ≤ r → ∀ x x', 0 ≤ x → x ≤ x' →
  f (realPt (s.sign * x)) ∉ lowC r' → f (realPt (s.sign * x')) ∉ lowC r'

/-- The scale `b` is much smaller than the marks, and the bank is high from `e^{-L-1} b` on. -/
def AGate (s : Side) (L r : ℝ) (f : SphereMap) (w : Word) (b : ℝ) : Prop :=
  (∀ m ∈ w.sites s, 0 < s.sign * m → 40 * Real.exp L * b ≤ s.sign * m) ∧
    ∀ q : ℚ, Real.exp (-(L + 1)) * b ≤ q → f (realPt (s.sign * q)) ∉ lowC r

/-- The loss of level at the scale `e^{-2L}`. -/
def dep (L : ℝ) : ℝ := 4 * (eA / Real.pi * (2 * L + 9) + Real.pi * eA + 1)

/-- **There is an admissible scale.** -/
theorem agate_exists {f : SphereMap} (hf : Cht f) {s : Side} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {w : Word}
    (hfar : ∀ m ∈ w.sites s, 0 < s.sign * m → ∀ x, s.sign * m ≤ x → f (realPt (s.sign * x)) ∉ lowC r)
    (hpole : f pole ∉ lowC r) (hmono : BankMono s f r) (hfin : (w.sites s).Finite) :
    ∃ n, AGate s L (Real.exp (-dep L) * r) f w (bs n) := by
  have hd : 0 ≤ dep L := by have := eA_pos; unfold dep; positivity
  have hlow : lowC (Real.exp (-dep L) * r) ⊆ lowC r :=
    lowC_mono (mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.2 (by linarith)))
  by_cases hE : ∃ m ∈ w.sites s, 0 < s.sign * m
  · obtain ⟨m, ⟨hm, hm0⟩, hmin⟩ := (hfin.subset (sep_subset _ fun m => 0 < s.sign * m)).exists_minimalFor
      (fun m => s.sign * m) _ hE
    have hmin' : ∀ m' ∈ w.sites s, 0 < s.sign * m' → s.sign * m ≤ s.sign * m' := fun m' h1 h2 =>
      (le_total _ _).elim id fun h => hmin ⟨h1, h2⟩ h
    set y := s.sign * m with hy
    obtain ⟨n, hn1, hn2⟩ := exists_bs (x := Real.exp (-L) * y / 80) (by positivity)
    refine ⟨n, fun m' h1 h2 => ?_, fun q hq hlq => ?_⟩
    · refine le_trans ?_ (hmin' m' h1 h2)
      have : 40 * Real.exp L * bs n ≤ 40 * Real.exp L * (2 * (Real.exp (-L) * y / 80)) :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [Real.exp_neg]; field_simp; ring
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = (q : ℝ) := ⟨_, rfl⟩
      rw [← hx₀] at hq hlq
      have hx0 : Real.exp (-(2 * L + 6)) * y ≤ x₀ := by
        refine le_trans ?_ hq
        have h1 : Real.exp (-(L + 1)) * (Real.exp (-L) * y / 80) ≤ Real.exp (-(L + 1)) * bs n :=
          mul_le_mul_of_nonneg_left hn1 (Real.exp_pos _).le
        refine le_trans ?_ h1
        have h2 : (80 : ℝ) ≤ Real.exp 5 := by
          have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          have h4 := Real.exp_one_gt_d9
          rw [h3]
          calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5
        have h5 : Real.exp (-(2 * L + 6)) * 80 ≤ Real.exp (-(L + 1)) * Real.exp (-L) := by
          calc _ ≤ Real.exp (-(2 * L + 6)) * Real.exp 5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [show Real.exp (-(L + 1)) * (Real.exp (-L) * y / 80) =
          Real.exp (-(L + 1)) * Real.exp (-L) * y / 80 by ring, le_div_iff₀ (by norm_num)]
        nlinarith
      have hx00 : 0 < x₀ := lt_of_lt_of_le (by positivity) hx0
      have hxy : x₀ < y := by
        by_contra h
        exact hfar m hm hm0 x₀ (not_lt.1 h) (hlow hlq)
      have hL4 : dep L = 4 * (eA / Real.pi * (2 * L + 9) + Real.pi * eA + 1) := rfl
      set L₃ := eA / Real.pi * (2 * L + 9) + Real.pi * eA + 1 with hL₃
      have hπ := Real.pi_pos
      have heA := eA_pos
      have h3 := ratio_down hf (s := s) (r := r) (L := L₃) (a := Real.log x₀ - 1) (b := Real.log y) hr
        (by have : 0 ≤ eA / Real.pi * (2 * L + 9) := by positivity
            linarith) (by rw [sub_add_cancel]; exact Real.log_le_log hx00 hxy.le)
        (fun x hx => hfar m hm hm0 _ (by
          rw [← hy, ← Real.exp_log hm0]; exact Real.exp_le_exp.2 hx.1.le))
        (fun x hx => by
          by_contra hh
          rw [← hL4] at hh
          refine hmono _ (by positivity) (mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.2 (by linarith)))
            (Real.exp x) x₀ (Real.exp_pos _).le ?_ hh hlq
          rw [← Real.exp_log hx00]
          exact Real.exp_le_exp.2 (by linarith [hx.2]))
      have h4 : Real.log y - Real.log x₀ ≤ 2 * L + 6 := by
        have := Real.log_le_log (by positivity) hx0
        rw [Real.log_mul (Real.exp_pos _).ne' hm0.ne', Real.log_exp] at this
        linarith
      have h5 : Real.pi * L₃ = eA * (2 * L + 9) + Real.pi * (Real.pi * eA + 1) := by
        rw [hL₃]; field_simp; ring
      have h6 : 0 < Real.pi * (Real.pi * eA + 1) := by positivity
      nlinarith
  · push Not at hE
    have h1 : Tendsto (fun x : ℝ => f (realPt (s.sign * x))) atTop (𝓝 (f pole)) := by
      have h2 : ContinuousWithinAt f (closure half) pole := hf.cont.continuousWithinAt N17_2Chart.pole_mem
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨far_pole s, Eventually.of_forall fun x => realPt_mem _⟩)
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (h1.eventually ((isClosed_lowC r).isOpen_compl.mem_nhds hpole))
    obtain ⟨n, hn1, -⟩ := exists_bs (x := Real.exp (L + 1) * max x₁ 1) (by positivity)
    refine ⟨n, fun m hm h0 => absurd (hE m hm) (not_le.2 h0), fun q hq hlq => ?_⟩
    refine hx₁ q ?_ (hlow hlq)
    refine le_trans ?_ hq
    have := mul_le_mul_of_nonneg_left hn1 (Real.exp_pos (-(L + 1))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    exact (le_max_left _ _).trans this

end IGBlueprint.Lib.N10_7Fin
