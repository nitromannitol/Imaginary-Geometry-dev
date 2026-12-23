import IGBlueprint.Lib.N68_2FinOne
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 68.2: the index of the loop of two arms

`loop_index`: the index of the loop `right · E · left⁻¹` is the sum of the turns of the three pieces. `loop_jump`: across an arc which is visited once by the
right arm the index jumps by one, across an arc of the left arm by minus one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ArcTurn (CTurns Turns cturns_ofRaw cturns_join cturns_rev winds_of_cturns argOf_sub)

/-- The turn of a curve which is given by a function. -/
theorem cturns_fun {g : ℝ → Sph} {v : ℂ} {A : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hp : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ pole)
    (hA : Lft (fun t => value (g t)) v 0 1 A) : CTurns (Curve.ofFun g) v (A 1 - A 0) := by
  let p : RawCurve := ⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hg⟩
  rw [N17_2Chart.ofFun_eq (p := p) fun _ => rfl, cturns_ofRaw]
  exact ⟨fun t => hp t t.2, fun t => A t, continuousOn_iff_continuous_domRestrict.1 hA.1, fun t => hA.2 t t.2, rfl⟩

theorem ofFun_run' (c : Curve) : Curve.ofFun c.run = c := by
  rw [N17_2Chart.ofFun_eq (p := c.rep) fun u => (N1_2.run_eq_rep c u).symm]
  exact N17_2Chart.ofRaw_rep c

theorem cturns_run {c : Curve} {v : ℂ} {A : ℝ → ℝ} (hp : pole ∉ c.trace) (hA : Lft (fun t => value (c.run t)) v 0 1 A) : CTurns c v (A 1 - A 0) := by
  have h := cturns_fun (N17_2Window.continuous_run c).continuousOn (fun t ht e => hp ⟨t, ht, e⟩) hA
  rwa [ofFun_run'] at h

/-- The index of a closed curve is its turn. -/
theorem index_of {c : Curve} {v : ℂ} {x : ℝ} (hc : c.start = c.finish) (h : CTurns c v x) :
    ∃ n : ℤ, x = n * fullTurn ∧ c.winds v n ∧ c.indexAt v = n := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x = n * fullTurn := by
    obtain ⟨-, a, -, ha, e⟩ := h
    have h1 : c.rep 0 = c.rep 1 := by
      have h2 := N1_2.run_eq_rep c 0
      have h3 := N1_2.run_eq_rep c 1
      rw [← h2, ← h3]; exact hc
    have h4 := ha 1
    rw [← h1] at h4
    rw [← e]; exact argOf_sub h4 (ha 0)
  subst hn
  have hw : c.winds v n := winds_of_cturns hc h
  exact ⟨n, rfl, hw, N31_7Fin.winds_unique (Classical.epsilon_spec (p := c.winds v) ⟨n, hw⟩) hw⟩

theorem trace_join_sub {a b : Curve} (h : a.finish = b.start) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  rw [WindSwap.join_eq h]
  refine N17_2Comp.trace_ofRaw_subset ((N9_8.isClosed_trace a).union (N9_8.isClosed_trace b)) fun t => ?_
  show WindSwap.gj a b t ∈ _
  rcases le_total (t : ℝ) (1 / 2) with h1 | h1
  · rw [CurveMeas.gj_low h1]; exact Or.inl ⟨2 * t, ⟨by linarith [t.2.1], by linarith⟩, rfl⟩
  · rw [CurveMeas.gj_high h h1]; exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [t.2.2]⟩, rfl⟩

/-- The exterior curve closes the arms. -/
structure Ext (Y : Side → Curve) (E : Curve) : Prop where
  start : ∀ s, (Y s).start = (Y s.opp).start
  one : E.start = (Y .right).finish
  two : E.finish = (Y .left).finish
  pole : pole ∉ E.trace

variable {Y : Side → Curve} {E : Curve} {v w z : ℂ}

theorem Ext.closed (h : Ext Y E) : (loop Y E).start = (loop Y E).finish := by
  have h1 : (Y .right).finish = E.start := h.one.symm
  have h2 : ((Y .right).join E).finish = (Y .left).rev.start := by rw [N31_6.finish_join h1, N31_6.start_rev]; exact h.two
  unfold loop
  rw [N31_6.start_join h2, N31_6.finish_join h2, N31_6.start_join h1, N31_6.finish_rev]
  exact h.start .right

theorem Ext.trace (h : Ext Y E) : (loop Y E).trace ⊆ (Y .right).trace ∪ E.trace ∪ (Y .left).trace := by
  have h1 : (Y .right).finish = E.start := h.one.symm
  have h2 : ((Y .right).join E).finish = (Y .left).rev.start := by rw [N31_6.finish_join h1, N31_6.start_rev]; exact h.two
  refine (trace_join_sub h2).trans (union_subset_union (trace_join_sub h1) ?_)
  rw [N14_1.trace_rev_eq]

/-- **The index of the loop.** -/
theorem Ext.index (h : Ext Y E) {xr xe xl : ℝ} (hr : CTurns (Y .right) v xr) (he : CTurns E v xe) (hl : CTurns (Y .left) v xl) :
    ∃ n : ℤ, xr + xe - xl = n * fullTurn ∧ (loop Y E).winds v n ∧ (loop Y E).indexAt v = n := by
  have h1 : (Y .right).finish = E.start := h.one.symm
  have h2 : ((Y .right).join E).finish = (Y .left).rev.start := by rw [N31_6.finish_join h1, N31_6.start_rev]; exact h.two
  exact index_of h.closed (cturns_join h2 (cturns_join h1 hr he) (cturns_rev hl))

/-- The index is constant on a connected set off the loop. -/
theorem index_const {c : Curve} {A : Set ℂ} (hc : c.start = c.finish) (hp : pole ∉ c.trace) (hA : IsPreconnected A) (hd : ∀ v ∈ A, pt v ∉ c.trace)
    (hv : v ∈ A) (hw : w ∈ A) : c.indexAt v = c.indexAt w := by
  have h1 : ∀ v ∈ A, c.winds v (c.indexAt v) := fun v hv => by
    obtain ⟨n, hn⟩ := N31_7Fin.winds_exists hc hp (hd v hv)
    exact Classical.epsilon_spec (p := c.winds v) ⟨n, hn⟩
  exact N31_7Fin.winds_const hA (disjoint_left.2 fun v hv => hd v hv) hv hw (h1 v hv) (h1 w hw)

/-- **The jump of the index.** -/
theorem Ext.jump {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {f : Flattening} {n : Side → ℕ} (h : Ext Y E) (hc : ∀ s, ContinuousOn (γ s) (Icc 0 1))
    (hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1) (hT : ∀ s v A, Lft (γ s) v 0 (τ s) A → CTurns (Y s) v (A (τ s) - A 0)) (hj : ∀ s, Jmp (γ s) f 0 (τ s) (n s))
    (hE : Jmp (fun t => value (E.run t)) f 0 1 0) : ∃ r > 0, ∀ v w, ‖f.F v‖ < r → ‖f.F w‖ < r → 0 < (f.F v).im → (f.F w).im < 0 →
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, γ s t ≠ v ∧ γ s t ≠ w) → (∀ t ∈ Icc (0 : ℝ) 1, value (E.run t) ≠ v ∧ value (E.run t) ≠ w) →
        (loop Y E).indexAt v - (loop Y E).indexAt w = (n .right : ℤ) - n .left := by
  obtain ⟨r₁, h1, k1⟩ := hj .right 1 one_pos
  obtain ⟨r₂, h2, k2⟩ := hj .left 1 one_pos
  obtain ⟨r₃, h3, k3⟩ := hE 1 one_pos
  refine ⟨min r₁ (min r₂ r₃), lt_min h1 (lt_min h2 h3), fun v w hv hw iv iw ho hoE => ?_⟩
  choose A hA using fun s => exists_lft (hc s) fun t ht => (ho s t ht).1
  choose B hB using fun s => exists_lft (hc s) fun t ht => (ho s t ht).2
  have cE := N31_7Fin.continuousOn_value h.pole
  obtain ⟨A', hA'⟩ := exists_lft cE fun t ht => (hoE t ht).1
  obtain ⟨B', hB'⟩ := exists_lft cE fun t ht => (hoE t ht).2
  have mA := fun s => (hA s).mono le_rfl (hτ s).2
  have mB := fun s => (hB s).mono le_rfl (hτ s).2
  obtain ⟨p, p1, -, p2⟩ := h.index (hT _ v _ (mA .right)) (cturns_run h.pole hA') (hT _ v _ (mA .left))
  obtain ⟨q, q1, -, q2⟩ := h.index (hT _ w _ (mB .right)) (cturns_run h.pole hB') (hT _ w _ (mB .left))
  have e1 := k1 v w (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) iv iw _ _ (mA .right) (mB .right)
  have e2 := k2 v w (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))) iv iw _ _
    (mA .left) (mB .left)
  have e3 := k3 v w (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))) iv iw _ _ hA' hB'
  rw [p2, q2]
  have h4 : (6 : ℝ) < fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  rw [abs_lt] at e1 e2 e3
  rw [Nat.cast_zero, zero_mul] at e3
  have h5 : |((p - q - ((n .right : ℤ) - n .left) : ℤ) : ℝ) * fullTurn| < 3 := by
    push_cast
    rw [abs_lt]; constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by linarith)] at h5
  have h6 : |((p - q - ((n .right : ℤ) - n .left) : ℤ) : ℝ)| < 1 := by
    by_contra h7; push Not at h7; nlinarith
  have h7 : |p - q - ((n .right : ℤ) - n .left)| < 1 := by exact_mod_cast h6
  have := Int.abs_lt_one_iff.1 h7
  omega

end IGBlueprint.Lib.N68_2Fin
