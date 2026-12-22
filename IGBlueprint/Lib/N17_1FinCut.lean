import IGBlueprint.Lib.N17_1FinDom
import IGBlueprint.Lib.N17_1FinArm
import IGBlueprint.Lib.N17_1FinRet
import IGBlueprint.Lib.N16_1FinTop
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 17.1: the critical path cut at its first visit

`cut_facts`: the path in the strip chart is the join of its two parts. `cut_law`: the two parts are the past and
an independent future, read through the chart of the pocket of the arm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N16_1Fin (stopAt mob offWord Mob mob_turn mob_mob mob_dilation CutAt)
open IGBlueprint.Lib.N5_2 (rawOf)

local notation "I" => unitInterval

variable {K : ℝ}

/-- The chart of the strip. -/
def tn : SphereMap := N16_1Fin.turn 1

theorem mob_tn : Mob tn := mob_turn 1

theorem tn_eq : (translate (-1) ∘ exchange : SphereMap) = tn := by
  funext z
  rw [tn, N16_1Fin.turn_eq]
  show translate (-1) (exchange z) = _
  congr 2
  push_cast; norm_num

theorem tn_mark : tn (realPt (-1)) = pt 0 := N16_1Fin.turn_mark one_pos
theorem tn_zero : tn (pt 0) = pole := N16_1Fin.turn_zero 1
theorem tn_pole : tn pole = realPt (-1) := by rw [tn, N16_1Fin.turn_pole, inv_one]

theorem tn_map (c : Curve) : (c.map (mob 1)).map exchange = c.map tn := by
  rw [N15_8Fin.map_comp (N16_1Fin.continuous_mob _) N17_2Rev.continuous_exchange]
  congr 1
  funext z
  show _ = exchange (mob 1⁻¹ z)
  rw [inv_one]; rfl

/-! ### Curves with one visit of the end -/

/-- `c` visits `x` only at its end. -/
def Once (c : Curve) (x : Sph) : Prop := ∀ t ∈ I, c.run t = x → t = 1

theorem once_map {d : Curve} {T : SphereMap} (hT : Continuous T) (hi : Function.Injective T) {x : Sph}
    (h : Once d x) (hne : d.start ≠ d.finish) : Once (d.map T) (T x) := by
  have hG : ContinuousOn (T ∘ d.run) I := hT.comp_continuousOn (N1_2.continuousOn_run d)
  have hL : 0 < Curve.clock (rawOf (T ∘ d.run)) 1 :=
    N16_1Fin.clock_of_ne hG N16_1Fin.mem_I0 N16_1Fin.mem_I1 fun he => hne (hi he)
  intro t ht he
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (rawOf (T ∘ d.run)) hL ⟨t, ht⟩
  have h1 : (d.map T).run t = T (d.run u) := by
    have := N5_2.run_Phi hG hL u
    rw [hu] at this
    exact this
  rw [h1] at he
  have h2 : u = 1 := Subtype.ext (h u u.2 (hi he))
  rw [h2, N4_3Rep.Phi_one _ hL] at hu
  exact congrArg Subtype.val hu.symm

theorem part_run (c : Curve) {s : ℝ} (hs : s ∈ I) {u : ℝ} (hu : u ∈ I) : (c.part 0 s).run u = c.run (s * u) := by
  have h1 := N1_2.run_eq_rep (c.part 0 s) ⟨u, hu⟩
  have h2 := N1_2.run_eq_rep c (N1_1.scaleI ⟨s, hs⟩ ⟨u, hu⟩)
  rw [N1_1.rep_part c hs] at h1
  exact h1.trans h2.symm

theorem once_cut {c : Curve} {x : Sph} (h : 0 < c.firstTime {x}) : Once (c.part 0 (c.firstTime {x})) x := by
  have hτ := N15_4Fin.ft_mem {x} c
  intro t ht he
  rw [part_run c hτ ht] at he
  have h1 := N16_1Fin.firstTime_le (unitInterval.mul_mem hτ ht) he
  refine le_antisymm ht.2 ?_
  by_contra hn
  nlinarith [not_le.1 hn]

/-- **The two parts of a join.** -/
theorem join_cut {p q : Curve} (h1 : p.finish = pt 0) (h2 : q.start = pt 0) (h3 : Once p (pt 0))
    (h4 : p.start ≠ pt 0) (h5 : q.finish ≠ pt 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (p.join q).firstTime {pt 0} = θ ∧ (p.join q).part 0 θ = p ∧
      (p.join q).part θ 1 = q := by
  obtain ⟨θ, h6, h7, h8, h9⟩ := N1_1J.join_parts (a := p) (b := q) (h1.trans h2.symm)
    ⟨1, N16_1Fin.mem_I1, fun h => h4 (by
      show p.run 0 = _
      rw [← h]; exact h1)⟩ (by rw [h2]; exact h5.symm)
  have hθ : θ ∈ I := ⟨h6.le, h7.le⟩
  have hrun : (p.join q).run θ = pt 0 := by rw [← N1_1J.part_finish _ 0 θ, h8, h1]
  refine ⟨θ, h6, h7, le_antisymm (N16_1Fin.firstTime_le hθ hrun)
    (N16_1Fin.le_firstTime hθ fun s hs he => ?_), h8, h9⟩
  by_contra hn
  have hsθ : s / θ ∈ I := ⟨div_nonneg hs.1 h6.le, (div_le_one h6).2 (not_le.1 hn).le⟩
  have h10 := h3 _ hsθ (by rw [← h8, part_run _ hθ hsθ, mul_div_cancel₀ _ h6.ne']; exact he)
  rw [div_eq_one_iff_eq h6.ne'] at h10
  exact hn h10.ge

/-- **The cut of a join.** -/
theorem join_zero {p q : Curve} (h1 : p.finish = pt 0) (h2 : q.start = pt 0) (h3 : Once p (pt 0))
    (h4 : p.start ≠ pt 0) (h5 : q.finish ≠ pt 0) (h0 : p.start ≠ q.finish) :
    beforeZero (p.join q) = p ∧ afterZero (p.join q) = q := by
  obtain ⟨θ, h6, h7, h8, h9, h10⟩ := join_cut h1 h2 h3 h4 h5
  have h11 : beforeZero (p.join q) = p := by
    show (p.join q).part 0 ((p.join q).firstTime {pt 0}) = p
    rw [h8, h9]
  refine ⟨h11, ?_⟩
  have e0 : (p.join q).start = p.start := by
    have := N1_1J.part_start (p.join q) 0 θ
    rw [h9] at this; exact this.symm
  have e1 : (p.join q).finish = q.finish := by
    have := N1_1J.part_finish (p.join q) θ 1
    rw [h10] at this; exact this.symm
  have h12 := StrongMarkov.after_part (N1_1.Lc_pos_of_ne (c := p.join q) (by rw [e0, e1]; exact h0))
    (show θ ∈ I from ⟨h6.le, h7.le⟩)
  rw [h9, h10] at h12
  rw [afterZero, h11, h12]

/-! ### The two parts of the critical path -/

/-- The two parts in the strip chart. -/
def parts (c : Curve) : Curve × Curve := (((stopAt 1).cut c).map tn, ((stopAt 1).tail c).map tn)

/-- How the two parts meet. -/
structure Meet (p q : Curve) : Prop where
  finish : p.finish = pt 0
  start : q.start = pt 0
  once : Once p (pt 0)
  first : p.start = pole
  last : q.finish = realPt (-1)
  inP : p.trace ⊆ closure half
  inQ : q.trace ⊆ closure half

theorem Meet.ne {p q : Curve} (h : Meet p q) : p.start ≠ pt 0 ∧ q.finish ≠ pt 0 ∧ p.start ≠ q.finish := by
  refine ⟨by rw [h.first]; exact (OnePoint.coe_ne_infty _).symm, ?_, by
    rw [h.first, h.last]; exact (OnePoint.coe_ne_infty _).symm⟩
  rw [h.last, pt_zero_real]
  exact fun h => by have := N9_8.realPt_injective h; norm_num at this

theorem Meet.cut {p q : Curve} (h : Meet p q) : beforeZero (p.join q) = p ∧ afterZero (p.join q) = q :=
  join_zero h.finish h.start h.once h.ne.1 h.ne.2.1 h.ne.2.2

theorem cut_facts {c : Curve} (h : CritFacts c) :
    Meet (parts c).1 (parts c).2 ∧ c.map tn = (parts c).1.join (parts c).2 := by
  obtain ⟨h1, h2, h3⟩ := N16_1Fin.tail_run h.half (h.real (-1))
  have hc := h.half
  set τ := c.firstTime {realPt (-1)} with hτ
  have hτI : τ ∈ I := N15_4Fin.ft_mem _ _
  have h0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun e => ?_
    rw [← e, show c.run 0 = pt 0 from hc.1, pt_zero_real] at h1
    have := N9_8.realPt_injective h1; norm_num at this
  have h1' : c.run τ ≠ c.run 1 := by
    rw [h1, show c.run 1 = pole from hc.2.1]; exact OnePoint.coe_ne_infty _
  have hlt : τ < 1 := lt_of_le_of_ne hτI.2 fun e => h1' (by rw [e])
  have e1 : (parts c).1 = (c.part 0 τ).map tn := by rw [parts, h2]
  have e2 : (parts c).2 = (c.part τ 1).map tn := by rw [parts, h3]
  have t1 : (c.part 0 τ).trace ⊆ closure half := by
    rw [N15_1.trace_part c le_rfl hτI.1 hτI.2]
    rintro _ ⟨s, hs, rfl⟩; exact hc.2.2 (N9_8.run_mem_trace c s)
  have t2 : (c.part τ 1).trace ⊆ closure half := by
    rw [N15_1.trace_part c hτI.1 hτI.2 le_rfl]
    rintro _ ⟨s, hs, rfl⟩; exact hc.2.2 (N9_8.run_mem_trace c s)
  have hcl : ∀ {d : Curve}, d.trace ⊆ closure half → (d.map tn).trace ⊆ closure half := by
    intro d hd
    rw [N6_3Fin.map_trace_of mob_tn.cont]
    rintro _ ⟨z, hz, rfl⟩
    exact mob_tn.closed (hd hz)
  have hst : ∀ d : Curve, (d.map tn).start = tn d.start ∧ (d.map tn).finish = tn d.finish := fun d =>
    ⟨N6_3Fin.map_start_of mob_tn.cont d, N6_3Fin.map_finish_of mob_tn.cont d⟩
  have hs0 : (c.part 0 τ).start = pt 0 := (N1_1J.part_start c 0 τ).trans hc.1
  have hf0 : (c.part 0 τ).finish = realPt (-1) := (N1_1J.part_finish c 0 τ).trans h1
  have hs1 : (c.part τ 1).start = realPt (-1) := (N1_1J.part_start c τ 1).trans h1
  have hf1 : (c.part τ 1).finish = pole := (N1_1J.part_finish c τ 1).trans hc.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e1, (hst _).2, hf0, tn_mark]
  · rw [e2, (hst _).1, hs1, tn_mark]
  · rw [e1, ← tn_mark]
    refine once_map mob_tn.cont mob_tn.bij.1 (once_cut h0) ?_
    rw [hs0, hf0, pt_zero_real]
    exact fun h => by have := N9_8.realPt_injective h; norm_num at this
  · rw [e1, (hst _).1, hs0, tn_zero]
  · rw [e2, (hst _).2, hf1, tn_pole]
  · rw [e1]; exact hcl t1
  · rw [e2]; exact hcl t2
  · rw [e1, e2, ← N8_2Fin.map_join' (hf0.trans hs1.symm) t1 t2 mob_tn.cont.continuousOn,
      N1_1J.join_part c ⟨h0, hlt⟩ (N1_1.Lc_pos_of_ne (by rw [hc.1, hc.2.1]; exact OnePoint.coe_ne_infty _)) h1']

end IGBlueprint.Lib.N17_1Fin
