import IGBlueprint.Lib.N38_5FinArm
import IGBlueprint.Lib.N17_1FinData

/-!
# Node 38.5: the future misses the repeated points of the past

`pair_sep`: for the two independent parts, no point is visited twice by the past and once by the future. `sepStep`: the
same on the clock of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin (PastOk Once futLaw parts glue tn mob_tn measurable_glue glue_trace fut_ends fut_prob lawA
  crit_facts CritFacts)
open IGBlueprint.Lib.N17_2Raw (pr)
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N19_3Fin (pr_val)
open IGBlueprint.Lib.N38_1Fin (Vis Many vis isClosed_vis isClosed_ex vis_trace many_ofRaw sdist_pos chartStep vis_ofRaw)

attribute [-instance] curveTopology

variable {K δ : ℝ} {c : Curve} {z : Sph}

local notation "cl" => closure (half : Set Sph)

theorem many_scale {k : ℕ} (h : Many c k z) : ∃ n : ℕ, Vis c (1 / ((n : ℝ) + 1)) k z := by
  obtain ⟨δ, hδ, t, h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact ⟨n, t, h1, h2, fun i hi => hn.le.trans (h3 i hi)⟩

theorem vis_one (h : z ∈ c.trace) : Vis c δ 1 z := by
  rw [N15_3G1Cut.trace_eq_range] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨fun _ => s, monotone_const, fun _ _ => hs, fun i hi => absurd hi (by omega)⟩

/-- The pairs of paths with a common point visited twice by the first one. -/
def Bad (δ : ℝ) : Set (Curve × Curve) := {x | ∃ z, Vis x.1 δ 2 z ∧ Vis x.2 1 1 z}

theorem isClosed_bad (δ : ℝ) : IsClosed (Bad δ) := by
  refine isClosed_ex (S := {x : (Curve × Curve) × Sph | Vis x.1.1 δ 2 x.2 ∧ Vis x.1.2 1 1 x.2}) ?_
  have h1 := (isClosed_vis δ 2).preimage (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.1, x.2))
  have h2 := (isClosed_vis 1 1).preimage (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.2, x.2))
  exact h1.inter h2

/-- **No point is visited twice by the past and once by the future.** -/
theorem pair_sep (h3 : LawStep) (h1 : FixedStep) (h2 : RimStep) (hK : narrow K) (hδ : 0 < δ) :
    ∀ᵐ c ∂critical K, parts c ∉ Bad δ := by
  obtain ⟨θ, mθ, t1, t2, t3, t4⟩ := h3 K hK
  have pA := lawA hK
  have pf := fut_prob hK
  set J := chordal (dual K) (outgoing (dual K)) ⊗ₘ θ with hJ
  have hB := (isClosed_bad δ).measurableSet
  have hΨ : Measurable fun x : (Curve × Curve) × Curve => (x.1.2, glue (x.1.1, x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk
      (measurable_glue.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hN : MeasurableSet {x : (Curve × Curve) × Curve | (x.1.2, glue (x.1.1, x.2)) ∉ Bad δ} := (hΨ hB).compl
  have key : ∀ᵐ x ∂J.prod (futLaw K), (x.1.2, glue (x.1.1, x.2)) ∉ Bad δ := by
    refine (Measure.ae_prod_iff_ae_ae hN).2 ?_
    have hQ : MeasurableSet {y : Curve × Curve | ∀ᵐ f ∂futLaw K, (y.2, glue (y.1, f)) ∉ Bad δ} := by
      have h5 := measurable_measure_prodMk_left (ν := futLaw K) hN.compl
      exact h5 (measurableSet_singleton 0)
    refine Measure.ae_compProd_of_ae_ae hQ ?_
    filter_upwards [t1, Measure.ae_ae_of_ae_compProd t2] with A a1 a2
    filter_upwards [arm_countable h1 h2 hK a1 a2, a2] with p ⟨b1, b2⟩ ⟨b3, _, b4, _, b5⟩
    have h6 : ∀ᵐ f ∂futLaw K, ∀ x ∈ {x : ℝ | x < -1 ∧ Many p 2 (undo (A, A) (realPt x))}, realPt x ∉ f.trace :=
      (ae_ball_iff b2).2 fun x hx => fut_miss hK hx.1
    filter_upwards [h6, fut_ends hK] with f h7 ⟨_, _, h8⟩ ⟨z, h9, h10⟩
    have h11 := vis_trace h10 one_pos
    rw [glue_trace b3.1 h8 A] at h11
    obtain ⟨ξ, hξ, rfl⟩ := h11
    have hm : Many p 2 (undo (A, A) ξ) := ⟨δ, hδ, h9⟩
    rcases meet_cases b3 b4 (h8 hξ) (vis_trace h9 (by norm_num)) hm with h12 | ⟨x, hx, rfl⟩
    · exact b1 (h12 ▸ hm)
    · exact h7 x ⟨hx, hm⟩ hξ
  have h5 : ∀ᵐ x ∂(critical K).map parts, x ∉ Bad δ := by
    rw [t4]
    exact (ae_map_iff hΨ.aemeasurable hB.compl).2 key
  exact ae_of_ae_map t3 h5

/-- Two visits in a time interval. -/
theorem part_many (hc : c.trace ⊆ cl) {a b : ℝ} (hab : a < b) {s v t : unitInterval} (h1 : s ≤ v) (h2 : v ≤ t)
    (ha : a ≤ s) (hb : (t : ℝ) ≤ b) (he : c.rep s = c.rep t) (hn : c.rep v ≠ c.rep t) :
    Many (c.part a b) 2 (c.rep t) := by
  rw [← map_ident (c.part a b), N17_2Raw.part_map ccl hc continuousOn_id, many_ofRaw]
  have h1' : (s : ℝ) ≤ v := h1
  have h2' : (v : ℝ) ≤ t := h2
  have hd : 0 < b - a := sub_pos.2 hab
  let x : ℕ → unitInterval := fun n => if n = 0 then s else if n = 1 then v else t
  have hin : ∀ n, a ≤ x n ∧ (x n : ℝ) ≤ b := fun n => by
    rcases n with _ | _ | n
    · exact ⟨ha, by show (s : ℝ) ≤ b; linarith⟩
    · exact ⟨by show a ≤ (v : ℝ); linarith, by show (v : ℝ) ≤ b; linarith⟩
    · exact ⟨by show a ≤ (t : ℝ); linarith, hb⟩
  have hmono : Monotone x := monotone_nat_of_le_succ fun n => by
    rcases n with _ | _ | n
    · exact h1
    · exact h2
    · exact le_rfl
  have hval : ∀ n, N17_2Raw.piece (N17_2Chart.comp id c.rep continuousOn_id fun u => hc (N17_2Chart.rep_mem_trace c u)) a b
      (pr (((x n : ℝ) - a) / (b - a))) = c.rep (x n) := fun n => by
    have h3 := hin n
    rw [N17_2Raw.piece_apply, pr_val (div_nonneg (by linarith [h3.1]) hd.le) ((div_le_one hd).2 (by linarith [h3.2])),
      mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    show c.rep (projIcc 0 1 zero_le_one (x n : ℝ)) = _
    rw [projIcc_of_mem zero_le_one (x n).2]
  refine ⟨sdist (c.rep t) (c.rep v), sdist_pos hn.symm, fun n => pr (((x n : ℝ) - a) / (b - a)), fun i j hij => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · exact monotone_projIcc _ (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 (hmono hij)) _) hd.le)
  · rw [hval]
    rcases i with _ | i
    · exact he
    · rfl
  · obtain rfl : i = 0 := by omega
    rw [hval]; exact le_rfl

/-- The two parts of the critical path in the half-plane. -/
theorem parts_eq (h : CritFacts c) : (parts c).1 = (c.part 0 (c.firstTime {realPt (-1)})).map tn ∧
    (parts c).2 = (c.part (c.firstTime {realPt (-1)}) 1).map tn := by
  obtain ⟨-, h2, h3⟩ := N16_1Fin.tail_run h.half (h.real (-1))
  exact ⟨by rw [parts, h2], by rw [parts, h3]⟩

theorem mark_time (h : CritFacts c) (ho : N38_4Fin.Once c) {τ : unitInterval} (hτ : c.rep τ = realPt (-1)) :
    c.firstTime {realPt (-1)} = τ ∧ (0 : ℝ) < τ ∧ (τ : ℝ) < 1 := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec (h.real (-1))
  have e : (((-1 : ℚ)) : ℝ) = -1 := by norm_num
  have h3 := ho (-1 : ℚ) (by norm_num) ⟨_, h1⟩ τ (by
    rw [← N17_2Chart.run_coe, e]; exact h2) (by rw [e]; exact hτ)
  refine ⟨congrArg Subtype.val h3, lt_of_le_of_ne τ.2.1 fun h0 => ?_, lt_of_le_of_ne τ.2.2 fun h0 => ?_⟩
  · have h4 : c.run (0 : ℝ) = realPt (-1) := by rw [h0, N17_2Chart.run_coe]; exact hτ
    rw [show c.run 0 = pt 0 from h.half.1, ← N7_3Fin.realPt_zero] at h4
    have := N9_8.realPt_injective h4
    norm_num at this
  · have h4 : c.run (1 : ℝ) = realPt (-1) := (congrArg c.run h0).symm.trans ((N17_2Chart.run_coe c τ).trans hτ)
    rw [show c.run 1 = pole from h.half.2.1] at h4
    exact OnePoint.infty_ne_coe _ h4

theorem part_in (hc : c.trace ⊆ cl) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (c.part a b).trace ⊆ cl := by
  rw [N15_1.trace_part c ha hab hb]
  rintro _ ⟨s, -, rfl⟩; exact hc (N9_8.run_mem_trace c s)

theorem sep_of (h : CritFacts c) (ho : N38_4Fin.Once c) (hB : ∀ n : ℕ, parts c ∉ Bad (1 / ((n : ℝ) + 1))) : Sep c := by
  intro s v t τ u hsv hvt htτ hτu hτ hst hv hu
  obtain ⟨h1, h2, h3⟩ := mark_time h ho hτ
  obtain ⟨p1, p2⟩ := parts_eq h
  rw [h1] at p1 p2
  have hc := h.half.2.2
  have h4 : Many (parts c).1 2 (tn (c.rep t)) := by
    rw [p1]
    exact (chartStep tn _ mob_tn.cont.continuousOn mob_tn.bij.1.injOn (part_in hc le_rfl h2.le h3.le) _
      (hc (N17_2Chart.rep_mem_trace c t)) 2).2 (part_many hc h2 hsv hvt s.2.1 htτ hst hv)
  have h5 : tn (c.rep t) ∈ (parts c).2.trace := by
    rw [p2, N6_3Fin.map_trace_of mob_tn.cont]
    refine mem_image_of_mem _ ?_
    rw [N15_1.trace_part c h2.le h3.le le_rfl, ← hu]
    exact ⟨u, ⟨hτu, u.2.2⟩, N17_2Chart.run_coe c u⟩
  obtain ⟨n, hn⟩ := many_scale h4
  exact hB n ⟨_, hn, vis_one h5⟩

/-- **The future misses the repeated points of the past.** -/
theorem sepStep : SepStep := by
  intro h3 h1 h2 K hK
  filter_upwards [crit_facts hK, N38_4Fin.onceStep K hK,
    ae_all_iff.2 fun n : ℕ => pair_sep h3 h1 h2 hK (δ := 1 / ((n : ℝ) + 1)) (by positivity)] with c a1 a2 a3
  exact sep_of a1 a2 a3

end IGBlueprint.Lib.N38_5Fin
