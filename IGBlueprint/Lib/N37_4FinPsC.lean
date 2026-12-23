import IGBlueprint.Lib.N37_4FinGrpVis
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1FinSkel

/-!
# Node 37.4: the parts of a ray between two times

`cut_prefix`: the part up to an earlier time is a prefix. `cut_after`: the rest runs through the points between the two times. `cut_trace`,
`cut_finish`: the points and the end of a part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N1_1 (Lc Lc_nonneg)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {U : Window} {q : Ray} {o : Option ℝ} {s t : ℝ}

theorem prefix_refl (a : Curve) : a.Prefix a := ⟨1, ⟨zero_le_one, le_rfl⟩, by
  refine Eq.trans (N5_2.ofFun_congr fun x _ => ?_) (N42_1Fin.ofFun_run a)
  simp⟩

/-- **The rest of a path after an initial part.** -/
theorem after_trace {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((Curve.ofFun F).after (upTo F s)).trace ⊆ F '' Icc s 1 := by
  obtain ⟨φ, h1, h2, h3, h4, -, h5, h6⟩ := clock_exists hF
  rw [← part_clock h1 h2 h3 h4 h6 hs]
  have key : ((Curve.ofFun F).part (φ s) 1).trace ⊆ F '' Icc s 1 := by
    rw [N15_1.trace_part _ (h3 hs).1 (h3 hs).2 le_rfl]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h5 y ⟨(h3 hs).1.trans hy.1, hy.2⟩
    rcases le_total s u with h | h
    · exact ⟨u, ⟨h, hu.2⟩, (h6 u hu).symm⟩
    · refine ⟨s, ⟨le_rfl, hs.2⟩, ?_⟩
      rw [le_antisymm (h1 hu hs h) hy.1, h6 s hs]
  rcases (Lc_nonneg (Curve.ofFun F)).lt_or_eq with hL | hL
  · rwa [N1_1.after_part _ (h3 hs) hL]
  · have hex : ∃ e, ∃ t' ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).part 0 t' = (Curve.ofFun F).part 0 (φ s) ∧ (Curve.ofFun F).part t' 1 = e :=
      ⟨_, φ s, h3 hs, rfl, rfl⟩
    obtain ⟨t', -, -, h7⟩ := Classical.epsilon_spec hex
    have h8 : (Curve.ofFun F).after ((Curve.ofFun F).part 0 (φ s)) = (Curve.ofFun F).part (φ s) 1 := by
      refine h7.symm.trans (N17_2Chart.ofFun_congr fun u => ?_)
      rw [N17_2Window.run_eq, N17_2Window.run_eq, CurveRepMeasurable.const_of_cs (CurveRepMeasurable.rep_mem _) hL.symm,
        CurveRepMeasurable.const_of_cs (CurveRepMeasurable.rep_mem _) hL.symm (projIcc 0 1 zero_le_one (φ s + (1 - φ s) * u))]
    rwa [h8]

/-- One function for the part up to a time and the part up to a later time. -/
theorem cut_form (h : Fine U q) (hs : s ∈ Alive U q) (hts : t ≤ s) (ho : ∀ u, o = some u → u ≤ t) :
    ∃ (F : ℝ → Sph) (x : ℝ), ContinuousOn F (Icc 0 1) ∧ x ∈ Icc (0 : ℝ) 1 ∧ Ray.betweenCuts U q o s = Curve.ofFun F ∧
      Ray.betweenCuts U q o t = upTo F x ∧ (∀ y ∈ Icc x 1, ∃ r ∈ Icc t s, F y = pt (posAt U q r)) := by
  have ht := low_alive hs hts
  cases o with
  | none =>
    refine ⟨headF U q s, Real.exp (t - s), head_cont h hs, exp_mem hts, cut_none h hs (head_cont h hs), ?_, fun y hy => ?_⟩
    · rw [cut_none h ht (head_cont h ht)]
      refine N5_2.ofFun_congr fun y hy => ?_
      unfold headF
      rcases hy.1.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, ite_eq_left le_rfl, ite_eq_left le_rfl]
      · rw [ite_eq_right (not_le.2 h0), ite_eq_right (not_le.2 (mul_pos (Real.exp_pos _) h0)), Real.log_mul (Real.exp_pos _).ne' h0.ne',
          Real.log_exp]
        congr 2; ring
    · have h0 : 0 < y := (Real.exp_pos _).trans_le hy.1
      refine ⟨s + Real.log y, ⟨?_, by linarith [Real.log_nonpos h0.le hy.2]⟩, ite_eq_right (not_le.2 h0)⟩
      have := Real.log_le_log (Real.exp_pos _) hy.1
      rw [Real.log_exp] at this; linarith
  | some u =>
    have hut := ho u rfl
    have hus := hut.trans hts
    rcases hus.eq_or_lt with h0 | h0
    · refine ⟨midF U q u s, 1, mid_cont h hs hus, ⟨zero_le_one, le_rfl⟩, cut_some h hs hus, ?_, fun y hy => ⟨s, ⟨hts, le_rfl⟩, ?_⟩⟩
      · rw [cut_some h ht hut, show t = s by linarith]
        exact N5_2.ofFun_congr fun y _ => by simp
      · unfold midF; rw [h0]; congr 2; ring
    · have hd : 0 < s - u := sub_pos.2 h0
      refine ⟨midF U q u s, (t - u) / (s - u), mid_cont h hs hus, ⟨div_nonneg (sub_nonneg.2 hut) hd.le, (div_le_one hd).2 (by linarith)⟩,
        cut_some h hs hus, ?_, fun y hy => ⟨u + (s - u) * y, ⟨?_, by nlinarith [hy.2]⟩, rfl⟩⟩
      · rw [cut_some h ht hut]
        refine N5_2.ofFun_congr fun y _ => ?_
        unfold midF
        congr 2
        field_simp
      · have := (div_le_iff₀ hd).1 hy.1; linarith

theorem cut_prefix (h : Fine U q) (hs : s ∈ Alive U q) (hts : t ≤ s) (ho : ∀ u, o = some u → u ≤ t) :
    (Ray.betweenCuts U q o t).Prefix (Ray.betweenCuts U q o s) := by
  obtain ⟨F, x, h1, h2, h3, h4, -⟩ := cut_form h hs hts ho
  rw [h3, h4]
  exact (prefix_iff h1).2 ⟨x, h2, rfl⟩

theorem cut_after (h : Fine U q) (hs : s ∈ Alive U q) (hts : t ≤ s) (ho : ∀ u, o = some u → u ≤ t) :
    ((Ray.betweenCuts U q o s).after (Ray.betweenCuts U q o t)).trace ⊆ (fun r => pt (posAt U q r)) '' Icc t s := by
  obtain ⟨F, x, h1, h2, h3, h4, h5⟩ := cut_form h hs hts ho
  rw [h3, h4]
  refine (after_trace h1 h2).trans ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, hr, h6⟩ := h5 y hy
  exact ⟨r, hr, h6.symm⟩

theorem cut_trace (h : Fine U q) (hs : s ∈ Alive U q) (ho : ∀ u, o = some u → u ≤ s) :
    (Ray.betweenCuts U q o s).trace ⊆ insert (pt 0) ((fun r => pt (posAt U q r)) '' Iic s) := by
  cases o with
  | none =>
    rw [cut_none h hs (head_cont h hs), N5_2.trace_ofFun (head_cont h hs)]
    rintro _ ⟨y, hy, rfl⟩
    unfold headF
    split_ifs with h0
    · exact Or.inl rfl
    · exact Or.inr ⟨_, mem_Iic.2 (by linarith [Real.log_nonpos hy.1 hy.2]), rfl⟩
  | some u =>
    rw [cut_some h hs (ho u rfl), N5_2.trace_ofFun (mid_cont h hs (ho u rfl))]
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr ⟨_, mem_Iic.2 (mid_mem (ho u rfl) hy).2, rfl⟩

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).finish = F 1 := by
  obtain ⟨φ, -, -, -, -, h5, -, h6⟩ := clock_exists hF
  have := h6 1 ⟨zero_le_one, le_rfl⟩
  rwa [h5] at this

theorem cut_finish (h : Fine U q) (hs : s ∈ Alive U q) (ho : ∀ u, o = some u → u ≤ s) :
    (Ray.betweenCuts U q o s).finish = pt (posAt U q s) := by
  cases o with
  | none =>
    rw [cut_none h hs (head_cont h hs), finish_ofFun (head_cont h hs)]
    unfold headF
    rw [ite_eq_right (by norm_num), Real.log_one, add_zero]
  | some u =>
    rw [cut_some h hs (ho u rfl), finish_ofFun (mid_cont h hs (ho u rfl))]
    unfold midF; congr 2; ring

end IGBlueprint.Lib.N37_4Fin
