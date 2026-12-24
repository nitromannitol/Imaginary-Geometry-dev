import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N78_MpkDis
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N78_MsmMea

/-!
# Node 78.1, `WorldStepJ`: `Joined` is measurable, and how it is proved

`joined_meas`: for simple `X` it is a Borel relation. `joined_of_clock`: a line which is off `X` before the time `T` and runs along `X` with an increasing clock from `T` on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Myu (first_mem before_off ends_joined)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveMeas.sph_borel
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The time of `L` at the end of `L.through X`. -/
def tm (z : Curve × Curve) : ℝ := z.2.firstTime {(z.2.through z.1.trace).finish}

theorem tm_eq {X L : Curve} (h : L.run (L.firstTime X.trace) ∈ X.trace) : tm (X, L) = L.firstTime X.trace := by
  have m := first_mem L X.trace
  have e : (L.through X.trace).finish = L.run (L.firstTime X.trace) := N47_3Fin.run_part_one _ _ _
  unfold tm
  rw [show ((X, L).2.through (X, L).1.trace).finish = L.run (L.firstTime X.trace) from e]
  refine le_antisymm (N4_1.firstTime_le m rfl) ?_
  have h2 := (N17_2Step.firstTime_spec (c := L) (z := L.run (L.firstTime X.trace)) ⟨_, m, rfl⟩).2
  refine le_of_not_gt fun hlt => before_off (first_mem _ _).1 hlt ?_
  rw [h2]; exact h

theorem end_meas : Measurable fun z : Curve × Curve => (z.2.through z.1.trace).finish := by
  have h2 : Measurable fun z : Curve × Curve => (z.2, z.1) := measurable_snd.prodMk measurable_fst
  have h3 := N78_Mpk.measurable_stopAt.comp h2
  have h4 := (N1_1.measurable_run 1).comp h3
  exact h4

theorem first_meas {f : Curve × Curve → Curve} {g : Curve × Curve → Sph} (hf : Measurable f) (hg : Measurable g) : Measurable fun z => (f z).firstTime {g z} := by
  have h := N14_1.measurable_firstTime_point.comp (hf.prodMk hg)
  exact h

theorem tm_meas : Measurable tm := first_meas measurable_snd end_meas

theorem on_meas {g : Curve × Curve → Sph} (hg : Measurable g) : MeasurableSet {z : Curve × Curve | g z ∈ z.1.trace} := by
  have h0 : Measurable fun z : Curve × Curve => (z.1, g z) := measurable_fst.prodMk hg
  have h1 := Measurable.comp (g := fun x : Curve × Sph => Metric.infEDist x.2 x.1.trace) N77_3Fin.Sup.trace_meas h0
  have h2 : MeasurableSet {z : Curve × Curve | Metric.infEDist (g z) z.1.trace = 0} := h1 (measurableSet_singleton 0)
  have e : {z : Curve × Curve | g z ∈ z.1.trace} = {z | Metric.infEDist (g z) z.1.trace = 0} := Set.ext fun z => by
    show _ ↔ Metric.infEDist (g z) z.1.trace = 0
    rw [← Metric.mem_closure_iff_infEDist_zero, (N9_8.isClosed_trace z.1).closure_eq]; rfl
  rw [e]; exact h2

/-- `Joined` with times which are read from the curves. -/
def Jnd (z : Curve × Curve) : Prop :=
  0 < z.1.firstTime {z.2.run (tm z)} ∧ z.1.firstTime {z.2.run (tm z)} < z.1.firstTime {z.2.run 1} ∧
    z.2.part (tm z) 1 = z.1.part (z.1.firstTime {z.2.run (tm z)}) (z.1.firstTime {z.2.run 1}) ∧ z.2.run (tm z) ∈ z.1.trace

theorem joined_iff {X L : Curve} (hX : X.Simple) : N78_Myu.Joined X L ↔ Jnd (X, L) := by
  constructor
  · rintro ⟨t, t', h0, h1, h2, h3⟩
    obtain ⟨a1, a2⟩ := ends_joined h3
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le.trans h2⟩
    have e : tm (X, L) = L.firstTime X.trace := tm_eq (by rw [a1]; exact ⟨t, ht, rfl⟩)
    unfold Jnd
    dsimp only
    rw [e, a1, a2, N29_5Fin.firstTime_run hX ht, N29_5Fin.firstTime_run hX ⟨(h0.trans h1).le, h2⟩]
    exact ⟨h0, h1, h3, t, ht, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    have e : tm (X, L) = L.firstTime X.trace := by
      refine tm_eq ?_
      have h4 : (L.trace ∩ X.trace).Nonempty := ⟨_, ⟨_, first_mem _ _, rfl⟩, h3⟩
      exact N4_6ClosedHit.first_hits (N9_8.isClosed_trace _) (not_disjoint_iff_nonempty_inter.2 h4)
    rw [e] at h0 h1 h2
    exact ⟨_, _, h0, h1, (first_mem _ _).2, h2⟩

/-- **`Joined` is a Borel relation, for simple `X`.** -/
theorem joined_meas : MeasurableSet {z : Curve × Curve | z.1.Simple ∧ N78_Myu.Joined z.1 z.2} := by
  have := N56_3Fin.borel_curve
  have e : {z : Curve × Curve | z.1.Simple ∧ N78_Myu.Joined z.1 z.2} = {z | z.1.Simple ∧ Jnd z} := Set.ext fun z => and_congr_right fun h => joined_iff h
  rw [e]
  have r1 : Measurable fun z : Curve × Curve => z.2.run (tm z) := by
    have h2 : (fun z : Curve × Curve => z.2.run (tm z)) = fun z => (z.2.through z.1.trace).finish := funext fun z => by
      refine (N17_2Step.firstTime_spec (c := z.2) ?_).2
      exact ⟨z.2.firstTime z.1.trace, first_mem _ _, (N47_3Fin.run_part_one _ _ _).symm⟩
    rw [h2]; exact end_meas
  have t1 : Measurable fun z : Curve × Curve => z.1.firstTime {z.2.run (tm z)} := first_meas measurable_fst r1
  have t2 : Measurable fun z : Curve × Curve => z.1.firstTime {z.2.run 1} := by
    have h0 : Measurable fun z : Curve × Curve => z.2 := measurable_snd
    have h := (N1_1.measurable_run 1).comp h0
    exact first_meas measurable_fst h
  have p1 : Measurable fun z : Curve × Curve => z.2.part (tm z) 1 := by
    have h := CurveMeas.measurable_part.comp ((show Measurable fun z : Curve × Curve => z.2 from measurable_snd).prodMk (tm_meas.prodMk (measurable_const (a := (1:ℝ)))))
    exact h
  have p2 : Measurable fun z : Curve × Curve => z.1.part (z.1.firstTime {z.2.run (tm z)}) (z.1.firstTime {z.2.run 1}) := by
    have h := CurveMeas.measurable_part.comp ((show Measurable fun z : Curve × Curve => z.1 from measurable_fst).prodMk (t1.prodMk t2))
    exact h
  have m4 := on_meas r1
  have m0 : MeasurableSet {z : Curve × Curve | z.1.Simple} := measurable_fst N15_6P.measurableSet_simple
  have m1 : MeasurableSet {z : Curve × Curve | 0 < z.1.firstTime {z.2.run (tm z)}} := measurableSet_lt measurable_const t1
  have m2 : MeasurableSet {z : Curve × Curve | z.1.firstTime {z.2.run (tm z)} < z.1.firstTime {z.2.run 1}} := measurableSet_lt t1 t2
  have m3 : MeasurableSet {z : Curve × Curve | z.2.part (tm z) 1 = z.1.part (z.1.firstTime {z.2.run (tm z)}) (z.1.firstTime {z.2.run 1})} :=
    measurableSet_eq_fun p1 p2
  exact m0.inter (m1.inter (m2.inter (m3.inter m4)))

/-- **A line which runs along `X` from its first contact on.** -/
theorem joined_of_clock {X L : Curve} {T : ℝ} (hT : T ∈ Ico (0:ℝ) 1) (hoff : ∀ w ∈ Ico (0:ℝ) T, L.run w ∉ X.trace) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Ico T 1)) (hm : StrictMonoOn ψ (Ico T 1)) (hψ : ∀ r ∈ Ico T 1, ψ r ∈ Ioo (0:ℝ) 1 ∧ L.run r = X.run (ψ r)) : N78_Myu.Joined X L := by
  have m0 : T ∈ Ico T 1 := ⟨le_rfl, hT.2⟩
  have hf : L.firstTime X.trace = T := by
    refine le_antisymm (N4_1.firstTime_le ⟨hT.1, hT.2.le⟩ (by rw [(hψ T m0).2]; exact ⟨_, Ioo_subset_Icc_self (hψ T m0).1, rfl⟩)) ?_
    refine le_of_not_gt fun hlt => hoff _ ⟨(first_mem _ _).1, hlt⟩ ?_
    refine N4_6ClosedHit.first_hits (N9_8.isClosed_trace _) (not_disjoint_iff.2 ⟨_, ⟨T, ⟨hT.1, hT.2.le⟩, rfl⟩, ?_⟩)
    rw [(hψ T m0).2]; exact ⟨_, Ioo_subset_Icc_self (hψ T m0).1, rfl⟩
  -- the limit time
  have hbd : BddAbove (ψ '' Ico T 1) := ⟨1, by rintro _ ⟨r, hr, rfl⟩; exact (hψ r hr).1.2.le⟩
  set t' := sSup (ψ '' Ico T 1) with ht'
  have hle : ∀ r ∈ Ico T 1, ψ r ≤ t' := fun r hr => le_csSup hbd ⟨r, hr, rfl⟩
  have ht1 : t' ≤ 1 := csSup_le ⟨_, T, m0, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact (hψ r hr).1.2.le)
  have hTt : ψ T < t' := by
    have h1 : (T + 1) / 2 ∈ Ico T 1 := ⟨by linarith [hT.2], by linarith [hT.2]⟩
    exact (hm m0 h1 (by linarith [hT.2])).trans_le (hle _ h1)
  have hlim : Tendsto ψ (𝓝[<] 1) (𝓝 t') := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (s := ψ '' Ico T 1) ⟨ψ T, T, m0, rfl⟩ ha
      filter_upwards [Ico_mem_nhdsLT hr.2] with s hs
      exact h2.trans_le (hm.monotoneOn hr ⟨hr.1.trans hs.1, hs.2⟩ hs.1)
    · filter_upwards [Ico_mem_nhdsLT hT.2] with s hs
      exact (hle s hs).trans_lt ha
  have hend : L.run 1 = X.run t' := by
    have h1 : Tendsto L.run (𝓝[<] 1) (𝓝 (L.run 1)) := (N17_2Window.continuous_run L).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r => X.run (ψ r)) (𝓝[<] 1) (𝓝 (X.run t')) := (N17_2Window.continuous_run X).continuousAt.tendsto.comp hlim
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [Ico_mem_nhdsLT hT.2] with r hr using (hψ r hr).2
  refine ⟨ψ T, t', (hψ T m0).1.1, hTt, ht1, ?_⟩
  rw [hf]
  -- the clock on the closed interval
  let g : ℝ → ℝ := fun r => if r < 1 then ψ r else t'
  have g1 : ∀ r ∈ Icc T 1, L.run r = X.run (g r) := fun r hr => by
    by_cases h : r < 1
    · show _ = X.run (if r < 1 then ψ r else t'); rw [ite_eq_left h]; exact (hψ r ⟨hr.1, h⟩).2
    · show _ = X.run (if r < 1 then ψ r else t'); rw [ite_eq_right h, ← hend, le_antisymm hr.2 (not_lt.1 h)]
  have g2 : MonotoneOn g (Icc T 1) := fun r hr s hs hrs => by
    show (if r < 1 then ψ r else t') ≤ if s < 1 then ψ s else t'
    by_cases h : s < 1
    · rw [ite_eq_left h, ite_eq_left (hrs.trans_lt h)]; exact hm.monotoneOn ⟨hr.1, hrs.trans_lt h⟩ ⟨hs.1, h⟩ hrs
    · rw [ite_eq_right h]
      by_cases h' : r < 1
      · rw [ite_eq_left h']; exact hle r ⟨hr.1, h'⟩
      · rw [ite_eq_right h']
  have g3 : SurjOn g (Icc T 1) (Icc (ψ T) t') := fun v hv => by
    rcases hv.2.eq_or_lt with h | h
    · exact ⟨1, ⟨hT.2.le, le_rfl⟩, by show (if (1:ℝ) < 1 then ψ 1 else t') = v; rw [ite_eq_right (lt_irrefl _), h]⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (s := ψ '' Ico T 1) ⟨ψ T, T, m0, rfl⟩ h
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hr.1 (hc.mono fun s hs => ⟨hs.1, hs.2.trans_lt hr.2⟩) ⟨hv.1, h2.le⟩
      exact ⟨s, ⟨hs.1, hs.2.trans hr.2.le⟩, by show (if s < 1 then ψ s else t') = _; rw [ite_eq_left (hs.2.trans_lt hr.2)]⟩
  have g0 : g T = ψ T := ite_eq_left hT.2
  have d1 : 0 < 1 - T := by linarith [hT.2]
  have d2 : 0 < t' - ψ T := by linarith
  have k1 : ∀ u ∈ Icc (0:ℝ) 1, T + (1 - T) * u ∈ Icc T 1 := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have k2 : ∀ u ∈ Icc (0:ℝ) 1, g (T + (1 - T) * u) ∈ Icc (ψ T) t' := fun u hu => by
    refine ⟨g0 ▸ g2 ⟨le_rfl, hT.2.le⟩ (k1 u hu) (k1 u hu).1, ?_⟩
    have := g2 (k1 u hu) ⟨hT.2.le, le_rfl⟩ (k1 u hu).2
    rwa [show g 1 = t' from ite_eq_right (lt_irrefl _)] at this
  show Curve.ofFun _ = Curve.ofFun _
  refine N62_7Fin.ofFun_reparam (φ := fun u => (g (T + (1 - T) * u) - ψ T) / (t' - ψ T)) ?_ ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩ fun u hu => ?_
  · exact ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (g2 (k1 u hu) (k1 v hv) (by nlinarith)) _) d2.le
  · exact ⟨div_nonneg (by linarith [(k2 u hu).1]) d2.le, (div_le_one d2).2 (by linarith [(k2 u hu).2])⟩
  · obtain ⟨r, hr, e⟩ := g3 (show ψ T + (t' - ψ T) * v ∈ Icc (ψ T) t' from ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩)
    refine ⟨(r - T) / (1 - T), ⟨div_nonneg (by linarith [hr.1]) d1.le, (div_le_one d1).2 (by linarith [hr.2])⟩, ?_⟩
    show (g (T + (1 - T) * ((r - T) / (1 - T))) - ψ T) / (t' - ψ T) = v
    rw [mul_div_cancel₀ _ d1.ne', add_sub_cancel, e, add_sub_cancel_left, mul_div_cancel_left₀ _ d2.ne']
  · show X.run (ψ T + (t' - ψ T) * ((g (T + (1 - T) * u) - ψ T) / (t' - ψ T))) = _
    rw [mul_div_cancel₀ _ d2.ne', add_sub_cancel, ← g1 _ (k1 u hu)]

end IGBlueprint.Lib.N78_Myv
