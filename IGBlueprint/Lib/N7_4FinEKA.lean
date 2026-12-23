import IGBlueprint.Lib.N7_4FinT
import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: the region beyond a stage, measurably

`exists_word`: the word of measurable heights is a measurable function of the parameter and of the root.
`rgB`, `rt`, `cht`, `exists_owd`: the chart, the root and the word of the first line in the region beyond the
second one, as measurable functions of the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Fit exists_of_graph realPt_mem sign_opp measurable_fillChart pth pth_eq
  measurable_pth cv cv_eq tm measurable_rew zipB zipB_eq measurable_zipB)
open IGBlueprint.Lib.N8_1Fin (Reg bk fill_bk measurable_bk)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart fill_at wallChart measurable_wallChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {v : Word} {e : ℝ} {a : Stage}

/-! ### The word of measurable heights -/

section Word

variable {X : Type} [MeasurableSpace X]

/-- The normal words with the heights `H x`, read from `o`. -/
def wdG (k : ℝ) (H : X × ℝ → ℝ) : Set ((X × ℝ) × Word) :=
  {q | (q.2.ordered ∧ q.2.atNewRoot k 0 = q.2) ∧
    (volume : Measure ℝ) {y | q.2.heights k y ≠ H (q.1.1, y + q.1.2)} = 0}

theorem measurableSet_wdG {H : X × ℝ → ℝ} (hH : Measurable H) : MeasurableSet (wdG k H) := by
  have h1 : MeasurableSet {q : (X × ℝ) × Word | q.2.ordered} :=
    measurable_snd (N42_1Fin.measurableSet_ordered measurable_id)
  have h2 : MeasurableSet {q : (X × ℝ) × Word | q.2.atNewRoot k 0 = q.2} :=
    measurableSet_eq_fun (N42_1Fin.measurable_atNewRoot measurable_snd k measurable_const) measurable_snd
  have h3 : MeasurableSet {p : ((X × ℝ) × Word) × ℝ | p.1.2.heights k p.2 ≠ H (p.1.1.1, p.2 + p.1.1.2)} := by
    refine (measurableSet_eq_fun ?_ ?_).compl
    · exact N42_1Fin.measurable_heights (V := fun p : ((X × ℝ) × Word) × ℝ => p.1.2)
        (measurable_snd.comp measurable_fst) k measurable_snd
    · exact hH.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.add (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have h4 : Measurable fun q : (X × ℝ) × Word => (volume : Measure ℝ)
      (Prod.mk q ⁻¹' {p : ((X × ℝ) × Word) × ℝ | p.1.2.heights k p.2 ≠ H (p.1.1.1, p.2 + p.1.1.2)}) :=
    measurable_measure_prodMk_left h3
  exact (h1.inter h2).inter (h4 (measurableSet_singleton 0))

/-- **The word of measurable heights is measurable** in the parameter and in the root. -/
theorem exists_word [StandardBorelSpace X] (hk : 0 < k) {H : X × ℝ → ℝ} (hH : Measurable H) : ∃ g : X × ℝ → Word, Measurable g ∧
    ∀ x o, Stp (fun y => H (x, y)) → g (x, o) = wdOf k (fun y => H (x, y)) o := by
  obtain ⟨g, hg, hgG⟩ : ∃ g : X × ℝ → Word, Measurable g ∧ ∀ x y, (x, y) ∈ wdG k H → y = g x := by
    refine exists_of_graph (measurableSet_wdG hH) fun x y y' h h' => ?_
    have h1 : Aeq (y.heights k) (y'.heights k) := aeq_of_ae (stp_heights k y) (stp_heights k y') (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.2, measure_eq_zero_iff_ae_notMem.1 h'.2] with r hr hr'
      exact (not_not.1 hr).trans (not_not.1 hr').symm)
    have h2 : ∀ v : Word, v.atNewRoot k 0 = wdOf k (v.heights k) 0 := fun v => can_eq k v
    exact h.1.2.symm.trans
      (((h2 y).trans ((wdOf_congr (stp_heights k y) (stp_heights k y') h1 k 0).trans (h2 y').symm)).trans h'.1.2)
  refine ⟨g, hg, fun x o hS => ?_⟩
  have hn : wdOf k ((wdOf k (fun y => H (x, y)) o).heights k) 0 = wdOf k (fun y => H (x, y)) o := by
    rw [← wdOf_trans hS k o]
    refine wdOf_congr (stp_heights k _) ?_ ?_ k 0
    · have h1 := hS.comp one_ne_zero o
      simpa only [one_mul] using h1
    · rw [wdOf_trans hS k o]
      exact wdOf_heights hk hS o
  refine (hgG (x, o) _ ⟨⟨wdOf_ordered _ _ _, (can_eq k _).trans hn⟩, ?_⟩).symm
  · obtain ⟨S, hSf, h2⟩ := wdOf_heights hk hS o
    refine measure_mono_null (fun y hy => ?_) (hSf.measure_zero _)
    by_contra hyS
    exact hy (h2 y hyS)

end Word

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurableSet_top : MeasurableSet {a : Stage | a.life = ⊤} :=
  PathMeasurable.measurable_life (measurableSet_singleton _)

/-- A stage of infinite lifetime that fits is a good line. -/
theorem fit_line (hF : Fit s v a) (hl : a.life = ⊤) : Line a.path ∧ a.path ∈ Gd s.opp := by
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' hF.gen hl
  have hfin' : a.path.run 1 = pole := hfin
  have h1 := hF.simple
  refine ⟨⟨hF.walk.start, hF.walk.sub, h1.mono Ico_subset_Icc_self, fun t ht h => ?_⟩, hfin, h1, hF.off⟩
  exact ht.2.ne (h1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hfin'.symm))

theorem hh_opp (k : ℝ) (s : Side) : hh k s.opp = -hh k s := by
  unfold hh; rw [sign_opp]; ring

/-! ### The chart and the root -/

/-- The chart of the region beyond the stage. -/
def rgB (s : Side) (a : Stage) : BankMap := if a.life = ⊤ then wallChart s.opp (pth a) else zipB a

theorem measurable_rgB : Measurable (rgB s) :=
  Measurable.ite measurableSet_top ((measurable_wallChart s.opp).comp measurable_pth) measurable_zipB

theorem rgB_eq (hR : a ∈ Reg) (hF : Fit s v a) (hE : Emb (rch s a)) :
    EqOn (fillChart (rgB s a)) (rch s a) (closure half) := by
  unfold rgB rch at *
  by_cases hl : a.life = ⊤
  · obtain ⟨h1, h2⟩ := fit_line hF hl
    rw [ite_eq_left hl, ite_eq_left hl, pth_eq hR]
    exact wch_eq h1 h2
  · rw [ite_eq_right hl] at hE
    rw [ite_eq_right hl, ite_eq_right hl, zipB_eq hR hl]
    exact fill_bk hE.cont

/-- The point of the region which is sent to `-e`. -/
def rt (s : Side) (e : ℝ) (a : Stage) : ℝ := (exists_pt (-e)).choose (rgB s a)

theorem measurable_rt : Measurable (rt s e) := (exists_pt (-e)).choose_spec.1.comp measurable_rgB

theorem rt_eq (hR : a ∈ Reg) (hF : Fit s v a) (hE : Emb (rch s a)) {o : ℝ}
    (ho : rch s a (realPt o) = realPt (-e)) : rt s e a = o := by
  have h0 := rgB_eq hR hF hE
  refine ((exists_pt (-e)).choose_spec.2 _ o ⟨fun p q h => ?_, (h0 (realPt_mem o)).trans ho⟩).symm
  refine Subtype.ext (hE.inj p.2 q.2 ?_)
  rw [← h0 p.2, ← h0 q.2, fill_at _ p.2, fill_at _ q.2]
  exact h

/-- The chart from the region to the half-plane, read from the root. -/
def cht (s : Side) (e : ℝ) (a : Stage) : SphereMap := aff 1 e ∘ fillChart (rgB s a) ∘ aff 1 (rt s e a)

theorem measurable_chB : Measurable fun a => bk (cht s e a) := by
  refine measurable_bk.comp (Measurable.of_eval fun z => ?_)
  have h1 : Measurable fun a => aff 1 (rt s e a) z := by
    have h2 : (fun a => aff 1 (rt s e a) z) = (fun x : ℝ => translate (x : ℂ) z) ∘ rt s e :=
      funext fun a => (congrFun (N7_3Fin.translate_eq (rt s e a)) z).symm
    rw [h2]
    exact (N7_3Fin.measurable_translate z).comp measurable_rt
  exact (N17_2Chart.continuous_aff one_pos e).measurable.comp (measurable_fillChart.comp (measurable_rgB.prodMk h1))

theorem cht_eq (hR : a ∈ Reg) (hF : Fit s v a) (hE : Emb (rch s a)) {o : ℝ}
    (ho : rch s a (realPt o) = realPt (-e)) : EqOn (cht s e a) (phi s e a o) (closure half) := fun p hp => by
  show aff 1 e (fillChart (rgB s a) (aff 1 (rt s e a) p)) = aff 1 e (rch s a (aff 1 o p))
  rw [rt_eq hR hF hE ho, rgB_eq hR hF hE (N17_2Chart.mapsTo_aff one_pos _ hp)]

/-! ### The word -/

/-- **The word of the first line in the region is a measurable function of the stage.** -/
theorem exists_owd (hk : 0 < k) (s : Side) (v : Word) (e : ℝ) : ∃ W : Stage → Word, Measurable W ∧
    ∀ a o, a ∈ Reg → Fit s v a → Emb (rch s a) → rch s a (realPt o) = realPt (-e) →
      W a = wdOf k (hout k s v a) o := by
  have hH : Measurable fun q : Word × ℝ => q.1.heights k q.2 + -hh k s :=
    (N42_1Fin.measurable_heights measurable_fst k measurable_snd).add_const _
  obtain ⟨g, hg, h1⟩ := exists_word hk hH
  refine ⟨fun a => if a.life = ⊤ then iw k s.opp v (-e) (pth a) else
    g ((cv a).reword v (tm (v, a)), rt s e a), Measurable.ite measurableSet_top
      ((measurable_iw (-e)).comp measurable_pth) (hg.comp ((measurable_rew.comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_rt)), fun a o hR hF hE ho => ?_⟩
  beta_reduce
  by_cases hl : a.life = ⊤
  · obtain ⟨h2, h3⟩ := fit_line hF hl
    have h4 : (pk s.opp a.path).chart (realPt o) = realPt (-e) := by
      unfold rch at ho
      rw [ite_eq_left hl] at ho
      exact ho
    rw [ite_eq_left hl, pth_eq hR, iw_eq hk h2 h3 h4]
    refine congrArg (fun b => wdOf k b o) (funext fun y => ?_)
    unfold hin hout rht
    rw [ite_eq_left hl, hh_opp]
  · rw [ite_eq_right hl, rt_eq hR hF hE ho, h1 _ o ((stp_heights k _).add _), cv_eq hR]
    refine congrArg (fun b => wdOf k b o) (funext fun y => ?_)
    unfold hout rht
    rw [ite_eq_right hl]
    rfl

end IGBlueprint.Lib.N7_4Fin
