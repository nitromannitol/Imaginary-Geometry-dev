import IGBlueprint.Lib.N42_1FinFibF

/-!
# Node 42.1: the field after an active step, for a fixed state

`flow_field`: after an active piece of finite length, the characters of the next field given the record
of the strand are those of the field of the next word.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

variable {κ : Measure HField} [IsProbabilityMeasure κ] {k : ℝ} {b : Steps} {u : BoundaryPlan} {S : Skel}
  {i : BoundaryTurn}

/-- Conditional expectations of functions equal on a known event. -/
theorem condExp_congr_on {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : MeasurableSet[m] E) {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ᵐ ω ∂P, ω ∈ E → f ω = g ω) : ∀ᵐ ω ∂P, ω ∈ E → (P[f | m]) ω = (P[g | m]) ω := by
  have h1 : E.indicator f =ᵐ[P] E.indicator g := by
    filter_upwards [h] with ω hω
    by_cases hE' : ω ∈ E
    · rw [indicator_of_mem hE', indicator_of_mem hE', hω hE']
    · rw [indicator_of_notMem hE', indicator_of_notMem hE']
  filter_upwards [condExp_indicator (m := m) hf hE, condExp_indicator (m := m) hg hE,
    condExp_congr_ae (m := m) h1] with ω h2 h3 h4 h5
  rw [h2, h3, indicator_of_mem h5, indicator_of_mem h5] at h4
  exact h4

theorem active_shift {v : Word} {a : Stage} (hr : Reg v a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (g : HField)
    (c : ℝ) : a.active k (shift g c) t = shift (a.active k g t) c := by
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  obtain ⟨-, h2, h3, h4⟩ := hr.unzip ht
  have hu : Conf (a.unzip t) := ⟨h2, h4, h3⟩
  exact hu.pull_shift (continuousOn_const.mul (N37_3.continuousOn_logTerm hW hW0 t.coe_nonneg)) g c

theorem fixS_good {v : Word} {a : Stage} (hg : StrandOK k v a) : fixS a = a := by
  have h1 : normS a = a := normS_eq (N2_3.good_of_regular (regular_of hg.reg hg.pos))
  unfold fixS
  rw [h1]
  exact ite_eq_left hg.reg.zero

theorem flow_done {a : Stage} (T : Stage → ℝ≥0∞) :
    (skFlow k S i (recT T a)).done = false ↔ (recT T a).1.life < ⊤ := by
  by_cases h : (recT T a).1.life = ⊤
  · rw [skFlow_top h, h]
    simp
  · rw [skFlow_fin h]
    simp [lt_top_iff_ne_top, h]

/-- The current field, zero after the end. -/
def Skel.gf (S : Skel) (h : HField) : HField := if S.done = true then 0 else S.fld h

theorem Skel.gf_live (hd : S.done = false) (h : HField) : S.gf h = S.fld h := by
  unfold Skel.gf
  rw [hd]
  exact ite_eq_right Bool.false_ne_true

/-- The next field is the active field at the end of the piece. -/
theorem next_fld (hS : SSt k b u S) (hd : S.done = false) {h : HField}
    (hg : StrandOK k (S.turn k i) (S.strand k i h)) (hT : OwnT (i.test S.log))
    (hl : (recT (i.test S.log) (S.strand k i h)).1.life < ⊤) :
    shift ((skFlow k S i (recT (i.test S.log) (S.strand k i h))).fld h) (i.θ * chi k) =
      actT k (i.test S.log) (S.strand k i h, S.src k i h) := by
  set a := S.strand k i h with ha
  rw [recT_life] at hl
  have hle : ((min (i.test S.log a) a.life).toNNReal : ℝ≥0∞) ≤ a.life := by
    rw [ENNReal.coe_toNNReal hl.ne]
    exact min_le_right _ _
  have h1 := (same_flow (h := h) hS hd hg hT).1
  have hfl : ftime (S.out h) k i < ⊤ := hl
  rw [flow_fin hfl] at h1
  have h2 : a.active k (S.fld h) (min (i.test S.log a) a.life).toNNReal =
      (skFlow k S i (recT (i.test S.log) a)).fld h := h1.h rfl
  unfold actT
  rw [fixS_good hg, ← h2]
  exact (active_shift hg.reg hle _ _).symm

/-- **The characters of the next field given the record of the strand.** -/
theorem flow_field (hk : flowing k) (ha : b.permits k u) (hF : FibOK κ k b u S) (hd : S.done = false)
    (hi : i ∈ u) (hr : (S.turn k i).ready) (hT : OwnT (i.test S.log)) (φ : HTest) :
    ∀ᵐ h ∂κ, (skFlow k S i (recT (i.test S.log) (S.strand k i h))).done = false →
      κ[fun h => cis (shift ((skFlow k S i (recT (i.test S.log) (S.strand k i h))).gf h) (i.θ * chi k) φ) |
        observed (recT (i.test S.log) ∘ S.strand k i)] h =
        charGaussian (∫ z, (skFlow k S i (recT (i.test S.log) (S.strand k i h))).w.mean k z * φ z)
          (gc IGBlueprint.H φ φ) := by
  set T := i.test S.log with hTdef
  have hgood := ae_good_strand hk ha hF hd hi hr
  have hl := strand_law hk hF hd hr
  have hY := hF.sst.meas_src hd i
  have hA := hF.sst.meas_strand hd i
  have hR : Measurable (recT T ∘ S.strand k i) := (measurable_recT hT.meas).comp hA
  have hev := fun g => LQGMetric.measurable_distOn_apply (U := hWin) (φ := g)
  have hE : MeasurableSet[observed (recT T ∘ S.strand k i)] {h | (recT T (S.strand k i h)).1.life < ⊤} :=
    ⟨{p : Stage × Bool | p.1.life < ⊤},
      measurableSet_lt (PathMeasurable.measurable_life.comp measurable_fst) measurable_const, rfl⟩
  have hact : Measurable fun h => actT k T (S.strand k i h, S.src k i h) φ :=
    (hev φ).comp ((measurable_actT k hT.meas).comp (hA.prodMk hY))
  -- the field after the step, read by cases
  have hfm : AEMeasurable (fun h => shift ((skFlow k S i (recT T (S.strand k i h))).gf h) (i.θ * chi k) φ) κ := by
    refine ⟨fun h => if (recT T (S.strand k i h)).1.life < ⊤ then actT k T (S.strand k i h, S.src k i h) φ
      else shift 0 (i.θ * chi k) φ, Measurable.ite (hR.comap_le _ hE) hact measurable_const, ?_⟩
    filter_upwards [hgood] with h hg
    by_cases h1 : (recT T (S.strand k i h)).1.life < ⊤
    · rw [ite_eq_left h1, Skel.gf_live ((flow_done T).2 h1), next_fld hF.sst hd hg.ok hT h1]
    · rw [ite_eq_right h1, skFlow_top (not_lt_top_iff.1 h1)]
      rfl
  have h2 := condExp_congr_on hE
    (f := fun h => cis (shift ((skFlow k S i (recT T (S.strand k i h))).gf h) (i.θ * chi k) φ))
    (g := fun h => cis (actT k T (S.strand k i h, S.src k i h) φ))
    (integrable_cis hfm.aestronglyMeasurable) (integrable_cis hact.aestronglyMeasurable)
    (by filter_upwards [hgood] with h hg h1
        rw [Skel.gf_live ((flow_done T).2 h1), next_fld hF.sst hd hg.ok hT h1])
  filter_upwards [hgood, h2, fib_active hk.1 hr hA hY hl hT φ] with h hg h3 h4 h5
  have h6 := (flow_done (S := S) (i := i) T).1 h5
  refine (h3 h6).trans ((h4 h6).trans ?_)
  have hreg := regular_of hg.ok.reg hg.ok.pos
  have e1 : (skFlow k S i (recT T (S.strand k i h))).w =
      (S.strand k i h).reword (S.turn k i) (min (T (S.strand k i h)) (S.strand k i h).life).toNNReal := by
    rw [skFlow_fin h6.ne, recT_life]
    rw [recT_life] at h6
    rw [recT_eq T hreg]
    show (cutStage _ _).reword _ _ = _
    have hB2 : cutStage (S.strand k i h) (min (T (S.strand k i h)) (S.strand k i h).life) =
        RootData.stopped (S.strand k i h) (min (T (S.strand k i h)) (S.strand k i h).life).toNNReal := by
      unfold cutStage
      rw [ite_eq_right h6.ne]
    rw [hB2, reword_stopped]
  rw [e1, recT_eq T hreg, recMean_core hreg (min_le_right _ _)]
  rfl

end IGBlueprint.Lib.N42_1Fin
