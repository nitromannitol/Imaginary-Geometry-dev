import IGBlueprint.Lib.N7_3FinNst
import IGBlueprint.Lib.N7_3FinStop
import IGBlueprint.Lib.N7_3FinAff
import IGBlueprint.Lib.N7_3FinGiven

/-!
# Node 7.3: the law of the next field, for a fixed state

`WK k`: the field laws of ordered words, as a kernel. `fib_step`: given the stage launched from a fixed
state, if the pass does not end, the next field has the law of the next word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk Reg ae_reg aeFit)

instance : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
instance : Nonempty HField := ⟨0⟩

theorem exists_wk (k : ℝ) : ∃ K : Kernel Word HField, IsMarkovKernel K ∧
    (ordinary k → ∀ w : Word, w.ordered → K w = w.field k) := by
  by_cases hk : ordinary k
  swap
  · exact ⟨Kernel.const _ (Measure.dirac 0), inferInstance, fun h => absurd h hk⟩
  obtain ⟨L, hL, h1⟩ := N2_3KK.exists_coupled_kernel
  have hO : MeasurableSet {w : Word | w.ordered} := N42_1Fin.measurableSet_ordered measurable_id
  let K0 : Word → Measure HField := fun w =>
    if w.ordered then (L (k, w)).map Prod.snd else Measure.dirac 0
  have hK0 : Measurable K0 := Measurable.ite hO
    ((Measure.measurable_map _ measurable_snd).comp (hL.comp (measurable_const.prodMk measurable_id)))
    measurable_const
  have h2 : ∀ w : Word, w.ordered → K0 w = w.field k := fun w hw => by
    show (if w.ordered then _ else _) = _
    rw [ite_eq_left hw, h1 k w hk.1 hw, N37_3.coupled_snd hk.1 hw]
  refine ⟨⟨K0, hK0⟩, ⟨fun w => ?_⟩, fun _ w hw => h2 w hw⟩
  show IsProbabilityMeasure (K0 w)
  by_cases hw : w.ordered
  · rw [h2 w hw]; exact N7_1F.isProb_word k w
  · show IsProbabilityMeasure (if w.ordered then _ else _)
    rw [ite_eq_right hw]; infer_instance

/-- The field laws of the ordered words. -/
def WK (k : ℝ) : Kernel Word HField := (exists_wk k).choose

instance (k : ℝ) : IsMarkovKernel (WK k) := (exists_wk k).choose_spec.1

theorem WK_eq {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) : WK k w = w.field k :=
  (exists_wk k).choose_spec.2 hk w hw

variable {k : ℝ} {s : Side} {x : Cst}

theorem nfd_active {a : Stage} (hr : x.2.1.ready) (hR : a ∈ Reg) (hl : a.life ≠ ⊤) (hF : Fit s x.2.1 a)
    (h : HField) : nfd k s ((x, a), h) = a.active k h a.life.toNNReal := by
  obtain ⟨y, hX, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  unfold nfd zet
  rw [show ((x, a), h).1.1.2.1 = x.2.1 from rfl, ite_eq_left hr, zipB_eq hR hl]
  exact ((hX.frel h).fld hX.emb hX.trav.sees).symm

theorem nwd_active {a : Stage} (hr : x.2.1.ready) (hR : a ∈ Reg) :
    nwd k s (x, a) = a.reword x.2.1 a.life.toNNReal := by
  unfold nwd
  rw [show (x, a).1.2.1 = x.2.1 from rfl, ite_eq_left hr, cv_eq hR]
  rfl

theorem nfd_conn {a : Stage} (hr : ¬ x.2.1.ready) (hE : x.2.1.sites s ∩ s.ray ≠ ∅) (h : HField) :
    nfd k s ((x, a), h) = affPull 1 (nextMark x.2.1 s) h := by
  have h1 : 0 < s.sign * nextMark x.2.1 s := (Finset.mem_filter.1 (nextMark_spec hE).1).2
  obtain ⟨g2, -, -⟩ := trav_translate h1
  unfold nfd zet
  rw [show ((x, a), h).1.1.2.1 = x.2.1 from rfl, ite_eq_right hr]
  refine (FRel.fld ?_ g2.emb g2.sees).symm
  rw [translate_eq]
  exact FRel.scale one_pos _ h

theorem conn_law (hk : ordinary k) (w : Word) (m : ℝ) :
    (w.field k).map (affPull 1 m) = (w.atNewRoot k m).field k := by
  have : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  refine aff_law (X := id) (N4_5J.marks_fin w) (N7_1F.gff_word k w) ⟨_, N7_1F.mean_spec k w⟩ one_pos
    ⟨insert 0 ((fun y => y - m) '' (w.breaks : Set ℝ)), ((Finset.finite_toSet _).image _).insert 0,
      fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  have h1 : (w.atNewRoot k m).heights k y = w.heights k (y + m) + 0 * chi k :=
    N5_2Fin.heights_value (b := ⟨w.heights k, w.breaks⟩) hk.1 (breaks_valid w k) m 0 hy.1
      fun h => hy.2 ⟨y + m, h, by ring⟩
  rw [h1, zero_mul, add_zero, one_mul]

/-- The joint law of the stage and the field, read by the sampler. -/
theorem smp_law (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h => (smp k (w, h), h)) = coupled k w := by
  have hm : Measurable fun h : HField => (smp k (w, h), h) :=
    ((measurable_smp k).comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
  rw [← N37_3.coupled_snd hk.1 hw.1, Measure.map_map hm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := coupled k w)]
  refine Measure.map_congr ?_
  filter_upwards [N42_1Fin.sampler.2 k hk w hw] with p hp
  show (smp k (w, p.2), p.2) = p
  have h1 : smp k (w, p.2) = p.1 := (ite_eq_left hw).trans hp
  rw [h1]

/-- The words met by a pass. -/
def Cls (k : ℝ) (s : Side) (w : Word) : Prop := w.ordered ∧ ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r

/-- Almost every stage sampled from a word met by a pass is regular and fits. -/
theorem ae_smp_fit (hk : ordinary k) {w : Word} (hw : w.ready) (hc : Cls k s w) :
    ∀ᵐ a ∂stageLaw k w, a ∈ Reg ∧ Fit s w a := (ae_reg hk hw).and (aeFit hk s w hw hc.2)

/-- **The next field, for a fixed state.** -/
theorem fib_step (hk : ordinary k) (hc : Cls k s x.2.1) :
    CL (((x.2.1.field k).map fun h => (smp k (x.2.1, h), h)).restrict {p | (x, p.1) ∉ lst s})
      (fun p => (x, p.1)) (fun p => nfd k s ((x, p.1), p.2)) ((WK k).comap (nwd k s) (measurable_nwd k s)) := by
  have hE : MeasurableSet {a : Stage | (x, a) ∉ lst s} :=
    (measurable_prodMk_left (measurableSet_lst s)).compl
  have hT : Measurable fun p : Stage × HField => nfd k s ((x, p.1), p.2) :=
    (measurable_nfd k s).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let Λ : Kernel (Cst × Stage) HField := (WK k).comap (nwd k s) (measurable_nwd k s)
  let Λ' : Kernel Stage HField := Λ.comap (Prod.mk x) measurable_prodMk_left
  suffices h : CL (((x.2.1.field k).map fun h => (smp k (x.2.1, h), h)).restrict
      (Prod.fst ⁻¹' {a : Stage | (x, a) ∉ lst s})) Prod.fst
      (fun p : Stage × HField => nfd k s ((x, p.1), p.2)) Λ' from
    h.coarsen (K' := Λ) (g := Prod.mk x) measurable_prodMk_left (Eventually.of_forall fun p => rfl)
  by_cases hr : x.2.1.ready
  · obtain ⟨G, K₀, hG, hK, hmap, hae⟩ := region_law hk hr
    have hp : IsProbabilityMeasure (paired k x.2.1) := N4_5K.isProb_paired hk hr
    rw [smp_law hk hr, ← hmap]
    refine cl_fiber hG hK hT hE ?_
    have h1 : (paired k x.2.1).map (fun p => G p.1) = stageLaw k x.2.1 := by
      have hGm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
        (hG.comp measurable_fst).prodMk measurable_snd
      rw [← N15_6.coupled_fst hk.1 hr.1, ← hmap, Measure.map_map measurable_fst hGm]
      rfl
    have h2 : ((paired k x.2.1).map Prod.fst).map G = stageLaw k x.2.1 := by
      rw [Measure.map_map hG measurable_fst]; exact h1
    have h3 := ae_smp_fit hk hr hc
    rw [← h2] at h3
    filter_upwards [hae, hK.2.2.2.1, ae_of_ae_map hG.aemeasurable h3] with c hc1 hc2 hc3 hl
    obtain ⟨g1, g2, g3⟩ := hc1
    obtain ⟨g4, g5⟩ := hc3
    have hl' : (G c).life ≠ ⊤ := fun e => hl (Or.inl ⟨hr, e⟩)
    have e1 : (fun h => nfd k s ((x, G c), h)) = fun h => (G c).active k h (G c).life.toNNReal :=
      funext fun h => nfd_active hr g4 hl' g5 h
    obtain ⟨y, hX, -, ho⟩ := g5.stop_at (lt_top_iff_ne_top.2 hl')
    rw [e1, active_law g2 (ENNReal.coe_toNNReal hl').symm hX g3]
    show _ = WK k (nwd k s (x, G c))
    rw [nwd_active hr g4, WK_eq hk (ho hr.1)]
  · have hsm : ∀ h, smp k (x.2.1, h) = default := fun h => ite_eq_right hr
    have hprob : IsProbabilityMeasure (x.2.1.field k) := N7_1F.isProb_word k _
    let ρ : Measure (Unit × HField) := (x.2.1.field k).map fun h => ((), h)
    have hm0 : Measurable fun h : HField => ((), h) := measurable_const.prodMk measurable_id
    have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).2 hprob
    have hgv : Given ρ Prod.fst Prod.snd fun _ => x.2.1.field k := by
      refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, aemeasurable_const,
        Eventually.of_forall fun _ => hprob, fun A B hA hB => ?_⟩
      rw [lintegral_const, Measure.restrict_apply_univ,
        show {ω : Unit × HField | ω.1 ∈ A ∧ ω.2 ∈ B} = A ×ˢ B from rfl,
        Measure.map_apply hm0 (hA.prod hB), Measure.map_apply hm0 (measurable_fst hA)]
      by_cases hu : () ∈ A
      · have e1 : (fun h : HField => ((), h)) ⁻¹' A ×ˢ B = B := by ext h; simp [hu]
        have e2 : (fun h : HField => ((), h)) ⁻¹' (Prod.fst ⁻¹' A) = univ := by ext h; simp [hu]
        rw [e1, e2, measure_univ, mul_one]
      · have e1 : (fun h : HField => ((), h)) ⁻¹' A ×ˢ B = ∅ := by ext h; simp [hu]
        have e2 : (fun h : HField => ((), h)) ⁻¹' (Prod.fst ⁻¹' A) = ∅ := by ext h; simp [hu]
        rw [e1, e2, measure_empty, mul_zero]
    have e : (x.2.1.field k).map (fun h => (smp k (x.2.1, h), h)) =
        ρ.map fun p : Unit × HField => ((fun _ : Unit => (default : Stage)) p.1, p.2) := by
      have hm1 : Measurable fun p : Unit × HField => ((fun _ : Unit => (default : Stage)) p.1, p.2) :=
        measurable_const.prodMk measurable_snd
      rw [Measure.map_map hm1 hm0]
      congr 1
      funext h
      rw [hsm h]
      rfl
    rw [e]
    refine cl_fiber measurable_const hgv hT hE (Eventually.of_forall fun _ hl => ?_)
    have hE' : x.2.1.sites s ∩ s.ray ≠ ∅ := fun e => hl (Or.inr ⟨hr, e⟩)
    have e1 : (fun h => nfd k s ((x, (default : Stage)), h)) = affPull 1 (nextMark x.2.1 s) :=
      funext fun h => nfd_conn hr hE' h
    rw [e1, conn_law hk]
    show _ = WK k (nwd k s (x, default))
    have hnw : nwd k s (x, default) = x.2.1.atNewRoot k (nextMark x.2.1 s) := ite_eq_right hr
    rw [hnw, WK_eq hk ?_]
    exact N5_2.word_ordered _ _ _ _

end IGBlueprint.Lib.N7_3Fin
