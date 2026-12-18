import IGBlueprint.Lib.N21_1PairConditionalRadial
import IGBlueprint.Lib.N21_1PairCodeRest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov

def seenLife (r : Radial) (t : ℝ≥0) : ℝ≥0∞ :=
  if r.life ≤ (t:ℝ≥0∞) then r.life else ⊤

theorem measurable_seenLife_restart {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0} {X : Ω → Radial}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t)) (s : ℝ≥0) :
    Measurable[restartFiltration F T hT s] (fun ω => seenLife (X ω) (T ω+s)) := by
  have hm (g : ℝ≥0∞ → ℝ) (hg : Measurable g) :
      Measurable[restartFiltration F T hT s] (fun ω => g (seenLife (X ω) (T ω+s))) := by
    have hp : IsStronglyProgressive F (fun t ω => g (seenLife (X ω) t)) := by
      apply isStronglyProgressive_of_rightContinuous
      · exact fun t => (hg.comp (hXa t).snd.snd).stronglyMeasurable
      · intro ω t
        by_cases h : (X ω).life ≤ (t:ℝ≥0∞)
        · apply (continuousWithinAt_const (b := g (X ω).life)).congr_of_mem _ (mem_Ici.2 le_rfl)
          intro u hu
          exact congrArg g (if_pos (h.trans (ENNReal.coe_le_coe.2 hu)))
        · have he : ∀ᶠ (u : ℝ≥0) in 𝓝[Ici t] t, (u:ℝ≥0∞) < (X ω).life :=
            (ENNReal.continuous_coe : Continuous (fun u : ℝ≥0 => (u:ℝ≥0∞))).continuousAt.continuousWithinAt
              |>.eventually (Iio_mem_nhds (lt_of_not_ge h))
          apply (continuousWithinAt_const (b := g (⊤:ℝ≥0∞))).congr_of_eventuallyEq ?_ (by simp [seenLife,h])
          filter_upwards [he] with u hu
          exact congrArg g (if_neg (not_le_of_gt hu))
    exact measurable_restart_eval hp hT s
  let g (L : ℝ≥0∞) : ℝ := if L=⊤ then 1 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_singleton ⊤) measurable_const measurable_const
  have htop : MeasurableSet[restartFiltration F T hT s] {ω | seenLife (X ω) (T ω+s)=⊤} := by
    have he : {ω | seenLife (X ω) (T ω+s)=⊤}={ω | g (seenLife (X ω) (T ω+s))=1} := by
      ext ω
      by_cases h : seenLife (X ω) (T ω+s)=⊤ <;> simp [g,h]
    rw [he]
    exact measurableSet_eq_fun (hm g hg) measurable_const
  have he : (fun ω => seenLife (X ω) (T ω+s))=
      fun ω => if seenLife (X ω) (T ω+s)=⊤ then ⊤ else ENNReal.ofReal ((seenLife (X ω) (T ω+s)).toReal) := by
    funext ω
    by_cases h : seenLife (X ω) (T ω+s)=⊤
    · simp only [h,ite_true]
    · simp only [h,ite_false,ENNReal.ofReal_toReal h]
  rw [he]
  exact Measurable.ite htop measurable_const (ENNReal.measurable_ofReal.comp (hm _ ENNReal.measurable_toReal))

theorem measurable_live_atStop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0} {X : Ω → Radial}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t)) :
    MeasurableSet[restartFiltration F T hT 0] {ω | (T ω:ℝ≥0∞)<(X ω).life} := by
  have hh := measurable_seenLife_restart hT hXa 0
  have he : {ω | (T ω:ℝ≥0∞)<(X ω).life}={ω | seenLife (X ω) (T ω+0)=⊤} := by
    ext ω
    by_cases h : (X ω).life ≤ (T ω:ℝ≥0∞)
    · have hn := ne_top_of_le_ne_top ENNReal.coe_ne_top h
      simp [seenLife,h,hn,not_lt_of_ge h]
    · simp [seenLife,h,lt_of_not_ge h]
  rw [he]
  exact hh (measurableSet_singleton ⊤)

theorem measurable_rawStateWord (a : CircleWord) : Measurable (rawStateWord a) := by
  apply measurable_comap_iff.2
  refine measurable_fst.prodMk ?_
  apply measurable_comap_iff.2
  apply Measurable.of_eval
  intro n
  have he (z : RawState a) : (rawStateWord a z).data=List.ofFn fun i : a.Idx => (z.2 i,a.ρ i,a.turns i) := by
    simp [rawStateWord,Radial.atCut,rawStatePath]
  simp only [Function.comp_apply,he]
  by_cases h : n < a.data.length
  · simp only [List.getElem?_ofFn,h,dif_pos]
    exact IGBlueprint.Lib.RMk.measurable_some' (((measurable_pi_apply (⟨n,h⟩ : a.Idx)).comp measurable_snd).prodMk measurable_const)
  · simp only [List.getElem?_ofFn,h,dif_neg]
    exact measurable_const

theorem measurable_record_atStop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0} {X : Ω → Radial}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) (a : CircleWord) :
    Measurable[restartFiltration F T hT 0] (fun ω => (X ω).record a (T ω)) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hXa
  let G := restartFiltration F T hT
  have hProgressive {Y : ℝ≥0 → Ω → ℝ}
      (hYm : ∀ t, Measurable[F t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω)) (u : ℝ≥0) :
      IsStronglyProgressive F (fun t ω => Y (min t u) ω) :=
    isStronglyProgressive_of_rightContinuous
      (fun t => ((hYm (min t u)).mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable)
      (fun ω t => ((hYc ω).comp (continuous_id.min continuous_const)).continuousWithinAt)
  have hw (u : ℝ≥0) : Measurable[G 0] (fun ω => (X ω).W (min (T ω) u)) :=
    measurable_restart_eval_zero (hProgressive hW (fun ω => (hXc ω).1) u) hT 0
  have hv (i : ℕ) (u : ℝ≥0) : Measurable[G 0] (fun ω => (X ω).V i (min (T ω) u)) :=
    measurable_restart_eval_zero (hProgressive (hV i) (fun ω => (hXc ω).2 i) u) hT 0
  have hWp := isStronglyProgressive_of_rightContinuous (fun t => (hW t).stronglyMeasurable)
    (fun ω t => (hXc ω).1.continuousWithinAt (x := t) (s := Ici t))
  have hVp (i : ℕ) := isStronglyProgressive_of_rightContinuous (fun t => (hV i t).stronglyMeasurable)
    (fun ω t => ((hXc ω).2 i).continuousWithinAt (x := t) (s := Ici t))
  have hz : Measurable[G 0] (fun ω => radialRawState a (X ω) (T ω)) := by
    letI : MeasurableSpace Ω := G 0
    exact (measurable_restart_eval_zero hWp hT 0).prodMk (Measurable.of_eval fun i => measurable_restart_eval_zero (hVp i.val) hT 0)
  have hl : Measurable[G 0] (fun ω => seenLife (X ω) (T ω)) := by
    simpa only [add_zero] using measurable_seenLife_restart hT hXa 0
  have hTm := measurable_clock_at_stop hT
  letI : MeasurableSpace Ω := G 0
  refine hTm.prodMk (((Measurable.of_eval hw).prodMk
      ((Measurable.of_eval fun i => Measurable.of_eval (hv i)).prodMk hl)).prodMk ?_)
  have hm := (measurable_rawStateWord a).comp hz
  change Measurable (fun ω => rawStateWord a (radialRawState a (X ω) (T ω))) at hm
  simpa only [rawStateWord_radialRawState] using hm

theorem adapted_radial_rest_atStop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0} {X : Ω → Radial}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) :
    Adapted (restartFiltration F T hT) (fun t ω => ((X ω).rest (T ω)).past t) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hXa
  have hWp := isStronglyProgressive_of_rightContinuous (fun t => (hW t).stronglyMeasurable)
    (fun ω t => (hXc ω).1.continuousWithinAt (x := t) (s := Ici t))
  have hVp (i : ℕ) := isStronglyProgressive_of_rightContinuous (fun t => (hV i t).stronglyMeasurable)
    (fun ω t => ((hXc ω).2 i).continuousWithinAt (x := t) (s := Ici t))
  refine adapted_radial_of_coordinates (measurable_restart_eval hWp hT)
    (fun i => measurable_restart_eval (hVp i) hT) (fun s => ?_)
  have hTm := (measurable_clock_at_stop hT).mono ((restartFiltration F T hT).mono (show 0 ≤ s from bot_le)) le_rfl
  have he : (fun ω => seenLife ((X ω).rest (T ω)) s)=
      fun ω => seenLife (X ω) (T ω+s)-(T ω:ℝ≥0∞) := by
    funext ω
    have hh : (X ω).life-(T ω:ℝ≥0∞) ≤ (s:ℝ≥0∞) ↔ (X ω).life ≤ ((T ω+s:ℝ≥0):ℝ≥0∞) := by
      rw [ENNReal.coe_add,tsub_le_iff_right,add_comm]
    by_cases h : (X ω).life ≤ ((T ω+s:ℝ≥0):ℝ≥0∞)
    · simp only [seenLife,Radial.rest,hh.2 h,h,ite_true]
    · simp only [seenLife,Radial.rest,show ¬(X ω).life-(T ω:ℝ≥0∞) ≤ (s:ℝ≥0∞) from mt hh.1 h,
        h,ite_false,ENNReal.top_sub ENNReal.coe_ne_top]
  change Measurable[restartFiltration F T hT s] (fun ω => seenLife ((X ω).rest (T ω)) s)
  rw [he]
  exact (measurable_seenLife_restart hT hXa s).sub (measurable_coe_nnreal_ennreal.comp hTm)

end IGBlueprint.Lib.N21_1Pair
