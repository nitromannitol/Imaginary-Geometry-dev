import IGBlueprint.Lib.N9_4MirrorStep
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N15_5PlaneArms
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N7_4ActiveFresh
import IGBlueprint.Lib.N7_4WallAlgebra
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N7_3OnePass

/-!
# The upward arc of the opposite side is the mirror arc

For one wall, the pass of side `s.opp` driven by the reflected field is the
mirror image of the pass of side `s`, step by step.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.FlowReflect

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem passWord_opp (k : ℝ) (s : Side) (u : Wall) :
    passWord k s.opp u = (passWord k s u).swap := by
  have hm : ∀ (v : Wall), v.marks s.opp = (v.marks s).map (fun p => (-p.1, p.2)) := by
    intro v
    unfold Wall.marks
    simp [List.map_map, Function.comp_def, opp_sign, neg_mul]
  unfold passWord
  cases s <;> simp [hm, Word.swap, Side.opp, Side.select, Wall.marks, Side.sign,
    List.map_map, Function.comp_def]

theorem const_mirror : (Curve.const (pt 0)).map mirror = Curve.const (pt 0) := by
  have e : mirror (pt 0) = pt 0 := by
    change pt (-(star (0 : ℂ))) = pt 0
    simp
  rw [N1_1.map_eq_cmap N1_1.iso_mirror]
  change N1_1.cmap N1_1.iso_mirror (Curve.ofFun fun _ => pt 0) = Curve.ofFun fun _ => pt 0
  rw [← N1_1.ofFun_comp N1_1.iso_mirror continuousOn_const]
  simp only [Function.comp_def, e]

theorem rel_begin (k : ℝ) (s : Side) (u : Wall) (h : HField) :
    Rel (Cursor.beginPass k s.opp u (reflField h)) (Cursor.beginPass k s u h) := by
  refine ⟨rfl, passWord_opp k s u, rfl, const_mirror.symm, fun z _ => ?_⟩
  change z = mirror (mirror z)
  rw [N1_1.mirror_mirror]

/-! ### A measurable set of good inputs for one step -/

/-- The sampled stage of the swapped word and reflected field has the mirrored driver. -/
def mirrorEq (k : ℝ) : Set (Word × HField) :=
  {p | p.1.ready →
    (sampleStage (k, p.1.swap, reflField p.2)).life = (sampleStage (k, p.1, p.2)).life ∧
    (∀ n, (sampleStage (k, p.1.swap, reflField p.2)).W (N4_6.tq n) =
      -(sampleStage (k, p.1, p.2)).W (N4_6.tq n)) ∧
    (∀ (s : Side) (i n : ℕ), (sampleStage (k, p.1.swap, reflField p.2)).V s i (N4_6.tq n) =
      -(sampleStage (k, p.1, p.2)).V s.opp i (N4_6.tq n)) ∧
    (∀ n, (sampleStage (k, p.1.swap, reflField p.2)).η (N4_6.tq n) =
      LP.reflectC ((sampleStage (k, p.1, p.2)).η (N4_6.tq n)))}

def stepSet (k : ℝ) : Set (Word × HField) :=
  {p | p.1.ordered → p ∈ N7_4.goodSteps k ∧ (p.1.swap, reflField p.2) ∈ N7_4.goodSteps k ∧
    p ∈ mirrorEq k}

theorem measurable_wordSwap : Measurable fun w : Word => w.swap := by
  have hl : Measurable fun w : Word => (w.left, w.right) :=
    comap_measurable (m := inferInstance) fun w : Word => (w.left, w.right)
  have hg : Measurable fun p : ℝ × ℝ => (-p.1, p.2) :=
    measurable_fst.neg.prodMk measurable_snd
  refine measurable_comap_iff.2 ?_
  exact ((N42_1ListCode.measurable_map_list hg).comp (measurable_snd.comp hl)).prodMk
    ((N42_1ListCode.measurable_map_list hg).comp (measurable_fst.comp hl))

theorem measurable_stage (k : ℝ) (hsamp : Sampler sampleStage) :
    Measurable fun p : Word × HField => sampleStage (k, p.1, p.2) :=
  hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

theorem measurable_swapInput :
    Measurable fun p : Word × HField => (p.1.swap, reflField p.2) :=
  (measurable_wordSwap.comp measurable_fst).prodMk (measurable_reflField.comp measurable_snd)

theorem measurableSet_mirrorEq (k : ℝ) (hsamp : Sampler sampleStage) :
    MeasurableSet (mirrorEq k) := by
  let a : Word × HField → Stage := fun p => sampleStage (k, p.1, p.2)
  let b : Word × HField → Stage := fun p => sampleStage (k, p.1.swap, reflField p.2)
  have ha : Measurable a := measurable_stage k hsamp
  have hb : Measurable b := (measurable_stage k hsamp).comp measurable_swapInput
  have hW : ∀ (f : Word × HField → Stage), Measurable f → ∀ t : ℝ≥0,
      Measurable fun p => (f p).W t := fun f hf t =>
    (N2_3.measurable_drive_W_at t).comp (N2_3.measurable_toDrive.comp hf)
  have hV : ∀ (f : Word × HField → Stage), Measurable f → ∀ (s : Side) (i : ℕ) (t : ℝ≥0),
      Measurable fun p => (f p).V s i t := fun f hf s i t =>
    (N2_3.measurable_drive_V_at s i t).comp (N2_3.measurable_toDrive.comp hf)
  have hη : ∀ (f : Word × HField → Stage), Measurable f → ∀ t : ℝ≥0,
      Measurable fun p => (f p).η t := fun f hf t =>
    (PathMeasurable.measurable_eta_at t).comp hf
  have hr : MeasurableSet {p : Word × HField | p.1.ready} :=
    measurable_fst N7_3Base.measurableSet_word_ready
  have e : mirrorEq k = {p : Word × HField | p.1.ready}ᶜ ∪
      ({p | (b p).life = (a p).life} ∩ (⋂ n, {p | (b p).W (N4_6.tq n) = -(a p).W (N4_6.tq n)}) ∩
      (⋂ s : Side, ⋂ i : ℕ, ⋂ n, {p | (b p).V s i (N4_6.tq n) = -(a p).V s.opp i (N4_6.tq n)}) ∩
      (⋂ n, {p | (b p).η (N4_6.tq n) = LP.reflectC ((a p).η (N4_6.tq n))})) := by
    ext p
    simp only [mirrorEq, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter,
      a, b, and_assoc]
    exact imp_iff_not_or
  rw [e]
  haveI : Countable Side := by
    refine Function.Injective.countable (f := fun s : Side => decide (s = .left)) ?_
    intro x y h
    cases x <;> cases y <;> simp_all
  refine hr.compl.union (((?_ : MeasurableSet _).inter ?_).inter ?_ |>.inter ?_)
  · exact measurableSet_eq_fun (PathMeasurable.measurable_life.comp hb) (PathMeasurable.measurable_life.comp ha)
  · exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hW b hb _) (hW a ha _).neg
  · exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun n => measurableSet_eq_fun (hV b hb s i _) (hV a ha s.opp i _).neg
  · exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hη b hb _)
      (LP.continuous_reflectC.measurable.comp (hη a ha _))

theorem stage_eq_of_mirrorEq {k : ℝ} {p : Word × HField} (hp : p ∈ mirrorEq k)
    (hr : p.1.ready) (ha : sampleStage (k, p.1, p.2) ∈ N4_6Gen.Gen)
    (hb : sampleStage (k, p.1.swap, reflField p.2) ∈ N4_6Gen.Gen) :
    sampleStage (k, p.1.swap, reflField p.2) =
      N1_1.reflStage (sampleStage (k, p.1, p.2)) := by
  obtain ⟨hl, hW, hV, hη⟩ := hp hr
  revert ha hb hl hW hV hη
  generalize sampleStage (k, p.1.swap, reflField p.2) = b
  generalize sampleStage (k, p.1, p.2) = a
  intro ha hb hl hW hV hη
  have hd : DenseRange N4_6.tq := TopologicalSpace.denseRange_denseSeq ℝ≥0
  refine N1_2.stage_ext ?_ ?_ hl ?_
  · exact hd.equalizer hb.1.1.1 ha.1.1.1.neg (funext hW)
  · funext s i
    exact hd.equalizer (hb.1.1.2.1 s i) (ha.1.1.2.1 s.opp i).neg (funext (hV s i))
  · exact hd.equalizer hb.1.1.2.2 (LP.continuous_reflectC.comp ha.1.1.2.2) (funext hη)

theorem ae_stepSet {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) (w : Word) :
    ∀ᵐ h ∂w.field k, (w, h) ∈ stepSet k := by
  by_cases hw : w.ordered
  swap
  · exact Filter.Eventually.of_forall fun _ h => absurd h hw
  have hk0 : 0 < k := hk.1
  obtain ⟨_, hG⟩ := N7_4.goodSteps_facts hk hsamp
  have h2 : ∀ᵐ h ∂w.field k, (w.swap, reflField h) ∈ N7_4.goodSteps k := by
    have h := hG w.swap
    rw [field_swap hk0 hw] at h
    exact ae_of_ae_map measurable_reflField.aemeasurable h
  have h3 : ∀ᵐ h ∂w.field k, (w, h) ∈ mirrorEq k := by
    by_cases hr : w.ready
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hr
    filter_upwards [sampleStage_swap hk hr] with h e _
    change (sampleStage (k, w.swap, reflField h)).life = _ ∧ _
    rw [e]
    exact ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  filter_upwards [hG w, h2, h3] with h a b c _
  exact ⟨a, b, c⟩

theorem measurableSet_stepSet {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) :
    MeasurableSet (stepSet k) := by
  obtain ⟨hG, _⟩ := N7_4.goodSteps_facts hk hsamp
  have e : stepSet k = {p : Word × HField | p.1.ordered}ᶜ ∪
      (N7_4.goodSteps k ∩ (fun p : Word × HField => (p.1.swap, reflField p.2)) ⁻¹' N7_4.goodSteps k
        ∩ mirrorEq k) := by
    ext p
    simp only [stepSet, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage,
      and_assoc]
    exact imp_iff_not_or
  rw [e]
  exact (measurable_fst N7_4.measurableSet_ordered_word).compl.union
    ((hG.inter (measurable_swapInput hG)).inter (measurableSet_mirrorEq k hsamp))

/-! ### The mirrored pass -/

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The record of the mirrored cursor, as a function of the record. -/
def mirrorRec (r : Curve × Word × Bool × SphereMap) : Curve × Word × Bool × SphereMap :=
  (r.1.map mirror, r.2.1.swap, r.2.2.1,
    fun z => if z ∈ closure half then mirror (r.2.2.2 (mirror z)) else pole)

theorem measurable_mirrorRec : Measurable mirrorRec := by
  refine (N15_5.measurable_map_mirror.comp measurable_fst).prodMk
    ((measurable_wordSwap.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (Measurable.of_eval fun z => ?_)))
  by_cases hz : z ∈ closure half
  · simp only [if_pos hz]
    exact continuous_mirror.measurable.comp
      ((measurable_pi_apply (mirror z)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · simp only [if_neg hz]
    exact measurable_const

theorem record_mirror {c' c : Cursor} (hR : Rel c' c) : c'.record = mirrorRec c.record := by
  unfold Cursor.record mirrorRec
  refine Prod.ext hR.past (Prod.ext hR.w (Prod.ext hR.done (funext fun z => ?_)))
  dsimp only
  by_cases hz : z ∈ closure half
  · rw [if_pos hz, if_pos hz, if_pos (mirror_closure_half hz)]
    exact hR.chart hz
  · rw [if_neg hz, if_neg hz]

/-- The upward arc of the opposite side, built from the reflected field. -/
theorem upArcCode_mirror {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) (s : Side)
    (u : Wall) (hu : u.valid) [IsProbabilityMeasure ((passWord k s u).field k)]
    (hfresh : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)) :
    ∀ᵐ h ∂(passWord k s u).field k,
      N7_4.upArcCode k s.opp (u, reflField h) = (N7_4.upArcCode k s (u, h)).map mirror := by
  set P := (passWord k s u).field k with hP
  have hk0 : 0 < k := hk.1
  have hhist : AEMeasurable (fun h => (upPass k s u h).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
  have hF := N7_4.upArcCode_eq_of_step_fresh (P := P) (k := k) (s := s) hk hsamp
    (prior := fun _ => ()) (F := upPass k s u) (fun _ => rfl) (fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => hu) hfresh.1 hhist
  have hdone_aem : ∀ n, AEMeasurable (fun h => ((upPass k s u h).cursor n).done) P := by
    intro n
    have hg : Measurable fun f : ℕ → Curve × Word × Bool × SphereMap => (f n).2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))
    exact hg.comp_aemeasurable hhist
  have hstep : ∀ n : ℕ, ∀ᵐ h ∂P, ((upPass k s u h).cursor n).done = false →
      (((upPass k s u h).cursor n).w, ((upPass k s u h).cursor n).h) ∈ stepSet k := by
    intro n
    have hE : MeasurableSet {q : (Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word) × HField |
        (q.1.2.2, q.2) ∈ stepSet k} :=
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
        (measurableSet_stepSet hk hsamp)
    have hae := N1_1.ae_of_given (hfresh.1 n) hE
      (Filter.Eventually.of_forall fun z => ae_stepSet hk hsamp z.2.2)
    exact (ae_restrict_iff'₀ ((hdone_aem n).nullMeasurable (MeasurableSet.singleton false))).1 hae
  have hrel : ∀ᵐ h ∂P, ∀ n, Rel ((upPass k s.opp u (reflField h)).cursor n)
      ((upPass k s u h).cursor n) := by
    filter_upwards [hF, ae_all_iff.2 hstep] with h hsound hall n
    induction n with
    | zero => exact rel_begin k s u h
    | succ n ih =>
      have hs := hsound.2 n
      have hc : Sound ((upPass k s u h).cursor n) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      have e1 : (upPass k s u h).cursor (n + 1) = ((upPass k s u h).cursor n).step k s := by
        unfold Pass.cursor
        rw [Function.iterate_succ_apply']
        rfl
      have e2 : (upPass k s.opp u (reflField h)).cursor (n + 1) =
          ((upPass k s.opp u (reflField h)).cursor n).step k s.opp := by
        unfold Pass.cursor
        rw [Function.iterate_succ_apply']
        rfl
      rw [e1, e2]
      refine rel_step ih hc fun hd hr => ?_
      obtain ⟨hg, hg', heq⟩ := hall n hd hc.ord
      have ha := (hg hr).1
      have hb := (hg' ((ready_swap _).2 hr)).1
      exact ⟨ha, hb, stage_eq_of_mirrorEq heq hr ha hb⟩
  have hGdone : ∀ n, ∀ᵐ h ∂P, ((upPass k s.opp u (reflField h)).cursor n).done =
      ((upPass k s u h).cursor n).done := fun n => hrel.mono fun h hh => (hh n).done
  have hGfresh : ∀ n, Given (P.restrict {h | ((upPass k s.opp u (reflField h)).cursor n).done
        = false})
      (fun h => ((), (upPass k s.opp u (reflField h)).history n,
        ((upPass k s.opp u (reflField h)).cursor n).w))
      (fun h => ((upPass k s.opp u (reflField h)).cursor n).h) (fun z => z.2.2.field k) := by
    intro n
    have hset : {h | ((upPass k s.opp u (reflField h)).cursor n).done = false} =ᵐ[P]
        {h | ((upPass k s u h).cursor n).done = false} := by
      filter_upwards [hGdone n] with h e
      change (_ = false) = (_ = false)
      rw [e]
    rw [Measure.restrict_congr_set hset]
    set ν := P.restrict {h | ((upPass k s u h).cursor n).done = false} with hν
    have hG := hfresh.1 n
    let φ : Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word →
        Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word :=
      fun x => ((), fun i => mirrorRec (x.2.1 i), x.2.2.swap)
    have hφ : Measurable φ :=
      measurable_const.prodMk ((Measurable.of_eval fun i => measurable_mirrorRec.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_wordSwap.comp (measurable_snd.comp measurable_snd)))
    have hK' : Measurable fun z : Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word =>
        z.2.2.field k :=
      (N7_3Base.measurable_word_field k hk0).comp (measurable_snd.comp measurable_snd)
    have hsoundν : ∀ᵐ h ∂ν, ((upPass k s u h).cursor n).w.ordered :=
      ae_restrict_of_ae (hF.mono fun h hh => (hh.2 n).1)
    have hlaw : ∀ᵐ h ∂ν, (((upPass k s u h).cursor n).w.field k).map reflField =
        ((upPass k s u h).cursor n).w.swap.field k :=
      hsoundν.mono fun h hh => (field_swap hk0 hh).symm
    have hprob : ∀ᵐ x' ∂ν.map (φ ∘ fun h => ((), (upPass k s u h).history n,
        ((upPass k s u h).cursor n).w)), IsProbabilityMeasure (x'.2.2.field k) := by
      have hm : MeasurableSet {x' : Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word |
          IsProbabilityMeasure (x'.2.2.field k)} := by
        have e : {x' : Unit × (ℕ → Curve × Word × Bool × SphereMap) × Word |
            IsProbabilityMeasure (x'.2.2.field k)} =
            (fun x' => x'.2.2.field k univ) ⁻¹' {1} := by
          ext x'
          exact isProbabilityMeasure_iff
        rw [e]
        exact ((Measure.measurable_coe MeasurableSet.univ).comp hK') (MeasurableSet.singleton 1)
      refine (ae_map_iff (hφ.comp_aemeasurable hG.1) hm).2 ?_
      have h0 := ae_of_ae_map hG.1 hG.2.2.2.1
      filter_upwards [h0, hlaw] with h hp e
      change IsProbabilityMeasure (((upPass k s u h).cursor n).w.swap.field k)
      rw [← e]
      haveI : IsProbabilityMeasure (((upPass k s u h).cursor n).w.field k) := hp
      exact (Measure.isProbabilityMeasure_map_iff measurable_reflField.aemeasurable).2 inferInstance
    have hres := N7_3OnePass.given_map_deterministic hG hφ (T := fun _ y => reflField y)
      (measurable_reflField.comp measurable_snd) (K' := fun z => z.2.2.field k)
      hK'.aemeasurable hprob hlaw
    refine N7_3OnePass.given_congr_ae hres ?_ ?_
    · refine ae_restrict_of_ae (hrel.mono fun h hh => ?_)
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · exact (record_mirror (hh (min i n))).symm
      · exact (hh n).w.symm
    · exact ae_restrict_of_ae (hrel.mono fun h hh => (hh n).h.symm)
  have hGhist : AEMeasurable (fun h => (upPass k s.opp u (reflField h)).endHistory) P := by
    refine AEMeasurable.congr (f := fun h i => mirrorRec ((upPass k s u h).endHistory i)) ?_ ?_
    · exact (Measurable.of_eval fun i => measurable_mirrorRec.comp
        (measurable_pi_apply i)).comp_aemeasurable hhist
    · filter_upwards [hrel] with h hh
      funext i
      exact (record_mirror (hh i)).symm
  have hG := N7_4.upArcCode_eq_of_step_fresh (P := P) (k := k) (s := s.opp) hk hsamp
    (prior := fun _ => ()) (F := fun h => upPass k s.opp u (reflField h)) (fun _ => rfl)
    (fun _ => rfl) (Filter.Eventually.of_forall fun _ => hu) hGfresh hGhist
  filter_upwards [hF, hG, hrel] with h a b c
  have hlen : (upPass k s.opp u (reflField h)).length = (upPass k s u h).length := by
    unfold Pass.length
    congr 1
    ext n
    simp only [mem_setOf_eq, (c n).done]
  have harc : (upPass k s.opp u (reflField h)).arc = (upPass k s u h).arc.map mirror := by
    unfold Pass.arc
    rw [hlen]
    exact (c _).past
  exact b.1.trans (harc.trans (congrArg (fun c : Curve => c.map mirror) a.1.symm))

/-- The law of the upward arc of the opposite side is the mirrored law. -/
theorem upArcCode_law_mirror {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) (s : Side)
    (u : Wall) (hu : u.valid) [IsProbabilityMeasure ((passWord k s u).field k)]
    (hfresh : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)) :
    ((passWord k s.opp u).field k).map (fun h => N7_4.upArcCode k s.opp (u, h)) =
      (((passWord k s u).field k).map (fun h => N7_4.upArcCode k s (u, h))).map
        (fun c => c.map mirror) := by
  have hord : (passWord k s u).ordered := N7_4.passWord_ordered hu
  have hm : ∀ t : Side, Measurable fun h => N7_4.upArcCode k t (u, h) := fun t =>
    (N7_4.measurable_upArcCode t hsamp).comp (measurable_const.prodMk measurable_id)
  rw [passWord_opp, field_swap hk.1 hord, Measure.map_map (hm _) measurable_reflField,
    Measure.map_map N15_5.measurable_map_mirror (hm _)]
  exact Measure.map_congr (upArcCode_mirror hk hsamp s u hu hfresh)

end IGBlueprint.Lib.N9_4Mirror
