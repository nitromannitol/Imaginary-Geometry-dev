import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N42_2_SignedField
import IGBlueprint.Lib.N42_2_InnerWordMeas
import IGBlueprint.Lib.N42_1KernelMap
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N42_2_TipSet

/-! The law of the chord at the new tip, given the recorded data and the inner word. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

/-! ## General facts on disintegrations -/


local instance : BorelSpace Sph := ⟨rfl⟩
theorem given_restrict_key {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {Q : Measure Ω} {F : Ω → X} {G : Ω → Y} {L : X → Measure Y}
    (h : Given Q F G L) {S : Set X} (hS : MeasurableSet S) :
    Given (Q.restrict (F ⁻¹' S)) F G L := by
  obtain ⟨hF, hG, hL, hprob, hrect⟩ := h
  have hle : (Q.restrict (F ⁻¹' S)).map F ≤ Q.map F := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply_of_aemeasurable hF.restrict hA, Measure.map_apply_of_aemeasurable hF hA]
    exact Measure.restrict_le_self _
  have hac := Measure.absolutelyContinuous_of_le hle
  refine ⟨hF.restrict, hG.restrict, hL.mono_ac hac, hac.ae_le hprob, fun A B hA hB => ?_⟩
  have hSn : NullMeasurableSet (F ⁻¹' S) Q := hF.nullMeasurableSet_preimage hS
  have hAS : NullMeasurableSet (F ⁻¹' (A ∩ S)) Q := hF.nullMeasurableSet_preimage (hA.inter hS)
  rw [Measure.restrict_apply₀' hSn, Measure.restrict_restrict₀' hSn]
  have e1 : {ω | F ω ∈ A ∧ G ω ∈ B} ∩ F ⁻¹' S = {ω | F ω ∈ A ∩ S ∧ G ω ∈ B} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
    tauto
  have e2 : F ⁻¹' A ∩ F ⁻¹' S = F ⁻¹' (A ∩ S) := rfl
  rw [e1, e2]
  exact hrect _ _ (hA.inter hS) hB

theorem given_coarsen {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {φ : X → X'} {M : X' → Measure Y} (hφ : Measurable φ)
    (h : Given P F G (fun x => M (φ x))) (hM : AEMeasurable M (P.map (φ ∘ F))) :
    Given P (φ ∘ F) G M := by
  obtain ⟨hF, hG, -, hprob, hrect⟩ := h
  have hmap : P.map (φ ∘ F) = (P.map F).map φ :=
    (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hF).symm
  have hφF : AEMeasurable (φ ∘ F) P := hφ.comp_aemeasurable hF
  have hprob' : ∀ᵐ x ∂P.map (φ ∘ F), IsProbabilityMeasure (M x) := by
    obtain ⟨M', hM', he⟩ := hM
    have h1 : ∀ᵐ y ∂P.map F, M (φ y) = M' (φ y) := by
      rw [hmap] at he
      exact ae_of_ae_map hφ.aemeasurable he
    have h2 : ∀ᵐ y ∂P.map F, IsProbabilityMeasure (M' (φ y)) := by
      filter_upwards [hprob, h1] with y hy e
      rwa [← e]
    have hs : MeasurableSet {x | IsProbabilityMeasure (M' x)} := by
      have : {x | IsProbabilityMeasure (M' x)} = (fun x => M' x univ) ⁻¹' {1} := by
        ext x
        exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [this]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp hM') (measurableSet_singleton 1)
    have h3 : ∀ᵐ x ∂P.map (φ ∘ F), IsProbabilityMeasure (M' x) := by
      rw [hmap]
      exact (ae_map_iff hφ.aemeasurable hs).2 h2
    filter_upwards [h3, he] with x hx e
    rwa [e]
  refine ⟨hφF, hG, hM, hprob', fun A B hA hB => ?_⟩
  exact hrect _ _ (hφ hA) hB

/-! ## The chord law is a measurable function of the word -/

theorem exists_measurable_paired (K : ℝ) (hK : 0 < K) :
    ∃ M : Word → Measure (Curve × HField), Measurable M ∧
      ∀ w : Word, w.ordered → M w = paired K w := by
  let Φ : Word × HField → Curve × HField := fun p => (N5_3.uniformGraph ((K,p.1),p.2), p.2)
  have hΦ : Measurable Φ :=
    (N5_3.measurable_uniformGraph.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).prodMk measurable_snd
  have hΦw : ∀ w : Word, Measurable fun H => Φ (w,H) := fun w =>
    hΦ.comp (measurable_const.prodMk measurable_id)
  let κ : ProbabilityTheory.Kernel Word HField :=
    ⟨fun w => w.field K, N7_3Base.measurable_word_field K hK⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun w => N7_3Base.isProbabilityMeasure_word_field hK w⟩
  refine ⟨fun w => (w.field K).map (fun H => Φ (w,H)), ?_, fun w hw => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun w : Word => (w.field K).map (fun H => Φ (w,H)) s)
        = fun w => κ w (Prod.mk w ⁻¹' (Φ ⁻¹' s)) := by
      funext w
      rw [Measure.map_apply (hΦw w) hs]
      rfl
    rw [e]
    exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hΦ hs)
  · have h := N5_3.uniformGraph_spec hK hw
    show (w.field K).map (fun H => Φ (w,H)) = paired K w
    rw [← N4_1.paired_snd' hK hw, Measure.map_map (hΦw w) measurable_snd]
    conv_rhs => rw [← Measure.map_id (μ := paired K w)]
    refine Measure.map_congr ?_
    filter_upwards [h.2] with p hp
    exact Prod.ext hp rfl

/-- The inner word of the wall data of `w`, shifted by the last angle `θ`. -/
def innerOf (K : ℝ) (p : ℝ × Word) : Word :=
  ((p.2.wallData (dual K)).withHeight (-p.1*chi (dual K))).innerWord K

theorem measurable_innerOf (K : ℝ) : Measurable (innerOf K) := measurable_innerWord K

/-- The signed law of the chord, for the inner word of `w` and the angle `θ`. -/
theorem signed_inner (K : ℝ) (hs : Signed422 K) (w : Word) (θ : ℝ) (ho : w.ordered)
    (hl : (innerOf K (θ, w)).legal) :
    (w.field (dual K)).map (fun H => (jointGraph ((K, innerOf K (θ, w)),
        signedIn (dual K) (shift H (-θ*chi (dual K)))),
        signedIn (dual K) (shift H (-θ*chi (dual K))))) = paired K (innerOf K (θ, w)) :=
  (hs w θ ho hl).2

theorem measurable_signed_shift (k : ℝ) :
    Measurable fun p : ℝ × HField => signedIn k (shift p.2 (-p.1*chi k)) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun p : ℝ × HField => signedIn k (shift p.2 (-p.1*chi k)) φ)
      = fun p => N7_1F.turn p.2 φ + ∫ z, angleMean k p.1 z * φ z :=
    funext fun p => signed_apply k p.1 p.2 φ
  rw [e]
  refine ((N25_2.measurable_eval φ).comp (N7_1F.measurable_turn.comp measurable_snd)).add ?_
  have hj : Measurable fun q : ℝ × ℂ => angleMean k q.1 q.2 * φ q.2 := by
    unfold angleMean
    exact ((measurable_const.mul (measurable_const.sub
      (measurable_const.mul (Complex.measurable_arg.comp measurable_snd)))).add
      (measurable_fst.mul_const _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.comp measurable_fst

/-- The kernel statement with the recorded data, the word and the field left abstract. -/
theorem kernel_abstract {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (K : ℝ) (hK : 0 < K) (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → A) (G0 : Ω → HField) (F : A → Word) (hF : Measurable F) (g : A → B)
    (hg1 : Measurable g) (Yf : A × HField → HField) (hYf : Measurable Yf)
    (Fld : A → Measure HField) (h1 : Given P Y G0 Fld) (Q : A → Prop)
    (hae : ∀ᵐ y ∂P.map Y, Q y ∧ (F y).legal)
    (hlaw : ∀ y, Q y → (F y).legal →
      (Fld y).map (fun H => (jointGraph ((K, F y), Yf (y, H)), Yf (y, H))) = paired K (F y))
    (hg : Measurable jointGraph) :
    Given P (fun h => (g (Y h), F (Y h)))
      (fun h => (jointGraph ((K, F (Y h)), Yf (Y h, G0 h)), Yf (Y h, G0 h)))
      (fun z => paired K z.2) := by
  let T : A × HField → Curve × HField := fun p => (jointGraph ((K, F p.1), Yf p), Yf p)
  have hT : Measurable T :=
    (hg.comp ((measurable_const.prodMk (hF.comp measurable_fst)).prodMk hYf)).prodMk hYf
  have h2 : Given P Y (fun h => T (Y h, G0 h)) (fun y => paired K (F y)) := by
    refine N42_1KernelMap.given_map_parameter h1 hT ?_
    filter_upwards [hae] with y hy
    exact hlaw y hy.1 hy.2
  let φ : A → B × Word := fun y => (g y, F y)
  have hφ : Measurable φ := hg1.prodMk hF
  obtain ⟨M, hM, hMe⟩ := exists_measurable_paired K hK
  have hMK : AEMeasurable (fun z : B × Word => paired K z.2) (P.map (φ ∘ Y)) := by
    refine ⟨fun z => M z.2, hM.comp measurable_snd, ?_⟩
    have hs2 : MeasurableSet {z : B × Word | z.2.ordered} :=
      measurable_snd N7_4.measurableSet_ordered_word
    have hz : ∀ᵐ z ∂P.map (φ ∘ Y), z.2.ordered := by
      rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable h1.1]
      refine (ae_map_iff hφ.aemeasurable hs2).2 ?_
      filter_upwards [hae] with y hy
      exact hy.2.1
    filter_upwards [hz] with z hz
    exact (hMe z.2 hz).symm
  exact given_coarsen (M := fun z : B × Word => paired K z.2) hφ h2 hMK

theorem tipWord_innerOf (c : Outward) (K : ℝ) :
    c.tipWord K = innerOf K (c.state.last, c.state.w) := rfl

theorem tipField_shift (c : Outward) (K : ℝ) :
    c.tipField K = signedIn (dual K) (shift (shift c.state.h (c.state.last * chi (dual K)))
      (-c.state.last * chi (dual K))) := by
  rw [N25_2Pin.shift_shift,
    show c.state.last * chi (dual K) + -c.state.last * chi (dual K) = 0 by ring,
    N25_2Pin.shift_zero]
  rfl

theorem tipChord_tip (c : Outward) (K : ℝ) :
    c.tipChord K = jointGraph ((K, c.tipWord K), c.tipField K) := rfl

attribute [local irreducible] innerOf signedIn jointGraph

set_option maxHeartbeats 1600000 in
/-- The kernel statement for an abstract run `R`, so that the unfolding of the run plays no part. -/
theorem kernel_core (K : ℝ) (hK : 4 < K) (μ : Measure HField) [IsProbabilityMeasure μ]
    (R : HField → Outward)
    (hG : Given (μ.restrict {h | (R h).state.done = false})
      (fun h => (Outward.info (R h), (R h).state.w, (R h).state.last))
      (fun h => shift (R h).state.h ((R h).state.last * chi (dual K))) (fun z => z.2.1.field (dual K)))
    (hn : NullMeasurableSet {h | (R h).insideTip} μ)
    (hdn : ∀ h, (R h).insideTip → (R h).state.done = false)
    (hw : ∀ᵐ h ∂μ.restrict {h | (R h).insideTip},
      (R h).state.w.ordered ∧ ((R h).tipWord K).legal)
    (hs : Signed422 K) (hg : Measurable jointGraph) :
    Given (μ.restrict {h | (R h).insideTip}) (fun h => ((R h).info, (R h).tipWord K))
      (fun h => ((R h).tipChord K, (R h).tipField K)) (fun z => paired K z.2) := by
  have hK0 : 0 < K := lt_trans (by norm_num) hK
  let Y := fun h => (Outward.info (R h), (R h).state.w, (R h).state.last)
  let G0 := fun h => shift (R h).state.h ((R h).state.last * chi (dual K))
  have h1 : Given (μ.restrict {h | (R h).insideTip}) Y G0 (fun z => z.2.1.field (dual K)) := by
    have hE : Y ⁻¹' tipSet SphereMap = {h | (R h).insideTip} := by
      ext h
      exact (insideTip_iff_tipSet (R h)).symm
    have hED : {h | (R h).insideTip} ∩ {h | (R h).state.done = false} = {h | (R h).insideTip} :=
      inter_eq_left.2 fun h hh => hdn h hh
    have hPQ : μ.restrict {h | (R h).insideTip}
        = (μ.restrict {h | (R h).state.done = false}).restrict (Y ⁻¹' tipSet SphereMap) := by
      rw [hE, Measure.restrict_restrict₀ (hn.mono_ac
        Measure.restrict_le_self.absolutelyContinuous), hED]
    rw [hPQ]
    exact given_restrict_key hG measurableSet_tipSet
  let F : (WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) × Word × ℝ → Word :=
    fun y => innerOf K (y.2.2, y.2.1)
  have hF : Measurable F :=
    (measurable_innerOf K).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  let Yf : ((WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) × Word × ℝ) × HField → HField :=
    fun p => signedIn (dual K) (shift p.2 (-p.1.2.2*chi (dual K)))
  have hYf : Measurable Yf :=
    (measurable_signed_shift (dual K)).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hae : ∀ᵐ y ∂(μ.restrict {h | (R h).insideTip}).map Y, y.2.1.ordered ∧ (F y).legal := by
    have hs1 : MeasurableSet
        {y : (WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) × Word × ℝ |
          y.2.1.ordered ∧ (F y).legal} :=
      ((measurable_fst.comp measurable_snd) N7_4.measurableSet_ordered_word).inter
        (hF measurableSet_legal)
    refine (ae_map_iff h1.1 hs1).2 ?_
    filter_upwards [hw] with h hh
    refine ⟨hh.1, ?_⟩
    have := hh.2
    rwa [tipWord_innerOf] at this
  have h2 := kernel_abstract K hK0 (μ.restrict {h | (R h).insideTip}) Y G0 F hF Prod.fst
    measurable_fst Yf hYf (fun z => z.2.1.field (dual K)) h1
    (fun y => y.2.1.ordered) hae
    (fun y ho hl => signed_inner K hs y.2.1 y.2.2 ho hl) hg
  have e1 : (fun h => ((R h).info, (R h).tipWord K)) = fun h => ((Y h).1, F (Y h)) :=
    funext fun h => Prod.ext rfl (tipWord_innerOf (R h) K)
  have e2 : (fun h => ((R h).tipChord K, (R h).tipField K))
      = fun h => (jointGraph ((K, F (Y h)), Yf (Y h, G0 h)), Yf (Y h, G0 h)) := by
    funext h
    have ef : (R h).tipField K = Yf (Y h, G0 h) := tipField_shift (R h) K
    have ew : (R h).tipWord K = F (Y h) := tipWord_innerOf (R h) K
    rw [tipChord_tip, ef, ew]
  rw [e1, e2]
  exact h2

/-! ## The kernel statement -/

/-- **Node 42.2, the kernel.** -/
theorem kernel422 (K : ℝ) (b : Steps) (u : BoundaryPlan) (hK : 4 < K)
    (hb : b.valid) (ha : Active422 K b u) (hs : Signed422 K) (hg : Measurable jointGraph)
    (hl : Outward.cutLaw (dual K) b (C422 K b u)) : Kernel422 K b u := by
  have hp : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
      (ContinuousOn.locallyIntegrableOn (fun z hz =>
        ((N42_1WordField.steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet)
  have hw : ∀ᵐ h ∂P422 K b u,
      (C422 K b u h).state.w.ordered ∧ ((C422 K b u h).tipWord K).legal :=
    ha.2.mono fun h hh => ⟨hh.2.1, hh.2.2.2.2.1⟩
  have hcut := hl.2.1
  have hn := ha.1
  unfold Kernel422
  unfold P422 E422 at hw ⊢
  unfold E422 at hn
  have hdn : ∀ h, (C422 K b u h).insideTip → (C422 K b u h).state.done = false :=
    fun h hh => done_false_of_insideTip (dual K) b u h hh
  generalize C422 K b u = R at hcut hn hw hdn ⊢
  exact kernel_core K hK b.law R hcut hn hdn hw hs hg

end IGBlueprint.Lib.N42_2
