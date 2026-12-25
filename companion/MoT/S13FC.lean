import IGBlueprint.Lib.N56_3FinStrand
import MoT.S13FB

/-! # 13-F, third part: the conditional law of the field given the ray `y` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Disks Both rep representative rep_info rep_chord glue glue_arms measurable_glue arms chartMap measurable_chartMap ae_chartMap indep_rep legal_good countable_disks)

variable {γ T y : ℝ} {ι : Type} {x : ι → ℝ}

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-! ### Independence of two halves of an independent family -/

theorem comap_pi {Ω A β : Type} [MeasurableSpace β] (f : A → Ω → β) :
    MeasurableSpace.comap (fun ω a => f a ω) MeasurableSpace.pi = ⨆ a, MeasurableSpace.comap (f a) inferInstance := by
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun a => ?_
  rw [MeasurableSpace.comap_comp]
  rfl

theorem indep_halves {Ω A B β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω} {f : A ⊕ B → Ω → β}
    (hm : ∀ i, Measurable (f i)) (h : iIndepFun f μ) :
    IndepFun (fun ω a => f (Sum.inl a) ω) (fun ω b => f (Sum.inr b) ω) μ := by
  have h1 := indep_iSup_of_disjoint (fun i => (hm i).comap_le) h.iIndep
    (S := range Sum.inl) (T := range Sum.inr) isCompl_range_inl_range_inr.disjoint
  rw [iSup_range, iSup_range] at h1
  show Indep _ _ μ
  rw [comap_pi, comap_pi]
  exact h1

/-! ### Rays on one side as functions of the component fields -/

/-- The ray at `x i` put together from the fields of the components on the side `s`. -/
def assemble (γ T y : ℝ) (x : ι → ℝ) {c : Curve} (hc : N5_3Fin.Good c) (s : Side) (Φ : Disks s c → HField)
    (i : {i // Beyond s y (x i)}) : Curve :=
  glue (σ := s) hc fun j => chartMap (γ ^ 2) (rayWord (width s T y) (subPos s y (x i))) (representative j)
    (ray γ (width s T y) (subPos s y (x i)) (Φ j))

theorem measurable_assemble (hγ : γ ∈ Ioo 0 2) (hx : ∀ i, x i ∈ Ioo 0 T) {c : Curve} (hc : N5_3Fin.Good c) (s : Side) :
    Measurable (assemble γ T y x hc s) :=
  measurable_pi_iff.2 fun i => (measurable_glue hc).comp (measurable_pi_iff.2 fun j =>
    (measurable_chartMap _ _ _).comp ((measurable_ray hγ (sub_mem (hx i) i.2)).comp (measurable_pi_apply j)))

theorem sideRays_eq [Countable ι] (hγ : γ ∈ Ioo 0 2) (hx : ∀ i, x i ∈ Ioo 0 T) {c : Curve} (hc : N5_3Fin.Good c)
    {μ : Measure HField}
    (h1 : ∀ p : Pocket, p.ofChord c → HasLawOn μ (sideField γ y p) (fanData γ (width p.side T y)).law ∧
      ∀ᵐ h ∂μ, ∀ i, Beyond p.side y (x i) →
        p.branch (ray γ T (x i) h) = ray γ (width p.side T y) (subPos p.side y (x i)) (sideField γ y p h))
    (h2 : ∀ᵐ h ∂μ, ∀ s i, Beyond s y (x i) → Pasted c (ray γ T (x i) h) s) (s : Side) :
    sideRays γ T y x s =ᵐ[μ] fun h => assemble γ T y x hc s fun j => sideField γ y (representative j) h := by
  have := countable_disks (σ := s) hc
  have hk := flowing_sq hγ
  have h3 : ∀ᵐ h ∂μ, ∀ (j : Disks s c) (i : {i // Beyond s y (x i)}),
      (representative j).branch (ray γ T (x i) h) =
        ray γ (width s T y) (subPos s y (x i)) (sideField γ y (representative j) h) ∧
      chartMap (γ ^ 2) (rayWord (width s T y) (subPos s y (x i))) (representative j)
        (ray γ (width s T y) (subPos s y (x i)) (sideField γ y (representative j) h)) =
      (ray γ (width s T y) (subPos s y (x i)) (sideField γ y (representative j) h)).map (representative j).chart := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    obtain ⟨hp, hs, -⟩ := rep_info j
    obtain ⟨h4, h5⟩ := h1 _ hp
    rw [hs] at h4 h5
    have hx' := sub_mem (hx i) i.2
    refine (h5.mono fun h h6 => h6 i i.2).and ?_
    have h7 := ae_chartMap hk.1 hp (rayWord_legal hx').1
    have h8 := (ray_law hγ hx').2
    rw [show chordal (γ ^ 2) (rayWord (width s T y) (subPos s y (x i))) = _ from h8.symm, ← h4.2,
      Measure.map_map (measurable_ray hγ hx') (measurable_sideField hp γ y)] at h7
    exact ae_of_ae_map ((measurable_ray hγ hx').comp (measurable_sideField hp γ y)).aemeasurable h7
  filter_upwards [h2, h3] with h h4 h5
  funext i
  rw [show sideRays γ T y x s h i = ray γ T (x i) h from rfl, ← glue_arms hc (h4 s i i.2)]
  unfold assemble
  congr 1
  funext j
  rw [(h5 j i).2, ← (h5 j i).1]
  rfl

/-! ### Assembly -/

theorem across_frame {c : Curve} {μ : Measure HField} (hy : y ∈ Ioo 0 T)
    (h : PocketFields (γ ^ 2) (rayWord T y) c (μ.map (frame γ y))) :
    Across μ (fun p => p.ofChord c) (sideField γ y) := by
  intro n p hp hi
  have h1 := h.2 n p (fun i => ⟨hp i, Or.inr (Or.inl (rayWord_legal hy))⟩) hi
  have hm : ∀ i, Measurable fun h : HField => (p i).inPocket (γ ^ 2) h := fun i => by
    have := N5_3Fin.measurable_shifted (hp i) (γ ^ 2) 0
    simpa only [shift_zero] using this
  have h2 : iIndepFun (fun i h => (p i).inPocket (γ ^ 2) (frame γ y h)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h1 ⊢
    intro S A hA
    have h3 := h1 S hA
    rw [Measure.map_apply (measurable_frame γ y) (S.measurableSet_biInter fun i hi => hm i (hA i hi))] at h3
    rw [preimage_iInter₂] at h3
    refine h3.trans (Finset.prod_congr rfl fun i hi => ?_)
    rw [Measure.map_apply (measurable_frame γ y) (hm i (hA i hi))]
    rfl
  have h3 := h2.comp (fun i u => shift u (-((1 - subPos (p i).side y y) * lam (γ ^ 2)))) fun i => measurable_shift _
  refine h3.congr fun i => Eventually.of_forall fun h => ?_
  show shift ((p i).inPocket (γ ^ 2) (frame γ y h)) _ = _
  rw [frame_side (hp i)]
  unfold frame
  rw [shift_shift, add_neg_cancel, shift_zero]

theorem read_same [IsProbabilityMeasure (fanData γ T).law] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) :
    ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), ∀ᵐ h ∂base γ T y c, ray γ T y h = c := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hm := measurable_ray hγ hy
  have h : Conditional (fanData γ T).law (ray γ T y) (ray γ T y) fun c ν => ν = Measure.dirac c := by
    refine ⟨Measure.dirac, ⟨hm.aemeasurable, hm.aemeasurable, Measure.measurable_dirac.aemeasurable,
      .of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩, .of_forall fun _ => rfl⟩
    have e : ∀ ω, Measure.dirac (ray γ T y ω) B = (ray γ T y ⁻¹' B).indicator 1 ω := fun ω => by
      rw [Measure.dirac_apply' _ hB]; rfl
    simp_rw [e]
    rw [lintegral_indicator_one (hm hB), Measure.restrict_apply (hm hB)]
    congr 1
    ext ω; exact and_comm
  filter_upwards [cond_read hm hm h] with c hc
  refine ae_of_ae_map (f := ray γ T y) hm.aemeasurable (p := fun z => z = c) ?_
  rw [show (base γ T y c).map (ray γ T y) = _ from hc]
  exact (ae_dirac_iff (p := fun z => z = c) (measurableSet_singleton c)).2 rfl

/-- **The conditional law of the field given the ray `y`.** -/
theorem base_given [IsProbabilityMeasure (fanData γ T).law] [Countable ι] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T)
    (hx : ∀ i, x i ∈ Ioo 0 T) :
    ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), FieldGiven γ T y x c (base γ T y c) := by
  have hl : y / 2 ∈ Ioo 0 T := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
  have hr : (y + T) / 2 ∈ Ioo 0 T := ⟨by linarith [hy.1, hy.2], by linarith [hy.2]⟩
  have a1 : ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), ∀ (i : ι) (s : Side), Beyond s y (x i) →
      ReadsSecond (γ ^ 2) s (rayWord T (x i)) (s.select (y - x i - 2) (x i - y - 2)) c
        ((base γ T y c).map fun h => (ray γ T (x i) h, frame γ (x i) h)) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ s : Side, ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), Beyond s y (x i) →
      ReadsSecond (γ ^ 2) s (rayWord T (x i)) (s.select (y - x i - 2) (x i - y - 2)) c
        ((base γ T y c).map fun h => (ray γ T (x i) h, frame γ (x i) h)) := fun s => by
      by_cases hs : Beyond s y (x i)
      · exact (read_second hγ hy (hx i) s hs).mono fun c h _ => h
      · exact .of_forall fun c h => absurd h hs
    filter_upwards [h1 .left, h1 .right] with c h2 h3 s
    cases s
    exacts [h2, h3]
  have a2 := read_second hγ hy hl .left (show y / 2 < y by linarith [hy.1])
  have a3 := read_second hγ hy hr .right (show y < (y + T) / 2 by linarith [hy.2])
  have a4 := legal_good (ordinary_sq hγ) (rayWord_legal hy)
  rw [show chordal (γ ^ 2) (rayWord T y) = _ from (ray_law hγ hy).2.symm] at a4
  filter_upwards [a1, a2, a3, a4, read_fields hγ hy, read_same hγ hy] with c b1 b2 b3 hc b5 b6
  have hP : IsProbabilityMeasure (base γ T y c) := by unfold base; infer_instance
  have hlaw : ∀ p : Pocket, p.ofChord c → HasLawOn (base γ T y c) (sideField γ y p) (fanData γ (width p.side T y)).law ∧
      ∀ᵐ h ∂base γ T y c, ∀ i, Beyond p.side y (x i) →
        p.branch (ray γ T (x i) h) = ray γ (width p.side T y) (subPos p.side y (x i)) (sideField γ y p h) := by
    intro p hp
    refine ⟨?_, ae_all_iff.2 fun i => ?_⟩
    · rcases hs : p.side with _ | _
      · have := (pocket_ray hγ hl hp (y := y) (by rw [hs]; show y / 2 < y; linarith [hy.1]) (by rw [hs]; exact b2)).1
        rwa [hs] at this
      · have := (pocket_ray hγ hr hp (y := y) (by rw [hs]; show y < (y + T) / 2; linarith [hy.2]) (by rw [hs]; exact b3)).1
        rwa [hs] at this
    · by_cases hs : Beyond p.side y (x i)
      · exact (pocket_ray hγ (hx i) hp hs (b1 i _ hs)).2.mono fun h h1 _ => h1
      · exact .of_forall fun h h1 => absurd h1 hs
  have hpas : ∀ᵐ h ∂base γ T y c, ∀ s i, Beyond s y (x i) → Pasted c (ray γ T (x i) h) s := by
    have h1 : ∀ s : Side, ∀ᵐ h ∂base γ T y c, ∀ i, Beyond s y (x i) → Pasted c (ray γ T (x i) h) s := fun s =>
      ae_all_iff.2 fun i => by
        by_cases hs : Beyond s y (x i)
        · have h2 := (b1 i s hs).1.2.1
          have h3 := ae_of_ae_map measurable_fst.aemeasurable h2
          exact (ae_of_ae_map ((measurable_ray hγ (hx i)).prodMk (measurable_frame γ (x i))).aemeasurable h3).mono
            fun h h4 _ => h4
        · exact .of_forall fun h h1 => absurd h1 hs
    filter_upwards [h1 .left, h1 .right] with h h2 h3 s
    cases s
    exacts [h2, h3]
  have hacr := across_frame hy b5
  refine ⟨hP, b6, hlaw, hacr, hpas, ?_⟩
  have h1 := indep_halves (fun i => measurable_sideField (rep_chord i) γ y)
    (indep_rep (σ := .left) (c := c) hacr fun p hp => hp)
  have h2 := h1.comp (measurable_assemble (y := y) hγ hx hc .left) (measurable_assemble (y := y) hγ hx hc .right)
  exact h2.congr (sideRays_eq hγ hx hc hlaw hpas .left).symm (sideRays_eq hγ hx hc hlaw hpas .right).symm

end MoT.S13F
