import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N37_3Kernel
import IGBlueprint.Lib.N1_3M3
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.N4_1Loc

/-!
# The own field of the bare launch lies in every set of full free law (node 27.3)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem localField_base (N : Nest) (hN : N.valid) (q : ℝ) (h : HField) :
    baseLaunch.localField N q h = restrictField N.middle.inside h := by
  have hv : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  rw [← N21_2.pullAdd_id_restrict hv h]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => mul_zero _)

theorem restrictField_twice {U V W : Window} (hWV : W ≤ V) (hv : V ≤ U) (h : Fld U) :
    restrictField W (restrictField V h) = restrictField W h := by
  ext φ
  rw [N4_7.restrictField_apply hWV, N4_7.restrictField_apply hv,
    N4_7.restrictField_apply (hWV.trans hv)]
  refine congrArg h (DFunLike.ext _ _ fun z => ?_)
  rw [N4_7.asTest_apply hv, N4_7.asTest_apply hWV, N4_7.asTest_apply (hWV.trans hv)]

theorem own_mem {k : ℝ} (hk : 0 < k) (N : Nest) (hN : N.valid) {W : Window}
    (hW : W ≤ N.middle.inside) (S : Set (Fld W)) (hSm : MeasurableSet S)
    (hS : ∀ᵐ y ∂(gffLaw hWin (fun _ => 0)).map (restrictField W), y ∈ S) :
    ∀ᵐ y ∂baseLaunch.experiment N k,
      restrictField W y.2 - regular W (Word.bare.mean k) ∈ S := by
  have hv : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hWh : W ≤ hWin := hW.trans hv
  set m : ℂ → ℝ := Word.bare.mean k with hm
  have hml : LocallyIntegrableOn m (points hWin) := N37_3.locInt_mean k Word.bare
  have hmlW : LocallyIntegrableOn m (points W) := hml.mono_set hWh
  have hr : Measurable (restrictField (U := hWin) W) := N25_2.measurable_restrictField hWh
  have hfree : ∀ᵐ h ∂gffLaw hWin m, restrictField W h - regular W m ∈ S := by
    have h1 : ∀ᵐ h ∂gffLaw hWin (fun _ => 0), restrictField W h ∈ S :=
      ae_of_ae_map hr.aemeasurable hS
    have hset : MeasurableSet {h : HField | restrictField W h - regular W m ∈ S} :=
      ((N25_2.measurable_sub_fld _).comp hr) hSm
    rw [N37_3.gffLaw_eq_map_add hml,
      ae_map_iff (N25_2.measurable_add_fld _).aemeasurable hset]
    filter_upwards [h1] with h hh
    have : restrictField W (h + regular hWin m) = restrictField W h + regular W m := by
      have hreg : restrictField W (regular hWin m) = regular W m := by
        ext φ
        rw [N4_7.restrictField_apply hWh, N25_2.regular_apply (W := W) hmlW,
          N25_2.regular_apply (W := hWin) hml]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [N4_7.asTest_apply hWh φ z]
      rw [← hreg]
      ext φ
      show restrictField W (h + regular hWin m) φ
        = restrictField W h φ + restrictField W (regular hWin m) φ
      simp only [N4_7.restrictField_apply hWh]
      rfl
    rw [this, add_sub_cancel_right]
    exact hh
  have hsnd : ∀ᵐ x ∂paired k Word.bare, restrictField W x.2 - regular W m ∈ S := by
    refine ae_of_ae_map measurable_snd.aemeasurable
      (p := fun h : HField => restrictField W h - regular W m ∈ S) ?_
    rw [N37_3.paired_snd hk N1_3.ordered_bare]
    exact hfree
  have hset : MeasurableSet
      {y : Curve × Fld N.middle.inside | restrictField W y.2 - regular W m ∈ S} :=
    (((N25_2.measurable_sub_fld _).comp (N25_2.measurable_restrictField hW)).comp
      measurable_snd) hSm
  have hbase : baseLaunch.valid N := N4_6.idLaunch_valid hN N4_6.ready_bare
  have hpair : AEMeasurable
      (fun x : Curve × HField => (baseLaunch.segment N x.1, baseLaunch.localField N k x.2))
      (paired k baseLaunch.word) := by
    have h1 : AEMeasurable (fun x : Curve × HField => baseLaunch.segment N x.1)
        (paired k baseLaunch.word) :=
      (N4_1.aemeasurable_segment_curve hk hN hbase).comp_measurable measurable_fst
    have h2 : (fun x : Curve × HField => baseLaunch.localField N k x.2)
        = fun x => restrictField N.middle.inside x.2 :=
      funext fun x => localField_base N hN k x.2
    exact h1.prodMk (h2 ▸ ((N25_2.measurable_restrictField hv).comp measurable_snd).aemeasurable)
  unfold Launch.experiment
  rw [ae_map_iff hpair hset]
  filter_upwards [show ∀ᵐ x ∂paired k baseLaunch.word, restrictField W x.2 - regular W m ∈ S
    from hsnd] with x hx
  show restrictField W (baseLaunch.localField N k x.2) - regular W m ∈ S
  rw [localField_base N hN, restrictField_twice hW hv]
  exact hx

end IGBlueprint.Lib.N27_3
