import IGBlueprint.Lib.N72_8FinMirDefs
import IGBlueprint.Lib.N40_1FinSeq
import InteractingSLE.Foundations.Loewner.Reflect

/-!
# Node 72.8, `MirStep`: one mirrored strand

The chart, the field, the word and the curve of the mirrored strand `reflStage a` at a time are the mirrored ones: `zip_refl`, `active_refl`, `reword_refl`,
`segment_refl`, `pathM_refl`, `cut_refl`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage iso_mirror)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip sigma_H)
open IGBlueprint.Lib.N42_1Fin (Reg cutStage)

variable {k : ℝ} {v v' : Word} {a : Stage} {t : ℝ≥0}

theorem reflC (z : ℂ) : InteractingSLE.LP.reflectC z = -star z := rfl

theorem drv_refl (a : Stage) : (reflStage a).toDrive.realDriver = -a.toDrive.realDriver := rfl

theorem unzip_refl (h : Reg v a) (t : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) : (reflStage a).unzip t z = -star (a.unzip t (-star z)) := by
  have h1 := InteractingSLE.CfNoReturn.fwdMapInv_neg h.drv h.drv0 t.coe_nonneg (sigma_H hz)
  rw [reflC, reflC, star_neg, star_star, neg_neg] at h1
  exact h1

/-- **The chart of the mirrored strand.** -/
theorem zip_refl (hk : flowing k) (hv : v.ordered) (hv' : v'.ordered) (h : Reg v a) (h' : Reg v' (reflStage a)) (hl : 0 < a.life) (ht : (t : ℝ≥0∞) ≤ a.life) :
    EqOn ((reflStage a).zipChart t) (mirror ∘ a.zipChart t ∘ mirror) (closure half) := by
  refine EqOn.of_subset_closure (s := half) ?_ (h'.pieceAll hk hv' hl ht).geo.cont (N9_4Fin.conj_cont (h.pieceAll hk hv hl ht).geo.cont) subset_closure le_rfl
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (h'.unzip (show (t : ℝ≥0∞) ≤ (reflStage a).life from ht)).1 z hz
  have h2 := (h.unzip ht).1 _ (sigma_H hz)
  show _ = mirror (a.zipChart t (pt (-star z)))
  rw [h2, h1, unzip_refl h t hz]
  rfl

/-- **The field of the mirrored strand.** -/
theorem active_refl (h : Reg v a) (h' : Reg v' (reflStage a)) (ht : (t : ℝ≥0∞) ≤ a.life) (g : HField) :
    (reflStage a).active k (flip g) t = flip (a.active k g t) := by
  refine N62_6Fin.flip_pull (N40_1Fin.conf_unzip h ht) (N40_1Fin.conf_unzip h' ht) (N40_1Fin.cont_ad h t) (N40_1Fin.cont_ad h' t) (fun z hz => unzip_refl h t hz) (fun z hz => ?_) g
  have h1 := InteractingSLE.LP.im_logDerivFwd_neg a.toDrive.realDriver t.coe_nonneg (a.unzip t (-star z))
  show chi k * (QuantumZipper.logDerivFwd (reflStage a).toDrive.realDriver t ((reflStage a).unzip t z)).im = -(chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t (-star z))).im)
  rw [unzip_refl h t hz, drv_refl, ← reflC, h1, mul_neg]

/-- **The word of the mirrored strand.** -/
theorem reword_refl (a : Stage) (w : Word) (t : ℝ≥0) : (reflStage a).reword w.swap t = (a.reword w t).swap := by
  refine word_ext ?_ ?_
  · show List.ofFn _ = (List.ofFn _).map _
    rw [List.map_ofFn, List.ofFn_congr (N15_3.len_swap_left w)]
    congr 1
    funext i
    refine Prod.ext ?_ ?_
    · show -a.V .right i t - -a.W t = -(a.V .right i t - a.W t); ring
    · exact N15_3.ρL_swap w _
  · show List.ofFn _ = (List.ofFn _).map _
    rw [List.map_ofFn, List.ofFn_congr (N15_3.len_swap_right w)]
    congr 1
    funext i
    refine Prod.ext ?_ ?_
    · show -a.V .left i t - -a.W t = -(a.V .left i t - a.W t); ring
    · exact N15_3.ρR_swap w _

/-- **The curve of the mirrored strand.** -/
theorem segment_refl (h : Reg v a) (t : ℝ≥0) : (reflStage a).segment t = mir (a.segment t) := by
  have hc : ContinuousOn (fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal)) unitInterval :=
    (OnePoint.continuous_coe.comp (h.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  unfold Stage.segment
  rw [N9_4Fin.mir_ofFun hc]
  rfl

theorem pathM_refl (ha : a ∈ PathMeasurable.good) : (reflStage a).path = mir a.path := N1_1.path_refl ha

theorem stop_refl (a : Stage) (t : ℝ≥0) : RootData.stopped (reflStage a) t = reflStage (RootData.stopped a t) := rfl

theorem cut_refl (a : Stage) (s : ℝ≥0∞) : cutStage (reflStage a) s = reflStage (cutStage a s) := by
  unfold cutStage; split_ifs <;> rfl

end IGBlueprint.Lib.N72_8Fin.Mi
