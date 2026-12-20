import IGBlueprint.Lib.N4_1ReferenceDilationMean
import IGBlueprint.Lib.N4_1ReferenceRewordEq

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal Real
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1

/-- The reference restarted mean and winding, read at a common
reference point, are unchanged by the positive dilation used to
identify the successful physical records. -/
theorem reference_pair_mean_same_prefix {q : ℝ}
    {c : ℝ≥0} (hc : c≠0) {a b : Stage} {w : Word} {T : ℝ≥0} {β β' : ℝ≥0 → ℝ}
    (hT : 0<T)
    (hTa : ((T/c:ℝ≥0):ℝ≥0∞)≤a.life) (hTb : ((T/c:ℝ≥0):ℝ≥0∞)≤(sdil c b).life)
    (ha : IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
      (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR a.W
      (fun i => a.toDrive.left (wdil (√(c:ℝ))⁻¹ w) i)
      (fun i => a.toDrive.right (wdil (√(c:ℝ))⁻¹ w) i) β a.life)
    (hb : IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
      (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR (sdil c b).W
      (fun i => (sdil c b).toDrive.left (wdil (√(c:ℝ))⁻¹ w) i)
      (fun i => (sdil c b).toDrive.right (wdil (√(c:ℝ))⁻¹ w) i) β' (sdil c b).life)
    (hWa : Continuous a.W) (hWb : Continuous (sdil c b).W)
    (haL : ∀ i, Continuous (a.toDrive.left (wdil (√(c:ℝ))⁻¹ w) i))
    (haR : ∀ i, Continuous (a.toDrive.right (wdil (√(c:ℝ))⁻¹ w) i))
    (hbL : ∀ i, Continuous ((sdil c b).toDrive.left (wdil (√(c:ℝ))⁻¹ w) i))
    (hbR : ∀ i, Continuous ((sdil c b).toDrive.right (wdil (√(c:ℝ))⁻¹ w) i))
    (he : EqOn a.W (sdil c b).W (Icc 0 (T/c)))
    (hw : (b.reword w T).ordered) {z : ℂ}
    (hz : fwdMap (fun r : ℝ => b.W r.toNNReal) T z∈H) :
    let k := (√(c:ℝ))⁻¹
    let Wa := fun r : ℝ => a.W r.toNNReal
    let Wb := fun r : ℝ => b.W r.toNNReal
    (a.reword (wdil k w) (T/c)).mean q (fwdMap Wa (T/c:ℝ≥0) ((k:ℂ)*z))-
      chi q*(logDerivFwd Wa (T/c:ℝ≥0) ((k:ℂ)*z)).im =
      (b.reword w T).mean q (fwdMap Wb T z)-chi q*(logDerivFwd Wb T z).im := by
  intro k Wa Wb
  have hs : 0<T/c := div_pos hT (pos_iff_ne_zero.2 hc)
  have heW := reference_stopped_reword_eq ha hb hWa hWb haL haR hbL hbR hs hTa hTb he
  have hc' : EqOn Wa (fun r : ℝ => (sdil c b).W r.toNNReal) (Icc 0 ((T/c:ℝ≥0):ℝ)) :=
    fun t ht => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  rw [heW]
  change ((sdil c b).reword (wdil k w) (T/c)).mean q (fwdMap Wa ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z))-
    chi q*(logDerivFwd Wa ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z)).im = _
  rw [Ito.fwdMap_congr_of_eqOn hc',Ito.logDerivFwd_congr_of_eqOn hc' (T/c).coe_nonneg le_rfl]
  exact reference_sdil_mean hc b w T q hw hz

end IGBlueprint.Lib.N4_1
