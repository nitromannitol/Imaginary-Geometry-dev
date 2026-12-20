import IGBlueprint.Lib.N4_1AmbientSwallowHeight
import IGBlueprint.Lib.N2_2Integrand

/-! The actual first loss of a fixed spatial point, truncated by the
observation stop, is an original-filtration stopping time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Topology Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {w : Word}

def ambientPointLoss (X : Ω → Stage) (σ : Ω → ℝ≥0∞) (G : Set Ω) (z : ℂ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if ω ∈ G then min (σ ω) (swallowTime (Ito.rpath (drvW X · ω)) z) else 0

theorem ambient_point_loss_stopping (hC : SignedCoupling q w P F X B h)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (filt F P) σ)
    {G : Set Ω} (hGm : MeasurableSet[filt F P 0] G) (hG : G ⊆ goodSet P X)
    (hσle : ∀ ω ∈ G, σ ω ≤ drvζ X ω)
    (hWc : ∀ ω ∈ G, Continuous (drvW X · ω)) {z : ℂ} (hz : z ∈ H) :
    IsStoppingTime (filt F P) (ambientPointLoss X σ G z) := by
  classical
  intro t
  have hpk : Measurable[filt F P t] (fun ω => pkW (drvW X) (drvζ X) (goodSet P X) t (z,ω)) :=
    (measurable_pkW (contOn_goodSet hC) (adaptedBefore_drv hC) (measurableSet_goodSet hC) t).comp (by
      letI : MeasurableSpace Ω := filt F P t
      exact measurable_const.prodMk measurable_id)
  have hGmt : MeasurableSet[filt F P t] G := (filt F P).mono (zero_le : (0:ℝ≥0) ≤ t) _ hGm
  have hstop : MeasurableSet[filt F P t] {ω | (t:ℝ≥0∞) < σ ω} := hσ.measurableSet_gt t
  have he : {ω | (t:ℝ≥0∞) < ambientPointLoss X σ G z ω} =
      G ∩ ({ω | (t:ℝ≥0∞) < σ ω} ∩ {ω | pkW (drvW X) (drvζ X) (goodSet P X) t (z,ω) < 0}) := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [ambientPointLoss,hω,if_pos,mem_setOf_eq,mem_inter_iff,true_and,lt_min_iff]
      apply and_congr_right
      intro ht
      have hlife := ht.trans_le (hσle ω hω)
      simp only [pkW,hG hω,ENNReal.ofReal_coe_nnreal,hlife,hz,and_self,if_true,
        max_eq_left t.coe_nonneg]
      constructor
      · intro h
        have hlt : ENNReal.ofReal (t:ℝ) < swallowTime (Ito.rpath (drvW X · ω)) z := by
          rwa [ENNReal.ofReal_coe_nnreal]
        rw [pk_eq_of_lt hlt]
        exact im_two_div_neg' (Ito.im_fwdMap_pos ((hWc ω hω).comp continuous_real_toNNReal)
          t.coe_nonneg (mem_compl_hull hz hlt) ⟨t.coe_nonneg,le_rfl⟩)
      · intro h
        by_contra hn
        have hn' : swallowTime (Ito.rpath (drvW X · ω)) z ≤ ENNReal.ofReal (t:ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact le_of_not_gt hn
        rw [pk_eq_zero_of_le hn'] at h
        exact lt_irrefl 0 h
    · simp [ambientPointLoss,hω]
  have hc : Measurable[filt F P t] (fun _ : Ω => (0:ℝ)) := measurable_const
  have hm := hGmt.inter (hstop.inter (measurableSet_lt hpk hc))
  rw [← he] at hm
  change MeasurableSet[filt F P t] {ω | ambientPointLoss X σ G z ω ≤ (t:ℝ≥0∞)}
  simpa only [Set.compl_setOf,not_lt] using hm.compl

end IGBlueprint.Lib.N4_1
