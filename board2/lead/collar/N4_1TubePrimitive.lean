import IGBlueprint.Lib.N4_1ItoWindow
import IGBlueprint.Lib.N4_1ItoDensity

/-! Integrable compensators and variation on a compact stopped
sample. The temporal velocity is only read at the driver graph. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem tube_compensator_integrable {T : ℝ≥0} {X D H : ℝ≥0 → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hV : ContinuousOn V P)
    (hX : Continuous X) (hD : Continuous D) (hH : Continuous H)
    (hP : ∀ t ≤ T, (t,X t)∈P) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T) :
    IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal) volume 0 T := by
  have hgraph : MapsTo (fun r : ℝ => (r.toNNReal,X r.toNNReal)) (Icc 0 (T:ℝ)) P :=
    fun r hr => hP _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hv := hV.comp (continuous_real_toNNReal.prodMk (hX.comp continuous_real_toNNReal)).continuousOn hgraph
  have h₁ := hv.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have h₂ := hb.continuousOn_mul (hD.comp continuous_real_toNNReal).continuousOn
  have h₃ := (hH.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 T
  exact (h₁.add h₂).add h₃

theorem tube_integral_increment {T u v : ℝ≥0} (hu : u≤v) (hv : v≤T)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
    (∫ r in (0:ℝ)..v, f r)-(∫ r in (0:ℝ)..u, f r)=∫ r in (u:ℝ)..v, f r := by
  have h (t : ℝ≥0) (ht : t≤T) : IntervalIntegrable f volume 0 t :=
    hf.mono_set (by rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
  exact intervalIntegral.integral_interval_sub_left (h v hv) (h u (hu.trans hv))

theorem stopped_variation_nonneg {T : ℝ≥0} {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 T) :
    let L := fun t : ℝ≥0 => ∫ u in (0:ℝ)..(min t T:ℝ≥0), 2+|b u|
    ∀ u v : ℝ≥0, u≤v → 0 ≤ L v-L u ∧ L v-L u ≤ ∫ r in (0:ℝ)..T, 2+|b r| := by
  intro L u v huv
  have hi := (intervalIntegrable_const (c := (2:ℝ))).add hb.abs
  have hm : min u T ≤ min v T := min_le_min_right _ huv
  rw [show L v-L u = ∫ r in ((min u T:ℝ≥0):ℝ)..(min v T:ℝ≥0), 2+|b r| from
    tube_integral_increment hm (min_le_right _ _) hi]
  constructor
  · exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hm) fun r _ => by positivity
  · have h₀ : IntervalIntegrable (fun r => 2+|b r|) volume (min u T:ℝ≥0) (min v T:ℝ≥0) :=
      hi.mono_set (by rw [uIcc_of_le (NNReal.coe_le_coe.2 hm),uIcc_of_le T.coe_nonneg]
                      exact fun r hr => ⟨(min u T).coe_nonneg.trans hr.1,hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩)
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hm),intervalIntegral.integral_of_le T.coe_nonneg]
    exact setIntegral_mono_set hi.1 (ae_of_all _ fun r => by positivity) (ae_of_all _ fun r hr =>
      ⟨(min u T).coe_nonneg.trans_lt hr.1,hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_compensator_integrable
#print axioms IGBlueprint.Lib.N4_1.stopped_variation_nonneg
