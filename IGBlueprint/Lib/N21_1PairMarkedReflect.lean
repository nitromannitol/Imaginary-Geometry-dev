import IGBlueprint.Lib.N21_1PairMarkedPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Exchange which of the adjacent gaps is singular on the current cell.
The additional force vector is retained and the smooth drift is
transformed accordingly. -/
def markedReflectState {ι : Type*} (v : MarkedPairState ι) : MarkedPairState ι :=
  (v.2.1,(v.1,(-v.2.2.1,v.2.2.2)))

@[simp] theorem markedReflectState_involutive {ι : Type*} (v : MarkedPairState ι) :
    markedReflectState (markedReflectState v)=v := by rcases v with ⟨x,y,w,z⟩; simp [markedReflectState]

theorem continuous_markedReflectState {ι : Type*} [Fintype ι] : Continuous (@markedReflectState ι) :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).neg).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))

theorem markedReflectState_norm_sub {ι : Type*} [Fintype ι] (v w : MarkedPairState ι) :
    ‖markedReflectState v-markedReflectState w‖=‖v-w‖ := by
  simp only [markedReflectState,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,neg_sub_neg,abs_sub_comm v.2.2.1]
  rw [max_left_comm]

theorem lipschitz_markedReflectState {ι : Type*} [Fintype ι] : LipschitzWith 1 (@markedReflectState ι) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm,dist_eq_norm,markedReflectState_norm_sub,NNReal.coe_one,one_mul]

/-- The cutoff drifts are reflected together with the coordinate system. -/
def MarkedPairDrifts.reflect {ι : Type*} [Fintype ι] (dr : MarkedPairDrifts ι) : MarkedPairDrifts ι where
  driver := fun v => -dr.driver (markedReflectState v)
  marks := fun v => dr.marks (markedReflectState v)
  Ldriver := dr.Ldriver
  Lmarks := dr.Lmarks
  Mdriver := dr.Mdriver
  Mmarks := dr.Mmarks
  driver_lip := by
    have h : LipschitzWith (dr.Ldriver*1) (fun v => -dr.driver (markedReflectState v)) := (dr.driver_lip.comp lipschitz_markedReflectState).neg
    simpa only [mul_one] using h
  marks_lip := by
    have h : LipschitzWith (dr.Lmarks*1) (fun v => dr.marks (markedReflectState v)) := dr.marks_lip.comp lipschitz_markedReflectState
    simpa only [mul_one] using h
  driver_bound := fun v => by rw [abs_neg]; exact dr.driver_bound _
  marks_bound := fun v => dr.marks_bound _

@[simp] theorem MarkedPairDrifts.reflect_reflect {ι : Type*} [Fintype ι] (dr : MarkedPairDrifts ι) :
    dr.reflect.reflect=dr := by
  cases dr
  simp [MarkedPairDrifts.reflect,markedReflectState_involutive]

/-- Reflection of the marked path equations exchanges the force groups
and the sign of the Brownian and constant driver drift. -/
theorem MarkedPairPath.reflect {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) :
    MarkedPairPath q (-μ) r l rem dr.reflect (-B) (fun t => markedReflectState (V t)) T := by
  refine ⟨fun t ht => ⟨(h.nonneg t ht).2,(h.nonneg t ht).1⟩,
    h.pos.mono (fun _ h => ⟨h.2,h.1⟩),h.intY,h.intX,?_⟩
  intro t ht
  obtain ⟨hx,hy,hw,hz⟩ := h.eq t ht
  dsimp only [markedReflectState] at hx hy hw hz ⊢
  have hD : (∫ u in (0:ℝ)..t, dr.reflect.driver (markedReflectState (V u.toNNReal))) =
      -(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)) := by
    simp only [MarkedPairDrifts.reflect,markedReflectState_involutive,intervalIntegral.integral_neg]
  have hG : (∫ u in (0:ℝ)..t, dr.reflect.marks (markedReflectState (V u.toNNReal))) =
      ∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) := by simp only [MarkedPairDrifts.reflect,markedReflectState_involutive]
  change (V t).2.1 = (V 0).2.1+Real.sqrt q*(-B t)+q*(-μ)*t+
      (1+l/2)*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1)-r/2*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1)+
      (∫ u in (0:ℝ)..t, dr.reflect.driver (markedReflectState (V u.toNNReal))) ∧
    (V t).1 = (V 0).1-Real.sqrt q*(-B t)-q*(-μ)*t+
      (1+r/2)*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1)-l/2*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1)-
      (∫ u in (0:ℝ)..t, dr.reflect.driver (markedReflectState (V u.toNNReal))) ∧
    -(V t).2.2.1 = -(V 0).2.2.1+Real.sqrt q*(-B t)+q*(-μ)*t+
      l/2*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1)-r/2*(∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1)+
      (∫ u in (0:ℝ)..t, dr.reflect.driver (markedReflectState (V u.toNNReal))) ∧
    (V t).2.2.2 = (V 0).2.2.2+∫ u in (0:ℝ)..t, dr.reflect.marks (markedReflectState (V u.toNNReal))
  rw [hD,hG]
  exact ⟨by rw [hy]; ring,by rw [hx]; ring,by rw [hw]; ring,hz⟩

/-- Agreement on the finite horizon preserves the marked path equation. -/
theorem MarkedPairPath.congr {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V V' : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) (he : ∀ t ≤ T, V t=V' t) : MarkedPairPath q μ l r rem dr B V' T := by
  have he' (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) := he u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  refine ⟨fun t ht => by rw [← he t ht]; exact h.nonneg t ht,?_,?_,?_,?_⟩
  · filter_upwards [h.pos,ae_restrict_mem measurableSet_Icc] with u hu hm
    rw [← he' u hm]
    exact hu
  · apply h.intX.congr
    intro u hu
    rw [uIoc_of_le (show 0 ≤ (T:ℝ) from T.2)] at hu
    exact congrArg (fun v : MarkedPairState ι => v.1⁻¹) (he' u ⟨hu.1.le,hu.2⟩)
  · apply h.intY.congr
    intro u hu
    rw [uIoc_of_le (show 0 ≤ (T:ℝ) from T.2)] at hu
    exact congrArg (fun v : MarkedPairState ι => v.2.1⁻¹) (he' u ⟨hu.1.le,hu.2⟩)
  · intro t ht
    have hI : ∀ (f : MarkedPairState ι → ℝ), (∫ u in (0:ℝ)..t, f (V u.toNNReal)) = ∫ u in (0:ℝ)..t, f (V' u.toNNReal) := by
      intro f
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact congrArg f (he' u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩)
    have hZ : (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) = ∫ u in (0:ℝ)..t, dr.marks (V' u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact congrArg dr.marks (he' u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩)
    have hh := h.eq t ht
    dsimp only at hh ⊢
    rw [hI (fun v => 2/v.1+rem v.1),hI (fun v => 2/v.2.1+rem v.2.1),hI dr.driver,hZ,he t ht,he 0 zero_le] at hh
    exact hh

end IGBlueprint.Lib.N21_1Pair
