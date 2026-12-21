import IGBlueprint.Lib.N4_1Cut
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_2Restart

/-! The complete finite directed curve is independent of the choice of
continuous increasing capacity parameter, even with repeated points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint PathMeasurable

def finiteStageRaw (a : Stage) (ha : a.generated) (T : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((T:ℝ)*u).toNNReal),
    OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous ha).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

theorem finite_stage_path_raw {a : Stage} (ha : a.generated) {T : ℝ≥0}
    (hT : 0<T) (hl : a.life=T) : a.path=Curve.ofRaw (finiteStageRaw a ha T) := by
  let α := (T:ℝ)/(1+T)
  have hα0 : 0<α := div_pos (NNReal.coe_pos.2 hT) (by positivity)
  have hα1 : α<1 := (div_lt_one (by positivity)).2 (by linarith [T.coe_nonneg])
  have hαT : α/((T:ℝ)*(1-α))=1 := by
    dsimp [α]
    field_simp
    ring
  let v := fun u : unitInterval => min (u:ℝ) α
  have hv0 (u : unitInterval) : 0≤v u := le_min u.2.1 hα0.le
  have hv1 (u : unitInterval) : v u<1 := (min_le_right _ _).trans_lt hα1
  have hd (u : unitInterval) : 0<(T:ℝ)*(1-v u) := mul_pos (NNReal.coe_pos.2 hT) (sub_pos.2 (hv1 u))
  let ψ : unitInterval → unitInterval := fun u =>
    ⟨v u / ((T:ℝ)*(1-v u)),div_nonneg (hv0 u) (hd u).le,
      (div_le_one (hd u)).2 (by
        have hv := min_le_right (u:ℝ) α
        have h := (le_div_iff₀ (by positivity : 0<1+(T:ℝ))).1 hv
        nlinarith)⟩
  have hψc : Continuous ψ := Continuous.subtype_mk
    ((continuous_subtype_val.min continuous_const).div
      (continuous_const.mul (continuous_const.sub (continuous_subtype_val.min continuous_const)))
      (fun u => (hd u).ne')) _
  have hψm : Monotone ψ := by
    intro u w huw
    change v u/((T:ℝ)*(1-v u))≤v w/((T:ℝ)*(1-v w))
    rw [div_le_div_iff₀ (hd u) (hd w)]
    have hle : v u≤v w := min_le_min_right _ (show (u:ℝ)≤w from huw)
    nlinarith [mul_le_mul_of_nonneg_left hle T.coe_nonneg]
  have hψ0 : ψ 0=0 := Subtype.ext (by simp [ψ,v,min_eq_left hα0.le])
  have hψ1 : ψ 1=1 := Subtype.ext (by
    change min 1 α/((T:ℝ)*(1-min 1 α))=1
    rw [min_eq_right hα1.le,hαT])
  rw [path_eq_raw (good_of_generated ha)]
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 ?_
  intro u
  rw [raw_apply,if_pos (good_of_generated ha)]
  change a.fromTime u=pt (a.η ((T:ℝ)*(ψ u:ℝ)).toNNReal)
  by_cases hu : (u:ℝ)≤α
  · have hu1 := hu.trans_lt hα1
    rw [N6_1.fromTime_lt a hu1]
    have he : (T:ℝ)*(ψ u:ℝ)=(u:ℝ)/(1-u) := by
      change (T:ℝ)*(min (u:ℝ) α/((T:ℝ)*(1-min (u:ℝ) α)))=_
      rw [min_eq_left hu]
      field_simp
    rw [he]
  · have he : ψ u=1 := Subtype.ext (by
      change min (u:ℝ) α/((T:ℝ)*(1-min (u:ℝ) α))=1
      rw [min_eq_right (le_of_not_ge hu),hαT])
    rw [he]
    change a.fromTime u=pt (a.η ((T:ℝ)*1).toNNReal)
    rw [mul_one,Real.toNNReal_coe]
    unfold Stage.fromTime
    by_cases hu1 : (u:ℝ)<1
    · rw [if_pos hu1]
      have hTu : T≤((u:ℝ)/(1-u)).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le (div_nonneg u.2.1 (sub_nonneg.2 hu1.le)),le_div_iff₀ (sub_pos.2 hu1)]
        have h := (div_le_iff₀ (by positivity : 0<1+(T:ℝ))).1 (le_of_not_ge hu)
        nlinarith
      congr 1
      have h := ha.2.2.1 ((u:ℝ)/(1-u)).toNNReal (by rw [hl]; exact ENNReal.coe_le_coe.2 hTu)
      rwa [hl,ENNReal.toNNReal_coe] at h
    · rw [if_neg hu1,Stage.endPoint,hl,if_neg ENNReal.coe_ne_top,ENNReal.toNNReal_coe]

theorem finite_stage_path_of_clock {a : Stage} (ha : a.generated) {S T : ℝ≥0}
    (hS : 0<S) (hl : a.life=S) (hT : 0<T)
    {s : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 T)) (hsm : MonotoneOn s (Icc 0 T))
    (hs0 : s 0=0) (hsT : s T=S) {ζ : ℝ≥0 → ℂ} (hζ : ContinuousOn ζ (Icc 0 T))
    (he : ∀ t∈Icc 0 T, a.η (s t)=ζ t) :
    a.path=Curve.ofFun (fun u => pt (ζ ((T:ℝ)*u).toNNReal)) := by
  let τ : unitInterval → ℝ≥0 := fun u => T*(u:ℝ).toNNReal
  have hτc : Continuous τ := continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)
  have hτm : Monotone τ := fun u v huv => mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal huv) bot_le
  have hτ0 : τ 0=0 := by simp [τ]
  have hτ1 : τ 1=T := by simp [τ]
  have hτT : MapsTo τ univ (Icc 0 T) := fun u _ =>
    ⟨bot_le,mul_le_of_le_one_right bot_le (Real.toNNReal_le_iff_le_coe.2 (by simpa using u.2.2))⟩
  let q : RawCurve := ⟨fun u => pt (ζ (τ u)),OnePoint.continuous_coe.comp (hζ.comp_continuous hτc (fun u => hτT (mem_univ u)))⟩
  let ψ : unitInterval → unitInterval := fun u =>
    ⟨(s (τ u):ℝ)/S,div_nonneg (s (τ u)).coe_nonneg (NNReal.coe_nonneg S),
      (div_le_one (NNReal.coe_pos.2 hS)).2 (NNReal.coe_le_coe.2 (hsT ▸ hsm (hτT (mem_univ u)) ⟨bot_le,le_rfl⟩ (hτT (mem_univ u)).2))⟩
  have hψc : Continuous ψ := Continuous.subtype_mk
    ((NNReal.continuous_coe.comp (hs.comp_continuous hτc (fun u => hτT (mem_univ u)))).div_const _) _
  have hψm : Monotone ψ := fun u v huv =>
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (hsm (hτT (mem_univ u)) (hτT (mem_univ v)) (hτm huv))) S.coe_nonneg
  have hψ0 : ψ 0=0 := Subtype.ext (by simp [ψ,hτ0,hs0])
  have hψ1 : ψ 1=1 := Subtype.ext (by simp [ψ,hτ1,hsT,hS.ne'])
  rw [finite_stage_path_raw ha hS hl, N1_2.ofFun_eq_ofRaw (q := q) (fun u => by
    change pt (ζ (τ u))=pt (ζ ((T:ℝ)*u).toNNReal)
    simp [τ,Real.toNNReal_mul T.coe_nonneg])]
  symm
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 ?_
  intro u
  change pt (ζ (τ u))=pt (a.η ((S:ℝ)*(ψ u:ℝ)).toNNReal)
  have h : (S:ℝ)*(ψ u:ℝ)=s (τ u) := by
    change (S:ℝ)*((s (τ u):ℝ)/S)=_
    field_simp
  rw [h,Real.toNNReal_coe,he _ (hτT (mem_univ u))]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_raw
#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_of_clock
