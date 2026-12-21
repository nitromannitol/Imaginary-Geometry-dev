import IGBlueprint.Lib.N4_1Cut
import IGBlueprint.Lib.N4_1Seg

/-! The finite closed capacity record has the same trace as the
directed first-edge cut, including its terminal point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.PathMeasurable

set_option maxHeartbeats 400000 in
theorem trace_stopSt_through {η : ℝ≥0 → ℂ} (hη : Continuous η) {T : ℝ≥0}
    {E : Set Sph} (hbefore : ∀ t<T, pt (η t)∉E) :
    ((stopSt (stopF η T) T).path.through E).trace=pt '' (η '' Icc 0 T) := by
  let a := stopSt (stopF η T) T
  let p := raw a
  have ha := good_stopSt hη T
  have hpath : a.path=Curve.ofRaw p := path_eq_raw ha
  have hp (u : unitInterval) : p u = if (u:ℝ)<1 then pt (η (min T (((u:ℝ)/(1-u)).toNNReal))) else pt (η T) := by
    rw [show p u=raw a u from rfl,raw_apply,if_pos ha]
    exact fromTime_stopSt η T u
  let α : unitInterval := ⟨(T:ℝ)/(1+T),div_nonneg T.coe_nonneg (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have hα : (α:ℝ)<1 := (div_lt_one (by positivity)).2 (by linarith)
  have hαT : ((α:ℝ)/(1-α)).toNNReal=T := by
    have h : (α:ℝ)/(1-α)=(T:ℝ) := by dsimp [α]; field_simp; ring
    rw [h,Real.toNNReal_coe]
  have hclock (u : unitInterval) : (u:ℝ)≤α →
      ((u:ℝ)/(1-u)).toNNReal≤T := by
    intro hu
    have hu1 : (u:ℝ)<1 := hu.trans_lt hα
    apply Real.toNNReal_le_iff_le_coe.2
    rw [div_le_iff₀ (sub_pos.2 hu1)]
    have h := (le_div_iff₀ (by positivity : 0<1+(T:ℝ))).1 hu
    nlinarith
  have hclocklt (u : unitInterval) (hu : u<α) : ((u:ℝ)/(1-u)).toNNReal<T := by
    have hu1 : (u:ℝ)<1 := (show (u:ℝ)<α from hu).trans hα
    have hT : 0<T := by
      by_contra! hz
      have he : T=0 := le_antisymm hz bot_le
      have hα0 : (α:ℝ)=0 := by simp [α,he]
      have hu' : (u:ℝ)<α := hu
      rw [hα0] at hu'
      exact (not_lt_of_ge u.2.1) hu'
    apply (Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 (sub_nonneg.2 hu1.le))).2
    rw [div_lt_iff₀ (sub_pos.2 hu1)]
    have h := (lt_div_iff₀ (by positivity : 0<1+(T:ℝ))).1 (show (u:ℝ)<α from hu)
    nlinarith
  have hαp : p α=pt (η T) := by rw [hp,if_pos hα,hαT,min_self]
  have hαbefore (u : unitInterval) (hu : u<α) : p u∉E := by
    rw [hp,if_pos ((show (u:ℝ)<α from hu).trans hα),min_eq_right (hclocklt u hu).le]
    exact hbefore _ (hclocklt u hu)
  have hafter (u : unitInterval) (hu : α≤u) : p u=pt (η T) := by
    rw [hp]
    split_ifs with hu1
    · have he : T≤((u:ℝ)/(1-u)).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le (div_nonneg u.2.1 (sub_nonneg.2 hu1.le)),
          le_div_iff₀ (sub_pos.2 hu1)]
        have h := (div_le_iff₀ (by positivity : 0<1+(T:ℝ))).1 (show (α:ℝ)≤u from hu)
        nlinarith
      rw [min_eq_left he]
    · rfl
  have hprefix : ∃ β : unitInterval, α≤β ∧ (Curve.ofRaw p).through E=Curve.ofRaw (N6_1C.cut.curry (p,β)) := by
    by_cases hE : pt (η T)∈E
    · exact ⟨α,le_rfl,N6_1.through_ofRaw p hαbefore (Or.inl (hαp ▸ hE))⟩
    · have hno (u : unitInterval) : p u∉E := by
        rcases lt_or_ge u α with hu|hu
        · exact hαbefore u hu
        · rw [hafter _ hu]; exact hE
      exact ⟨1,α.2.2,N6_1.through_ofRaw p (fun u _ => hno u) (Or.inr rfl)⟩
  obtain ⟨β,hαβ,hβ⟩ := hprefix
  change (a.path.through E).trace=_
  rw [hpath,hβ,trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    change p (N6_1C.tmul β u)∈pt '' (η '' Icc 0 T)
    rw [hp]
    split_ifs
    · exact ⟨_,⟨min T _,⟨bot_le,min_le_left _ _⟩,rfl⟩,rfl⟩
    · exact ⟨_,⟨T,⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    let v : unitInterval := ⟨(t:ℝ)/(1+t),div_nonneg t.coe_nonneg (by positivity),(div_le_one (by positivity)).2 (by linarith)⟩
    have hv : v≤α := by
      change (t:ℝ)/(1+t)≤(T:ℝ)/(1+T)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [NNReal.coe_le_coe.2 ht.2]
    obtain ⟨u,hu⟩ := N6_1C.mem_range_cut (p := p) (τ := β) (hv.trans hαβ)
    have hv1 : (v:ℝ)<1 := (show (v:ℝ)≤α from hv).trans_lt hα
    have hvt : ((v:ℝ)/(1-v)).toNNReal=t := by
      have h : (v:ℝ)/(1-v)=(t:ℝ) := by dsimp [v]; field_simp; ring
      rw [h,Real.toNNReal_coe]
    refine ⟨u,?_⟩
    rw [hu,hp,if_pos hv1,hvt,min_eq_right ht.2]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.trace_stopSt_through
