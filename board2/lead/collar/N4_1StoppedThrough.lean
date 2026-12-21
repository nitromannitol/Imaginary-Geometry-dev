import IGBlueprint.Lib.N4_1Cut
import IGBlueprint.Lib.N6_3Cut

/-! A stopped record with no earlier edge visit is unchanged by
the directed cut at that edge, including a terminal contact. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.PathMeasurable

set_option maxHeartbeats 400000 in
theorem stopped_through_eq {η : ℝ≥0 → ℂ} (hη : Continuous η) {T : ℝ≥0} (hT : 0<T)
    {E : Set Sph} (hbefore : ∀ t<T, pt (η t)∉E) :
    (stopSt (stopF η T) T).path.through E=(stopSt (stopF η T) T).path := by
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
  have hαpos : 0<(α:ℝ) := div_pos (NNReal.coe_pos.2 hT) (by positivity)
  have hβpos : 0<(β:ℝ) := hαpos.trans_le hαβ
  let ψ : unitInterval → unitInterval := fun u =>
    ⟨min ((u:ℝ)/β) 1,le_min (div_nonneg u.2.1 hβpos.le) zero_le_one,min_le_right _ _⟩
  have hψc : Continuous ψ := Continuous.subtype_mk
    (show Continuous (fun u : unitInterval => min ((u:ℝ)/(β:ℝ)) 1) by fun_prop) _
  have hψm : Monotone ψ := by
    intro u v huv
    change min ((u:ℝ)/(β:ℝ)) 1 ≤ min ((v:ℝ)/(β:ℝ)) 1
    exact min_le_min_right _ (div_le_div_of_nonneg_right (show (u:ℝ)≤v from huv) hβpos.le)
  have hψ0 : ψ 0=0 := Subtype.ext (by simp [ψ])
  have hψ1 : ψ 1=1 := Subtype.ext (show min (1/(β:ℝ)) 1=1 from min_eq_right
    ((le_div_iff₀ hβpos).2 (by simpa using β.2.2)))
  have heq : Curve.ofRaw p=Curve.ofRaw (N6_1C.cut.curry (p,β)) := by
    refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 ?_
    intro u
    change p u=p (N6_1C.tmul β (ψ u))
    by_cases hu : u≤β
    · have he : N6_1C.tmul β (ψ u)=u := by
        apply Subtype.ext
        change (β:ℝ)*min ((u:ℝ)/β) 1=u
        rw [min_eq_left ((div_le_one hβpos).2 hu)]
        field_simp
      rw [he]
    · have he : N6_1C.tmul β (ψ u)=β := by
        apply Subtype.ext
        change (β:ℝ)*min ((u:ℝ)/β) 1=β
        rw [min_eq_right ((le_div_iff₀ hβpos).2 (by simpa using (le_of_not_ge hu : β≤u))),mul_one]
      rw [he,hafter u (hαβ.trans (le_of_not_ge hu)),hafter β hαβ]
  change a.path.through E=a.path
  rw [hpath,hβ,← heq]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stopped_through_eq
