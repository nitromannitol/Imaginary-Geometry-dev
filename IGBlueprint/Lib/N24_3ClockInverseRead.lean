import IGBlueprint.Lib.N24_3JointHullRead
import IGBlueprint.Lib.N24_3ClockEntrance
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint N21_3 N20_0 N22_1
open TopologicalSpace (NonemptyCompacts)

/-- The inverse of a capacity clock is a single Borel read, jointly
in the full path code and the requested target capacity. -/
def inverseClockRead {Ω : Type} (θ : Ω×ℝ→ℝ) (x : Ω×ℝ) : ℝ :=
  (⨅ q : ℚ,if x.2<θ (x.1,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤).toReal

theorem measurable_inverseClockRead {Ω : Type} [MeasurableSpace Ω] {θ : Ω×ℝ→ℝ} (hθ : Measurable θ) :
    Measurable (inverseClockRead θ) := by
  apply Measurable.ereal_toReal
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_lt measurable_snd
    (hθ.comp (measurable_fst.prodMk measurable_const))) measurable_const measurable_const

theorem inverseClockRead_eq {Ω : Type} {θ : Ω×ℝ→ℝ} {e : Ω}
    (hm : StrictMono (fun t=>θ (e,t))) (s : ℝ) :
    inverseClockRead θ (e,θ (e,s))=s := by
  have hi : (⨅ q : ℚ,if θ (e,s)<θ (e,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤)=(s:EReal) := by
    apply le_antisymm
    · by_contra! hh
      obtain ⟨q,hq,hi⟩ := EReal.exists_rat_btwn_of_lt hh
      have hs : s<(q:ℝ) := EReal.coe_lt_coe_iff.1 hq
      have hle := iInf_le (fun q : ℚ=>if θ (e,s)<θ (e,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤) q
      rw [if_pos (hm hs)] at hle
      exact (not_lt_of_ge hle) hi
    · apply le_iInf
      intro q
      by_cases h : θ (e,s)<θ (e,(q:ℝ))
      · rw [if_pos h,EReal.coe_le_coe_iff]
        exact (hm.lt_iff_lt.1 h).le
      · rw [if_neg h];exact le_top
  simp only [inverseClockRead,hi,EReal.toReal_coe]

/-- Continuously extend the actual physical image clock past the exit
with unit slope. This gives a strictly increasing bijective real
clock even though the path itself is frozen at the exit. -/
def extendedImageClock (θ : PlaneRay×ℝ→ℝ) (V : Window) (x : PlaneRay×ℝ) : ℝ :=
  let t := (planeContinuous x.1).exitTime V
  θ (x.1,min x.2 t)+max 0 (x.2-t)

theorem measurable_extendedImageClock {θ : PlaneRay×ℝ→ℝ} (hθ : Measurable θ) (V : Window) :
    Measurable (extendedImageClock θ V) := by
  have ht := (measurable_exitTime_version V).comp
    (measurable_fst : Measurable (Prod.fst : PlaneRay×ℝ→PlaneRay))
  exact (hθ.comp (measurable_fst.prodMk (measurable_snd.min ht))).add
    (measurable_const.max (measurable_snd.sub ht))

/-- Clock on a prescribed source cut, extended after that cut by unit
slope. Its inverse is read on the joint cut record. -/
def cutImageClock (θ : PlaneRay×ℝ→ℝ) (x : (PlaneRay×ℝ)×ℝ) : ℝ :=
  θ (x.1.1,min x.2 x.1.2)+max 0 (x.2-x.1.2)

theorem measurable_cutImageClock {θ : PlaneRay×ℝ→ℝ} (hθ : Measurable θ) :
    Measurable (cutImageClock θ) :=
  (hθ.comp (measurable_fst.fst.prodMk (measurable_snd.min measurable_fst.snd))).add
    (measurable_const.max (measurable_snd.sub measurable_fst.snd))

theorem cutImageClock_properties {θ : PlaneRay×ℝ→ℝ} {e : PlaneRay} {T : ℝ}
    (hθc : ContinuousOn (fun s=>θ (e,s)) (Iic T))
    (hθm : StrictMonoOn (fun s=>θ (e,s)) (Iic T))
    (hθb : Tendsto (fun s=>θ (e,s)) atBot atBot) :
    Continuous (fun s=>cutImageClock θ ((e,T),s)) ∧
    StrictMono (fun s=>cutImageClock θ ((e,T),s)) ∧
    Function.Surjective (fun s=>cutImageClock θ ((e,T),s)) := by
  let f := fun s=>cutImageClock θ ((e,T),s)
  have he (s : ℝ) : f s=θ (e,min s T)+max 0 (s-T) := rfl
  have hleft (s : ℝ) (hs : s≤T) : f s=θ (e,s) := by
    rw [he,min_eq_left hs,max_eq_left (sub_nonpos.2 hs),add_zero]
  have hright (s : ℝ) (hs : T≤ s) : f s=θ (e,T)+(s-T) := by
    rw [he,min_eq_right hs,max_eq_right (sub_nonneg.2 hs)]
  have hfc : Continuous f := by
    have h₁ : ContinuousOn f (Iic T) := hθc.congr (fun s hs=>hleft s hs)
    have h₂ : ContinuousOn f (Ici T) :=
      (continuous_const.add (continuous_id.sub continuous_const)).continuousOn.congr (fun s hs=>hright s hs)
    rw [←continuousOn_univ,←Iic_union_Ici (a:=T)]
    exact h₁.union_of_isClosed h₂ isClosed_Iic isClosed_Ici
  have hfm : StrictMono f := by
    intro a b hab
    by_cases hb : b≤T
    · rw [hleft a (hab.le.trans hb),hleft b hb]
      exact hθm (hab.le.trans hb) hb hab
    · have hb' : T<b := lt_of_not_ge hb
      by_cases ha : T≤a
      · rw [hright a ha,hright b hb'.le];linarith
      · have ha' : a<T := lt_of_not_ge ha
        rw [hleft a ha'.le,hright b hb'.le]
        have hh := hθm ha'.le (mem_Iic.2 le_rfl) ha'
        linarith
  have hbot : Tendsto f atBot atBot := hθb.congr' (by
    filter_upwards [eventually_le_atBot T] with s hs
    exact (hleft s hs).symm)
  have htop : Tendsto f atTop atTop := (tendsto_atTop_add_const_left _
    (θ (e,T)-T) tendsto_id).congr' (by
      filter_upwards [eventually_ge_atTop T] with s hs
      rw [hright s hs,id_eq];ring)
  exact ⟨hfc,hfm,hfc.surjective htop hbot⟩

end IGBlueprint.Lib.N24_3
