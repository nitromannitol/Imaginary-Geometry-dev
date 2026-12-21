import IGBlueprint.Lib.N28_2LogClock
import IGBlueprint.Lib.N28_2ProjectArc
import Mathlib.Analysis.Complex.CoveringMap

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The physical log of the actual selected compact exit has the same
exponential as its simple logarithmic lift. -/
theorem exp_logPath_atClock {U : Window} {γ : Ray}
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime U γ n))
    {t : ℝ} (ht : Ray.live U γ t) : Complex.exp (Ray.logPath U γ t) = (Ray.atClock U γ t).η t := by
  obtain ⟨hgeo,f,_,_,hf⟩ := selected_live_geometry ht hg hl
  exact exp_tipLog (hgeo.2.2.2 t le_rfl).2.1 (by rw [← hf t le_rfl]; exact Complex.exp_ne_zero _)

/-- A continuous actual log read differs from the simple lift on
an earlier compact prefix by a single deck translation; it is
therefore injective on the entire live interval. -/
theorem injOn_logPath_live {U : Window} {γ : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime U γ n)) :
    InjOn (Ray.logPath U γ) {t | Ray.live U γ t} := by
  intro s hs t ht he
  let T := max s t
  have hT : Ray.live U γ T := by
    rcases le_total s t with h|h
    · simpa only [T,max_eq_right h] using ht
    · simpa only [T,max_eq_left h] using hs
  obtain ⟨n,hn⟩ := hT
  have hI : Iic T ⊆ {u | Ray.live U γ u} := fun u hu => ⟨n,hu.trans hn⟩
  obtain ⟨l,hlc,hli,hle⟩ := (selected_live_geometry hT hg hl).2
  have hV (i : ℕ) : points (exhauster U i) ⊆ points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  let D := Iic T
  have hD (u : ℝ) (hu : u ∈ D) : Complex.exp (Ray.logPath U γ u - l u) = 1 := by
    have hEq := (exp_logPath_atClock hg hl (hI hu)).trans
      ((selected_physical_past hV hc hu hT).symm.trans (hle u hu).symm)
    rw [Complex.exp_sub,hEq,div_self (Complex.exp_ne_zero _)]
  have hDc : ContinuousOn (fun u => Ray.logPath U γ u - l u) D :=
    ((continuousOn_logPath_live hE hc hg hl).mono hI).sub hlc
  letI : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_Iic
  have hmax : T∈D := le_rfl
  have hCover := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hDc)
    (continuous_const (y := Ray.logPath U γ T-l T))
    (funext fun u => Subtype.ext ((hD u u.2).trans (hD T hmax).symm)) ⟨T,hmax⟩ rfl
  have hsD : s∈D := le_max_left _ _
  have htD : t∈D := le_max_right _ _
  have h₁ := congrFun hCover ⟨s,hsD⟩
  have h₂ := congrFun hCover ⟨t,htD⟩
  simp only [restrict_apply] at h₁ h₂
  apply hli hsD htD
  have hh : Ray.logPath U γ s-l s = Ray.logPath U γ t-l t := h₁.trans h₂.symm
  rw [he] at hh
  linear_combination -hh

/-- The absolutely normalized log tends to the left end along the
actual full past; the remote past limit is the singular seed. -/
theorem logPath_re_atBot {U : Window} {γ : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime U γ n)) :
    Tendsto (Complex.re ∘ Ray.logPath U γ) atBot atBot := by
  let T := Ray.endTime U γ 0
  let e := γ 0
  have hV (i : ℕ) : points (exhauster U i) ⊆ points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  obtain ⟨l,_,_,hle⟩ := hl 0
  have hne (u : ℝ) (hu : u≤T) : e.η u≠0 := by rw [← hle u hu]; exact Complex.exp_ne_zero _
  have hEq : ∀ᶠ u in atBot, (Complex.re ∘ Ray.logPath U γ) u = Real.log ‖e.η u‖ := by
    filter_upwards [eventually_le_atBot T] with u hu
    change (Ray.logPath U γ u).re = _
    rw [logPath_eq_later_exit hV hc hu]
    exact re_tipLog ((hg 0).2.2.2 u hu).2.1 (hne u hu)
  apply Tendsto.congr' hEq.symm
  apply Real.tendsto_log_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have h := (hg 0).1.norm
    rwa [norm_zero] at h
  · filter_upwards [eventually_le_atBot T] with u hu
    exact norm_pos_iff.2 (hne u hu)

end IGBlueprint.Lib.N28_2
