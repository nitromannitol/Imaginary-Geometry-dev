import IGBlueprint.Lib.N53_3FinBaA
import IGBlueprint.Lib.N59_2FinThin

/-!
# Node 53.3: charts with real values on a piece of the real line

`real_sec`: a chart `G` of the half-plane has real values between the real points `x` and `e`, and a real conformal germ `κ` at `x`. Then the argument of `G'`
near `x` is the principal argument of `κ'`, up to the argument of the secant from `x` to `e`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)

/-- The upper half-plane with a real set. -/
def HI (I : Set ℝ) : Set ℂ := H ∪ Complex.ofReal '' I

theorem convex_HI {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ (HI I) := by
  intro z hz w hw s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst; subst hst; simpa using hw
  rcases ht.eq_or_lt with rfl | ht'
  · rw [add_zero] at hst; subst hst; simpa using hz
  have key : ∀ {z w : ℂ} {s t : ℝ}, 0 < s → 0 ≤ t → z ∈ H → 0 ≤ w.im → s • z + t • w ∈ H := fun {z w s t} hs ht hz hw => by
    have h1 : 0 < z.im := hz
    show 0 < (s • z + t • w).im
    simp; positivity
  have h0 : ∀ {w : ℂ}, w ∈ HI I → 0 ≤ w.im := fun {w} hw => by
    rcases hw with hw | ⟨x, -, rfl⟩
    · exact (show 0 < w.im from hw).le
    · simp
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact Or.inl (key hs' ht hz (h0 hw))
  · rcases hw with hw | ⟨y, hy, rfl⟩
    · left; rw [add_comm]; exact key ht' hs hw (by simp)
    · right; exact ⟨s • x + t • y, hI hx hy hs ht hst, by simp⟩

variable {G κ : ℂ → ℂ} {x e R : ℝ} {θ : ℂ → ℝ} {S : ℂ × ℂ → ℝ}

/-- **The lift of the secants on a larger set.** -/
theorem real_ext (h : Adm G θ x e) (hS : Sc2 G θ x e S) {I : Set ℝ} (hI : Convex ℝ I) (hxI : x ∉ I) (heI : e ∈ I)
    (hc : ContinuousOn G (HI I)) (hne : ∀ w ∈ I, G w ≠ G x) (ho : ∀ w ∈ I, ∀ z ∈ H, G w ≠ G z) :
    ContinuousOn (fun p : ℂ × ℂ => dslope G p.1 p.2) (Hx x ×ˢ HI I) ∧ (∀ p ∈ Hx x ×ˢ HI I, dslope G p.1 p.2 ≠ 0) ∧
      ∃ V : ℂ × ℂ → ℝ, ContinuousOn V (Hx x ×ˢ HI I) ∧ (∀ p ∈ Hx x ×ˢ HI I, ArgOf (V p) (dslope G p.1 p.2)) ∧ V (x, e) = S (x, e) ∧
        ∀ z ∈ H, V (z, z) = θ z := by
  have hii : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hxn : ∀ w ∈ I, (w : ℂ) ≠ x := fun w hw e => hxI (Complex.ofReal_injective e ▸ hw)
  -- the lift on the larger set
  have hdc : ContinuousOn (fun p : ℂ × ℂ => dslope G p.1 p.2) (Hx x ×ˢ HI I) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases hb : z ∈ H ∧ w ∈ H
    · have h3 := (N29_5Fin.continuousOn_dslope isOpen_H h.diff) (z, w) hb
      exact (h3.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds hb)).continuousWithinAt
    · have hzw : w ≠ z := by
        rcases hz with rfl | hz
        · rcases hw with hw | ⟨y, hy, rfl⟩
          · exact fun e => real_notMem x (e ▸ hw)
          · exact hxn y hy
        · rcases hw with hw | ⟨y, hy, rfl⟩
          · exact absurd ⟨hz, hw⟩ hb
          · exact fun e => real_notMem y (e ▸ hz)
      have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => (G p.2 - G p.1) / (p.2 - p.1)) (Hx x ×ˢ HI I) (z, w) := by
        refine ContinuousWithinAt.div (ContinuousWithinAt.sub ?_ ?_) (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.2 hzw)
        · exact ContinuousWithinAt.comp (t := HI I) (hc w hw) continuous_snd.continuousWithinAt fun p hp => hp.2
        · exact ContinuousWithinAt.comp (t := Hx x) (h.cx z hz) continuous_fst.continuousWithinAt fun p hp => hp.1
      refine h1.congr_of_eventuallyEq ?_ ?_
      · have : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.2 ≠ p.1 := (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hzw
        filter_upwards [mem_nhdsWithin_of_mem_nhds this] with p hp
        rw [dslope_of_ne _ hp, slope_def_field]
      · show dslope G z w = _
        rw [dslope_of_ne _ hzw, slope_def_field]
  have hdn : ∀ p ∈ Hx x ×ˢ HI I, dslope G p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases hb : z ∈ H ∧ w ∈ H
    · exact N29_5Fin.dslope_ne_zero isOpen_H h.diff h.inj hb.1 hb.2
    · have hzw : w ≠ z ∧ G w ≠ G z := by
        rcases hz with rfl | hz
        · rcases hw with hw | ⟨y, hy, rfl⟩
          · exact ⟨fun e => real_notMem x (e ▸ hw), (h.ox w hw).symm⟩
          · exact ⟨hxn y hy, hne y hy⟩
        · rcases hw with hw | ⟨y, hy, rfl⟩
          · exact absurd ⟨hz, hw⟩ hb
          · exact ⟨fun e => real_notMem y (e ▸ hz), ho y hy z hz⟩
      show dslope G z w ≠ 0
      rw [dslope_of_ne _ hzw.1, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 hzw.2) (sub_ne_zero.2 hzw.1)
  obtain ⟨V, hV, hV0, hVa⟩ := N5_3LiftBase.exists_arg_lift_convex ((convex_Hx x).prod (convex_HI hI)) hdc hdn (z₀ := (Complex.I, Complex.I))
    ⟨Or.inr hii, Or.inl hii⟩ (hS.arg _ (Or.inr hii) _ (Or.inr hii))
  -- it extends the given one
  have hsub : Hx x ×ˢ Hx e ⊆ Hx x ×ˢ HI I := prod_mono Subset.rfl (by rintro w (rfl | hw); exacts [Or.inr ⟨e, heI, rfl⟩, Or.inl hw])
  have hVS : ∀ p ∈ Hx x ×ˢ Hx e, V p = S p := fun p hp => by
    have h1 := N29_1.connected_turn_constant ((convex_Hx x).prod (convex_Hx e)).isPreconnected ((hV.mono hsub).sub hS.cont)
      (fun q hq => N27_1Fin.argOf_diff (hVa q (hsub hq)) (hS.arg _ hq.1 _ hq.2)) hp (y := (Complex.I, Complex.I)) ⟨Or.inr hii, Or.inr hii⟩
    have h2 : V p - S p = V (Complex.I, Complex.I) - S (Complex.I, Complex.I) := h1
    rw [hV0] at h2; linarith
  exact ⟨hdc, hdn, V, hV, hVa, hVS (x, e) ⟨mem_insert _ _, mem_insert _ _⟩, fun z hz => by rw [hVS (z, z) ⟨Or.inr hz, Or.inr hz⟩, hS.diag z hz]⟩

variable {I : Set ℝ} {V : ℂ × ℂ → ℝ}

/-- **The lift near the corner.** -/
theorem corner (hI : Convex ℝ I) (hxI : x ∉ I) (hdc : ContinuousOn (fun p : ℂ × ℂ => dslope G p.1 p.2) (Hx x ×ˢ HI I))
    (hdn : ∀ p ∈ Hx x ×ˢ HI I, dslope G p.1 p.2 ≠ 0) (hV : ContinuousOn V (Hx x ×ˢ HI I)) (hVa : ∀ p ∈ Hx x ×ˢ HI I, ArgOf (V p) (dslope G p.1 p.2))
    (hR : 0 < R) (hκ : RH κ x R) (hd : 0 < (deriv κ x).re) (hG : ∀ z ∈ ball (x : ℂ) R, 0 ≤ z.im → G z = κ z) :
    ∃ ρ > 0, ∀ w ∈ I, |w - x| < ρ → 0 < (dslope G x w).re ∧ ∀ z ∈ H, z ∈ ball (x : ℂ) ρ → V (z, z) - (deriv κ z).arg = V (x, w) - (dslope G x w).arg := by
  have hxn : ∀ w ∈ I, (w : ℂ) ≠ x := fun w hw e => hxI (Complex.ofReal_injective e ▸ hw)
  -- near the corner
  have hbx : (x : ℂ) ∈ ball (x : ℂ) R := mem_ball_self hR
  have hdk : ContinuousAt (fun p : ℂ × ℂ => dslope κ p.1 p.2) ((x : ℂ), (x : ℂ)) :=
    (N29_5Fin.continuousOn_dslope isOpen_ball hκ.diff).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hbx, hbx⟩)
  obtain ⟨ρ, hρ, hρR, hpos⟩ : ∃ ρ > 0, ρ ≤ R ∧ ∀ z ∈ ball (x : ℂ) ρ, ∀ w ∈ ball (x : ℂ) ρ, 0 < (dslope κ z w).re := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (dslope κ p.1 p.2).re) ((x : ℂ), (x : ℂ)) := ContinuousAt.comp (g := Complex.re) (f := fun p : ℂ × ℂ => dslope κ p.1 p.2) Complex.continuous_re.continuousAt hdk
    have h0 : 0 < (dslope κ (x : ℂ) (x : ℂ)).re := by rw [dslope_same]; exact hd
    have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), (x : ℂ)), 0 < (dslope κ p.1 p.2).re := h1.tendsto.eventually (lt_mem_nhds h0)
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h3
    refine ⟨min ρ R, lt_min hρ hR, min_le_right _ _, fun z hz w hw => h2 (z, w) ?_⟩
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball (min_le_left _ _) hw⟩
  set Q : Set (ℂ × ℂ) := (Hx x ∩ ball (x : ℂ) ρ) ×ˢ (HI I ∩ ball (x : ℂ) ρ) with hQ
  have hQc : Convex ℝ Q := ((convex_Hx x).inter (convex_ball _ _)).prod ((convex_HI hI).inter (convex_ball _ _))
  have hQs : Q ⊆ Hx x ×ˢ HI I := prod_mono inter_subset_left inter_subset_left
  have h0I : ∀ {w : ℂ}, w ∈ HI I → 0 ≤ w.im := fun {w} hw => by
    rcases hw with hw | ⟨y, -, rfl⟩
    · exact (show 0 < w.im from hw).le
    · simp
  have hds : ∀ p ∈ Q, dslope G p.1 p.2 = dslope κ p.1 p.2 := by
    rintro ⟨z, w⟩ ⟨⟨hz, hz'⟩, hw, hw'⟩
    have gz := hG z (ball_subset_ball hρR hz') (Hx_cl hz)
    have gw := hG w (ball_subset_ball hρR hw') (h0I hw)
    show dslope G z w = dslope κ z w
    by_cases hzw : w = z
    · subst hzw
      have hwH : w ∈ H := by
        rcases hz with rfl | hz
        · rcases hw with hw | ⟨y, hy, e'⟩
          · exact hw
          · exact absurd e' (hxn y hy)
        · exact hz
      rw [dslope_same, dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_H.mem_nhds hwH, isOpen_ball.mem_nhds hw'] with u hu hu'
      exact hG u (ball_subset_ball hρR hu') (le_of_lt hu)
    · rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, slope_def_field, slope_def_field, gz, gw]
  have hQp : ∀ p ∈ Q, 0 < (dslope G p.1 p.2).re := fun p hp => by rw [hds p hp]; exact hpos _ hp.1.2 _ hp.2.2
  have hint : ∀ p ∈ Q, ∃ n : ℤ, V p - (dslope G p.1 p.2).arg = n * fullTurn := fun p hp =>
    N27_1Fin.argOf_diff (hVa p (hQs hp)) (N27_4Fin.argOf_arg (hdn p (hQs hp)))
  have hdQ : ContinuousOn (fun p : ℂ × ℂ => dslope G p.1 p.2) Q := hdc.mono hQs
  have hca : ContinuousOn (fun p : ℂ × ℂ => (dslope G p.1 p.2).arg) Q := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun p : ℂ × ℂ => dslope G p.1 p.2)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hQp p hp)))) (hdQ p hp)
  have hcs : ContinuousOn (fun p : ℂ × ℂ => V p - (dslope G p.1 p.2).arg) Q := (hV.mono hQs).sub hca
  have hconst : ∀ p ∈ Q, ∀ q ∈ Q, V p - (dslope G p.1 p.2).arg = V q - (dslope G q.1 q.2).arg := fun p hp q hq =>
    N29_1.connected_turn_constant (d := fun p : ℂ × ℂ => V p - (dslope G p.1 p.2).arg) hQc.isPreconnected hcs hint hp hq
  refine ⟨ρ, hρ, fun w hw hwρ => ?_⟩
  have hwQ : ((x : ℂ), (w : ℂ)) ∈ Q := ⟨⟨mem_insert _ _, mem_ball_self hρ⟩, Or.inr ⟨w, hw, rfl⟩, by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hwρ⟩
  have hwp : 0 < (dslope G (x : ℂ) (w : ℂ)).re := hQp ((x : ℂ), (w : ℂ)) hwQ
  refine ⟨hwp, fun z hz hz' => ?_⟩
  have hzQ : (z, z) ∈ Q := ⟨⟨Or.inr hz, hz'⟩, Or.inl hz, hz'⟩
  have h1 := hconst (z, z) hzQ ((x : ℂ), (w : ℂ)) hwQ
  have h2 := hds (z, z) hzQ
  simp only [dslope_same] at h1 h2
  rwa [h2] at h1

/-- **The lift along the real line.** -/
theorem along (hI : Convex ℝ I) (hxI : x ∉ I) (hdc : ContinuousOn (fun p : ℂ × ℂ => dslope G p.1 p.2) (Hx x ×ˢ HI I))
    (hdn : ∀ p ∈ Hx x ×ˢ HI I, dslope G p.1 p.2 ≠ 0) (hV : ContinuousOn V (Hx x ×ˢ HI I)) (hVa : ∀ p ∈ Hx x ×ˢ HI I, ArgOf (V p) (dslope G p.1 p.2))
    (hr : ∀ w ∈ insert x I, (G w).im = 0) {w₀ : ℝ} (hw₀I : w₀ ∈ I) (hw₀ : 0 < (dslope G x w₀).re) :
    ∀ w ∈ I, V (x, w) = V (x, w₀) ∧ (dslope G x w).arg = 0 := by
  have hxn : ∀ w ∈ I, (w : ℂ) ≠ x := fun w hw e => hxI (Complex.ofReal_injective e ▸ hw)
  -- the secants along the real line
  have hxx : ∀ w ∈ I, ((x : ℂ), (w : ℂ)) ∈ Hx x ×ˢ HI I := fun w hw => ⟨mem_insert _ _, Or.inr ⟨w, hw, rfl⟩⟩
  have him : ∀ w ∈ I, (dslope G x w).im = 0 := fun w hw => by
    rw [dslope_of_ne _ (hxn w hw), slope_def_field, ← Complex.ofReal_sub, Complex.div_ofReal_im, Complex.sub_im, hr w (mem_insert_of_mem _ hw), hr x (mem_insert _ _)]
    simp
  have hmap : ContinuousOn (fun w : ℝ => ((x : ℂ), (w : ℂ))) I := by fun_prop
  have hrc' : ContinuousOn (fun w : ℝ => dslope G (x : ℂ) (w : ℂ)) I :=
    ContinuousOn.comp (g := fun p : ℂ × ℂ => dslope G p.1 p.2) (f := fun w : ℝ => ((x : ℂ), (w : ℂ))) hdc hmap fun w hw => hxx w hw
  have hrc : ContinuousOn (fun w : ℝ => (dslope G (x : ℂ) (w : ℂ)).re) I := Complex.continuous_re.comp_continuousOn hrc'
  have hrpos : ∀ w ∈ I, 0 < (dslope G x w).re := fun w hw => by
    by_contra hn
    have h1 : (0 : ℝ) ∈ (fun w : ℝ => (dslope G x w).re) '' I :=
      (hI.isPreconnected.image _ hrc).ordConnected.out (mem_image_of_mem _ hw) (mem_image_of_mem _ hw₀I) ⟨not_lt.1 hn, hw₀.le⟩
    obtain ⟨v, hv, e'⟩ := h1
    exact hdn _ (hxx v hv) (Complex.ext e' (him v hv))
  have harg : ∀ w ∈ I, (dslope G x w).arg = 0 := fun w hw => Complex.arg_eq_zero_iff.2 ⟨(hrpos w hw).le, him w hw⟩
  refine fun w hw => ⟨?_, harg w hw⟩
  refine N29_1.connected_turn_constant (d := fun w : ℝ => V (x, w)) hI.isPreconnected (hV.comp hmap fun w hw => hxx w hw) (fun w hw => ?_) hw hw₀I
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (hVa _ (hxx w hw)) (N27_4Fin.argOf_arg (hdn _ (hxx w hw)))
  refine ⟨n, ?_⟩
  have h2 : (dslope G x w).arg = 0 := harg w hw
  simp only [h2, sub_zero] at hn; exact hn

/-- **The argument of the derivative near a real point, from a secant along the real line.** -/
theorem real_sec (h : Adm G θ x e) (hS : Sc2 G θ x e S) {I : Set ℝ} (hI : Convex ℝ I) (hxI : x ∉ I) (heI : e ∈ I) (hac : x ∈ closure I)
    (hc : ContinuousOn G (HI I)) (hr : ∀ w ∈ insert x I, (G w).im = 0) (hne : ∀ w ∈ I, G w ≠ G x) (ho : ∀ w ∈ I, ∀ z ∈ H, G w ≠ G z)
    (hR : 0 < R) (hκ : RH κ x R) (hd : 0 < (deriv κ x).re) (hG : ∀ z ∈ ball (x : ℂ) R, 0 ≤ z.im → G z = κ z) :
    ∀ᶠ z in 𝓝[H] (x : ℂ), θ z = S (x, e) + (deriv κ z).arg := by
  obtain ⟨hdc, hdn, V, hV, hVa, hSe, hVd⟩ := real_ext h hS hI hxI heI hc hne ho
  obtain ⟨ρ, hρ, h1⟩ := corner hI hxI hdc hdn hV hVa hR hκ hd hG
  obtain ⟨w₀, hw₀I, hw₀⟩ : ∃ w₀ ∈ I, |w₀ - x| < ρ := by
    obtain ⟨w, h1, h2⟩ := Metric.mem_closure_iff.1 hac ρ hρ
    exact ⟨w, h1, by rwa [dist_comm, Real.dist_eq] at h2⟩
  obtain ⟨h2, h3⟩ := h1 w₀ hw₀I hw₀
  have h4 := along hI hxI hdc hdn hV hVa hr hw₀I h2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))] with z hz hz'
  have h5 := h3 z hz hz'
  rw [(h4 w₀ hw₀I).2, hVd z hz, ← (h4 e heI).1, hSe] at h5
  linarith

end IGBlueprint.Lib.N53_3Fin.Ba
