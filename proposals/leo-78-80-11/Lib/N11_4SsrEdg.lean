import IGBlueprint.Lib.N11_4SsrTri
import IGBlueprint.Lib.N11_4RmtMap
import IGBlueprint.Lib.N72_8FinGorTwD
import IGBlueprint.Lib.N72_8FinGorCrnD
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.S2_N11_4Access

/-! # Node 11.4, `RimStep`, file 3: the change of charts of two chords and the order of three accesses

`edge_of`: at an access the change of charts is a real germ. `keep_order`: `no_swap` for the change of charts of two chords on a common part `G` of their domains. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

/-- The change of charts from `f` to `f'`. -/
def chg (f f' : SphereMap) : SphereMap := InverseOn f' half ∘ f

/-- The part of the upper half-plane over `G`. -/
def ovr (f : SphereMap) (G : Set Sph) : Set ℂ := {z | 0 < z.im ∧ f (pt z) ∈ G}

variable {f f' : SphereMap} {U U' G : Region}

theorem chg_mem (hf' : Extended f' half U') {z : Sph} (h : f z ∈ U') : chg f f' z ∈ half ∧ f' (chg f f' z) = f z := by
  obtain ⟨w, hw, e⟩ := hf'.1.2.2.1.surjOn h
  exact Classical.epsilon_spec (p := fun y => y ∈ half ∧ f' y = f z) ⟨w, hw, e⟩

theorem half_pt {z : ℂ} (h : 0 < z.im) : pt z ∈ half := ⟨z, h, rfl⟩

theorem chg_pt (hf' : Extended f' half U') {z : ℂ} (h : f (pt z) ∈ U') : pt (localCoord (chg f f') z) = chg f f' (pt z) ∧ 0 < (localCoord (chg f f') z).im := by
  have h1 := (chg_mem hf' h).1
  have h2 : pt (value (chg f f' (pt z))) = chg f f' (pt z) := pt_value fun e => pole_not (e ▸ h1)
  exact ⟨h2, mem_half (h2.symm ▸ h1)⟩

theorem chg_diff (hf : Extended f half U) (hU : U ⊆ half) (hf' : Extended f' half U') (hU' : U' ⊆ half) :
    DifferentiableOn ℂ (localCoord (chg f f')) (ovr f U') := by
  obtain ⟨φ, -, he, hm, -, hd⟩ := chart_change hf' hU' hf.2 (fun z hz => hf.1.2.2.2.2 z hz.1 fun h1 => pole_not (h1 ▸ hU (hf.1.2.2.1.mapsTo hz.1)))
    (S := ∅) (empty_subset _) (fun q hq => hq.elim)
  have e : ∀ z ∈ ovr f U', φ (pt z) = chg f f' (pt z) := fun z hz => by
    have h1 : pt z ∈ half ∩ f ⁻¹' U' := ⟨half_pt hz.1, hz.2⟩
    exact hf'.1.2.2.1.injOn (hm h1) (chg_mem hf' hz.2).1 ((he (Or.inr h1)).trans (chg_mem hf' hz.2).2.symm)
  have ho : IsOpen (ovr f U') := by
    have h1 : ContinuousOn (fun z : ℂ => f (pt z)) {z | 0 < z.im} := hf.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun z hz => half_pt hz
    exact h1.isOpen_inter_preimage (isOpen_lt continuous_const continuous_im) hf'.1.2.1.1
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ((hd z ⟨half_pt hz.1, hz.2⟩).congr_of_eventuallyEq ?_)
  filter_upwards [ho.mem_nhds hz] with w hw
  exact congrArg value (e w hw).symm

theorem ovr_open (hf : Extended f half U) (hG : IsOpen G) : IsOpen (ovr f G) := by
  have h1 : ContinuousOn (fun z : ℂ => f (pt z)) {z | 0 < z.im} := hf.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun z hz => half_pt hz
  exact h1.isOpen_inter_preimage (isOpen_lt continuous_const continuous_im) hG

/-- The access `v` of the first chord comes to the access `v'` of the second. -/
structure Acc (f f' : SphereMap) (U' G : Region) (v v' : ℝ) : Prop where
  near : ∀ᶠ z in 𝓝[half] realPt v, f z ∈ G
  lim : Tendsto (chg f f') (𝓝[half] realPt v) (𝓝 (realPt v'))
  off : ∀ᶠ t in 𝓝 v, f (realPt t) ∉ U'

/-- **The change of charts is a real germ at an access.** -/
theorem edge_of (hf : Extended f half U) (hU : U ⊆ half) (hf' : Extended f' half U') (hU' : U' ⊆ half) (hG : G ⊆ U') {v v' : ℝ} (h : Acc f f' U' G v v') :
    Edge (ovr f G) (localCoord (chg f f')) v v' := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  obtain ⟨δ, hδ, hin, hout⟩ : ∃ δ > 0, (∀ z ∈ ball (v : ℂ) δ, 0 < z.im → f (pt z) ∈ G) ∧ ∀ t ∈ Ioo (v - δ) (v + δ), f (realPt t) ∉ U' := by
    obtain ⟨a, ha, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually (eventually_nhdsWithin_iff.1 h.near))
    obtain ⟨b, hb', h2⟩ := Metric.eventually_nhds_iff_ball.1 h.off
    refine ⟨min a b, lt_min ha hb', fun z hz hzi => h1 z (ball_subset_ball (min_le_left _ _) hz) ⟨z, hzi, rfl⟩, fun t ht => h2 t ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_right a b], by linarith [ht.2, min_le_right a b]⟩
  set S : Set Sph := realPt '' Ioo (v - δ) (v + δ) with hS
  have rmem : ∀ {δ' t : ℝ}, t ∈ Ioo (v - δ') (v + δ') → (t : ℂ) ∈ ball (v : ℂ) δ' := by
    intro δ' t ht
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨φ, hc, he, hm, hmS, hd⟩ := chart_change hf' hU' hf.2
    (fun z hz => hf.1.2.2.2.2 z hz.1 fun h1 => pole_not (h1 ▸ hU (hf.1.2.2.1.mapsTo hz.1))) (S := S)
    (by rintro _ ⟨t, -, rfl⟩; exact real_closed t) (by
      rintro _ ⟨t, ht, rfl⟩
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [(OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem pt (rmem ht))]
      rintro _ ⟨z, hz, rfl⟩ hzh
      exact hG (hin z hz (mem_half hzh)))
  set Dm : Set Sph := S ∪ (half ∩ f ⁻¹' U') with hDm
  have dom : ∀ z ∈ ball (v : ℂ) δ, 0 ≤ z.im → pt z ∈ Dm := by
    intro z hz hzi
    rcases hzi.lt_or_eq with h | h
    · exact Or.inr ⟨⟨z, h, rfl⟩, hG (hin z hz h)⟩
    · refine Or.inl ⟨z.re, ?_, congrArg pt (Complex.ext rfl (by simpa using h))⟩
      have h1 : |z.re - v| < δ := by
        have := (abs_re_le_norm (z - v)).trans_lt (by simpa [dist_eq_norm] using hz)
        simpa using this
      exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  have hxD : realPt v ∈ Dm := dom v (mem_ball_self hδ) (by simp)
  have agree : ∀ q ∈ half ∩ f ⁻¹' U', φ q = chg f f' q := fun q hq =>
    hf'.1.2.2.1.injOn (hm hq) (chg_mem hf' hq.2).1 ((he (Or.inr hq)).trans (chg_mem hf' hq.2).2.symm)
  have near' : ∀ᶠ z in 𝓝[half] (realPt v), z ∈ half ∩ f ⁻¹' U' := by
    filter_upwards [h.near, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, hG h1⟩
  have hφv : φ (realPt v) = realPt v' := by
    have h2 : Tendsto φ (𝓝[half] (realPt v)) (𝓝 (φ (realPt v))) :=
      (hc _ hxD).mono_left (nhdsWithin_le_iff.2 (near'.mono fun z hz => Or.inr hz))
    have : (𝓝[half] (realPt v)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed v)
    exact tendsto_nhds_unique (h2.congr' (near'.mono agree)) h.lim
  obtain ⟨ε, hε, hεδ, hfin⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ z ∈ ball (v : ℂ) ε, pt z ∈ Dm → φ (pt z) ≠ pole := by
    have h1 : ∀ᶠ q in 𝓝[Dm] (realPt v), φ q ≠ pole := hc _ hxD (isOpen_ne.mem_nhds (by rw [hφv]; exact OnePoint.coe_ne_infty _))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨a, ha, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually h1)
    exact ⟨min a δ, lt_min ha hδ, min_le_right _ _, fun z hz hzd => h3 z (ball_subset_ball (min_le_left _ _) hz) hzd⟩
  have dom' : ∀ z ∈ ball (v : ℂ) ε, 0 ≤ z.im → pt z ∈ Dm := fun z hz => dom z (ball_subset_ball hεδ hz)
  set F : ℂ → ℂ := fun z => value (φ (pt z)) with hF
  have hval : ∀ z ∈ ball (v : ℂ) ε, 0 ≤ z.im → pt (F z) = φ (pt z) := fun z hz hzi => pt_value (hfin z hz (dom' z hz hzi))
  have ovh : ∀ z ∈ ball (v : ℂ) ε, 0 < z.im → pt z ∈ half ∩ f ⁻¹' U' := fun z hz hzi => ⟨half_pt hzi, hG (hin z (ball_subset_ball hεδ hz) hzi)⟩
  have hFT : ∀ z ∈ ball (v : ℂ) ε, 0 < z.im → F z = localCoord (chg f f') z := fun z hz hzi => congrArg value (agree _ (ovh z hz hzi))
  have hFc : ContinuousOn F (ball (v : ℂ) ε ∩ {z | 0 ≤ z.im}) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (hc.comp hpt.continuousOn fun z hz => dom' z hz.1 hz.2).congr fun z hz => hval z hz.1 hz.2
  have hFd : DifferentiableOn ℂ F (ball (v : ℂ) ε ∩ H) := fun z hz => (hd z (ovh z hz.1 hz.2)).differentiableWithinAt
  have hup : ∀ z ∈ ball (v : ℂ) ε, 0 < z.im → 0 < (F z).im := fun z hz hzi => mem_half (hval z hz hzi.le ▸ hm (ovh z hz hzi))
  have hFi : InjOn F (ball (v : ℂ) ε ∩ H) := fun z hz w hw e => by
    have h1 : φ (pt z) = φ (pt w) := by rw [← hval z hz.1 (le_of_lt hz.2), ← hval w hw.1 (le_of_lt hw.2), e]
    have h2 : f (pt z) = f (pt w) := by
      have := congrArg f' h1
      rwa [show f' (φ (pt z)) = f (pt z) from he (Or.inr (ovh z hz.1 hz.2)), show f' (φ (pt w)) = f (pt w) from he (Or.inr (ovh w hw.1 hw.2))] at this
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (half_pt hz.2) (half_pt hw.2) h2)
  have hre : ∀ x : ℝ, (x : ℂ) ∈ ball (v : ℂ) ε → (F x).im = 0 := fun x hx => by
    have hx1 : x ∈ Ioo (v - δ) (v + δ) := by
      have h1 := ball_subset_ball hεδ hx
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hxS : realPt x ∈ S := mem_image_of_mem _ hx1
    show (value (φ (realPt x))).im = 0
    rcases half_cases (hmS hxS) with k | k | ⟨y, k⟩
    · refine absurd ?_ (hout x hx1)
      have h1 : f' (φ (realPt x)) = f (realPt x) := he (Or.inl hxS)
      exact h1 ▸ hf'.1.2.2.1.mapsTo k
    · exact absurd k (hfin x hx (Or.inl hxS))
    · rw [k]; exact ofReal_im y
  have hD : IsOpen (ball (v : ℂ) ε ∩ H) := isOpen_ball.inter N1_1.isOpen_H
  have hDc : Convex ℝ (ball (v : ℂ) ε ∩ H) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  obtain ⟨α, hα⟩ : ∃ α, Lift (ball (v : ℂ) ε ∩ H) F α := by
    have hne : (ball (v : ℂ) ε ∩ H).Nonempty := by
      refine ⟨(v : ℂ) + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (half_pos hε).le]; linarith
      · show 0 < ((v : ℂ) + ((ε / 2 : ℝ) : ℂ) * I).im
        simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]; exact half_pos hε
    obtain ⟨ℓ, l1, l2⟩ := N29_5Fin.exists_log_convex hDc hD hne (hFd.deriv hD).continuousOn fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hD hFd hFi hz
    refine ⟨fun z => (ℓ z).im, continuous_im.comp_continuousOn l1, fun z hz => ?_⟩
    rw [← l2 z hz]
    refine ⟨exp_ne_zero _, ?_⟩
    show exp (ℓ z) = (‖exp (ℓ z)‖ : ℂ) * exp _
    rw [norm_exp, ofReal_exp, ← exp_add]; congr 1; exact (re_add_im _).symm
  have hcw : ∀ w ∈ ball (v : ℂ) ε, 0 ≤ w.im → ContinuousWithinAt F {z | 0 ≤ z.im} w := fun w hw hi =>
    (hFc w ⟨hw, hi⟩).mono_of_mem_nhdsWithin (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)) self_mem_nhdsWithin)
  obtain ⟨ρ, g, n, hρε, E⟩ := N72_8Fin.ext_loc hε hFd hFi (fun z hz => hup z hz.1 hz.2) hα hcw hre
  have hρ : 0 < ρ := E.pos
  have bb : ball (v : ℂ) ρ ⊆ ball (v : ℂ) ε := ball_subset_ball hρε
  have hF2 : ∀ w ∈ ball (v : ℂ) ρ, 0 ≤ w.im → g w = F w := fun w hw hi => E.eq w hw hi
  have hRH : N59_2Fin.RH g v ρ := ⟨E.diff, fun x hx => by rw [hF2 x hx (by simp)]; exact hre x (bb hx)⟩
  have hv0 : (v : ℂ) ∈ ball (v : ℂ) ρ := mem_ball_self hρ
  have hpos := N72_8Fin.deriv_pos_of hρ hRH E.inj fun a b ha hb hab => E.mono
    (by rw [N59_2Fin.ofReal_mem_ball, abs_lt] at ha; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (by rw [N59_2Fin.ofReal_mem_ball, abs_lt] at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩) hab
  refine ⟨ρ, hρ, g, E.diff, fun z hz hi => ⟨⟨hi, hin z (ball_subset_ball hεδ (bb hz)) hi⟩, ?_⟩, ?_, _, hpos, ?_⟩
  · rw [hF2 z hz hi.le, hFT z (bb hz) hi]
  · rw [hF2 v hv0 (by simp)]
    show value (φ (realPt v)) = v'
    rw [hφv]; rfl
  · exact Complex.ext rfl (by simpa using hRH.deriv.real v hv0)

/-- **The order of two accesses, beside a third one.** -/
theorem keep_order (hf : Extended f half U) (hU : U ⊆ half) (hf' : Extended f' half U') (hU' : U' ⊆ half) (hGo : IsOpen G) (hGc : IsPreconnected G)
    (hG : G ⊆ U) (hG' : G ⊆ U') {a b e a' b' e' : ℝ} (ha : Acc f f' U' G a a') (hb : Acc f f' U' G b b') (he : Acc f f' U' G e e') (hab : a < b)
    (hne : a' ≠ b') (h : (e < a ∧ e' < b') ∨ (b < e ∧ a' < e')) : a' < b' := by
  rcases lt_or_gt_of_ne hne with k | k
  · exact k
  have sub : ovr f G ⊆ ovr f U' := fun z hz => ⟨hz.1, hG' hz.2⟩
  have hWc : IsPreconnected (ovr f G) := by
    have h1 : ContinuousOn (InverseOn f half) U := by
      obtain ⟨φ, c, e, m, -, -⟩ := chart_change (g := id) hf hU continuousOn_id (fun z _ => differentiableAt_id) (S := ∅) (empty_subset _) (fun q hq => hq.elim)
      refine (c.mono fun q hq => Or.inr ⟨hU hq, hq⟩).congr fun q hq => ?_
      obtain ⟨w, hw⟩ := N14_1.inverseOn_spec (f := f) (K := half) (y := q) (hf.1.2.2.1.surjOn hq)
      exact hf.1.2.2.1.injOn w (m ⟨hU hq, hq⟩) (hw.trans (e (Or.inr ⟨hU hq, hq⟩)).symm)
    have h2 : IsPreconnected ((fun q => value (InverseOn f half q)) '' G) := by
      refine hGc.image _ fun q hq => ?_
      obtain ⟨w, hw⟩ := N14_1.inverseOn_spec (f := f) (K := half) (y := q) (hf.1.2.2.1.surjOn (hG hq))
      exact (N4_5.continuousAt_value fun e => pole_not (e ▸ w)).comp_continuousWithinAt ((h1 q (hG hq)).mono hG)
    convert h2 using 1
    ext z
    constructor
    · intro hz
      refine ⟨_, hz.2, ?_⟩
      obtain ⟨w, hw⟩ := N14_1.inverseOn_spec (f := f) (K := half) (y := f (pt z)) ⟨pt z, half_pt hz.1, rfl⟩
      simp only
      rw [hf.1.2.2.1.injOn w (half_pt hz.1) hw]; rfl
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := N14_1.inverseOn_spec (f := f) (K := half) (y := q) (hf.1.2.2.1.surjOn (hG hq))
      have e1 : pt (value (InverseOn f half q)) = InverseOn f half q := pt_value fun e => pole_not (e ▸ w)
      exact ⟨mem_half (e1.symm ▸ w), by simp only; rw [e1, hw]; exact hq⟩
  refine (no_swap (ovr_open hf hGo) hWc (fun z hz => hz.1) ((chg_diff hf hU hf' hU').mono sub) (fun z hz w hw e => ?_) (fun z hz => (chg_pt hf' (hG' hz.2)).2)
    (edge_of hf hU hf' hU' hG' ha) (edge_of hf hU hf' hU' hG' hb) (edge_of hf hU hf' hU' hG' he) hab k h).elim
  have h1 := chg_mem hf' (hG' hz.2)
  have h2 := chg_mem hf' (hG' hw.2)
  have h3 : chg f f' (pt z) = chg f f' (pt w) := by rw [← (chg_pt hf' (hG' hz.2)).1, ← (chg_pt hf' (hG' hw.2)).1, e]
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn (half_pt hz.1) (half_pt hw.1) (h1.2.symm.trans ((congrArg f' h3).trans h2.2)))

end IGBlueprint.Lib.N11_4Ssr
