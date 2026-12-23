import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N57_2FinGlw

/-!
# Node 57.2: the image of a set without holes

`no_hole`: a closed set in the closed half-plane which contains the target, has a connected complement and whose image misses the past path has an
image with a connected complement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp radialCoverTip_zero radialCoverInv_bijOn deck_eq_of_cover_exp_eq radialCoverInv_boundary_ne_interior)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc)

theorem lower_conn : IsPreconnected (closure half)ᶜ := by
  have e : (closure half)ᶜ = pt '' {z : ℂ | z.im < 0} := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => absurd N17_2Chart.pole_mem h, ?_⟩
      rintro ⟨z, -, e⟩; exact absurd e (OnePoint.coe_ne_infty z)
    | coe z =>
      constructor
      · intro h; exact ⟨z, not_le.1 fun h1 => h (N9_4Fin.mem_shut.2 h1), rfl⟩
      · rintro ⟨w, hw, e⟩ h
        rw [OnePoint.coe_injective e] at hw
        exact (not_le.2 hw) (N9_4Fin.mem_shut.1 h)
  rw [e]
  exact ((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn

theorem half_conn : IsPreconnected half := by
  have : IsPreconnected (pt '' {z : ℂ | 0 < z.im}) := ((convex_halfSpace_im_gt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  exact this

/-- An open part of the closed half-plane lies in the half-plane. -/
theorem open_half {V : Set Sph} (hV : IsOpen V) (h : V ⊆ closure half) : V ⊆ half := by
  intro x hx
  have h1 : (V ∩ half).Nonempty := _root_.mem_closure_iff.1 (h hx) V hV hx
  by_contra hn
  induction x using OnePoint.rec with
  | infty =>
    have h2 : Tendsto (fun y : ℝ => pt (-(y:ℂ) * Complex.I)) atTop (𝓝 pole) := by
      have h3 : Tendsto (fun y : ℝ => -(y:ℂ) * Complex.I) atTop (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff] at h3
      exact h3
    obtain ⟨y, hy, hy'⟩ := ((h2.eventually (hV.mem_nhds hx)).and (eventually_gt_atTop 0)).exists
    have h4 := N9_4Fin.mem_shut.1 (h hy)
    simp at h4; linarith
  | coe z =>
    have hz : z.im = 0 := le_antisymm (not_lt.1 fun h2 => hn (pt_half.2 h2)) (N9_4Fin.mem_shut.1 (h hx))
    have h2 : Tendsto (fun y : ℝ => pt (z - (y:ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (pt z)) := by
      have h3 : Continuous fun y : ℝ => pt (z - (y:ℂ) * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨y, hy, hy'⟩ := ((h2.eventually (hV.mem_nhds hx)).and self_mem_nhdsWithin).exists
    have h4 := N9_4Fin.mem_shut.1 (h hy)
    simp [hz] at h4
    exact absurd (show (0:ℝ) < y from hy') (not_lt.2 h4)

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W)
include hA

/-- The image of the half-plane. -/
theorem Ph_image {w : ℂ} (hw : 0 < w.im) : wp w ∈ Ph W T '' half ↔ Complex.exp (Complex.I * (w + W 0)) ∈ radialDomain W T := by
  have hb := radialCoverInv_bijOn hA.cont (hA.gen0 T)
  constructor
  · rintro ⟨x, hx, e⟩
    unfold Ph at e
    rw [ite_eq_right (half_ne hx)] at e
    have h1 := wp_inj e
    have h2 := hb.mapsTo (show 0 < (wc x + W T).im by rw [shift_im hA]; exact half_wc hx)
    rw [← h1]
    show Complex.exp (Complex.I * (radialCoverInv W T (wc x + W T) - W 0 + W 0)) ∈ _
    rw [sub_add_cancel]; exact h2
  · intro h
    obtain ⟨z, hz, e⟩ := hb.surjOn (show w + W 0 ∈ {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain W T} from h)
    have hz' : 0 < (z - W T).im := by
      have h1 : 0 < z.im := hz
      simpa using h1
    refine ⟨wp (z - W T), wp_half hz', ?_⟩
    unfold Ph
    rw [ite_eq_right (wp_ne _), wc_wp]
    congr 1
    unfold ph
    rw [sub_add_cancel, e, add_sub_cancel_right]

/-- Points of the half-plane next to the image of the half-plane are in the image or on the past path. -/
theorem Ph_front {x : Sph} (hx : x ∈ half) (hc : x ∈ closure (Ph W T '' half)) (hs : wc x ∉ Str W T) : x ∈ Ph W T '' half := by
  by_contra hn
  have h0 := half_ne hx
  have hxw := half_wc hx
  have e : wp (wc x) = x := wp_wc h0
  have h1 : Complex.exp (Complex.I * (wc x + W 0)) ∉ radialDomain W T := fun h => hn (e ▸ (Ph_image hA hxw).2 h)
  have hcont : ContinuousAt (fun y => Complex.exp (Complex.I * (wc y + W 0))) x :=
    (continuousAt_const.mul ((continuousAt_wc h0).add continuousAt_const)).cexp
  have h2 : Complex.exp (Complex.I * (wc x + W 0)) ∈ closure (radialDomain W T) := by
    refine hcont.continuousWithinAt.mem_closure hc fun y hy => ?_
    have hy' : y ∈ half := by obtain ⟨z, hz, rfl⟩ := hy; exact Ph_half hA hz
    rw [← wp_wc (half_ne hy')] at hy
    exact (Ph_image hA (half_wc hy')).1 hy
  have hUo : IsOpen (radialDomain W T) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont T)
  have h3 : Complex.exp (Complex.I * (wc x + W 0)) ∈ traceSet W T :=
    frontier_subset_traceSet (hA.gen0 T) hA.tip0.continuousOn (by rw [hUo.frontier_eq]; exact ⟨h2, h1⟩)
  rcases h3 with h3 | ⟨r, hr, h3⟩
  · have := exp_mem_circle_iff.1 h3
    simp at this; exact hxw.ne' this
  · rw [← radialCoverTip_exp hA.cont (hA.gen0 r)] at h3
    obtain ⟨j, hj⟩ := deck_eq_of_cover_exp_eq h3.symm
    exact hs ⟨r, hr.2, j, by linear_combination hj⟩

/-- **No holes.** -/
theorem no_hole {F : Set Sph} (hF : IsClosed F) (hs : F ⊆ closure half) (h0 : pt 0 ∈ F) (hc : IsPreconnected Fᶜ)
    (hq : ∀ x ∈ F, x ≠ pt 0 → ph W T (wc x) ∉ Str W T) : IsConnected (Ph W T '' F)ᶜ := by
  have hcont := (Ph_cont hA (T := T)).mono hs
  have hE : IsClosed (Ph W T '' F) := (hF.isCompact.image_of_continuousOn hcont).isClosed
  have hEs : Ph W T '' F ⊆ closure half := by rintro _ ⟨x, hx, rfl⟩; exact Ph_mem hA (hs hx)
  have hEq : ∀ y ∈ Ph W T '' F, y ≠ pt 0 → wc y ∉ Str W T := by
    rintro _ ⟨x, hx, rfl⟩ hy
    have hx0 : x ≠ pt 0 := fun e => hy (Ph_ne.2 e)
    unfold Ph; rw [ite_eq_right hx0, wc_wp]; exact hq x hx hx0
  have hqn : north (-1) ∉ closure half := south_out
  refine ⟨⟨_, fun h => hqn (hEs h)⟩, isPreconnected_of_forall (north (-1)) fun p hp => ?_⟩
  suffices hqp : north (-1) ∈ connectedComponentIn (Ph W T '' F)ᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  by_contra hno
  set V := connectedComponentIn (Ph W T '' F)ᶜ p with hV
  have hVo : IsOpen V := hE.isOpen_compl.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  have hVE : V ⊆ (Ph W T '' F)ᶜ := connectedComponentIn_subset _ _
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have absorb : ∀ S : Set Sph, IsPreconnected S → S ⊆ (Ph W T '' F)ᶜ → (V ∩ S).Nonempty → S ⊆ V := fun S h1 h2 ⟨v, hv, hv'⟩ => by
    have h3 := h1.subset_connectedComponentIn hv' h2
    rwa [← connectedComponentIn_eq hv] at h3
  have hfrV : frontier V ⊆ Ph W T '' F := fun x hx => by
    by_contra hn
    have h1 := comp_adh (frontier_subset_closure hx) hn hp
    rw [hVo.frontier_eq] at hx
    exact hx.2 h1
  have hVh : V ⊆ half := open_half hVo fun v hv => by
    by_contra hn
    exact hno (absorb _ lower_conn (compl_subset_compl.2 hEs) ⟨v, hv, hn⟩ hqn)
  -- the component misses the past path
  have hVs : ∀ v ∈ V, wc v ∉ Str W T := by
    rintro v hv ⟨r, hr, j, e⟩
    let γ : ℝ≥0 → Sph := fun t => wp (radialCoverTip W t - W 0 + 2 * π * j)
    have hγ : Continuous γ := wp_cont.comp (((continuous_coverTip hA).sub continuous_const).add continuous_const)
    have h1 : γ '' Icc 0 T ⊆ V := by
      refine absorb _ (isPreconnected_Icc.image _ hγ.continuousOn) ?_ ⟨v, hv, r, ⟨bot_le, hr⟩, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩ h2
        exact hEq _ h2 (wp_ne _) ⟨t, ht.2, j, by rw [wc_wp]⟩
      · show wp _ = v; rw [← e]; exact wp_wc (half_ne (hVh hv))
    have h2 := half_wc (hVh (h1 ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩))
    have h3 : wc (γ 0) = ((2 * π * j : ℝ) : ℂ) := by
      show wc (wp _) = _
      rw [wc_wp, radialCoverTip_zero hA.cont (hA.gen0 0)]; push_cast; ring
    rw [h3, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  have hPc := Ph_cont hA (T := T)
  have hOc : Ph W T '' closure half ⊆ closure (Ph W T '' half) := hPc.image_closure
  have hOsub : Ph W T '' half ⊆ half := by rintro _ ⟨x, hx, rfl⟩; exact Ph_half hA hx
  have hOo : IsOpen (Ph W T '' half) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyh := hOsub hy
    have hUo : IsOpen (radialDomain W T) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont T)
    have h1 : ContinuousAt (fun y => Complex.exp (Complex.I * (wc y + W 0))) y :=
      (continuousAt_const.mul ((continuousAt_wc (half_ne hyh)).add continuousAt_const)).cexp
    have h2 : Complex.exp (Complex.I * (wc y + W 0)) ∈ radialDomain W T := by
      rw [← wp_wc (half_ne hyh)] at hy; exact (Ph_image hA (half_wc hyh)).1 hy
    filter_upwards [h1 (hUo.mem_nhds h2), N1_1.isOpen_half.mem_nhds hyh] with z hz hzh
    rw [← wp_wc (half_ne hzh)]; exact (Ph_image hA (half_wc hzh)).2 hz
  by_cases hm : (V ∩ Ph W T '' half).Nonempty
  · -- the component is in the image: take it back
    have hVO : V ⊆ Ph W T '' half := by
      refine N14_1.subset_of_frontier hVc hOo (fun v hv h1 => ?_) hm
      rw [hOo.frontier_eq] at h1
      exact h1.2 (Ph_front hA (hVh hv) h1.1 (hVs v hv))
    have hinj : InjOn (Ph W T) half := fun x hx y hy e => by
      unfold Ph at e
      rw [ite_eq_right (half_ne hx), ite_eq_right (half_ne hy)] at e
      have h1 := sub_left_injective (wp_inj e)
      have h2 := (radialCoverInv_bijOn hA.cont (hA.gen0 T)).injOn (show 0 < (wc x + W T).im by rw [shift_im hA]; exact half_wc hx)
        (show 0 < (wc y + W T).im by rw [shift_im hA]; exact half_wc hy) h1
      exact N59_2Fin.wc_inj (half_ne hx) (half_ne hy) (add_right_cancel h2)
    set V' := half ∩ Ph W T ⁻¹' V with hV'
    have hV'o : IsOpen V' := (hPc.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half hVo
    have hV'F : V' ⊆ Fᶜ := fun x hx hxF => hVE hx.2 ⟨x, hxF, rfl⟩
    obtain ⟨p', hp', e'⟩ := hVO hpV
    have hfr : ∀ v ∈ Fᶜ, v ∉ frontier V' := by
      intro v hvF hv
      have hvc : v ∈ closure V' := frontier_subset_closure hv
      have hvh : v ∈ closure half := closure_mono inter_subset_left hvc
      have hvn : v ∉ V' := by rw [hV'o.frontier_eq] at hv; exact hv.2
      have hv0 : v ≠ pt 0 := fun e => hvF (e ▸ h0)
      have h1 : Ph W T v ∈ closure V := ContinuousWithinAt.mem_closure (s := V') ((hPc v hvh).mono (inter_subset_left.trans subset_closure)) hvc fun y hy => hy.2
      have h2 : Ph W T v ∉ V := fun h2 => by
        by_cases h3 : v ∈ half
        · exact hvn ⟨h3, h2⟩
        · obtain ⟨y, hy, e⟩ := hVO h2
          unfold Ph at e
          rw [ite_eq_right (half_ne hy), ite_eq_right hv0] at e
          refine radialCoverInv_boundary_ne_interior hA.cont (hA.gen0 T) (z := wc y + W T) (u := wc v + W T) ?_ ?_ (sub_left_injective (wp_inj e))
          · show 0 < (wc y + W T).im; rw [shift_im hA]; exact half_wc hy
          · rw [shift_im hA]; exact real_of hvh h3 hv0
      obtain ⟨u, hu, e⟩ := hfrV (by rw [hVo.frontier_eq]; exact ⟨h1, h2⟩)
      exact hvF (Ph_inj hA (hs hu) hvh e (hq u hu) ▸ hu)
    have h3 := N14_1.subset_of_frontier hc hV'o hfr ⟨p', hV'F ⟨hp', by show Ph W T p' ∈ V; rw [e']; exact hpV⟩, hp', by show Ph W T p' ∈ V; rw [e']; exact hpV⟩
    exact hqn (subset_closure (h3 (fun h => hqn (hs h)) : north (-1) ∈ V').1)
  · -- the component is outside the image: it is the whole half-plane
    have h1 : ∀ v ∈ half, v ∉ frontier V := by
      intro v hv hvf
      have h2 := hfrV hvf
      have h3 := hEq v h2 (half_ne hv)
      have h4 : v ∈ closure (Ph W T '' half) := by
        obtain ⟨x, hx, rfl⟩ := h2; exact hOc ⟨x, hs hx, rfl⟩
      have h5 := Ph_front hA hv h4 h3
      obtain ⟨w, hw, hw'⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hvf) _ hOo h5
      exact hm ⟨w, hw', hw⟩
    have h2 := N14_1.subset_of_frontier half_conn hVo h1 ⟨p, hVh hpV, hpV⟩
    have h3 : pt Complex.I ∈ half := pt_half.2 (by simp)
    exact hm ⟨_, h2 (hOsub ⟨_, h3, rfl⟩), ⟨_, h3, rfl⟩⟩

end IGBlueprint.Lib.N57_2Fin
