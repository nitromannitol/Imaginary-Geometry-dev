import IGBlueprint.Lib.PrintedP4OSArcs
import IGBlueprint.Lib.PrintedP4OSLife

/-!
# Finitely many arcs covering one ray

The ray is read in the coordinate `w ↦ (w - z₀)⁻¹` on a clock.  The arcs cover its points up to a time which lie in
the closure of a connected open set `W0` around `z₀` disjoint from the ray up to that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.OneSidedLife

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N30_1Fin
open IGBlueprint.PrintedIV.OneSidedPaths IGBlueprint.PrintedIV.OneSidedRays

/-- A ray which is not live for all times has an end point on the real line or goes to infinity. -/
def Landing (γ : Ray) (z : ℂ) : Prop :=
  BddAbove (life γ z) → (∃ w : ℝ, Tendsto (rpos γ z) (late (life γ z)) (𝓝 (w : ℂ))) ∨
    Tendsto (rpos γ z) (late (life γ z)) (Bornology.cobounded ℂ)

/-- `ray_cover` with a time in `EReal`; `t = ⊤` is the whole line. A landing is asked only when `t` is after the
whole life of the ray. -/
theorem ray_cover_ereal {γ : Ray} {z z0 : ℂ} (h : Good γ z) (hz : z ∈ H) (t : EReal) (ht0 : t ≠ ⊥)
    (hland : (∀ s ∈ life γ z, (s : EReal) < t) →
      (∃ w : ℝ, Tendsto (rpos γ z) (late (life γ z)) (𝓝 (w : ℂ))) ∨
        Tendsto (rpos γ z) (late (life γ z)) (Bornology.cobounded ℂ))
    {W0 : Set ℂ} (hWo : IsOpen W0) (hWc : IsPreconnected W0) (hz0 : z0 ∈ W0)
    (hdis : Disjoint W0 (rpos γ z '' (life γ z ∩ {s : ℝ | (s : EReal) ≤ t}))) :
    ∃ a a' : ℝ → ℝ, ∃ A : Set ℝ, Clock a a' A ∧ A ⊆ life γ z ∧ (∀ r, rpos γ z (a r) ≠ z0) ∧
      ∃ S : Set ℝ, (∀ r ∈ S, (a r : EReal) ≤ t) ∧ (∀ r ∈ interior S, (a r : EReal) < t) ∧
        ArcCover (fun r => (rpos γ z (a r) - z0)⁻¹) S
          ((fun w => (w - z0)⁻¹) ''
            (closure (rpos γ z '' (life γ z ∩ {s : ℝ | (s : EReal) ≤ t})) ∩ closure W0)) := by
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, (t0 : EReal) ≤ t := by
    induction t with
    | bot => exact absurd rfl ht0
    | coe u => exact ⟨u, le_rfl⟩
    | top => exact ⟨0, le_top⟩
  have htl : ∀ {r : ℝ}, r ≤ t0 → (r : EReal) ≤ t := fun hr => (EReal.coe_le_coe_iff.2 hr).trans ht0
  set M : ℂ → ℂ := fun w => (w - z0)⁻¹ with hM
  set R : Set ℂ := rpos γ z '' (life γ z ∩ {s : ℝ | (s : EReal) ≤ t}) with hR
  have Minj : Function.Injective M := fun u v e => sub_left_injective (inv_injective e)
  have Mc : ∀ w, w ≠ z0 → ContinuousAt M w := fun w hw =>
    (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hw)
  have hz0R : z0 ∉ closure R := fun hc => by
    obtain ⟨p, hp, hpR⟩ := mem_closure_iff.1 hc W0 hWo hz0
    exact hdis.le_bot ⟨hp, hpR⟩
  have hzR : z ∈ closure R := by
    refine mem_closure_of_tendsto h.atBot ?_
    obtain ⟨s, hs⟩ := life_nonempty (γ := γ) (z := z)
    exact Filter.eventually_of_mem (Iic_mem_atBot (min s t0)) fun r hr =>
      mem_image_of_mem _ ⟨life_lower (le_trans hr (min_le_left _ _)) hs, htl (le_trans hr (min_le_right s t0))⟩
  have hzz0 : z ≠ z0 := fun e => hz0R (e ▸ hzR)
  set A : Set ℝ := {s | s ∈ life γ z ∧ ∀ r ≤ s, rpos γ z r ≠ z0} with hA
  have hAl : A ⊆ life γ z := fun s hs => hs.1
  have hAlow : IsLowerSet A := fun a b hle ha =>
    ⟨life_lower hle ha.1, fun r hr => ha.2 r (hr.trans hle)⟩
  have hAo : IsOpen A := by
    refine Metric.isOpen_iff.2 fun s hs => ?_
    have h1 : ∀ᶠ u in 𝓝 s, u ∈ life γ z ∧ rpos γ z u ≠ z0 :=
      (h.isOpen.eventually_mem hs.1).and
        ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hs.1)).eventually_ne (hs.2 s le_rfl))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε, hε, fun u hu => ⟨(hb u hu).1, fun r hr => ?_⟩⟩
    rcases le_or_gt r s with h2 | h2
    · exact hs.2 r h2
    refine (hb r ?_).2
    rw [mem_ball, Real.dist_eq] at hu ⊢
    rw [abs_lt] at hu ⊢
    exact ⟨by linarith, by linarith [hu.2]⟩
  have hRA : life γ z ∩ {s : ℝ | (s : EReal) ≤ t} ⊆ A := fun s hs => ⟨hs.1, fun r hr e => by
    exact hz0R (subset_closure ⟨r, ⟨life_lower hr hs.1, (EReal.coe_le_coe_iff.2 hr).trans hs.2⟩, e⟩)⟩
  have hAne : A.Nonempty := by
    obtain ⟨s, hs⟩ := life_nonempty (γ := γ) (z := z)
    obtain ⟨m, hm⟩ := eventually_atBot.1 (h.atBot.eventually_ne hzz0)
    exact ⟨min s m, life_lower (min_le_left _ _) hs, fun r hr => hm r (hr.trans (min_le_right _ _))⟩
  obtain ⟨a, a', hc⟩ := exists_clock hAo hAne hAlow
  have ha0 : ∀ r, rpos γ z (a r) ≠ z0 := fun r => (hc.mem r).2 _ le_rfl
  have halife : ∀ r, a r ∈ life γ z := fun r => hAl (hc.mem r)
  have hrc : Continuous fun r => rpos γ z (a r) := h.continuousOn.comp_continuous hc.cont halife
  set x : ℝ → ℂ := fun r => M (rpos γ z (a r)) with hx
  have hxc : Continuous x := (hrc.sub continuous_const).inv₀ fun r => sub_ne_zero.2 (ha0 r)
  have hloc : ∀ r, Lib.N28_2Fin.LocArc x r := fun r => by
    obtain ⟨d, hd, -, hi⟩ := h.locArc hc hAl r
    exact ⟨d, hd, hxc.continuousOn, fun u hu v hv e => hi hu hv (Minj e)⟩
  have h0 : Tendsto x atBot (𝓝 (M z)) :=
    (Mc z hzz0).tendsto.comp (h.atBot.comp (clock_atBot hc hAlow))
  have hc0 : M z ∉ range x := by
    rintro ⟨r, e⟩
    exact h.ne (halife r) (Minj e)
  set F : Set ℂ := M '' closure W0 with hF
  have hstart : (∃ s0, InjOn x (Iic s0)) ∨ M z ∉ F ∧ ∀ s0, ∃ s ≤ s0, Disjoint (x '' Iic s) F := by
    refine or_iff_not_imp_left.2 fun hn => ?_
    push Not at hn
    have hρ : 0 < ‖z - z0‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hzz0))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (h.atBot.eventually (ball_mem_nhds z hρ))
    obtain ⟨s1, hs1⟩ := eventually_atBot.1
      ((clock_atBot hc hAlow).eventually (Iic_mem_atBot (min m t0)))
    obtain ⟨u, hu, v, hv, e, hne⟩ : ∃ u ∈ Iic s1, ∃ v ∈ Iic s1, x u = x v ∧ u ≠ v := by
      have := hn s1
      simp only [InjOn, not_forall] at this
      obtain ⟨u, hu, v, hv, e, hne⟩ := this
      exact ⟨u, hu, v, hv, e, hne⟩
    obtain ⟨u, v, huv, hv, e⟩ : ∃ u v, u < v ∧ v ≤ s1 ∧ x u = x v := by
      rcases hne.lt_or_gt with h' | h'
      · exact ⟨u, v, h', hv, e⟩
      · exact ⟨v, u, h', hu, e.symm⟩
    set K : Set ℂ := rpos γ z '' Icc (a u) (a v) with hK
    have hav : a v ≤ min m t0 := hs1 v hv
    have hKR : K ⊆ R := image_mono fun w hw =>
      ⟨life_lower hw.2 (halife v), htl (hw.2.trans (hav.trans (min_le_right _ _)))⟩
    have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
      (h.continuousOn.mono fun w hw => life_lower hw.2 (halife v))
    have hzK : z ∉ K := by
      rintro ⟨w, hw, e'⟩
      exact h.ne (life_lower hw.2 (halife v)) e'
    have hz0K : z0 ∉ K := fun hk => hz0R (subset_closure (hKR hk))
    have hsep := h.separates (hc.mono huv) (halife v) (Minj e)
      (fun w hw => hm w (hw.2.trans (hav.trans (min_le_left _ _)))) hz0K
    set B : Set ℂ := connectedComponentIn Kᶜ z with hB
    have hBo : IsOpen B := hKc.isClosed.isOpen_compl.connectedComponentIn
    have hzB : z ∈ B := mem_connectedComponentIn hzK
    have hBW : Disjoint B W0 := by
      refine disjoint_left.2 fun p hpB hpW => hsep ?_
      have hWK : W0 ⊆ Kᶜ := fun w hw hk => hdis.le_bot ⟨hw, hKR hk⟩
      have h1 : W0 ⊆ connectedComponentIn Kᶜ p := hWc.subset_connectedComponentIn hpW hWK
      rw [hB, connectedComponentIn_eq hpB]
      exact h1 hz0
    have hBcl : Disjoint B (closure W0) := hBW.closure_right hBo
    refine ⟨fun hzF => ?_, fun s0 => ?_⟩
    · obtain ⟨w, hw, e'⟩ := hzF
      exact hBcl.le_bot ⟨Minj e' ▸ hzB, hw⟩
    obtain ⟨s2, hs2⟩ := eventually_atBot.1
      ((h.atBot.comp (clock_atBot hc hAlow)).eventually (hBo.mem_nhds hzB))
    refine ⟨min s0 s2, min_le_left _ _, disjoint_left.2 ?_⟩
    rintro _ ⟨r, hr, rfl⟩ ⟨w, hw, e'⟩
    refine hBcl.le_bot ⟨hs2 r (le_trans hr (min_le_right s0 s2)), ?_⟩
    show rpos γ z (a r) ∈ closure W0
    rw [← Minj e']
    exact hw
  have hsub : M '' (closure R ∩ closure W0) ⊆ M '' closure R ∩ F := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem _ hw.1, mem_image_of_mem _ hw.2⟩
  have hcl : ∀ S : Set ℝ, R ⊆ (fun r => rpos γ z (a r)) '' S → M '' closure R ⊆ closure (x '' S) := by
    rintro S hS _ ⟨w, hw, rfl⟩
    have h1 : M w ∈ closure (M '' R) :=
      (Mc w fun e => hz0R (e ▸ hw)).continuousWithinAt.mem_closure_image hw
    refine closure_mono ?_ h1
    refine (image_mono hS).trans ?_
    rw [image_image]
  refine ⟨a, a', A, hc, hAl, ha0, ?_⟩
  by_cases ht : ∃ t1 ∈ life γ z, (t1 : EReal) = t
  · obtain ⟨t1, ht1, rfl⟩ := ht
    have htA : t1 ∈ A := hRA ⟨ht1, le_refl (t1 : EReal)⟩
    have hac : a (a' t1) = t1 := hc.right htA
    have hle : ∀ r ∈ Iic (a' t1), a r ≤ t1 := fun r hr => (hc.mono.monotone hr).trans_eq hac
    refine ⟨Iic (a' t1), fun r hr => EReal.coe_le_coe_iff.2 (hle r hr), fun r hr => ?_, ?_⟩
    · rw [interior_Iic] at hr
      exact EReal.coe_lt_coe_iff.2 ((hc.mono hr).trans_eq hac)
    refine (cover_upto hxc hloc h0 hc0 hstart (a' t1)).mono subset_rfl (hsub.trans ?_)
    refine inter_subset_inter_left _ (hcl _ ?_)
    rintro _ ⟨s, hs, rfl⟩
    have hsA : s ∈ A := hRA hs
    refine ⟨a' s, hc.mono.le_iff_le.1 ?_, congrArg _ (hc.right hsA)⟩
    rw [hac, hc.right hsA]
    exact EReal.coe_le_coe_iff.1 hs.2
  · have hlt : ∀ s ∈ life γ z, (s : EReal) < t := fun s hs => lt_of_not_ge fun hle => by
      refine ht ?_
      induction t with
      | bot => exact absurd (le_bot_iff.1 ht0) (EReal.coe_ne_bot _)
      | coe u => exact ⟨u, life_lower (EReal.coe_le_coe_iff.1 hle) hs, rfl⟩
      | top => exact absurd (top_le_iff.1 hle) (EReal.coe_ne_top _)
    have hfull : life γ z ∩ {s : ℝ | (s : EReal) ≤ t} = life γ z :=
      inter_eq_left.2 fun s hs => (hlt s hs).le
    have hAfull : A = life γ z := hAl.antisymm fun s hs => hRA (by rw [hfull]; exact hs)
    refine ⟨univ, fun r _ => (hlt _ (halife r)).le, fun r _ => hlt _ (halife r), ?_⟩
    have hlate : Tendsto a atTop (late (life γ z)) := hAfull ▸ clock_late hc
    have hsurj : ∀ s ∈ life γ z, ∃ r, a r = s := fun s hs => ⟨a' s, hc.right (hAfull ▸ hs)⟩
    have hRx : R ⊆ (fun r => rpos γ z (a r)) '' univ := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨r, hr⟩ := hsurj s hs.1
      exact ⟨r, mem_univ _, congrArg _ hr⟩
    have tail : ∀ s1, InjOn (rpos γ z) (life γ z ∩ Ici (a s1)) → InjOn x (Ici s1) := fun s1 hi u hu v hv e =>
      hc.mono.injective (hi ⟨halife u, hc.mono.monotone hu⟩ ⟨halife v, hc.mono.monotone hv⟩ (Minj e))
    obtain ⟨c1, h1, hc1, hend⟩ : ∃ c1, Tendsto x atTop (𝓝 c1) ∧ c1 ∉ range x ∧ ∃ s1, InjOn x (Ici s1) := by
      rcases hland hlt with ⟨w, hw⟩ | hw
      · have hr : Tendsto (fun r => rpos γ z (a r)) atTop (𝓝 (w : ℂ)) := hw.comp hlate
        have hwz0 : (w : ℂ) ≠ z0 := fun e => by
          refine hz0R (e ▸ mem_closure_of_tendsto hr (Eventually.of_forall fun r => ?_))
          exact mem_image_of_mem _ (by rw [hfull]; exact halife r)
        have hwz : (w : ℂ) ≠ z := fun e => by
          have h2 : (w : ℂ).im = z.im := congrArg Complex.im e
          rw [Complex.ofReal_im] at h2
          exact (ne_of_lt hz) h2
        refine ⟨M w, (Mc _ hwz0).tendsto.comp hr, ?_, ?_⟩
        · rintro ⟨r, e⟩
          have h2 : (rpos γ z (a r)).im = 0 := by rw [Minj e, Complex.ofReal_im]
          exact (ne_of_gt (h.mem_H (halife r))) h2
        obtain ⟨L, hL, hexp⟩ := log_near (z := z) hwz
        obtain ⟨s1, hs1⟩ := eventually_atTop.1
          (hr.eventually (ball_mem_nhds (w : ℂ) (norm_pos_iff.2 (sub_ne_zero.2 hwz))))
        refine ⟨s1, tail s1 (h.injOn hL hexp fun s hs hle => ?_)⟩
        obtain ⟨r, rfl⟩ := hsurj s hs
        exact hs1 r (hc.mono.le_iff_le.1 hle)
      · have hr : Tendsto (fun r => rpos γ z (a r)) atTop (Bornology.cobounded ℂ) := hw.comp hlate
        have hn : Tendsto (fun r => ‖rpos γ z (a r)‖) atTop atTop := tendsto_norm_cobounded_atTop.comp hr
        refine ⟨0, ?_, ?_, ?_⟩
        · refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
          refine tendsto_atTop_mono (fun r => norm_sub_norm_le _ z0) ?_
          exact tendsto_atTop_add_const_right _ (-‖z0‖) hn
        · rintro ⟨r, e⟩
          exact inv_ne_zero (sub_ne_zero.2 (ha0 r)) e
        obtain ⟨L, hL, hexp⟩ := log_far z
        obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hn.eventually_gt_atTop (2 * ‖z‖))
        refine ⟨s1, tail s1 (h.injOn hL hexp fun s hs hle => ?_)⟩
        obtain ⟨r, rfl⟩ := hsurj s hs
        exact ⟨h.mem_H hs, hs1 r (hc.mono.le_iff_le.1 hle)⟩
    refine (cover_all hxc hloc h0 hc0 h1 hc1 hstart hend).mono subset_rfl (hsub.trans ?_)
    refine inter_subset_inter_left _ ((hcl univ hRx).trans ?_)
    rw [image_univ]

theorem ray_cover {γ : Ray} {z z0 : ℂ} (h : Good γ z) (hz : z ∈ H) (hland : Landing γ z) (t : ℝ) {W0 : Set ℂ}
    (hWo : IsOpen W0) (hWc : IsPreconnected W0) (hz0 : z0 ∈ W0)
    (hdis : Disjoint W0 (rpos γ z '' (life γ z ∩ Iic t))) :
    ∃ a a' : ℝ → ℝ, ∃ A : Set ℝ, Clock a a' A ∧ A ⊆ life γ z ∧ (∀ r, rpos γ z (a r) ≠ z0) ∧
      ∃ S : Set ℝ, (∀ r ∈ S, a r ≤ t) ∧ (∀ r ∈ interior S, a r < t) ∧
        ArcCover (fun r => (rpos γ z (a r) - z0)⁻¹) S
          ((fun w => (w - z0)⁻¹) '' (closure (rpos γ z '' (life γ z ∩ Iic t)) ∩ closure W0)) := by
  have e : {s : ℝ | (s : EReal) ≤ (t : EReal)} = Iic t := Set.ext fun s => EReal.coe_le_coe_iff
  obtain ⟨a, a', A, h1, h2, h3, S, h4, h5, h6⟩ := ray_cover_ereal h hz (t : EReal) (EReal.coe_ne_bot _)
    (fun hlt => hland ⟨t, fun s hs => (EReal.coe_lt_coe_iff.1 (hlt s hs)).le⟩) hWo hWc hz0 (by rwa [e])
  rw [e] at h6
  exact ⟨a, a', A, h1, h2, h3, S, fun r hr => EReal.coe_le_coe_iff.1 (h4 r hr),
    fun r hr => EReal.coe_lt_coe_iff.1 (h5 r hr), h6⟩

end IGBlueprint.PrintedIV.OneSidedLife
