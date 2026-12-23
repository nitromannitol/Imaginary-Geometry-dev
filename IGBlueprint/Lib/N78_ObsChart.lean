import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N8_2Normal
import IGBlueprint.Lib.N76_11
import IGBlueprint.Lib.N74_1Circle

/-!
The disk chart of the region cut out by two curves which end at the pole (IG.tex 35460): the component of `0` of the
complement of the two traces has a uniformization by the disc which extends to the closed disc, sends `0` to `0`, has a
positive derivative there and is `pole` outside the closed disc.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N78_ObsChart

open IGBlueprint QuantumZipper.CA

/-- Two curves with a common endpoint have the image of one path as the union of their traces. -/
theorem exists_path_trace_union (A B : Curve) (h : A.finish = B.finish) :
    ∃ γ : ℝ → Sph, Continuous γ ∧ γ '' Icc 0 1 = A.trace ∪ B.trace := by
  have h1 : A.run 1 = B.run 1 := h
  refine ⟨fun t => if t ≤ 1/2 then A.run (2 * t) else B.run (2 - 2 * t), ?_, ?_⟩
  · refine Continuous.if_le ((N17_2Window.continuous_run A).comp (continuous_const.mul continuous_id))
      ((N17_2Window.continuous_run B).comp (continuous_const.sub (continuous_const.mul continuous_id)))
      continuous_id continuous_const fun x hx => ?_
    have e1 : (2 : ℝ) * x = 1 := by rw [hx]; norm_num
    have e2 : (2 : ℝ) - 2 * x = 1 := by rw [e1]; norm_num
    rw [e2, e1]; exact h1
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only
      split_ifs with hc
      · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
      · exact Or.inr ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, rfl⟩
    · rintro y (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        dsimp only
        rw [if_pos (by linarith [hs.2]), show (2 : ℝ) * (s / 2) = s by ring]
      · refine ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        dsimp only
        split_ifs with hc
        · have hs1 : s = 1 := le_antisymm hs.2 (by linarith)
          subst hs1
          rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]; exact h1
        · rw [show (2 : ℝ) - 2 * (1 - s / 2) = s by ring]

theorem locallyConnectedSpace_image_Icc {γ : ℝ → Sph} (hγ : Continuous γ) :
    LocallyConnectedSpace (γ '' Icc (0 : ℝ) 1) := by
  have := IGBlueprint.Lib.N74_1Full.locallyConnectedSpace_unitInterval
  let g : unitInterval → (γ '' Icc (0 : ℝ) 1) := fun t => ⟨γ t, mem_image_of_mem γ t.2⟩
  have hg : Continuous g := (hγ.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective g := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  exact (hg.isClosedMap.isQuotientMap hg hs).isCoinducing.locallyConnectedSpace

/-- **The disk chart of two curves to the pole.** -/
theorem exists_obs_chart (A B : Curve) (hA : A.finish = pole) (hB : B.finish = pole) (hs : A.start ≠ pole)
    (h0 : pt 0 ∉ A.trace ∪ B.trace) :
    ∃ f : SphereMap, f (pt 0) = pt 0 ∧ Extended f disc (connectedComponentIn (A.trace ∪ B.trace)ᶜ (pt 0)) ∧
      0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole := by
  obtain ⟨γ, hγ, himg⟩ := exists_path_trace_union A B (hA.trans hB.symm)
  have hFk : IsCompact (A.trace ∪ B.trace) := himg ▸ isCompact_Icc.image hγ
  have hFc : IsConnected (A.trace ∪ B.trace) := himg ▸ (isConnected_Icc zero_le_one).image γ hγ.continuousOn
  have hpole : pole ∈ A.trace ∪ B.trace := Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hA⟩
  have hFn : (A.trace ∪ B.trace).Nontrivial :=
    ⟨A.start, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, pole, hpole, hs⟩
  have hFl : LocallyConnectedSpace (A.trace ∪ B.trace : Set Sph) := by
    rw [← himg]; exact locallyConnectedSpace_image_Icc hγ
  obtain ⟨f0, hf0⟩ := Lib.SphereRiemann.exists_extended hFk hFc hFn hFl
    (show IsComp (A.trace ∪ B.trace)ᶜ (connectedComponentIn (A.trace ∪ B.trace)ᶜ (pt 0)) from ⟨pt 0, h0, rfl⟩)
  set U := connectedComponentIn (A.trace ∪ B.trace)ᶜ (pt 0) with hU
  have h0U : pt 0 ∈ U := mem_connectedComponentIn h0
  have hUp : pole ∉ U := fun h => connectedComponentIn_subset _ _ h hpole
  obtain ⟨⟨hD, hUr, hbij, hcont, hhol⟩, hcl⟩ := hf0
  obtain ⟨_, ⟨a, ha, rfl⟩, hfa⟩ := hbij.surjOn h0U
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, diskMobius (-a) z ∈ ball (0 : ℂ) 1 := fun z hz =>
    diskMobius_mem_ball hna hz
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, diskMobius a (diskMobius (-a) z) = z := fun z hz => by
    have h := diskMobius_neg_diskMobius hna (mem_ball_zero_iff.1 hz).le
    rwa [neg_neg] at h
  have hinv' : ∀ z ∈ ball (0 : ℂ) 1, diskMobius (-a) (diskMobius a z) = z := fun z hz =>
    diskMobius_neg_diskMobius ha1 (mem_ball_zero_iff.1 hz).le
  have hfin : ∀ w ∈ ball (0 : ℂ) 1, f0 (pt w) ≠ pole := fun w hw h =>
    hUp (h ▸ hbij.mapsTo ⟨w, hw, rfl⟩)
  set φ : ℂ → ℂ := fun z => value (f0 (pt (diskMobius (-a) z))) with hφ
  have hφpt : ∀ z ∈ ball (0 : ℂ) 1, pt (φ z) = f0 (pt (diskMobius (-a) z)) := fun z hz =>
    N74_1Full.pt_value (hfin _ (hmaps z hz))
  have hMd : DifferentiableOn ℂ (diskMobius (-a)) (ball 0 1) :=
    (differentiableOn_diskMobius hna).mono ball_subset_closedBall
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro z hz
    have h1 := hhol _ ⟨_, hmaps z hz, rfl⟩ (hfin _ (hmaps z hz))
    have h2 := (hMd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (h1.comp z h2).differentiableWithinAt
  have hφi : InjOn φ (ball 0 1) := by
    intro x hx y hy hxy
    have h1 : f0 (pt (diskMobius (-a) x)) = f0 (pt (diskMobius (-a) y)) := by
      rw [← hφpt x hx, ← hφpt y hy, hxy]
    have h2 := hbij.injOn ⟨_, hmaps x hx, rfl⟩ ⟨_, hmaps y hy, rfl⟩ h1
    have h3 := congrArg (diskMobius a) (OnePoint.coe_injective h2)
    rwa [hinv x hx, hinv y hy] at h3
  obtain ⟨u, hu, hder⟩ := Lib.N8_2Normal.exists_rotation hφd hφi
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hrot : ∀ z ∈ ball (0 : ℂ) 1, u * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.1 hz
  set m : ℂ → ℂ := fun z => diskMobius (-a) (u * z) with hm
  have hmB : MapsTo m (ball 0 1) (ball 0 1) := fun z hz => hmaps _ (hrot z hz)
  have hrotc : MapsTo (fun z : ℂ => u * z) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul]
    exact mem_closedBall_zero_iff.1 hz
  have hmc : ContinuousOn m (closedBall 0 1) :=
    (differentiableOn_diskMobius hna).continuousOn.comp (continuous_const.mul continuous_id).continuousOn hrotc
  have hmC : MapsTo m (closedBall 0 1) (closedBall 0 1) := by
    have h := hmB.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rwa [closure_ball (0 : ℂ) one_ne_zero] at h
  classical
  set g : SphereMap := fun p => if p ∈ closure disc then f0 (pt (m (value p))) else pole with hg
  have hgc : ∀ z ∈ closedBall (0 : ℂ) 1, g (pt z) = f0 (pt (m z)) := by
    intro z hz
    have h : pt z ∈ closure disc := by rw [N76.closure_disc]; exact ⟨z, hz, rfl⟩
    show (if pt z ∈ closure disc then f0 (pt (m (value (pt z)))) else pole) = _
    rw [if_pos h]; rfl
  have hgb : ∀ z ∈ ball (0 : ℂ) 1, g (pt z) = f0 (pt (m z)) := fun z hz => hgc z (ball_subset_closedBall hz)
  have hgcont : ContinuousOn g (closure disc) := by
    have h1 : ContinuousOn (N76.lift m) (closure disc) := by
      rw [N76.closure_disc]; exact N76.lift_contOn hmc
    have h2 : MapsTo (N76.lift m) (closure disc) (closure disc) := by
      rw [N76.closure_disc]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨m z, hmC hz, rfl⟩
    refine (hcl.comp h1 h2).congr fun p hp => ?_
    show (if p ∈ closure disc then f0 (pt (m (value p))) else pole) = _
    rw [if_pos hp]; rfl
  have hgbij : BijOn g disc U := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h := hbij.mapsTo ⟨_, hmB hz, rfl⟩
      rwa [← hgb z hz] at h
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have h1 : f0 (pt (m x)) = f0 (pt (m y)) := (hgb x hx).symm.trans (hxy.trans (hgb y hy))
      have h2 := hbij.injOn ⟨_, hmB hx, rfl⟩ ⟨_, hmB hy, rfl⟩ h1
      have h3 := congrArg (diskMobius a) (OnePoint.coe_injective h2)
      rw [hinv _ (hrot x hx), hinv _ (hrot y hy)] at h3
      rw [mul_left_cancel₀ hu0 h3]
    · intro y hy
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hbij.surjOn hy
      have hz : u⁻¹ * diskMobius a w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]
        exact mem_ball_zero_iff.1 (diskMobius_mem_ball ha1 hw)
      have hmz : m (u⁻¹ * diskMobius a w) = w := by
        show diskMobius (-a) (u * (u⁻¹ * diskMobius a w)) = w
        rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul, hinv' w hw]
      exact ⟨_, ⟨_, hz, rfl⟩, (hgb _ hz).trans (congrArg (fun v => f0 (pt v)) hmz)⟩
  have hgl : ∀ z ∈ ball (0 : ℂ) 1, localCoord g z = φ (u * z) := fun z hz =>
    congrArg value (hgb z hz)
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (localCoord g) z := by
    intro z hz
    have h1 := (hφd _ (hrot z hz)).differentiableAt (isOpen_ball.mem_nhds (hrot z hz))
    have h2 : DifferentiableAt ℂ (fun v => φ (u * v)) z :=
      h1.comp z (differentiableAt_id.const_mul u)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    exact hgl v hv
  have hderiv : deriv (localCoord g) 0 = deriv (fun z => φ (u * z)) 0 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with v hv
    exact hgl v hv
  rw [← hderiv, Complex.lt_def] at hder
  refine ⟨g, ?_, ⟨⟨hD, hUr, hgbij, hgcont.mono subset_closure, ?_⟩, hgcont⟩, hder.1, hder.2.symm, ?_⟩
  · have hm0 : m 0 = a := by
      show diskMobius (-a) (u * 0) = a
      simp [diskMobius]
    rw [hgb 0 (mem_ball_self one_pos), hm0]
    exact hfa
  · intro z hz _
    exact hgd z (N76.mem_disc.1 hz)
  · intro z hz
    exact if_neg hz

#print axioms exists_obs_chart

end IGBlueprint.Lib.N78_ObsChart
