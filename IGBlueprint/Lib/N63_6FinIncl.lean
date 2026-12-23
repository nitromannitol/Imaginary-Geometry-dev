import IGBlueprint.Lib.N63_6FinSeg
import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N62_4TailEquality

/-!
# Node 63.6: following is an inclusion of traces

`follow_of_sub`: for two simple paths from the root, the second follows the first in the window as soon as the points of the first are
carried into the trace of the second.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem hd_compact (r : ℝ) : IsCompact (hd r) := by
  refine (isCompact_closedBall (0:ℂ) r).of_isClosed_subset ?_ fun x hx => mem_closedBall_zero_iff.2 hx.2
  exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)

theorem hd_ball {r : ℝ} (hr : r < 1) : hd r ⊆ ball (0:ℂ) 1 := fun _ hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr)

theorem lft_cont {L : ℂ → ℂ} (hL : ContinuousOn L (ball 0 1)) {r : ℝ} (hr : r < 1) : ContinuousOn (lft L) (pt '' hd r) := by
  rintro _ ⟨u, hu, rfl⟩
  have h1 : ContinuousAt L (value (pt u)) := hL.continuousAt (isOpen_ball.mem_nhds (hd_ball hr hu))
  exact (OnePoint.continuous_coe.continuousAt.comp (h1.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)))).continuousWithinAt

theorem lft_inj {L : ℂ → ℂ} (hL : InjOn L (ball 0 1)) {r : ℝ} (hr : r < 1) : InjOn (lft L) (pt '' hd r) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
  exact congrArg pt (hL (hd_ball hr hu) (hd_ball hr hv) (OnePoint.coe_injective h))

theorem part_zero (c : Curve) (F : SphereMap) : (c.part 0 0).map F = Curve.ofFun fun _ => F c.start := by
  have h : ∀ u ∈ I, (c.part 0 0).run u = c.start := fun u hu => by
    have h1 : (c.part 0 0).run u ∈ (c.part 0 0).trace := ⟨u, hu, rfl⟩
    rw [N15_1.trace_part c le_rfl le_rfl zero_le_one] at h1
    obtain ⟨v, hv, h2⟩ := h1
    rw [← h2, le_antisymm hv.2 hv.1]; rfl
  exact N17_2Chart.ofFun_congr fun u => congrArg F (h u u.2)

/-- **Following is an inclusion of traces.** -/
theorem follow_of_sub {L L' : ℂ → ℂ} (hL : ContinuousOn L (ball 0 1)) (hi : InjOn L (ball 0 1)) (h0 : L 0 = 0)
    (hL' : ContinuousOn L' (ball 0 1)) (hi' : InjOn L' (ball 0 1)) (h0' : L' 0 = 0) {X Y : Curve} (hX : X.Simple) (hY : Y.Simple)
    (hX0 : X.start = pt 0) (hY0 : Y.start = pt 0) {r : ℝ} (hr : r < 1)
    (h : ∀ t ∈ I, X.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r →
      ∀ u ∈ hd r, pt (L u) ∈ X.run '' Icc 0 t → pt (L' u) ∈ Y.trace) : Follow L L' X Y r := by
  intro t ht hsub
  set J := pt '' hd r with hJ
  have hJc : IsCompact J := (hd_compact r).image OnePoint.continuous_coe
  have hFc := lft_cont hL hr
  have hFi := lft_inj hi hr
  set g : SphereMap := InverseOn (lft L) J with hg
  have hKc : IsCompact (lft L '' J) := hJc.image_of_continuousOn hFc
  have hgc : ContinuousOn g (lft L '' J) := N14_1.continuousOn_inverseOn hJc hFc hFi
  have hge : ∀ u ∈ hd r, g (pt (L u)) = pt u := fun u hu => N6_4Fin.inverseOn_eq hFi ⟨u, hu, rfl⟩
  have hgm : MapsTo g (lft L '' J) J := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    show g (pt (L u)) ∈ J
    rw [hge u hu]; exact ⟨u, hu, rfl⟩
  have hsK : (X.part 0 t).trace ⊆ lft L '' J := by
    rw [N15_1.trace_part X le_rfl ht.1 ht.2]
    refine hsub.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hback : ∀ F : ℂ → ℂ, ContinuousOn F (ball 0 1) → ((X.part 0 t).map g).map (lft F) = (X.part 0 t).map (lft F ∘ g) := fun F hF =>
    N17_2Chart.map_map hKc hJc hsK hgc hgm (lft_cont hF hr)
  have hd1 : ((X.part 0 t).map g).trace ⊆ J := by
    rw [N4_1.trace_map_compact hKc hsK hgc]
    rintro _ ⟨z, hz, rfl⟩
    exact hgm (hsK hz)
  have hd2 : ((X.part 0 t).map g).map (lft L) = X.part 0 t := by
    rw [hback L hL]
    have h1 : (X.part 0 t).map (lft L ∘ g) = (X.part 0 t).map id := N17_2Chart.map_congr hsK (by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      show lft L (g (pt (L u))) = pt (L u)
      rw [hge u hu]; rfl)
    rw [h1]
    exact N1_2.ofFun_run (N4_3Rep.hasRep _)
  refine ⟨(X.part 0 t).map g, hd1, (N17_2Window.continuous_run _).continuousOn, hd2, ?_⟩
  rw [hback L' hL']
  have hGc : ContinuousOn (lft L' ∘ g) (lft L '' J) := (lft_cont hL' hr).comp hgc hgm
  have hst : (lft L' ∘ g) (pt 0) = pt 0 := by
    by_cases h1 : (0:ℂ) ∈ hd r
    · have h2 := hge 0 h1
      rw [h0] at h2
      show lft L' (g (pt 0)) = _
      rw [h2]; exact congrArg pt h0'
    · exfalso
      obtain ⟨u, hu, -⟩ := hsub ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩
      exact h1 ⟨by simp, by simpa using (norm_nonneg u).trans hu.2⟩
  rcases ht.1.eq_or_lt with ht0 | ht0
  · refine ⟨0, unitInterval.zero_mem, ?_⟩
    rw [← ht0, part_zero, hX0, hst]
    have := part_zero Y id
    rw [show (Y.part 0 0).map id = Y.part 0 0 from N1_2.ofFun_run (N4_3Rep.hasRep _)] at this
    rw [this, hY0]; rfl
  · have hs := N4_5B.simple_part hX le_rfl ht0 ht.2
    have hGi : InjOn (lft L' ∘ g) (lft L '' J) := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ e
      have e' : lft L' (g (pt (L u))) = lft L' (g (pt (L v))) := e
      rw [hge u hu, hge v hv] at e'
      have := hi' (hd_ball hr hu) (hd_ball hr hv) (OnePoint.coe_injective e')
      rw [this]
    have hDs := N62_4.mapped_simple_on_trace hs (hGc.mono hsK) (hGi.mono hsK)
    have hDe := N59_2.map_endpoints (A := X.part 0 t) (hGc.mono hsK)
    have hDt : ((X.part 0 t).map (lft L' ∘ g)).trace ⊆ Y.trace := by
      rw [N4_1.trace_map_compact hKc hsK hGc]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hsK hz
      show lft L' (g (pt (L u))) ∈ _
      rw [hge u hu]
      rw [N15_1.trace_part X le_rfl ht.1 ht.2] at hz
      exact h t ht hsub u hu hz
    have hstart : ((X.part 0 t).map (lft L' ∘ g)).start = pt 0 := by
      rw [hDe.1, N1_1J.part_start, show X.run 0 = pt 0 from hX0, hst]
    obtain ⟨v, hv, hve⟩ := hDt (show ((X.part 0 t).map (lft L' ∘ g)).finish ∈ _ from ⟨1, unitInterval.one_mem, rfl⟩)
    have hv0 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun h1 => ?_
      rw [← h1, show Y.run 0 = pt 0 from hY0, ← hstart] at hve
      exact zero_ne_one (hDs unitInterval.zero_mem unitInterval.one_mem hve)
    exact ⟨v, hv, (N62_4.ordered_subarc_of_trace hY hDs hDt le_rfl hv0 hv.2 (hY0.trans hstart.symm) hve).symm⟩

end IGBlueprint.Lib.N63_6Fin
