import IGBlueprint.Lib.N63_6FinMrk
import IGBlueprint.Lib.N62_8FinRigEnd
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N62_4CorLau
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-!
# Node 63.6: from a common launched segment to a common initial part

`img_part`: an initial part of the image of a curve is the image of an initial part, for an injective continuous map on a compact set.
`follow_of_launch`: two launches with the same segment make one path follow the other inside the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open N62_4 N62_4ChartLaw N6_3Nest N4_1

local notation "I" => unitInterval

theorem part_part' (c : Curve) {T t : ℝ} (hT : T ∈ I) (ht : t ∈ I) (h : t ≤ T) :
    ∃ u ∈ I, (c.part 0 T).part 0 u = c.part 0 t := by
  rcases hT.1.eq_or_lt with h0 | h0
  · have : t = 0 := le_antisymm (h.trans h0.symm.le) ht.1
    exact ⟨0, unitInterval.zero_mem, by rw [N1_1.part_part c hT unitInterval.zero_mem, this, mul_zero]⟩
  · have hu : t / T ∈ I := ⟨div_nonneg ht.1 h0.le, (div_le_one h0).2 h⟩
    exact ⟨t / T, hu, by rw [N1_1.part_part c hT hu, mul_div_cancel₀ _ h0.ne']⟩

/-- Initial parts of an image. -/
theorem img_part {s : Curve} {K : Set Sph} (hK : IsCompact K) (hs : s.trace ⊆ K) {F F' : SphereMap} (hF : ContinuousOn F K)
    (hi : InjOn F K) (hF' : ContinuousOn F' K) (hi' : InjOn F' K) (hn : ¬ s.trace.Subsingleton) {u : ℝ} (hu : u ∈ I) :
    ∃ v ∈ I, (s.part 0 v).map F = (s.map F).part 0 u ∧ ∃ u' ∈ I, (s.part 0 v).map F' = (s.map F').part 0 u' := by
  obtain ⟨-, -, h1, -, -, -, h2⟩ := N5_4.mapped_prefix_clock hK hs hF hi hn
  obtain ⟨-, -, -, -, -, -, h3⟩ := N5_4.mapped_prefix_clock hK hs hF' hi' hn
  obtain ⟨v, hv⟩ := h1 ⟨u, hu⟩
  refine ⟨v, v.2, ?_, _, Subtype.prop _, h3 v⟩
  rw [h2 v, hv]

/-- **Two launches with the same segment.** -/
theorem follow_of_launch {N : Nest} (hN : N.valid) {A B : Launch} (hA : A.valid N) (hB : B.valid N) {c₁ c₂ : Curve}
    (h₁0 : c₁.start = pt 0) (h₂0 : c₂.start = pt 0) (h₁H : c₁.trace ⊆ closure half) (h₂H : c₂.trace ⊆ closure half)
    (h₁s : c₁.Simple) (he : A.segment N c₁ = B.segment N c₂) {L L' : ℂ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hL : ContinuousOn L (ball 0 1)) (hL' : ContinuousOn L' (ball 0 1)) (hi : InjOn L (ball 0 1))
    (h0 : L 0 = 0)
    (hpole : pole ∉ closure (onSphere N.outer.inside)) (hv : ∀ z ∈ closure (onSphere N.outer.inside), value z ∈ ball (0:ℂ) 1)
    (hgc : ContinuousOn g (ball 0 1)) (hgm : MapsTo g (ball 0 1) (ball 0 1))
    (hAe : EqOn A.embed (fun z => pt (L (g (value z)))) (closure (onSphere N.outer.inside)))
    (hBe : EqOn B.embed (fun z => pt (L' (g (value z)))) (closure (onSphere N.outer.inside)))
    (hE : ∀ z ∈ N.inner.edge.trace, r < ‖g (value z)‖) (hr0 : 0 ≤ r) : Follow L L' c₁ c₂ r := by
  intro t ht hsub
  set K := closure (onSphere N.outer.inside) with hKd
  have hKc : IsCompact K := isClosed_closure.isCompact
  obtain ⟨hs₁, hm₁⟩ := N4_1.launch_segment_map_spec hN hA h₁0 h₁H
  obtain ⟨-, hm₂⟩ := N4_1.launch_segment_map_spec hN hB h₂0 h₂H
  rw [← he] at hm₂
  set s := A.segment N c₁ with hs
  have hEK : N.inner.edge.trace ⊆ K := fun z hz => by
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hEc : IsClosed (A.embed '' N.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono hEK)).isClosed
  have hgr : ∀ z ∈ K, ∀ u ∈ hd r, A.embed z = pt (L u) → g (value z) = u := fun z hz u hu h => by
    rw [hAe hz] at h
    exact hi (hgm (hv z hz)) (mem_ball_zero_iff.2 (hu.2.trans_lt hr)) (OnePoint.coe_injective h)
  have hdis : ∀ u ∈ hd r, pt (L u) ∉ A.embed '' N.inner.edge.trace := by
    rintro u hu ⟨z, hz, h⟩
    have h1 := hE z hz
    rw [hgr z (hEK hz) u hu h] at h1
    exact absurd hu.2 (not_le.2 h1)
  set T := c₁.firstTime (A.embed '' N.inner.edge.trace) with hT
  have hTI : T ∈ I := N4_1.firstTime_mem _ _
  have htT : t ≤ T := by
    by_contra! hlt
    rcases (N37_3.firstTime_le_iff hEc c₁ T).1 le_rfl with h | ⟨v, hv1, hv2⟩
    · exact absurd (hlt.trans_le ht.2) (not_lt.2 h)
    · obtain ⟨u, hu, h⟩ := hsub ⟨v, ⟨v.2.1, hv1.trans hlt.le⟩, rfl⟩
      rw [N17_2Window.run_eq, projIcc_val] at h
      rw [← h] at hv2; exact hdis u hu hv2
  have hT0 : 0 < T := by
    refine N62_4Cor.firstTime_pos hEc ?_
    have h1 : c₁.run 0 = pt (L 0) := by rw [h0]; exact h₁0
    rw [h1]
    exact hdis 0 ⟨by simp, by simpa using hr0⟩
  have hn : ¬ s.trace.Subsingleton := fun h => by
    have h1 : (c₁.part 0 T).trace.Subsingleton := by
      have : c₁.part 0 T = s.map A.embed := hm₁.symm
      rw [this, N4_1.trace_map_compact hKc hs₁ hA.2.2.1]
      exact h.image _
    rw [N15_1.trace_part c₁ le_rfl hTI.1 hTI.2] at h1
    exact hT0.ne (h₁s unitInterval.zero_mem hTI (h1 ⟨0, ⟨le_rfl, hTI.1⟩, rfl⟩ ⟨T, ⟨hTI.1, le_rfl⟩, rfl⟩))
  obtain ⟨u, hu, hue⟩ := part_part' c₁ hTI ht htT
  obtain ⟨v, hv0, h1, u', hu', h2⟩ := img_part hKc hs₁ hA.2.2.1 hA.2.2.2.1 hB.2.2.1 hB.2.2.2.1 hn hu
  have h3 : (s.part 0 v).map A.embed = c₁.part 0 t := by rw [h1, hm₁, ← hue]; rfl
  have h4 : (s.part 0 v).map B.embed = c₂.part 0 (c₂.firstTime (B.embed '' N.inner.edge.trace) * u') := by
    rw [h2, hm₂]; exact N1_1.part_part c₂ (N4_1.firstTime_mem _ _) hu'
  have hsv : (s.part 0 v).trace ⊆ K := by
    rw [N15_1.trace_part s le_rfl hv0.1 hv0.2]
    rintro _ ⟨x, hx, rfl⟩
    exact hs₁ ⟨x, ⟨hx.1, hx.2.trans hv0.2⟩, rfl⟩
  have hvc : ContinuousOn value K := fun z hz => (N4_5.continuousAt_value fun h => hpole (h ▸ hz)).continuousWithinAt
  set G : SphereMap := fun z => pt (g (value z)) with hG
  have hGc : ContinuousOn G K := OnePoint.continuous_coe.comp_continuousOn (hgc.comp hvc hv)
  set d := (s.part 0 v).map G with hdd
  have hdt : d.trace ⊆ pt '' hd r := by
    rw [hdd, N4_1.trace_map_compact hKc hsv hGc]
    rintro _ ⟨z, hz, rfl⟩
    have h5 : A.embed z ∈ (c₁.part 0 t).trace := by
      rw [← h3, N4_1.trace_map_compact hKc hsv hA.2.2.1]
      exact ⟨z, hz, rfl⟩
    rw [N15_1.trace_part c₁ le_rfl ht.1 ht.2] at h5
    obtain ⟨x, hx, h6⟩ := hsub h5
    exact ⟨x, hx, by rw [hG]; exact congrArg pt (hgr z (hsv hz) x hx h6.symm).symm⟩
  have hJ : IsCompact (pt '' hd r) := by
    have h5 : IsCompact (hd r) := by
      refine (isCompact_closedBall (0:ℂ) r).of_isClosed_subset ?_ fun x hx => mem_closedBall_zero_iff.2 hx.2
      exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h5.image OnePoint.continuous_coe
  have hmp : ∀ {M : ℂ → ℂ} {F : SphereMap}, ContinuousOn M (ball 0 1) → EqOn F (fun z => pt (M (g (value z)))) K →
      d.map (lft M) = (s.part 0 v).map F := fun {M F} hM hF => by
    have hK' : IsCompact (G '' K) := hKc.image_of_continuousOn hGc
    rw [hdd, N17_2Chart.map_map hKc hK' hsv hGc (mapsTo_image _ _)]
    · refine N17_2Chart.map_congr hsv fun z hz => ?_
      rw [hF hz]; rfl
    · rintro _ ⟨z, hz, rfl⟩
      have h5 : ContinuousAt value (G z) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
      have h6 : g (value z) ∈ ball (0:ℂ) 1 := hgm (hv z hz)
      have h7 : ContinuousAt M (value (G z)) := hM.continuousAt (isOpen_ball.mem_nhds h6)
      exact (OnePoint.continuous_coe.continuousAt.comp (h7.comp h5)).continuousWithinAt
  refine ⟨d, hdt, (N17_2Window.continuous_run d).continuousOn, by rw [hmp hL hAe, h3], _, ?_, by rw [hmp hL' hBe, h4]⟩
  exact unitInterval.mul_mem (N4_1.firstTime_mem _ _) hu'

end IGBlueprint.Lib.N63_6Fin
