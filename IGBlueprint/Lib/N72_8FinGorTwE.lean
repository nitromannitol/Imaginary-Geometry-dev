import IGBlueprint.Lib.N62_4BufferedLaunch
import IGBlueprint.Lib.N62_4LaunchExtend
import IGBlueprint.Lib.N59_1FinRst
import IGBlueprint.Lib.N67_1FinClk

/-!
# Node 72.8, `TwinStep`: from a common launch to a common piece

`ahead_meet`: two simple curves which both are read, for some time after `t` and `v`, along initial parts of one curve `R`, go on together. `launch_ahead`: two paths with a
common launch, whose images are pieces of `X` and `Y` until some time after the retained parts, give this. No global injectivity is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)

/-- **Two curves which are read along one curve go on together.** -/
theorem ahead_meet {X Y R : Curve} (hX : X.Simple) (hY : Y.Simple) {b₁ b₂ τ₁ τ₂ t v : ℝ} {ν₁ ν₂ ξ ζ : ℝ → ℝ} (h1 : τ₁ ∈ Ico 0 b₁) (h2 : τ₂ ∈ Ico 0 b₂)
    (c1 : ContinuousOn ν₁ (Icc 0 b₁)) (m1 : StrictMonoOn ν₁ (Icc 0 b₁)) (z1 : ν₁ 0 = 0) (c2 : ContinuousOn ν₂ (Icc 0 b₂)) (m2 : StrictMonoOn ν₂ (Icc 0 b₂)) (z2 : ν₂ 0 = 0)
    (d1 : ContinuousOn ξ (Icc 0 b₁)) (n1 : StrictMonoOn ξ (Icc 0 b₁)) (i1 : MapsTo ξ (Icc 0 b₁) (Icc 0 1)) (d2 : ContinuousOn ζ (Icc 0 b₂)) (n2 : StrictMonoOn ζ (Icc 0 b₂))
    (i2 : MapsTo ζ (Icc 0 b₂) (Icc 0 1)) (r1 : ∀ s ∈ Icc 0 b₁, R.run (ν₁ s) = X.run (ξ s)) (r2 : ∀ s ∈ Icc 0 b₂, R.run (ν₂ s) = Y.run (ζ s))
    (e1 : ξ τ₁ = t) (e2 : ζ τ₂ = v) (e : X.run t = Y.run v) : Ahead X Y t v := by
  have b1 : 0 ≤ b₁ := h1.1.trans h1.2.le
  have b2 : 0 ≤ b₂ := h2.1.trans h2.2.le
  have t1 : τ₁ ∈ Icc 0 b₁ := ⟨h1.1, h1.2.le⟩
  have t2 : τ₂ ∈ Icc 0 b₂ := ⟨h2.1, h2.2.le⟩
  have o1 : (0 : ℝ) ∈ Icc 0 b₁ := ⟨le_rfl, b1⟩
  have o2 : (0 : ℝ) ∈ Icc 0 b₂ := ⟨le_rfl, b2⟩
  have l1 : b₁ ∈ Icc 0 b₁ := ⟨b1, le_rfl⟩
  have l2 : b₂ ∈ Icc 0 b₂ := ⟨b2, le_rfl⟩
  have s1 : ∀ p ∈ Icc 0 (ν₁ b₁), ∃ s ∈ Icc 0 b₁, ν₁ s = p := fun p hp => intermediate_value_Icc b1 c1 (by rwa [z1])
  have s2 : ∀ p ∈ Icc 0 (ν₂ b₂), ∃ s ∈ Icc 0 b₂, ν₂ s = p := fun p hp => intermediate_value_Icc b2 c2 (by rwa [z2])
  have j1 : InjOn R.run (Icc 0 (ν₁ b₁)) := fun p hp p' hp' h => by
    obtain ⟨s, hs, rfl⟩ := s1 p hp
    obtain ⟨s', hs', rfl⟩ := s1 p' hp'
    rw [r1 s hs, r1 s' hs'] at h
    rw [n1.injOn hs hs' (hX (i1 hs) (i1 hs') h)]
  have j2 : InjOn R.run (Icc 0 (ν₂ b₂)) := fun p hp p' hp' h => by
    obtain ⟨s, hs, rfl⟩ := s2 p hp
    obtain ⟨s', hs', rfl⟩ := s2 p' hp'
    rw [r2 s hs, r2 s' hs'] at h
    rw [n2.injOn hs hs' (hY (i2 hs) (i2 hs') h)]
  have p1 : 0 ≤ ν₁ τ₁ := by rw [← z1]; exact m1.monotoneOn o1 t1 h1.1
  have p2 : 0 ≤ ν₂ τ₂ := by rw [← z2]; exact m2.monotoneOn o2 t2 h2.1
  have q1 : ν₁ τ₁ < ν₁ b₁ := m1 t1 l1 h1.2
  have q2 : ν₂ τ₂ < ν₂ b₂ := m2 t2 l2 h2.2
  have hR : R.run (ν₁ τ₁) = R.run (ν₂ τ₂) := by rw [r1 _ t1, r2 _ t2, e1, e2, e]
  have hm : ν₁ τ₁ = ν₂ τ₂ := by
    rcases le_total (ν₁ τ₁) (ν₂ τ₂) with h | h
    · exact j2 ⟨p1, h.trans q2.le⟩ ⟨p2, q2.le⟩ hR
    · exact j1 ⟨p1, q1.le⟩ ⟨p2, h.trans q1.le⟩ hR
  set M := min (ν₁ b₁) (ν₂ b₂) with hM
  have hmM : ν₁ τ₁ < M := lt_min q1 (hm ▸ q2)
  obtain ⟨s, hs, es⟩ := s1 M ⟨p1.trans hmM.le, min_le_left _ _⟩
  obtain ⟨s', hs', es'⟩ := s2 M ⟨p1.trans hmM.le, min_le_right _ _⟩
  have k1 : τ₁ < s := (m1.lt_iff_lt t1 hs).1 (by rw [es]; exact hmM)
  have k2 : τ₂ < s' := (m2.lt_iff_lt t2 hs').1 (by rw [es', ← hm]; exact hmM)
  have u1 : Icc τ₁ s ⊆ Icc 0 b₁ := Icc_subset_Icc h1.1 hs.2
  have u2 : Icc τ₂ s' ⊆ Icc 0 b₂ := Icc_subset_Icc h2.1 hs'.2
  have w1 : X.part (ξ τ₁) (ξ s) = R.part (ν₁ τ₁) (ν₁ s) :=
    (N47_2Fin.part_of k1.le (d1.mono u1) (n1.monotoneOn.mono u1) fun x hx => (r1 x (u1 hx)).symm).trans
      (N47_2Fin.part_of k1.le (c1.mono u1) (m1.monotoneOn.mono u1) fun x hx => rfl).symm
  have w2 : Y.part (ζ τ₂) (ζ s') = R.part (ν₂ τ₂) (ν₂ s') :=
    (N47_2Fin.part_of k2.le (d2.mono u2) (n2.monotoneOn.mono u2) fun x hx => (r2 x (u2 hx)).symm).trans
      (N47_2Fin.part_of k2.le (c2.mono u2) (m2.monotoneOn.mono u2) fun x hx => rfl).symm
  refine ⟨ξ s, ⟨by rw [← e1]; exact n1 t1 hs k1, (i1 hs).2⟩, ζ s', ⟨by rw [← e2]; exact n2 t2 hs' k2, (i2 hs').2⟩, ?_⟩
  rw [← e1, ← e2, w1, w2, es, es', hm]

/-- **The clock of the image of an initial part**, up to a time until which the image is a piece of a simple curve. -/
theorem image_clock {c R X : Curve} {F : SphereMap} {b B : ℝ} {ξ : ℝ → ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hF : ContinuousOn F (c.part 0 b).trace) (hR : R = (c.part 0 b).map F)
    (hB : 0 < B) (hX : X.Simple) (n1 : StrictMonoOn ξ (Icc 0 B)) (i1 : MapsTo ξ (Icc 0 B) (Icc 0 1)) (hr : ∀ s ∈ Icc 0 B, F (c.run s) = X.run (ξ s)) :
    ∃ ν : ℝ → ℝ, ContinuousOn ν (Icc 0 (min b B)) ∧ StrictMonoOn ν (Icc 0 (min b B)) ∧ ν 0 = 0 ∧ ∀ s ∈ Icc 0 (min b B), R.run (ν s) = X.run (ξ s) := by
  have hm : 0 < min b B := lt_min hb hB
  set γ : ℝ → Sph := fun s => F (c.run (0 + (b - 0) * s)) with hγ
  have hin : ∀ s ∈ unitInterval, c.run (0 + (b - 0) * s) ∈ (c.part 0 b).trace := fun s hs => by
    rw [N15_1.trace_part c le_rfl hb.le hb1]
    exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  have hcc : ContinuousOn (fun s => c.run (0 + (b - 0) * s)) unitInterval := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have hγc : ContinuousOn γ unitInterval := hF.comp hcc hin
  have e : R = Curve.ofFun γ := by
    rw [hR]
    exact N47_2Fin.map_ofFun hcc (hF.mono (by rintro _ ⟨s, hs, rfl⟩; exact hin s hs))
  have hval : ∀ s ∈ Icc 0 (min b B), s / b ∈ unitInterval ∧ γ (s / b) = X.run (ξ s) := fun s hs => by
    refine ⟨⟨div_nonneg hs.1 hb.le, (div_le_one hb).2 (hs.2.trans (min_le_left _ _))⟩, ?_⟩
    show F (c.run (0 + (b - 0) * (s / b))) = _
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hb.ne']
    exact hr s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hsub : Icc 0 (min b B) ⊆ Icc 0 B := Icc_subset_Icc le_rfl (min_le_right _ _)
  have m0 : (0 : ℝ) ∈ Icc 0 (min b B) := ⟨le_rfl, hm.le⟩
  have m1 : min b B ∈ Icc 0 (min b B) := ⟨hm.le, le_rfl⟩
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock hγc ⟨_, (hval _ m0).1, _, (hval _ m1).1, fun h => by
    rw [(hval _ m0).2, (hval _ m1).2] at h
    exact hm.ne (n1.injOn (hsub m0) (hsub m1) (hX (i1 (hsub m0)) (i1 (hsub m1)) h))⟩
  rw [← e] at hφ
  have run : ∀ s ∈ Icc 0 (min b B), R.run (φ (s / b)) = X.run (ξ s) := fun s hs => (hφ.run _ (hval s hs).1).trans (hval s hs).2
  refine ⟨fun s => φ (s / b), (hφ.cont.comp (by fun_prop)).continuousOn, fun s hs s' hs' h => ?_, by show φ (0 / b) = 0; rw [zero_div, hφ.zero], run⟩
  refine lt_of_le_of_ne (hφ.mono (div_le_div_of_nonneg_right h.le hb.le)) fun h' => h.ne ?_
  have h2 : R.run (φ (s / b)) = R.run (φ (s' / b)) := congrArg R.run h'
  rw [run s hs, run s' hs'] at h2
  exact n1.injOn (hsub hs) (hsub hs') (hX (i1 (hsub hs)) (i1 (hsub hs')) h2)

/-- **Two paths with a common launch.** -/
theorem launch_ahead {N : Nest} (hN : N.valid) {A B : Launch} (hA : A.valid N) (hB : B.valid N) {c d : Curve} (hc0 : c.start = pt 0) (hd0 : d.start = pt 0)
    (hc : c.trace ⊆ closure half) (hd : d.trace ⊆ closure half) (he : A.segment N c = B.segment N d) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h2 : 0 ≤ τ₂) (h1' : τ₁ < 1) (h2' : τ₂ < 1)
    (htavoid : ∀ u ∈ Icc 0 τ₁, c.run u ∉ A.embed '' N.inner.edge.trace) (hsavoid : ∀ u ∈ Icc 0 τ₂, d.run u ∉ B.embed '' N.inner.edge.trace)
    {F G : SphereMap} (hFc : ContinuousOn F (A.embed '' closure (onSphere N.outer.inside))) (hGc : ContinuousOn G (B.embed '' closure (onSphere N.outer.inside)))
    (hcoord : EqOn (F ∘ A.embed) (G ∘ B.embed) (closure (onSphere N.outer.inside))) {X Y : Curve} (hX : X.Simple) (hY : Y.Simple) {B₁ B₂ t v : ℝ} {ξ ζ : ℝ → ℝ}
    (g1 : τ₁ < B₁) (g2 : τ₂ < B₂) (d1 : ContinuousOn ξ (Icc 0 B₁)) (n1 : StrictMonoOn ξ (Icc 0 B₁)) (i1 : MapsTo ξ (Icc 0 B₁) (Icc 0 1)) (d2 : ContinuousOn ζ (Icc 0 B₂))
    (n2 : StrictMonoOn ζ (Icc 0 B₂)) (i2 : MapsTo ζ (Icc 0 B₂) (Icc 0 1)) (r1 : ∀ s ∈ Icc 0 B₁, F (c.run s) = X.run (ξ s)) (r2 : ∀ s ∈ Icc 0 B₂, G (d.run s) = Y.run (ζ s))
    (e1 : ξ τ₁ = t) (e2 : ζ τ₂ = v) (e : X.run t = Y.run v) : Ahead X Y t v := by
  set K := closure (onSphere N.outer.inside) with hKd
  have hKc : IsCompact K := isClosed_closure.isCompact
  have hAc : ContinuousOn A.embed K := hA.2.2.1
  have hBc : ContinuousOn B.embed K := hB.2.2.1
  have hEdge : N.inner.edge.trace ⊆ K := by
    intro z hz
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hE₁ : IsClosed (A.embed '' N.inner.edge.trace) := ((N4_1.isCompact_trace _).image_of_continuousOn (hAc.mono hEdge)).isClosed
  have hE₂ : IsClosed (B.embed '' N.inner.edge.trace) := ((N4_1.isCompact_trace _).image_of_continuousOn (hBc.mono hEdge)).isClosed
  obtain ⟨hcK, hcEq⟩ := N4_1.launch_segment_map_spec hN hA hc0 hc
  obtain ⟨hdK, hdEq⟩ := N4_1.launch_segment_map_spec hN hB hd0 hd
  have j1 : IsCompact (A.embed '' K) := hKc.image_of_continuousOn hAc
  have j2 : IsCompact (B.embed '' K) := hKc.image_of_continuousOn hBc
  have tr1 : (c.through (A.embed '' N.inner.edge.trace)).trace ⊆ A.embed '' K := by
    rw [← hcEq, N67_1Fin.trace_map' (hAc.mono hcK)]; exact image_mono hcK
  have tr2 : (d.through (B.embed '' N.inner.edge.trace)).trace ⊆ B.embed '' K := by
    rw [← hdEq, N67_1Fin.trace_map' (hBc.mono hdK)]; exact image_mono hdK
  have key : (c.through (A.embed '' N.inner.edge.trace)).map F = (d.through (B.embed '' N.inner.edge.trace)).map G := by
    rw [← hcEq, ← hdEq, N17_2Chart.map_map hKc j1 hcK hAc (mapsTo_image _ _) hFc, N17_2Chart.map_map hKc j2 hdK hBc (mapsTo_image _ _) hGc,
      N17_2Chart.map_congr hcK hcoord, he]
  have l1 := N62_4.firstTime_gt_prefix hE₁ h1' htavoid
  have l2 := N62_4.firstTime_gt_prefix hE₂ h2' hsavoid
  set b₁ := c.firstTime (A.embed '' N.inner.edge.trace)
  set b₂ := d.firstTime (B.embed '' N.inner.edge.trace)
  obtain ⟨ν₁, a1, a2, a3, a4⟩ := image_clock (c := c) (F := F) (b := b₁) (h1.trans_lt l1) (N2_9.firstTime_le_one _ _) (hFc.mono tr1) rfl (h1.trans_lt g1) hX n1 i1 r1
  obtain ⟨ν₂, b1, b2, b3, b4⟩ := image_clock (c := d) (F := G) (b := b₂) (R := (c.part 0 b₁).map F) (h2.trans_lt l2) (N2_9.firstTime_le_one _ _) (hGc.mono tr2) key
    (h2.trans_lt g2) hY n2 i2 r2
  have s1 : Icc 0 (min b₁ B₁) ⊆ Icc 0 B₁ := Icc_subset_Icc le_rfl (min_le_right _ _)
  have s2 : Icc 0 (min b₂ B₂) ⊆ Icc 0 B₂ := Icc_subset_Icc le_rfl (min_le_right _ _)
  exact ahead_meet hX hY ⟨h1, lt_min l1 g1⟩ ⟨h2, lt_min l2 g2⟩ a1 a2 a3 b1 b2 b3 (d1.mono s1) (n1.mono s1) (i1.mono_left s1) (d2.mono s2) (n2.mono s2) (i2.mono_left s2)
    a4 b4 e1 e2 e

end IGBlueprint.Lib.N72_8Fin
