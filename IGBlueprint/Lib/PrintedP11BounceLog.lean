import IGBlueprint.Lib.N34_4LogTransfer
import IGBlueprint.Lib.N27_1FinSecant

/-! Crossing and signed contacts of two projected simple log paths are contacts of the log paths. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.P11Bounce

open IGBlueprint IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N27_1Fin

variable {f : ℂ → ℂ} {κ : ℂ → ℂ → ℝ} {W : Set ℂ} {a1 a2 b1 b2 : Passage} {s t k : ℝ}

section Pull

variable (hf : Chart f κ W) (hc1 : ContinuousAt a1.pos s) (hc2 : ContinuousAt a2.pos t)
  (hl1 : a1.localArc s) (hl2 : a2.localArc t) (h1 : Img f κ W a1 b1 s) (h2 : Img f κ W a2 b2 t)

include hf hc1 hc2 hl1 hl2 h1 h2

/-- The flattening of the images, read through the chart. -/
private theorem flat_pull (hst : a1.pos s = a2.pos t) (F : Flattening)
    (hF : F.straight b1 s) :
    ∃ G : Flattening, G.straight a1 s ∧
      (∀ e, ∀ᶠ u in 𝓝 t, G.height e a2 u = F.height e b2 u) ∧
      (∀ e m n, F.branches e b1 b2 s t m n → G.branches e a1 a2 s t m n) := by
  obtain ⟨hFL, hF0, N, hN, hmono, him⟩ := hF
  obtain ⟨G, hG, U, hU, hGF, hGL⟩ :=
    N27_3.pull_flat_open hf.isOpen h1.mem hf.diff hf.inj hf.lift hFL
  have m1 : ∀ᶠ r in 𝓝 s, a1.pos r ∈ U ∧ b1.pos r = f (a1.pos r) :=
    (hc1.eventually hU).and h1.pos
  have m2 : ∀ᶠ r in 𝓝 t, a2.pos r ∈ U ∧ b2.pos r = f (a2.pos r) :=
    (hc2.eventually (hst ▸ hU)).and h2.pos
  have v1 : ∀ r, a1.pos r ∈ U → b1.pos r = f (a1.pos r) → G.F (a1.pos r) = F.F (b1.pos r) := by
    intro r hr e; rw [hGF hr, e]; rfl
  have v2 : ∀ r, a2.pos r ∈ U → b2.pos r = f (a2.pos r) → G.F (a2.pos r) = F.F (b2.pos r) := by
    intro r hr e; rw [hGF hr, e]; rfl
  have s1 := m1.self_of_nhds
  have t2 := m2.self_of_nhds
  refine ⟨G, ⟨hG, ?_, ?_⟩, fun e => ?_, fun e m n hbr => ?_⟩
  · rw [v1 s s1.1 s1.2, hF0]
  · refine ⟨_, inter_mem hN m1, ?_, fun r hr => ?_⟩
    · intro x hx y hy hxy
      change (G.F (a1.pos x)).re < (G.F (a1.pos y)).re
      rw [v1 x hx.2.1 hx.2.2, v1 y hy.2.1 hy.2.2]
      exact hmono hx.1 hy.1 hxy
    · rw [v1 r hr.2.1 hr.2.2]
      exact him r hr.1
  · filter_upwards [m2] with u hu
    simp only [Flattening.height, v2 u hu.1 hu.2]
  · obtain ⟨d1, hd1, _, _, hi1, _⟩ := hl1
    obtain ⟨d2, hd2, _, _, hi2, _⟩ := hl2
    have j1 : ∀ᶠ u in 𝓝 s, u ∈ Icc (s - d1) (s + d1) :=
      Icc_mem_nhds (by linarith) (by linarith)
    have j2 : ∀ᶠ u in 𝓝 t, u ∈ Icc (t - d2) (t + d2) :=
      Icc_mem_nhds (by linarith) (by linarith)
    have q1 : Tendsto (fun u : ℝ => ((s, u) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, s)) :=
      (Continuous.prodMk continuous_const continuous_id).tendsto s
    have q2 : Tendsto (fun u : ℝ => ((u, t) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, t)) :=
      (Continuous.prodMk continuous_id continuous_const).tendsto t
    have hs1 : s ∈ Icc (s - d1) (s + d1) := ⟨by linarith, by linarith⟩
    have ht2 : t ∈ Icc (t - d2) (t + d2) := ⟨by linarith, by linarith⟩
    constructor
    · have w : ∀ᶠ u in 𝓝[>] s, G.angle a1 s u = F.angle b1 s u := by
        filter_upwards [nhdsWithin_le_nhds m1, nhdsWithin_le_nhds j1,
          nhdsWithin_le_nhds (q1.eventually h1.arg), self_mem_nhdsWithin] with u hu hj ha hsu
        have hne : a1.pos s ≠ a1.pos u := fun e => (ne_of_lt hsu) (hi1 hs1 hj e)
        simp only [Flattening.angle]
        rw [ha hsu, hGL _ s1.1 _ hu.1 hne, s1.2, hu.2]
        ring
      filter_upwards [w, hbr.1] with u hu hu'
      rw [hu, hu']
    · have w : ∀ᶠ u in 𝓝[<] t,
          G.angle a2 u t = F.angle b2 u t ∧ G.F (a2.pos u) = F.F (b2.pos u) := by
        filter_upwards [nhdsWithin_le_nhds m2, nhdsWithin_le_nhds j2,
          nhdsWithin_le_nhds (q2.eventually h2.arg), self_mem_nhdsWithin] with u hu hj ha hut
        have hne : a2.pos u ≠ a2.pos t := fun e => (ne_of_lt hut) (hi2 hj ht2 e)
        refine ⟨?_, v2 u hu.1 hu.2⟩
        simp only [Flattening.angle]
        rw [ha hut, hGL _ hu.1 _ (hst ▸ s1.1) hne, hu.2, t2.2]
        ring
      filter_upwards [w, hbr.2] with u hu hu'
      rw [hu.1, hu.2, hu']

private theorem signed_pull (hst : a1.pos s = a2.pos t) {e : Side} {d : ℝ}
    (h : b1.signed b2 k s t e d) : a1.signed a2 k s t e d := by
  obtain ⟨_, F, hF, hfrom, m, n, hbr, hd⟩ := h
  obtain ⟨G, hG, hh, hb⟩ := flat_pull hf hc1 hc2 hl1 hl2 h1 h2 hst F hF
  refine ⟨⟨hl1, hl2, hst⟩, G, hG, ?_, m, n, hb e m n hbr, ?_⟩
  · have l : ∀ᶠ u in 𝓝[<] t, G.height e a2 u = F.height e b2 u := nhdsWithin_le_nhds (hh e)
    refine ⟨?_, (hfrom.2.and_eventually l).mono fun u hu => hu.2 ▸ hu.1⟩
    filter_upwards [hfrom.1, l] with u hu hu'
    rw [hu']; exact hu
  · rw [← h1.off, ← h2.off]; exact hd

private theorem crossesAt_pull (hst : a1.pos s = a2.pos t) {e : Side}
    (h : b1.crossesAt b2 s t e) : a1.crossesAt a2 s t e := by
  obtain ⟨_, F, hF, hsw⟩ := h
  obtain ⟨G, hG, hh, _⟩ := flat_pull hf hc1 hc2 hl1 hl2 h1 h2 hst F hF
  refine ⟨⟨hl1, hl2, hst⟩, G, hG, ?_, ?_⟩
  · have l : ∀ᶠ u in 𝓝[<] t, G.height e a2 u = F.height e b2 u := nhdsWithin_le_nhds (hh e)
    exact (hsw.1.and_eventually l).mono fun u hu => hu.2 ▸ hu.1
  · have l : ∀ᶠ u in 𝓝[>] t, G.height e.opp a2 u = F.height e.opp b2 u :=
      nhdsWithin_le_nhds (hh e.opp)
    exact (hsw.2.and_eventually l).mono fun u hu => hu.2 ▸ hu.1

end Pull

/-- A simple log path has a local arc at every live time. -/
theorem log_localArc {I : Set ℝ} {v : ℝ → ℂ} (hv : LogArc I v) {o : ℝ} (hs : s ∈ I) :
    (⟨I, v, logSecants I v, o⟩ : Passage).localArc s := by
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hv.op.mem_nhds hs)
  rw [Real.closedBall_eq_Icc] at h
  refine ⟨d, hd, h, hv.cont.mono h, hv.inj.mono h, ?_, fun p hp => ?_⟩
  · exact hv.spec.1.1.mono fun p hp => ⟨h hp.1, h hp.2.1, hp.2.2⟩
  · exact hv.spec.1.2 p ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- **A crossing or a signed contact of the projections is one of the log paths.** -/
theorem log_of_project {I J : Set ℝ} {v w : ℝ → ℂ} (hv : LogArc I v) (hw : LogArc J w)
    {oa oc : ℝ} (z : ℂ) (hs : s ∈ I) (ht : t ∈ J) (h0 : v s = w t) :
    (∀ e, ((⟨I, v, logSecants I v, oa⟩ : Passage).project z).crossesAt
        ((⟨J, w, logSecants J w, oc⟩ : Passage).project z) s t e →
      (⟨I, v, logSecants I v, oa⟩ : Passage).crossesAt ⟨J, w, logSecants J w, oc⟩ s t e) ∧
    (∀ e d, ((⟨I, v, logSecants I v, oa⟩ : Passage).project z).signed
        ((⟨J, w, logSecants J w, oc⟩ : Passage).project z) k s t e d →
      (⟨I, v, logSecants I v, oa⟩ : Passage).signed ⟨J, w, logSecants J w, oc⟩ k s t e d) := by
  set a : Passage := ⟨I, v, logSecants I v, oa⟩ with ha
  set c : Passage := ⟨J, w, logSecants J w, oc⟩ with hc
  have hf := chart_exp z (v s)
  have c1 : ContinuousAt a.pos s := hv.cont.continuousAt (hv.op.mem_nhds hs)
  have c2 : ContinuousAt c.pos t := hw.cont.continuousAt (hw.op.mem_nhds ht)
  have l1 : a.localArc s := log_localArc hv hs
  have l2 : c.localArc t := log_localArc hw ht
  have i1 : Img (fun u => Complex.exp u + z) expTurn (ball (v s) (1 / 4)) a (a.project z) s :=
    ⟨rfl, mem_ball_self (by norm_num), Eventually.of_forall fun _ => rfl,
      Eventually.of_forall fun _ _ => rfl⟩
  have i2 : Img (fun u => Complex.exp u + z) expTurn (ball (v s) (1 / 4)) c (c.project z) t :=
    ⟨rfl, by change w t ∈ _; rw [← h0]; exact mem_ball_self (by norm_num),
      Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ _ => rfl⟩
  exact ⟨fun e h => crossesAt_pull hf c1 c2 l1 l2 i1 i2 h0 h,
    fun e d h => signed_pull hf c1 c2 l1 l2 i1 i2 h0 h⟩

end IGBlueprint.Lib.P11Bounce
