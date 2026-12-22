import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N27_3_Transport

/-! Node 34.4: the meeting rule of two flow lines from the same point passes from the plane to the
log plane about that point. A rule given for the two passages read through an analytic chart holds
for the passages themselves, and the exponential chart has an analytic inverse near each point. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

variable {f : ℂ → ℂ} {κ : ℂ → ℂ → ℝ} {W : Set ℂ} {a a1 a2 b b1 b2 : Passage} {s t δ k : ℝ}

/-- Near `s` the passage `b` is the passage `a` read through the chart `f`, whose secants turn
by `κ`. -/
structure Img (f : ℂ → ℂ) (κ : ℂ → ℂ → ℝ) (W : Set ℂ) (a b : Passage) (s : ℝ) : Prop where
  off : b.offset = a.offset
  mem : a.pos s ∈ W
  pos : ∀ᶠ r in 𝓝 s, b.pos r = f (a.pos r)
  arg : ∀ᶠ q in 𝓝 (s, s), q.1 < q.2 → b.arg q.1 q.2 = a.arg q.1 q.2 + κ (a.pos q.1) (a.pos q.2)

/-- An analytic chart with its pair lift. -/
structure Chart (f : ℂ → ℂ) (κ : ℂ → ℂ → ℝ) (W : Set ℂ) : Prop where
  isOpen : IsOpen W
  diff : DifferentiableOn ℂ f W
  inj : InjOn f W
  lift : PairLift W f κ

private structure Near (f : ℂ → ℂ) (κ : ℂ → ℂ → ℝ) (W : Set ℂ) (a b : Passage) (s δ : ℝ) :
    Prop where
  mem : ∀ r ∈ Icc (s - δ) (s + δ), a.pos r ∈ W
  pos : ∀ r ∈ Icc (s - δ) (s + δ), b.pos r = f (a.pos r)
  arg : ∀ p ∈ Icc (s - δ) (s + δ), ∀ q ∈ Icc (s - δ) (s + δ), p < q →
    b.arg p q = a.arg p q + κ (a.pos p) (a.pos q)

private theorem Near.mono {δ' : ℝ} (h : Near f κ W a b s δ) (hd : δ' ≤ δ) :
    Near f κ W a b s δ' := by
  have hI : Icc (s - δ') (s + δ') ⊆ Icc (s - δ) (s + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨fun r hr => h.mem r (hI hr), fun r hr => h.pos r (hI hr),
    fun p hp q hq => h.arg p (hI hp) q (hI hq)⟩

private theorem near_of_img (hf : Chart f κ W) (ha : Tame a) (h : Img f κ W a b s) :
    ∃ δ > 0, Near f κ W a b s δ := by
  have h1 : ∀ᶠ r in 𝓝 s, a.pos r ∈ W ∧ b.pos r = f (a.pos r) :=
    (ha.cont.continuousAt.eventually (hf.isOpen.mem_nhds h.mem)).and h.pos
  obtain ⟨d1, hd1, k1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  obtain ⟨d2, hd2, k2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h.arg
  have hm : ∀ d r : ℝ, min d1 d2 ≤ d → r ∈ Icc (s - min d1 d2) (s + min d1 d2) →
      r ∈ closedBall s d := by
    intro d r hd hr
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) (by linarith) hr
  refine ⟨min d1 d2, lt_min hd1 hd2, ⟨fun r hr => (k1 (hm _ r (min_le_left _ _) hr)).1,
    fun r hr => (k1 (hm _ r (min_le_left _ _) hr)).2, fun p hp q hq hpq => ?_⟩⟩
  have : ((p, q) : ℝ × ℝ) ∈ closedBall (s, s) d2 := by
    rw [← closedBall_prod_same]
    exact ⟨hm _ p (min_le_right _ _) hp, hm _ q (min_le_right _ _) hq⟩
  exact k2 this hpq

private theorem near_both (hf : Chart f κ W) (ha1 : Tame a1) (ha2 : Tame a2)
    (h1 : Img f κ W a1 b1 s) (h2 : Img f κ W a2 b2 t) :
    ∃ δ > 0, Near f κ W a1 b1 s δ ∧ Near f κ W a2 b2 t δ := by
  obtain ⟨d1, hd1, k1⟩ := near_of_img hf ha1 h1
  obtain ⟨d2, hd2, k2⟩ := near_of_img hf ha2 h2
  exact ⟨min d1 d2, lt_min hd1 hd2, k1.mono (min_le_left _ _), k2.mono (min_le_right _ _)⟩

/-- A common outgoing stretch of the images is one of the passages, as short as wanted. -/
private theorem pull_out (hf : Chart f κ W) (ha1 : Tame a1) (ha2 : Tame a2) (hb1 : Tame b1)
    (hb2 : Tame b2) (n1 : Near f κ W a1 b1 s δ) (n2 : Near f κ W a2 b2 t δ) (hδ : 0 < δ)
    {p q u v : ℝ} (hp : p ∈ Icc (s - δ / 2) (s + δ / 2)) (hq : q ∈ Icc (t - δ / 2) (t + δ / 2))
    (hu : p < u) (hv : q < v) (h : b1.piece p u = b2.piece q v) :
    ∃ u' v', p < u' ∧ u' ≤ u ∧ u' ≤ s + δ ∧ q < v' ∧ v' ≤ v ∧ v' ≤ t + δ ∧
      a1.piece p u' = a2.piece q v' := by
  obtain ⟨_, ψ, hm, hc, hp', hu', he⟩ := match_of_piece hb1 hb2 hu hv h
  have hc' : ∀ᶠ r in 𝓝[Icc p u] p, ψ r < q + δ / 2 := by
    have := hc p (left_mem_Icc.2 hu.le)
    refine this.eventually (Iio_mem_nhds ?_)
    rw [hp']; linarith
  obtain ⟨d, hd, hd'⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hc'
  set w := min (p + min (d / 2) (δ / 2)) u with hw
  have h0 : 0 < min (d / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  have hpw : p < w := lt_min (by linarith) hu
  have hwu : w ≤ u := min_le_right _ _
  have hwd : w ≤ p + min (d / 2) (δ / 2) := min_le_left _ _
  have hwI : w ∈ Icc p u := ⟨hpw.le, hwu⟩
  have hsub : Icc p w ⊆ Icc p u := Icc_subset_Icc le_rfl hwu
  have hψ : ψ w < q + δ / 2 := by
    refine hd' ⟨?_, hwI⟩
    rw [Real.ball_eq_Ioo]
    have := min_le_left (d / 2) (δ / 2)
    constructor <;> linarith
  have hmd := min_le_right (d / 2) (δ / 2)
  have hqw : q < ψ w := by
    rw [← hp']
    exact hm (left_mem_Icc.2 hu.le) hwI hpw
  have hψv : ψ w ≤ v := by
    rw [← hu']
    exact hm.monotoneOn hwI (right_mem_Icc.2 hu.le) hwu
  have hmatch : Match a1 a2 p q w (ψ w) := by
    refine ⟨hpw, ψ, hm.mono hsub, hc.mono hsub, hp', rfl, fun r hr => ?_⟩
    have h1 : r ∈ Icc (s - δ) (s + δ) :=
      ⟨by linarith [hp.1, hr.1], by linarith [hp.2, hr.2]⟩
    have h2 : ψ r ∈ Icc (t - δ) (t + δ) := by
      have l1 : q ≤ ψ r := by
        rw [← hp']
        exact hm.monotoneOn (left_mem_Icc.2 hu.le) (hsub hr) hr.1
      have l2 : ψ r ≤ ψ w := hm.monotoneOn (hsub hr) hwI hr.2
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    refine hf.inj (n2.mem _ h2) (n1.mem _ h1) ?_
    rw [← n2.pos _ h2, ← n1.pos _ h1]
    exact he (hsub hr)
  exact ⟨w, ψ w, hpw, hwu, by linarith [hp.2], hqw, hψv, by linarith [hq.2],
    (piece_of_match ha1 ha2 hmatch).2⟩

/-- The same for a common incoming stretch at the meeting. -/
private theorem pull_in (hf : Chart f κ W) (ha1 : Tame a1) (ha2 : Tame a2) (hb1 : Tame b1)
    (hb2 : Tame b2) (n1 : Near f κ W a1 b1 s δ) (n2 : Near f κ W a2 b2 t δ) (hδ : 0 < δ)
    {u v : ℝ} (hu : u < s) (hv : v < t) (h : b1.piece u s = b2.piece v t) :
    ∃ u' v', u' < s ∧ u ≤ u' ∧ s - δ ≤ u' ∧ v' < t ∧ v ≤ v' ∧ t - δ ≤ v' ∧
      a1.piece u' s = a2.piece v' t := by
  obtain ⟨_, ψ, hm, hc, hu', hs', he⟩ := match_of_piece hb1 hb2 hu hv h
  have hc' : ∀ᶠ r in 𝓝[Icc u s] s, t - δ < ψ r := by
    have := hc s (right_mem_Icc.2 hu.le)
    refine this.eventually (Ioi_mem_nhds ?_)
    rw [hs']; linarith
  obtain ⟨d, hd, hd'⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hc'
  set w := max (s - min (d / 2) δ) u with hw
  have h0 : 0 < min (d / 2) δ := lt_min (by linarith) hδ
  have hws : w < s := max_lt (by linarith) hu
  have huw : u ≤ w := le_max_right _ _
  have hwd : s - min (d / 2) δ ≤ w := le_max_left _ _
  have hwI : w ∈ Icc u s := ⟨huw, hws.le⟩
  have hsub : Icc w s ⊆ Icc u s := Icc_subset_Icc huw le_rfl
  have hψ : t - δ < ψ w := by
    refine hd' ⟨?_, hwI⟩
    rw [Real.ball_eq_Ioo]
    have := min_le_left (d / 2) δ
    constructor <;> linarith
  have hmd := min_le_right (d / 2) δ
  have hwt : ψ w < t := by
    rw [← hs']
    exact hm hwI (right_mem_Icc.2 hu.le) hws
  have hvw : v ≤ ψ w := by
    rw [← hu']
    exact hm.monotoneOn (left_mem_Icc.2 hu.le) hwI huw
  have hmatch : Match a1 a2 w (ψ w) s t := by
    refine ⟨hws, ψ, hm.mono hsub, hc.mono hsub, rfl, hs', fun r hr => ?_⟩
    have h1 : r ∈ Icc (s - δ) (s + δ) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : ψ r ∈ Icc (t - δ) (t + δ) := by
      have l1 : ψ w ≤ ψ r := hm.monotoneOn hwI (hsub hr) hr.1
      have l2 : ψ r ≤ t := by
        rw [← hs']
        exact hm.monotoneOn (hsub hr) (right_mem_Icc.2 hu.le) hr.2
      exact ⟨by linarith, by linarith⟩
    refine hf.inj (n2.mem _ h2) (n1.mem _ h1) ?_
    rw [← n2.pos _ h2, ← n1.pos _ h1]
    exact he (hsub hr)
  exact ⟨w, ψ w, hws, huw, by linarith, hwt, hvw, hψ.le, (piece_of_match ha1 ha2 hmatch).2⟩

private theorem pull_agrees (n1 : Near f κ W a1 b1 s δ) (n2 : Near f κ W a2 b2 t δ)
    (o1 : b1.offset = a1.offset) (o2 : b2.offset = a2.offset) {p u q v p' u' q' v' : ℝ}
    (h : b1.agreesOn b2 k p u q v) (hp : p ≤ p') (hu : u' ≤ u) (hq : q ≤ q') (hv : v' ≤ v)
    (h1 : Icc p' u' ⊆ Icc (s - δ) (s + δ)) (h2 : Icc q' v' ⊆ Icc (t - δ) (t + δ))
    (hpiece : a1.piece p' u' = a2.piece q' v') : a1.agreesOn a2 k p' u' q' v' := by
  refine ⟨hpiece, fun x hx y hy hxy => ?_⟩
  have hxy' : b1.pos x = b2.pos y := by rw [n1.pos x (h1 hx), n2.pos y (h2 hy), hxy]
  filter_upwards [h.2 x (Icc_subset_Icc hp hu hx) y (Icc_subset_Icc hq hv hy) hxy']
    with z hz
  dsimp only
  intro h11 h12 h21 h22 l1 l2 e1 e2
  have eb1 : b1.pos z.1.1 = b2.pos z.1.2 := by rw [n1.pos _ (h1 h11), n2.pos _ (h2 h12), e1]
  have eb2 : b1.pos z.2.1 = b2.pos z.2.2 := by rw [n1.pos _ (h1 h21), n2.pos _ (h2 h22), e2]
  have h3 := hz (Icc_subset_Icc hp hu h11) (Icc_subset_Icc hq hv h12) (Icc_subset_Icc hp hu h21)
    (Icc_subset_Icc hq hv h22) l1 l2 eb1 eb2
  rw [o1, o2, n1.arg _ (h1 h11) _ (h1 h21) l1, n2.arg _ (h2 h12) _ (h2 h22) l2, e1, e2] at h3
  linarith

section Pull

variable (hf : Chart f κ W) (ha1 : Tame a1) (ha2 : Tame a2) (hb1 : Tame b1) (hb2 : Tame b2)
  (h1 : Img f κ W a1 b1 s) (h2 : Img f κ W a2 b2 t)
include hf ha1 ha2 hb1 hb2 h1 h2

private theorem sameOut_pull :
    ∀ᶠ z in 𝓝 s ×ˢ 𝓝 t, b1.sameOut b2 z.1 z.2 → a1.sameOut a2 z.1 z.2 := by
  obtain ⟨δ, hδ, n1, n2⟩ := near_both hf ha1 ha2 h1 h2
  have hI : ∀ r : ℝ, ∀ᶠ p in 𝓝 r, p ∈ Icc (r - δ / 2) (r + δ / 2) := fun r =>
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [(hI s).prod_mk (hI t)] with z hz
  rintro ⟨u, _, v, _, hu, hv, h⟩
  obtain ⟨u', v', k1, _, _, k4, _, _, k7⟩ :=
    pull_out hf ha1 ha2 hb1 hb2 n1 n2 hδ hz.1 hz.2 hu hv h
  exact ⟨u', ha1.all ▸ mem_univ _, v', ha2.all ▸ mem_univ _, k1, k4, k7⟩

private theorem sameIn_pull (h : b1.sameIn b2 s t) : a1.sameIn a2 s t := by
  obtain ⟨δ, hδ, n1, n2⟩ := near_both hf ha1 ha2 h1 h2
  obtain ⟨u, _, v, _, hu, hv, h⟩ := h
  obtain ⟨u', v', k1, _, _, k4, _, _, k7⟩ := pull_in hf ha1 ha2 hb1 hb2 n1 n2 hδ hu hv h
  exact ⟨u', ha1.all ▸ mem_univ _, v', ha2.all ▸ mem_univ _, k1, k4, k7⟩

private theorem matchedOut_pull (h : b1.matchedOut b2 k s t) : a1.matchedOut a2 k s t := by
  obtain ⟨δ, hδ, n1, n2⟩ := near_both hf ha1 ha2 h1 h2
  obtain ⟨u, _, v, _, hu, hv, h⟩ := h
  have hI : ∀ r : ℝ, r ∈ Icc (r - δ / 2) (r + δ / 2) := fun r => ⟨by linarith, by linarith⟩
  obtain ⟨u', v', k1, k2, k3, k4, k5, k6, k7⟩ :=
    pull_out hf ha1 ha2 hb1 hb2 n1 n2 hδ (hI s) (hI t) hu hv h.1
  exact ⟨u', ha1.all ▸ mem_univ _, v', ha2.all ▸ mem_univ _, k1, k4,
    pull_agrees n1 n2 h1.off h2.off h le_rfl k2 le_rfl k5 (Icc_subset_Icc (by linarith) k3)
      (Icc_subset_Icc (by linarith) k6) k7⟩

private theorem matchedIn_pull (h : b1.matchedIn b2 k s t) : a1.matchedIn a2 k s t := by
  obtain ⟨δ, hδ, n1, n2⟩ := near_both hf ha1 ha2 h1 h2
  obtain ⟨u, _, v, _, hu, hv, h⟩ := h
  obtain ⟨u', v', k1, k2, k3, k4, k5, k6, k7⟩ := pull_in hf ha1 ha2 hb1 hb2 n1 n2 hδ hu hv h.1
  exact ⟨u', ha1.all ▸ mem_univ _, v', ha2.all ▸ mem_univ _, k1, k4,
    pull_agrees n1 n2 h1.off h2.off h k2 le_rfl k5 le_rfl (Icc_subset_Icc k3 (by linarith))
      (Icc_subset_Icc k6 (by linarith)) k7⟩

omit hb1 hb2 in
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
    (ha1.cont.continuousAt.eventually hU).and h1.pos
  have m2 : ∀ᶠ r in 𝓝 t, a2.pos r ∈ U ∧ b2.pos r = f (a2.pos r) :=
    (ha2.cont.continuousAt.eventually (hst ▸ hU)).and h2.pos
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
  · obtain ⟨d1, hd1, _, _, hi1, _⟩ := ha1.arcs s
    obtain ⟨d2, hd2, _, _, hi2, _⟩ := ha2.arcs t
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

omit hf ha1 ha2 hb1 hb2 in
private theorem pos_pull (hst : a1.pos s = a2.pos t) : b1.pos s = b2.pos t := by
  rw [h1.pos.self_of_nhds, h2.pos.self_of_nhds, hst]

omit hb1 hb2 in
private theorem signed_pull (hst : a1.pos s = a2.pos t) {e : Side} {d : ℝ}
    (h : b1.signed b2 k s t e d) : a1.signed a2 k s t e d := by
  obtain ⟨_, F, hF, hfrom, m, n, hbr, hd⟩ := h
  obtain ⟨G, hG, hh, hb⟩ := flat_pull hf ha1 ha2 h1 h2 hst F hF
  refine ⟨⟨ha1.arcs s, ha2.arcs t, hst⟩, G, hG, ?_, m, n, hb e m n hbr, ?_⟩
  · have l : ∀ᶠ u in 𝓝[<] t, G.height e a2 u = F.height e b2 u := nhdsWithin_le_nhds (hh e)
    refine ⟨?_, (hfrom.2.and_eventually l).mono fun u hu => hu.2 ▸ hu.1⟩
    filter_upwards [hfrom.1, l] with u hu hu'
    rw [hu']; exact hu
  · rw [← h1.off, ← h2.off]; exact hd

omit hb1 hb2 in
private theorem crossesAt_pull (hst : a1.pos s = a2.pos t) {e : Side}
    (h : b1.crossesAt b2 s t e) : a1.crossesAt a2 s t e := by
  obtain ⟨_, F, hF, hsw⟩ := h
  obtain ⟨G, hG, hh, _⟩ := flat_pull hf ha1 ha2 h1 h2 hst F hF
  refine ⟨⟨ha1.arcs s, ha2.arcs t, hst⟩, G, hG, ?_, ?_⟩
  · have l : ∀ᶠ u in 𝓝[<] t, G.height e a2 u = F.height e b2 u := nhdsWithin_le_nhds (hh e)
    exact (hsw.1.and_eventually l).mono fun u hu => hu.2 ▸ hu.1
  · have l : ∀ᶠ u in 𝓝[>] t, G.height e.opp a2 u = F.height e.opp b2 u :=
      nhdsWithin_le_nhds (hh e.opp)
    exact (hsw.2.and_eventually l).mono fun u hu => hu.2 ▸ hu.1

omit hb1 hb2 in
private theorem onSide_pull (hst : a1.pos s = a2.pos t) {e : Side}
    (h : b1.onSide b2 s t e) : a1.onSide a2 s t e := by
  obtain ⟨_, F, hF, hon⟩ := h
  obtain ⟨G, hG, hh, _⟩ := flat_pull hf ha1 ha2 h1 h2 hst F hF
  refine ⟨⟨ha1.arcs s, ha2.arcs t, hst⟩, G, hG, ?_⟩
  filter_upwards [hon, hh e] with u hu hu'
  rw [hu']; exact hu

end Pull

private theorem noCommonNear_iff (x1 x2 : Passage) :
    x1.noCommonNear x2 s t ↔ ∀ᶠ z in 𝓝 s ×ˢ 𝓝 t, ¬ x1.sameOut x2 z.1 z.2 := by
  constructor
  · rintro ⟨N, hN, V, hV, h⟩
    filter_upwards [prod_mem_prod hN hV] with z hz using h _ hz.1 _ hz.2
  · intro h
    obtain ⟨N, hN, V, hV, k⟩ := Filter.mem_prod_iff.1 h
    exact ⟨N, hN, V, hV, fun p hp q hq => k (mk_mem_prod hp hq)⟩

/-- **The meeting rule passes back through a chart with an analytic inverse.** -/
theorem meet_chart {g : ℂ → ℂ} {κ' : ℂ → ℂ → ℝ} {W' : Set ℂ} (hf : Chart f κ W)
    (hg : Chart g κ' W') (ha1 : Tame a1) (ha2 : Tame a2) (hb1 : Tame b1) (hb2 : Tame b2)
    (h1 : Img f κ W a1 b1 s) (h2 : Img f κ W a2 b2 t)
    (h1' : Img g κ' W' b1 a1 s) (h2' : Img g κ' W' b2 a2 t) (hst : a1.pos s = a2.pos t)
    (h : (b1.sameIn b2 s t → b1.matchedIn b2 k s t ∧ b1.matchedOut b2 k s t) ∧
      (¬ b1.sameIn b2 s t → b1.rule b2 k s t)) :
    (a1.sameIn a2 s t → a1.matchedIn a2 k s t ∧ a1.matchedOut a2 k s t) ∧
      (¬ a1.sameIn a2 s t → a1.rule a2 k s t) := by
  have hst' : b1.pos s = b2.pos t := pos_pull h1 h2 hst
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have := h.1 (sameIn_pull hg hb1 hb2 ha1 ha2 h1' h2' hs)
    exact ⟨matchedIn_pull hf ha1 ha2 hb1 hb2 h1 h2 this.1,
      matchedOut_pull hf ha1 ha2 hb1 hb2 h1 h2 this.2⟩
  have hr := h.2 fun hs' => hs (sameIn_pull hf ha1 ha2 hb1 hb2 h1 h2 hs')
  obtain ⟨⟨e, d, hsig⟩, hall, hcross⟩ := hr
  have down : ∀ e d, b1.signed b2 k s t e d → a1.signed a2 k s t e d := fun e d x =>
    signed_pull hf ha1 ha2 h1 h2 hst x
  have up : ∀ e d, a1.signed a2 k s t e d → b1.signed b2 k s t e d := fun e d x =>
    signed_pull hg hb1 hb2 h1' h2' hst' x
  have cr : ∀ e, a1.crossesAt a2 s t e ↔ b1.crossesAt b2 s t e := fun e =>
    ⟨crossesAt_pull hg hb1 hb2 h1' h2' hst',
      crossesAt_pull hf ha1 ha2 h1 h2 hst⟩
  have on : ∀ e, a1.onSide a2 s t e ↔ b1.onSide b2 s t e := fun e =>
    ⟨onSide_pull hg hb1 hb2 h1' h2' hst', onSide_pull hf ha1 ha2 h1 h2 hst⟩
  have mo : a1.matchedOut a2 k s t ↔ b1.matchedOut b2 k s t :=
    ⟨matchedOut_pull hg hb1 hb2 ha1 ha2 h1' h2', matchedOut_pull hf ha1 ha2 hb1 hb2 h1 h2⟩
  have ncn : a1.noCommonNear a2 s t ↔ b1.noCommonNear b2 s t := by
    rw [noCommonNear_iff, noCommonNear_iff]
    constructor
    · intro h
      filter_upwards [h, sameOut_pull hf ha1 ha2 hb1 hb2 h1 h2] with z h0 hp using
        fun c => h0 (hp c)
    · intro h
      filter_upwards [h, sameOut_pull hg hb1 hb2 ha1 ha2 h1' h2'] with z h0 hp using
        fun c => h0 (hp c)
  refine ⟨⟨e, d, down e d hsig⟩, fun e d hs => ?_, fun e hc => ?_⟩
  · obtain ⟨hI, ⟨j, hj⟩, hlt, heq, hpos⟩ := hall e d (up e d hs)
    exact ⟨hI, ⟨j, by rw [← h1.off, ← h2.off]; exact hj⟩, hlt.trans (cr e).symm,
      heq.trans mo.symm, hpos.trans (and_congr (on e).symm ncn.symm)⟩
  · obtain ⟨d, hd, hi⟩ := hcross e ((cr e).1 hc)
    exact ⟨d, down e d hd, hi⟩

private theorem im_small {u v : ℂ} {p : ℂ} (hu : u ∈ ball p (1 / 4)) (hv : v ∈ ball p (1 / 4)) :
    |v.im - u.im| < π := by
  have h : ‖v - u‖ < 1 / 2 := by
    have := dist_triangle_right v u p
    rw [mem_ball] at hu hv
    rw [← dist_eq_norm]
    linarith
  have h' := Complex.abs_im_le_norm (v - u)
  rw [Complex.sub_im] at h'
  linarith [Real.pi_gt_three]

/-- The exponential about `z` is a chart on a ball of radius `1/4`. -/
theorem chart_exp (z p : ℂ) :
    Chart (fun u => Complex.exp u + z) expTurn (ball p (1 / 4)) := by
  have hinj : InjOn (fun u => Complex.exp u + z) (ball p (1 / 4)) := by
    intro u hu v hv h
    have h' : Complex.exp v = Complex.exp u := (add_right_cancel h).symm
    have hi := abs_lt.1 (im_small hu hv)
    have e1 := Complex.log_exp (x := v - u) (by rw [Complex.sub_im]; exact hi.1)
      (by rw [Complex.sub_im]; exact hi.2.le)
    rw [Complex.exp_sub, h', div_self (Complex.exp_ne_zero _), Complex.log_one] at e1
    exact (sub_eq_zero.1 e1.symm).symm
  have hne : ∀ u ∈ ball p (1 / 4), ∀ v ∈ ball p (1 / 4), N27_1.Q025.expQuot (v - u) ≠ 0 :=
    fun u hu v hv => Complex.slitPlane_ne_zero
      (N27_1.Q025.expQuot_mem_slitPlane (by rw [Complex.sub_im]; exact im_small hu hv))
  refine ⟨isOpen_ball, (Complex.differentiable_exp.add_const z).differentiableOn, hinj,
    ?_, fun u hu v hv huv => ⟨?_, N27_1.Q025.expTurn_comm (im_small hu hv)⟩⟩
  · have e : Function.uncurry expTurn =
        fun q : ℂ × ℂ => q.1.im + (N27_1.Q025.expQuot (q.2 - q.1)).arg := by
      funext q; exact N27_1.Q025.expTurn_eq q.1 q.2
    rw [e]
    refine (Complex.continuous_im.comp continuous_fst).continuousOn.add fun q hq => ?_
    have hc : Continuous fun q : ℂ × ℂ => N27_1.Q025.expQuot (q.2 - q.1) :=
      N27_1.Q025.continuous_expQuot.comp (continuous_snd.sub continuous_fst)
    have ha := Complex.continuousAt_arg (N27_1.Q025.expQuot_mem_slitPlane (d := q.2 - q.1)
      (by rw [Complex.sub_im]; exact im_small hq.1 hq.2.1))
    exact (ContinuousAt.comp (f := fun q : ℂ × ℂ => N27_1.Q025.expQuot (q.2 - q.1)) (x := q) ha
      hc.continuousAt).continuousWithinAt
  · have := N27_1.Q025.argOf_exp_sub huv (hne u hu v hv)
    rwa [add_sub_add_right_eq_sub]

/-- **The meeting rule passes from the plane to the log plane**, for two passages which meet
there. -/
theorem meet_of_project (z : ℂ) (ha1 : Tame a1) (ha2 : Tame a2) (hb1 : Tame (a1.project z))
    (hb2 : Tame (a2.project z)) (hst : a1.pos s = a2.pos t)
    (h : ((a1.project z).sameIn (a2.project z) s t →
        (a1.project z).matchedIn (a2.project z) k s t ∧
          (a1.project z).matchedOut (a2.project z) k s t) ∧
      (¬ (a1.project z).sameIn (a2.project z) s t → (a1.project z).rule (a2.project z) k s t)) :
    (a1.sameIn a2 s t → a1.matchedIn a2 k s t ∧ a1.matchedOut a2 k s t) ∧
      (¬ a1.sameIn a2 s t → a1.rule a2 k s t) := by
  set P := a1.pos s with hP
  set ρ : ℝ := 1 / 8 with hρ
  set g : ℂ → ℂ := fun w => P + Complex.log ((w - z) * Complex.exp (-P)) with hg
  set W' : Set ℂ := ball (Complex.exp P + z) (‖Complex.exp P‖ * ρ) with hW'
  have hE : 0 < ‖Complex.exp P‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hζ : ∀ w ∈ W', ‖(w - z) * Complex.exp (-P) - 1‖ < ρ := by
    intro w hw
    have e : (w - z) * Complex.exp (-P) - 1 = (w - (Complex.exp P + z)) / Complex.exp P := by
      rw [Complex.exp_neg]
      field_simp
      ring
    rw [e, norm_div, div_lt_iff₀ hE, mul_comm ρ]
    rwa [hW', mem_ball, dist_eq_norm] at hw
  have hslit : ∀ w ∈ W', (w - z) * Complex.exp (-P) ∈ Complex.slitPlane := by
    intro w hw
    refine Or.inl ?_
    have h1 := Complex.abs_re_le_norm ((w - z) * Complex.exp (-P) - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := (abs_le.1 (h1.trans (hζ w hw).le)).1
    rw [hρ] at h2
    linarith
  have hgW : MapsTo g W' (ball P (1 / 4)) := by
    intro w hw
    have h1 := hζ w hw
    have h2 := Complex.norm_log_one_add_half_le_self
      (z := (w - z) * Complex.exp (-P) - 1) (h1.le.trans (by rw [hρ]; norm_num))
    rw [add_sub_cancel] at h2
    rw [mem_ball, dist_eq_norm]
    have e : g w - P = Complex.log ((w - z) * Complex.exp (-P)) := by simp only [hg]; ring
    rw [e]
    rw [hρ] at h1
    linarith
  have hfg : ∀ w ∈ W', Complex.exp (g w) + z = w := by
    intro w hw
    simp only [hg]
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw)), Complex.exp_neg]
    field_simp
    ring
  have hf := chart_exp z P
  have hgc : ContinuousOn g W' := by
    refine continuousOn_const.add (ContinuousOn.clog ?_ hslit)
    exact ((continuous_id.sub continuous_const).mul continuous_const).continuousOn
  have hginj : InjOn g W' := fun x hx y hy e => by rw [← hfg x hx, ← hfg y hy, e]
  have hgchart : Chart g (fun x y => -expTurn (g x) (g y)) W' := by
    refine ⟨isOpen_ball, fun w hw => ?_, hginj, ?_, fun x hx y hy hxy => ?_⟩
    · have d : DifferentiableAt ℂ (fun w => (w - z) * Complex.exp (-P)) w :=
        (differentiableAt_id.sub_const z).mul_const _
      exact ((d.clog (hslit w hw)).const_add P).differentiableWithinAt
    · have hc : ContinuousOn (fun q : ℂ × ℂ => (g q.1, g q.2))
          {q : ℂ × ℂ | q.1 ∈ W' ∧ q.2 ∈ W' ∧ q.1 ≠ q.2} :=
        (hgc.comp continuousOn_fst fun q hq => hq.1).prodMk
          (hgc.comp continuousOn_snd fun q hq => hq.2.1)
      have hm : MapsTo (fun q : ℂ × ℂ => (g q.1, g q.2))
          {q : ℂ × ℂ | q.1 ∈ W' ∧ q.2 ∈ W' ∧ q.1 ≠ q.2}
          {q : ℂ × ℂ | q.1 ∈ ball P (1 / 4) ∧ q.2 ∈ ball P (1 / 4) ∧ q.1 ≠ q.2} :=
        fun q hq => ⟨hgW hq.1, hgW hq.2.1, fun e => hq.2.2 (hginj hq.1 hq.2.1 e)⟩
      exact (ContinuousOn.comp hf.lift.1 hc hm).neg
    · have hne : g x ≠ g y := fun e => hxy (hginj hx hy e)
      obtain ⟨k1, k2⟩ := hf.lift.2 _ (hgW hx) _ (hgW hy) hne
      refine ⟨?_, by simp only [k2]⟩
      have := N27_3.argOf_inv k1
      dsimp only at this
      rwa [hfg x hx, hfg y hy, inv_div] at this
  have img : ∀ (a : Passage) (r : ℝ), Tame a → a.pos r = P →
      Img (fun u => Complex.exp u + z) expTurn (ball P (1 / 4)) a (a.project z) r ∧
        Img g (fun x y => -expTurn (g x) (g y)) W' (a.project z) a r := by
    intro a r ha har
    have hback : ∀ᶠ q in 𝓝 r, g (Complex.exp (a.pos q) + z) = a.pos q := by
      have : ∀ᶠ q in 𝓝 r, a.pos q ∈ ball P (1 / 4) :=
        ha.cont.continuousAt.eventually (isOpen_ball.mem_nhds (har ▸ mem_ball_self (by norm_num)))
      filter_upwards [this] with q hq
      have hi := abs_lt.1 (im_small (mem_ball_self (x := P) (by norm_num : (0 : ℝ) < 1 / 4)) hq)
      simp only [hg, add_sub_cancel_right]
      rw [← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (by rw [Complex.sub_im]; exact hi.1)
        (by rw [Complex.sub_im]; exact hi.2.le)]
      ring
    refine ⟨⟨rfl, har ▸ mem_ball_self (by norm_num), Eventually.of_forall fun _ => rfl,
      Eventually.of_forall fun _ _ => rfl⟩, ⟨rfl, ?_, ?_, ?_⟩⟩
    · change Complex.exp (a.pos r) + z ∈ W'
      rw [har]
      exact mem_ball_self (mul_pos hE (by rw [hρ]; norm_num))
    · exact hback.mono fun q hq => hq.symm
    · rw [nhds_prod_eq]
      filter_upwards [hback.prod_mk hback] with q hq _
      change a.arg q.1 q.2 = a.arg q.1 q.2 + expTurn (a.pos q.1) (a.pos q.2) +
        -expTurn (g (Complex.exp (a.pos q.1) + z)) (g (Complex.exp (a.pos q.2) + z))
      rw [hq.1, hq.2]; ring
  have i1 := img a1 s ha1 hP.symm
  have i2 := img a2 t ha2 (hst ▸ hP.symm)
  exact meet_chart hf hgchart ha1 ha2 hb1 hb2 i1.1 i2.1 i1.2 i2.2 hst h

end IGBlueprint.Lib.N34_4
