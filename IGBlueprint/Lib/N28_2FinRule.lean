import IGBlueprint.Lib.N28_2FinLocal

/-!
# Node 28.2: transport of the frozen local rule

`localRule_transport`: `LocalRule` depends only on the two passages near the two visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

variable {a b c : Passage} {k s u t v x : ℝ} {σ τ : ℝ → ℝ}

/-- The change of time as a map of one-sided neighborhoods, with positions and secants. -/
theorem push_out (h : Push a b s u) (h' : Push b a u s) :
    map (fun r => (a.pos r, a.arg s r)) (𝓝[>] s) = map (fun r => (b.pos r, b.arg u r)) (𝓝[>] u) := by
  have key : ∀ {a b : Passage} {s u : ℝ}, Push a b s u →
      map (fun r => (a.pos r, a.arg s r)) (𝓝[>] s) ≤ map (fun r => (b.pos r, b.arg u r)) (𝓝[>] u) := by
    intro a b s u h
    obtain ⟨-, ε, hε, σ, rfl, -, -, h3, h4, h5, h6⟩ := h
    have hs : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    have hσ : Tendsto σ (𝓝[>] s) (𝓝[>] (σ s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(h3.continuousAt hN).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with r hr hr'
        using h4 hs hr' hr
    have he : (fun r => (a.pos r, a.arg s r)) =ᶠ[𝓝[>] s]
        (fun r => (b.pos r, b.arg (σ s) r)) ∘ σ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with r hr hr'
      rw [Function.comp_apply, h5 r hr', h6 s hs r hr' hr]
    rw [map_congr he, ← map_map]
    exact map_mono hσ
  exact le_antisymm (key h) (key h')

theorem push_in (h : Push a b s u) (h' : Push b a u s) :
    map (fun r => (a.pos r, a.arg r s)) (𝓝[<] s) = map (fun r => (b.pos r, b.arg r u)) (𝓝[<] u) := by
  have key : ∀ {a b : Passage} {s u : ℝ}, Push a b s u →
      map (fun r => (a.pos r, a.arg r s)) (𝓝[<] s) ≤ map (fun r => (b.pos r, b.arg r u)) (𝓝[<] u) := by
    intro a b s u h
    obtain ⟨-, ε, hε, σ, rfl, -, -, h3, h4, h5, h6⟩ := h
    have hs : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    have hσ : Tendsto σ (𝓝[<] s) (𝓝[<] (σ s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(h3.continuousAt hN).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with r hr hr'
        using h4 hr' hs hr
    have he : (fun r => (a.pos r, a.arg r s)) =ᶠ[𝓝[<] s]
        (fun r => (b.pos r, b.arg r (σ s))) ∘ σ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with r hr hr'
      rw [Function.comp_apply, h5 r hr', h6 r hr' s hs hr]
    rw [map_congr he, ← map_map]
    exact map_mono hσ
  exact le_antisymm (key h) (key h')

/-- Two visits which are matched in both directions of time. -/
structure Twin (a b : Passage) (s u : ℝ) : Prop where
  fwd : Push a b s u
  back : Push b a u s
  pa : IsPath a
  pb : IsPath b
  ha : s ∈ a.I
  hb : u ∈ b.I

namespace Twin

theorem symm (h : Twin a b s u) : Twin b a u s := ⟨h.back, h.fwd, h.pb, h.pa, h.hb, h.ha⟩

theorem pos (h : Twin a b s u) : b.pos u = a.pos s := by
  obtain ⟨-, ε, hε, σ, rfl, -, -, -, -, h5, -⟩ := h.fwd
  exact h5 s ⟨by linarith, by linarith⟩

theorem ofInterior (hk : chi k ≠ 0) (h : Track a b k v t σ) (ho : a.offset = b.offset)
    (hx : x ∈ Ioo v t) (pa : IsPath a) (pb : IsPath b) (haI : Icc v t ⊆ a.I)
    (hbI : MapsTo σ (Icc v t) b.I) : Twin a b x (σ x) := by
  have hvt : v < t := hx.1.trans hx.2
  obtain ⟨τ, h1, h2, h3⟩ := h.symm hvt.le
  have h4 : σ x ∈ Ioo (σ v) (σ t) := ⟨h.mono ⟨le_rfl, hvt.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
    h.mono ⟨hx.1.le, hx.2.le⟩ ⟨hvt.le, le_rfl⟩ hx.2⟩
  have h5 := h1.push hk ho.symm h4 (pb.ord.out (hbI ⟨le_rfl, hvt.le⟩) (hbI ⟨hvt.le, le_rfl⟩))
    fun y hy => haI (h3 y hy).1
  rw [h2 x ⟨hx.1.le, hx.2.le⟩] at h5
  exact ⟨h.push hk ho hx haI hbI, h5, pa, pb, haI ⟨hx.1.le, hx.2.le⟩, hbI ⟨hx.1.le, hx.2.le⟩⟩

theorem ev_right (h : Twin a b s u) (p : ℂ → ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] s, p (a.pos r) (a.arg s r)) ↔ ∀ᶠ r in 𝓝[>] u, p (b.pos r) (b.arg u r) := by
  have := congrArg (fun F => ∀ᶠ z in F, p z.1 z.2) (push_out h.fwd h.back)
  simpa only [eventually_map, eq_iff_iff] using this

theorem ev_left (h : Twin a b s u) (p : ℂ → ℝ → Prop) :
    (∀ᶠ r in 𝓝[<] s, p (a.pos r) (a.arg r s)) ↔ ∀ᶠ r in 𝓝[<] u, p (b.pos r) (b.arg r u) := by
  have := congrArg (fun F => ∀ᶠ z in F, p z.1 z.2) (push_in h.fwd h.back)
  simpa only [eventually_map, eq_iff_iff] using this

theorem ev_near (h : Twin a b s u) (p : ℂ → Prop) :
    (∀ᶠ r in 𝓝 s, p (a.pos r)) ↔ ∀ᶠ r in 𝓝 u, p (b.pos r) := by
  have key : ∀ (c : Passage) (x : ℝ), (∀ᶠ r in 𝓝 x, p (c.pos r)) ↔
      (∀ᶠ r in 𝓝[<] x, p (c.pos r)) ∧ p (c.pos x) ∧ ∀ᶠ r in 𝓝[>] x, p (c.pos r) := by
    intro c x
    rw [← nhdsNE_sup_pure, ← Iio_union_Ioi, nhdsWithin_union, eventually_sup, eventually_sup,
      eventually_pure]
    tauto
  rw [key a s, key b u, h.pos, h.ev_left fun z _ => p z, h.ev_right fun z _ => p z]

theorem outT (h : Twin a b s u) : OutT a b k s u := h.fwd.outT
theorem inT (h : Twin a b s u) : InT a b k s u := h.fwd.inT

theorem co_near (h : Push a b s u) {B : Set ℝ} (hB : B ∈ 𝓝 u) :
    ∀ᶠ r in 𝓝 s, ∃ y ∈ B, Co a.pos b.pos r y := by
  obtain ⟨ε, hε, σ, h0, h1, h2, h3, h4, h5, -⟩ := push_small h univ_mem hB
  filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)] with r hr
  have hs : Icc r (s + ε) ⊆ Icc (s - ε) (s + ε) := Icc_subset_Icc hr.1.le le_rfl
  exact ⟨σ r, (h2 ⟨hr.1.le, hr.2.le⟩).2, s + ε, hr.2, σ, rfl, h3.mono hs, h4.mono hs,
    fun q hq => h5 q (hs hq)⟩

theorem co (h : Twin a b s u) : Co a.pos b.pos s u := by
  obtain ⟨u', hu, σ, h1, h2⟩ := h.outT (k := 0)
  exact ⟨u', hu, σ, h1, h2.cont, h2.mono, h2.pos⟩

theorem co_neg (h : Twin a b s u) : Co (neg a.pos) (neg b.pos) (-s) (-u) := by
  obtain ⟨-, ε, hε, σ, h1, -, -, h3, h4, h5, -⟩ := h.fwd
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-s) (-s + ε)) (Icc (s - ε) (s + ε)) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨-s + ε, by linarith, fun r => -σ (-r), by simp [h1], (h3.comp continuousOn_neg hm).neg,
    fun p hp q hq hpq => neg_lt_neg (h4 (hm hq) (hm hp) (neg_lt_neg hpq)), fun r hr => ?_⟩
  simp only [neg, neg_neg]
  exact h5 _ (hm hr)

theorem straight (h : Twin a b s u) {f : Flattening} (hf : f.straight a s) : f.straight b u := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hf
  refine ⟨h1, by rw [h.pos]; exact h2, ?_⟩
  obtain ⟨ε, hε, τ, h5, h6, h7, h8, h9, h10, -⟩ := push_small h.back univ_mem hN
  refine ⟨_, Icc_mem_nhds (show u - ε < u by linarith) (show u < u + ε by linarith),
    fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · show (f.F (b.pos p)).re < (f.F (b.pos q)).re
    rw [← h10 p hp, ← h10 q hq]
    exact h3 (h7 hp).2 (h7 hq).2 (h9 hp hq hpq)
  · rw [← h10 p hp]; exact h4 _ (h7 hp).2

theorem carries (h : Twin a b s u) {C : GateChart} {w : Passage} {x : ℝ}
    (hc : C.carries k a s w x) : C.carries k b u w x := by
  obtain ⟨h1, I, hI, hIa, r, h2, h3, h4, h5, h6, h7⟩ := hc
  obtain ⟨ε, hε, τ, e5, e6, e7, e8, e9, e10, e11⟩ := push_small h.back univ_mem hI
  have hm : MapsTo τ (Icc (u - ε) (u + ε)) I := fun y hy => (e7 hy).2
  refine ⟨h1, _, Icc_mem_nhds (show u - ε < u by linarith) (show u < u + ε by linarith),
    fun y hy => (e6 hy).1, r ∘ τ, by simp [e5, h2], h3.comp hm, fun p hp q hq hpq =>
      h4 (hm hp) (hm hq) (e9 hp hq hpq), h5.comp e8 hm, fun y hy => ?_, fun p hp q hq hpq => ?_⟩
  · rw [Function.comp_apply, ← e10 y hy]; exact h6 _ (hm hy)
  · have := h7 _ (hm hp) _ (hm hq) (e9 hp hq hpq)
    rw [e11 p hp q hq hpq, h.back.1]; exact this

end Twin

end IGBlueprint.Lib.N28_2Fin
