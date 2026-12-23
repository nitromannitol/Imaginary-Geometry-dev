import IGBlueprint.Lib.N27_3FinRefl
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 27.3: changes of clock

`Clock α β σ τ s u t v`: the arc `β` on `[t, v]` is the arc `α` on `[s, u]` run with the clock `σ`,
with inverse `τ`. Every `Follow` has a clock (`Follow.clock`), so it can be reversed, composed and cut.
`Ref.clock` moves the reference outcome along two clocks. `follow_of_image`: a simple arc contained in
a second simple arc with the same start is an initial piece of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

structure Clock (α β : ℝ → ℂ) (σ τ : ℝ → ℝ) (s u t v : ℝ) : Prop where
  c₁ : ContinuousOn σ (Icc s u)
  m₁ : StrictMonoOn σ (Icc s u)
  c₂ : ContinuousOn τ (Icc t v)
  m₂ : StrictMonoOn τ (Icc t v)
  a₁ : MapsTo σ (Icc s u) (Icc t v)
  a₂ : MapsTo τ (Icc t v) (Icc s u)
  l : ∀ r ∈ Icc s u, τ (σ r) = r
  r : ∀ r ∈ Icc t v, σ (τ r) = r
  eq : ∀ r ∈ Icc s u, β (σ r) = α r

variable {α β γ : ℝ → ℂ} {σ τ : ℝ → ℝ} {s u t v p q : ℝ}

theorem Clock.symm (h : Clock α β σ τ s u t v) : Clock β α τ σ t v s u :=
  ⟨h.c₂, h.m₂, h.c₁, h.m₁, h.a₂, h.a₁, h.r, h.l, fun r hr => by
    rw [← h.eq _ (h.a₂ hr), h.r r hr]⟩

theorem Clock.left (h : Clock α β σ τ s u t v) (hs : s ≤ u) (ht : t ≤ v) : σ s = t := by
  have h1 := h.a₁ ⟨le_rfl, hs⟩
  have h2 := h.a₂ ⟨le_rfl, ht⟩
  have h3 := h.m₁.monotoneOn ⟨le_rfl, hs⟩ h2 h2.1
  rw [h.r t ⟨le_rfl, ht⟩] at h3
  exact le_antisymm h3 h1.1

theorem Clock.right (h : Clock α β σ τ s u t v) (hs : s ≤ u) (ht : t ≤ v) : σ u = v := by
  have h1 := h.a₁ ⟨hs, le_rfl⟩
  have h2 := h.a₂ ⟨ht, le_rfl⟩
  have h3 := h.m₁.monotoneOn h2 ⟨hs, le_rfl⟩ h2.2
  rw [h.r v ⟨ht, le_rfl⟩] at h3
  exact le_antisymm h1.2 h3

theorem image_Icc_of_mono (hc : ContinuousOn σ (Icc s u)) (hm : StrictMonoOn σ (Icc s u))
    (hsu : s ≤ u) : σ '' Icc s u = Icc (σ s) (σ u) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hsu hc)
  rintro - ⟨r, hr, rfl⟩
  exact Follow.maps hm hr

theorem Follow.clock (h : Follow α β s u t v) (hsu : s ≤ u) : ∃ σ τ, Clock α β σ τ s u t v := by
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  have him := image_Icc_of_mono hc hm hsu
  have hsurj : SurjOn σ (Icc s u) (Icc (σ s) (σ u)) := him.ge
  let τ := Function.invFunOn σ (Icc s u)
  have h2 : MapsTo τ (Icc (σ s) (σ u)) (Icc s u) := hsurj.mapsTo_invFunOn
  have h3 : ∀ r ∈ Icc (σ s) (σ u), σ (τ r) = r := fun r hr => hsurj.rightInvOn_invFunOn hr
  have h4 : ∀ r ∈ Icc s u, τ (σ r) = r := fun r hr => hm.injOn.leftInvOn_invFunOn hr
  have h5 : StrictMonoOn τ (Icc (σ s) (σ u)) := fun x hx y hy hxy => by
    rw [← hm.lt_iff_lt (h2 hx) (h2 hy), h3 x hx, h3 y hy]; exact hxy
  refine ⟨σ, τ, hc, hm, ?_, h5, fun r hr => Follow.maps hm hr, h2, h4, h3, he⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let g : Icc (σ s) (σ u) → Icc s u := fun x => ⟨τ x, h2 x.2⟩
  have hg : Monotone g := fun x y hxy => h5.monotoneOn x.2 y.2 hxy
  have hgs : Function.Surjective g := fun y =>
    ⟨⟨σ y, Follow.maps hm y.2⟩, Subtype.ext (h4 y y.2)⟩
  have : OrdConnected (Icc s u) := ordConnected_Icc
  exact continuous_subtype_val.comp (hg.continuous_of_surjective hgs)

theorem Clock.follow (h : Clock α β σ τ s u t v) (hp : s ≤ p) (_ : p ≤ q) (hq : q ≤ u) :
    Follow α β p q (σ p) (σ q) :=
  ⟨σ, h.c₁.mono (Icc_subset_Icc hp hq), h.m₁.mono (Icc_subset_Icc hp hq), rfl, rfl,
    fun r hr => h.eq r ⟨hp.trans hr.1, hr.2.trans hq⟩⟩

theorem Follow.symm (h : Follow α β s u t v) (hsu : s ≤ u) : Follow β α t v s u := by
  obtain ⟨σ, τ, hc⟩ := h.clock hsu
  have htv : t ≤ v := by
    obtain ⟨σ', -, hm, rfl, rfl, -⟩ := h
    exact hm.monotoneOn ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu
  have h1 := hc.symm.follow le_rfl htv le_rfl
  rwa [hc.symm.left htv hsu, hc.symm.right htv hsu] at h1

theorem Follow.trans {a b : ℝ} (h : Follow α β s u t v) (h' : Follow β γ t v a b) :
    Follow α γ s u a b := by
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  obtain ⟨σ', hc', hm', rfl, rfl, he'⟩ := h'
  have hma : MapsTo σ (Icc s u) (Icc (σ s) (σ u)) := fun r hr => Follow.maps hm hr
  exact ⟨σ' ∘ σ, hc'.comp hc hma, hm'.comp hm hma, rfl, rfl, fun r hr => by
    show γ (σ' (σ r)) = α r
    rw [he' _ (hma hr), he r hr]⟩

/-- Near an interior time a clock is continuous. -/
theorem Clock.contAt (h : Clock α β σ τ s u t v) (hp : p ∈ Ioo s u) : ContinuousAt σ p :=
  h.c₁.continuousAt (Icc_mem_nhds hp.1 hp.2)

theorem Clock.mem (h : Clock α β σ τ s u t v) (hp : p ∈ Ioo s u) : σ p ∈ Ioo t v := by
  have hsu : s ≤ u := (hp.1.trans hp.2).le
  have htv : t ≤ v := (h.a₁ ⟨hp.1.le, hp.2.le⟩).1.trans (h.a₁ ⟨hp.1.le, hp.2.le⟩).2
  constructor
  · rw [← h.left hsu htv]; exact h.m₁ ⟨le_rfl, hsu⟩ ⟨hp.1.le, hp.2.le⟩ hp.1
  · rw [← h.right hsu htv]; exact h.m₁ ⟨hp.1.le, hp.2.le⟩ ⟨hsu, le_rfl⟩ hp.2

theorem Clock.tendsto_right (h : Clock α β σ τ s u t v) (hp : p ∈ Ioo s u) :
    Tendsto σ (𝓝[>] p) (𝓝[>] (σ p)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.contAt hp).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp.2)] with r h1 h2
  exact h.m₁ ⟨hp.1.le, hp.2.le⟩ ⟨(hp.1.trans h1).le, h2.le⟩ h1

/-- **The reference outcome in other clocks.** -/
theorem Ref.clock {k x : ℝ} {e : Side} {α β α' β' : ℝ → ℂ} {σ τ σ' τ' : ℝ → ℝ}
    {s₀ s₁ a₀ a₁ t₀ t₁ b₀ b₁ : ℝ} (ha : Clock α α' σ τ s₀ s₁ a₀ a₁) (hb : Clock β β' σ' τ' t₀ t₁ b₀ b₁)
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (h : Ref k α' β' (σ s) a₁ (σ' t) b₁ e x) :
    Ref k α β s s₁ t t₁ e x := by
  have hs' := ha.mem hs
  have ht' := hb.mem ht
  have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ Icc t₀ t₁ := ⟨ht.1.le, ht.2.le⟩
  have hN : NoShare α' β' (σ s) (σ' t) → NoShare α β s t := by
    rintro ⟨ε, hε, h1⟩
    have e1 := (ha.contAt hs).preimage_mem_nhds (Ioo_mem_nhds (sub_lt_self (σ s) hε)
      (lt_add_of_pos_right (σ s) hε))
    have e2 := (hb.contAt ht).preimage_mem_nhds (Ioo_mem_nhds (sub_lt_self (σ' t) hε)
      (lt_add_of_pos_right (σ' t) hε))
    obtain ⟨d₁, hd₁, f₁⟩ := Metric.mem_nhds_iff.1 (inter_mem e1 (Ioo_mem_nhds hs.1 hs.2))
    obtain ⟨d₂, hd₂, f₂⟩ := Metric.mem_nhds_iff.1 (inter_mem e2 (Ioo_mem_nhds ht.1 ht.2))
    rw [Real.ball_eq_Ioo] at f₁ f₂
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun p hp q hq u hu v hv hF => ?_⟩
    have m1 := min_le_left d₁ d₂
    have m2 := min_le_right d₁ d₂
    have gp := f₁ (show p ∈ Ioo (s - d₁) (s + d₁) from ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    have gu := f₁ (show u ∈ Ioo (s - d₁) (s + d₁) from ⟨by linarith [hp.1, hu.1], by linarith [hu.2]⟩)
    have gq := f₂ (show q ∈ Ioo (t - d₂) (t + d₂) from ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    have gv := f₂ (show v ∈ Ioo (t - d₂) (t + d₂) from ⟨by linarith [hq.1, hv.1], by linarith [hv.2]⟩)
    have k1 := (ha.follow gp.2.1.le hu.1.le gu.2.2.le).symm hu.1.le
    have k2 := hb.follow gq.2.1.le hv.1.le gv.2.2.le
    refine h1 _ gp.1 _ gq.1 (σ u) ⟨?_, gu.1.2⟩ (σ' v) ⟨?_, gv.1.2⟩ ((k1.trans hF).trans k2)
    · exact ha.m₁ ⟨gp.2.1.le, gp.2.2.le⟩ ⟨gu.2.1.le, gu.2.2.le⟩ hu.1
    · exact hb.m₁ ⟨gq.2.1.le, gq.2.2.le⟩ ⟨gv.2.1.le, gv.2.2.le⟩ hv.1
  have hS : ∀ {F : ℂ ≃ₜ ℂ}, (∃ d, Straight F α' (σ s) d) → ∃ d, Straight F α s d := by
    rintro F ⟨d, h1⟩
    have e1 := (ha.contAt hs).preimage_mem_nhds (Icc_mem_nhds (sub_lt_self (σ s) h1.pos)
      (lt_add_of_pos_right (σ s) h1.pos))
    obtain ⟨d₁, hd₁, f₁⟩ := Metric.mem_nhds_iff.1 (inter_mem e1 (Ioo_mem_nhds hs.1 hs.2))
    rw [Real.ball_eq_Ioo] at f₁
    have g : ∀ r ∈ Icc (s - d₁ / 2) (s + d₁ / 2),
        σ r ∈ Icc (σ s - d) (σ s + d) ∧ r ∈ Icc s₀ s₁ := fun r hr => by
      have := f₁ (show r ∈ Ioo (s - d₁) (s + d₁) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      exact ⟨this.1, this.2.1.le, this.2.2.le⟩
    refine ⟨d₁ / 2, half_pos hd₁, ?_, fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
    · have := h1.zero
      rwa [ha.eq s hsI] at this
    · have := h1.mono (g r hr).1 (g r' hr').1 (ha.m₁ (g r hr).2 (g r' hr').2 hrr)
      simpa only [ha.eq r (g r hr).2, ha.eq r' (g r' hr').2] using this
    · have := h1.real (σ r) (g r hr).1
      rwa [ha.eq r (g r hr).2] at this
  refine ⟨h.low, h.high, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨h2, F, h3, h4, h5⟩ := h.neg h1
    refine ⟨hN h2, F, h3, hS h4, ?_⟩
    have k1 := hb.symm.tendsto_right ht'
    rw [hb.l t htI] at k1
    refine k1.frequently (p := fun v => 0 < e.sign * (F.F (β v)).im) (h5.mp ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)] with v hv h6
    rwa [hb.symm.eq v ⟨hv.1.le, hv.2.le⟩]
  · obtain ⟨u, hu, v, hv, h2⟩ := h.zero h1
    have hu' : u ∈ Icc a₀ a₁ := ⟨(hs'.1.trans hu.1).le, hu.2⟩
    have hv' : v ∈ Icc b₀ b₁ := ⟨(ht'.1.trans hv.1).le, hv.2⟩
    have hsI' : σ s ∈ Icc a₀ a₁ := ⟨hs'.1.le, hs'.2.le⟩
    have htI' : σ' t ∈ Icc b₀ b₁ := ⟨ht'.1.le, ht'.2.le⟩
    refine ⟨τ u, ⟨?_, (ha.a₂ hu').2⟩, τ' v, ⟨?_, (hb.a₂ hv').2⟩, ?_⟩
    · have := ha.m₂ hsI' hu' hu.1
      rwa [ha.l s hsI] at this
    · have := hb.m₂ htI' hv' hv.1
      rwa [hb.l t htI] at this
    · have k1 := (ha.symm.follow hsI'.1 hu.1.le hu'.2).symm hu.1.le
      have k2 := hb.symm.follow htI'.1 hv.1.le hv'.2
      rw [ha.l s hsI] at k1
      rw [hb.l t htI] at k2
      exact (k1.trans h2).trans k2
  · obtain ⟨h2, F, h3, h4, h5⟩ := h.pos h1
    refine ⟨hN h2, F, h3, hS h4, ?_⟩
    filter_upwards [(hb.contAt ht).tendsto.eventually h5, Ioo_mem_nhds ht.1 ht.2] with v hv hv'
    rwa [hb.eq v ⟨hv'.1.le, hv'.2.le⟩] at hv

/-- **An arc inside another arc with the same start is an initial piece.** -/
theorem follow_of_image (hsu : s < u) (hα : ContinuousOn α (Icc s u)) (hαi : InjOn α (Icc s u))
    (hβ : ContinuousOn β (Icc t v)) (hβi : InjOn β (Icc t v)) (h0 : α s = β t)
    (hsub : ∀ r ∈ Icc s u, α r ∈ β '' Icc t v) :
    ∃ v' ∈ Ioc t v, Follow α β s u t v' := by
  obtain ⟨r₀, hr₀, -⟩ := hsub s ⟨le_rfl, hsu.le⟩
  have htv : t ≤ v := hr₀.1.trans hr₀.2
  let σ : ℝ → ℝ := fun r => Function.invFunOn β (Icc t v) (α r)
  have h1 : ∀ r ∈ Icc s u, σ r ∈ Icc t v ∧ β (σ r) = α r := fun r hr =>
    ⟨Function.invFunOn_mem (hsub r hr), Function.invFunOn_eq (hsub r hr)⟩
  have h2 : σ s = t := hβi (h1 s ⟨le_rfl, hsu.le⟩).1 ⟨le_rfl, htv⟩
    ((h1 s ⟨le_rfl, hsu.le⟩).2.trans h0)
  have hinj : InjOn σ (Icc s u) := fun r hr r' hr' h => hαi hr hr' (by
    rw [← (h1 r hr).2, ← (h1 r' hr').2, h])
  have hcont : ContinuousOn σ (Icc s u) := by
    exact (N29_5Fin.continuousOn_invFunOn isCompact_Icc hβ hβi).comp hα hsub
  have hmono : StrictMonoOn σ (Icc s u) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' hsu.le hinj with h | h
    · exact h
    · exfalso
      have h3 := h ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu
      rw [h2] at h3
      exact absurd (h1 u ⟨hsu.le, le_rfl⟩).1.1 (not_le.2 h3)
  have h4 := hmono ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu
  rw [h2] at h4
  exact ⟨σ u, ⟨h4, (h1 u ⟨hsu.le, le_rfl⟩).1.2⟩, σ, hcont, hmono, h2, rfl, fun r hr => (h1 r hr).2⟩

end IGBlueprint.Lib.N27_3Fin
