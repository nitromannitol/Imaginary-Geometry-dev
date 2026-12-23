import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Pockets

/-!
# Node 62.6: two curves which run along each other

`Lk γ δ s₀ t₀ s₁ t₁`: from the time `s₀` to the time `s₁` the path `γ` has the same trace, with the same ends, as the path `δ` from `t₀` to `t₁`.
For injective paths this is agreement up to a change of time (`Lk.sigma`). The lemmas are the calculus which is used to extend an agreement step by
step: `trans`, `cut`, `closed` (agreement up to every earlier time), `squeeze` (agreement from every later time), `follow` (real induction), and the
translations from and to equalities of parts of curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

theorem cont_invFunOn {Z : ℝ → Sph} {K : Set ℝ} (hK : IsCompact K) (hc : ContinuousOn Z K) (hi : InjOn Z K) :
    ContinuousOn (Function.invFunOn Z K) (Z '' K) := by
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨Z '' (S ∩ K), ((hK.inter_left hS).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  have e : ∀ {x}, x ∈ K → Function.invFunOn Z K (Z x) = x := fun hx =>
    hi (Function.invFunOn_mem ⟨_, hx, rfl⟩) hx (Function.invFunOn_eq ⟨_, hx, rfl⟩)
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    exact ⟨⟨x, ⟨by rwa [mem_preimage, e hx] at h1, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨h1, hx⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, e hx], h2⟩

/-- `γ` from `s₀` to `s₁` runs along `δ` from `t₀` to `t₁`. -/
structure Lk (γ δ : ℝ → Sph) (s₀ t₀ s₁ t₁ : ℝ) : Prop where
  les : s₀ ≤ s₁
  let_ : t₀ ≤ t₁
  bot : γ s₀ = δ t₀
  top : γ s₁ = δ t₁
  image : γ '' Icc s₀ s₁ = δ '' Icc t₀ t₁

namespace Lk

variable {γ δ : ℝ → Sph} {s₀ t₀ s₁ t₁ s₂ t₂ : ℝ}

theorem symm (h : Lk γ δ s₀ t₀ s₁ t₁) : Lk δ γ t₀ s₀ t₁ s₁ := ⟨h.let_, h.les, h.bot.symm, h.top.symm, h.image.symm⟩

theorem refl (e : γ s₀ = δ t₀) : Lk γ δ s₀ t₀ s₀ t₀ := ⟨le_rfl, le_rfl, e, e, by simp [e]⟩

theorem trans (h : Lk γ δ s₀ t₀ s₁ t₁) (h' : Lk γ δ s₁ t₁ s₂ t₂) : Lk γ δ s₀ t₀ s₂ t₂ :=
  ⟨h.les.trans h'.les, h.let_.trans h'.let_, h.bot, h'.top, by
    rw [← Icc_union_Icc_eq_Icc h.les h'.les, ← Icc_union_Icc_eq_Icc h.let_ h'.let_, image_union, image_union, h.image, h'.image]⟩

/-- **The change of time.** -/
theorem sigma (h : Lk γ δ s₀ t₀ s₁ t₁) (hγ : ContinuousOn γ (Icc s₀ s₁)) (iγ : InjOn γ (Icc s₀ s₁)) (hδ : ContinuousOn δ (Icc t₀ t₁))
    (iδ : InjOn δ (Icc t₀ t₁)) : ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc s₀ s₁) ∧ StrictMonoOn σ (Icc s₀ s₁) ∧ σ s₀ = t₀ ∧ σ s₁ = t₁ ∧
      ∀ s ∈ Icc s₀ s₁, σ s ∈ Icc t₀ t₁ ∧ δ (σ s) = γ s := by
  have hex : ∀ s ∈ Icc s₀ s₁, ∃ t ∈ Icc t₀ t₁, δ t = γ s := fun s hs => by
    have h1 : γ s ∈ δ '' Icc t₀ t₁ := h.image ▸ mem_image_of_mem _ hs
    exact h1
  choose! σ h1 h2 using hex
  have hc : ContinuousOn σ (Icc s₀ s₁) := by
    have e : EqOn σ (Function.invFunOn δ (Icc t₀ t₁) ∘ γ) (Icc s₀ s₁) := fun s hs =>
      iδ (h1 s hs) (Function.invFunOn_mem ⟨_, h1 s hs, h2 s hs⟩) ((h2 s hs).trans (Function.invFunOn_eq ⟨_, h1 s hs, h2 s hs⟩).symm)
    refine ContinuousOn.congr ?_ e
    refine ContinuousOn.comp (t := δ '' Icc t₀ t₁) ?_ hγ fun s hs => ⟨_, h1 s hs, h2 s hs⟩
    exact cont_invFunOn isCompact_Icc hδ iδ
  have hi : InjOn σ (Icc s₀ s₁) := fun x hx y hy hxy => iγ hx hy (by rw [← h2 x hx, ← h2 y hy, hxy])
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, h.les⟩
  have hs1 : s₁ ∈ Icc s₀ s₁ := ⟨h.les, le_rfl⟩
  have e0 : σ s₀ = t₀ := iδ (h1 _ hs0) ⟨le_rfl, h.let_⟩ ((h2 _ hs0).trans h.bot)
  have e1 : σ s₁ = t₁ := iδ (h1 _ hs1) ⟨h.let_, le_rfl⟩ ((h2 _ hs1).trans h.top)
  exact ⟨σ, hc, ContinuousOn.strictMonoOn_of_injOn_Icc h.les (by rw [e0, e1]; exact h.let_) hc hi, e0, e1, fun s hs => ⟨h1 s hs, h2 s hs⟩⟩

/-- **An agreement may be cut at every time.** -/
theorem cut (h : Lk γ δ s₀ t₀ s₁ t₁) (hγ : ContinuousOn γ (Icc s₀ s₁)) (iγ : InjOn γ (Icc s₀ s₁)) (hδ : ContinuousOn δ (Icc t₀ t₁))
    (iδ : InjOn δ (Icc t₀ t₁)) {s : ℝ} (hs : s ∈ Icc s₀ s₁) : ∃ t ∈ Icc t₀ t₁, Lk γ δ s₀ t₀ s t ∧ Lk γ δ s t s₁ t₁ := by
  obtain ⟨σ, hc, hm, e0, e1, h2⟩ := h.sigma hγ iγ hδ iδ
  have key : ∀ a b, a ∈ Icc s₀ s₁ → b ∈ Icc s₀ s₁ → a ≤ b → Lk γ δ a (σ a) b (σ b) := fun a b ha hb hab => by
    have hsub : Icc a b ⊆ Icc s₀ s₁ := Icc_subset_Icc ha.1 hb.2
    have him : σ '' Icc a b = Icc (σ a) (σ b) := by
      refine Subset.antisymm ?_ (intermediate_value_Icc hab (hc.mono hsub))
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hm.monotoneOn ha (hsub hu) hu.1, hm.monotoneOn (hsub hu) hb hu.2⟩
    refine ⟨hab, hm.monotoneOn ha hb hab, (h2 a ha).2.symm, (h2 b hb).2.symm, ?_⟩
    rw [← him, image_image]
    exact image_congr fun u hu => (h2 u (hsub hu)).2.symm
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, h.les⟩
  have hs1 : s₁ ∈ Icc s₀ s₁ := ⟨h.les, le_rfl⟩
  exact ⟨σ s, (h2 s hs).1, e0 ▸ key s₀ s hs0 hs hs.1, e1 ▸ key s s₁ hs hs1 hs.2⟩

theorem top_unique {t₁' : ℝ} (h : Lk γ δ s₀ t₀ s₁ t₁) (h' : Lk γ δ s₀ t₀ s₁ t₁') {b : ℝ} (hb : t₁ ≤ b) (hb' : t₁' ≤ b)
    (iδ : InjOn δ (Icc t₀ b)) : t₁ = t₁' :=
  iδ ⟨h.let_, hb⟩ ⟨h'.let_, hb'⟩ (h.top.symm.trans h'.top)

end Lk

variable {γ δ : ℝ → Sph} {s₀ t₀ s₁ t₁ : ℝ}

/-- **Agreement up to every earlier time is agreement.** -/
theorem Lk.closed' (hγ : ContinuousOn γ (Icc s₀ s₁)) (iγ : InjOn γ (Icc s₀ s₁)) (hδ : ContinuousOn δ (Icc t₀ 1)) (iδ : InjOn δ (Ico t₀ 1))
    (h01 : s₀ < s₁) (h : ∀ s ∈ Ioo s₀ s₁, ∃ t < 1, Lk γ δ s₀ t₀ s t) : ∃ t ≤ 1, Lk γ δ s₀ t₀ s₁ t := by
  choose! τ h1 h2 using h
  have sub : ∀ {s}, s ∈ Ioo s₀ s₁ → Icc s₀ s ⊆ Icc s₀ s₁ := fun hs => Icc_subset_Icc le_rfl hs.2.le
  have hsub : ∀ {s}, s ∈ Ioo s₀ s₁ → Icc t₀ (τ s) ⊆ Icc t₀ 1 := fun hs => Icc_subset_Icc le_rfl (h1 _ hs).le
  have hsub' : ∀ {s}, s ∈ Ioo s₀ s₁ → Icc t₀ (τ s) ⊆ Ico t₀ 1 := fun hs => Icc_subset_Ico_right (h1 _ hs)
  have hm : ∀ a ∈ Ioo s₀ s₁, ∀ b ∈ Ioo s₀ s₁, a ≤ b → Lk γ δ a (τ a) b (τ b) := fun a ha b hb hab => by
    obtain ⟨t, ht, k1, k2⟩ := (h2 b hb).cut (hγ.mono (sub hb)) (iγ.mono (sub hb)) (hδ.mono (hsub hb)) (iδ.mono (hsub' hb)) ⟨ha.1.le, hab⟩
    have e : t = τ a := k1.top_unique (h2 a ha) (b := max t (τ a)) (le_max_left _ _) (le_max_right _ _)
      (iδ.mono (Icc_subset_Ico_right (max_lt (lt_of_le_of_lt ht.2 (h1 b hb)) (h1 a ha))))
    rw [← e]; exact k2
  -- the limit of the times
  set T := sSup (τ '' Ioo s₀ s₁) with hT
  have hne : (τ '' Ioo s₀ s₁).Nonempty := (nonempty_Ioo.2 h01).image _
  have hbd : BddAbove (τ '' Ioo s₀ s₁) := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (h1 s hs).le⟩
  have hle : ∀ s ∈ Ioo s₀ s₁, τ s ≤ T := fun s hs => le_csSup hbd ⟨s, hs, rfl⟩
  have hT1 : T ≤ 1 := csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (h1 s hs).le)
  obtain ⟨m, hmm⟩ := nonempty_Ioo.2 h01
  have hT0 : t₀ ≤ T := (h2 m hmm).let_.trans (hle m hmm)
  have mon : MonotoneOn τ (Ioo s₀ s₁) := fun a ha b hb hab => (hm a ha b hb hab).let_
  have lim : Tendsto τ (𝓝[<] s₁) (𝓝 T) := by
    have := mon.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 h01) hbd
    exact this
  have ev : ∀ᶠ s in 𝓝[<] s₁, s ∈ Ioo s₀ s₁ := Ioo_mem_nhdsLT h01
  have top : γ s₁ = δ T := by
    have a1 : Tendsto (fun s => γ s) (𝓝[<] s₁) (𝓝 (γ s₁)) :=
      ((hγ s₁ ⟨h01.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem (by
        filter_upwards [ev] with s hs using ⟨hs.1.le, hs.2.le⟩)))
    have a2 : Tendsto (fun s => δ (τ s)) (𝓝[<] s₁) (𝓝 (δ T)) :=
      (hδ T ⟨hT0, hT1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim, by
        filter_upwards [ev] with s hs using ⟨(h2 s hs).let_, (h1 s hs).le⟩⟩)
    refine tendsto_nhds_unique a1 (a2.congr' ?_)
    filter_upwards [ev] with s hs using (h2 s hs).top.symm
  refine ⟨T, hT1, h01.le, hT0, (h2 m hmm).bot, top, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with rfl | hs2
    · exact ⟨T, ⟨hT0, le_rfl⟩, top.symm⟩
    · have hs' : max s m ∈ Ioo s₀ s₁ := ⟨lt_max_of_lt_right hmm.1, max_lt hs2 hmm.2⟩
      have : γ s ∈ γ '' Icc s₀ (max s m) := ⟨s, ⟨hs.1, le_max_left _ _⟩, rfl⟩
      rw [(h2 _ hs').image] at this
      obtain ⟨t, ht, e⟩ := this
      exact ⟨t, ⟨ht.1, ht.2.trans (hle _ hs')⟩, e⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | ht2
    · exact ⟨s₁, ⟨h01.le, le_rfl⟩, top⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, h3⟩ := exists_lt_of_lt_csSup hne ht2
      have : δ t ∈ δ '' Icc t₀ (τ s) := ⟨t, ⟨ht.1, h3.le⟩, rfl⟩
      rw [← (h2 s hs).image] at this
      obtain ⟨u, hu, e⟩ := this
      exact ⟨u, ⟨hu.1, hu.2.trans hs.2.le⟩, e⟩

/-- Agreement up to every earlier time is agreement, unless `δ` ends at the time `1` in this point. -/
theorem Lk.closed (hγ : ContinuousOn γ (Icc s₀ s₁)) (iγ : InjOn γ (Icc s₀ s₁)) (hδ : ContinuousOn δ (Icc t₀ 1)) (iδ : InjOn δ (Ico t₀ 1))
    (h01 : s₀ < s₁) (h : ∀ s ∈ Ioo s₀ s₁, ∃ t < 1, Lk γ δ s₀ t₀ s t) (he : δ 1 ≠ γ s₁) : ∃ t < 1, Lk γ δ s₀ t₀ s₁ t := by
  obtain ⟨T, hT, h1⟩ := Lk.closed' hγ iγ hδ iδ h01 h
  exact ⟨T, lt_of_le_of_ne hT fun e => he (by rw [h1.top, e]), h1⟩

/-- **Agreement from every later time is agreement.** -/
theorem Lk.squeeze (e : γ s₀ = δ t₀) (h0 : s₀ < s₁) (h0' : t₀ < t₁)
    (h : ∀ ε > 0, ∃ s ∈ Icc s₀ (s₀ + ε), ∃ t ∈ Icc t₀ (t₀ + ε), Lk γ δ s t s₁ t₁) : Lk γ δ s₀ t₀ s₁ t₁ := by
  obtain ⟨_, -, _, -, h1⟩ := h 1 one_pos
  refine ⟨h0.le, h0'.le, e, h1.top, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs1
    · exact ⟨t₀, ⟨le_rfl, h0'.le⟩, e.symm⟩
    · obtain ⟨s', hs', t', ht', h2⟩ := h (s - s₀) (by linarith)
      have : γ s ∈ γ '' Icc s' s₁ := ⟨s, ⟨by linarith [hs'.2], hs.2⟩, rfl⟩
      rw [h2.image] at this
      obtain ⟨t, ht, e'⟩ := this
      exact ⟨t, ⟨ht'.1.trans ht.1, ht.2⟩, e'⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht1
    · exact ⟨s₀, ⟨le_rfl, h0.le⟩, e⟩
    · obtain ⟨s', hs', t', ht', h2⟩ := h (t - t₀) (by linarith)
      have : δ t ∈ δ '' Icc t' t₁ := ⟨t, ⟨by linarith [ht'.2], ht.2⟩, rfl⟩
      rw [← h2.image] at this
      obtain ⟨s, hs, e'⟩ := this
      exact ⟨s, ⟨hs'.1.trans hs.1, hs.2⟩, e'⟩

/-- **Real induction.** An agreement which starts, and which can always be continued, holds as long as `γ` runs. -/
theorem Lk.follow {S : ℝ} (hS : 0 < S) (hγ : ContinuousOn γ (Icc 0 S)) (iγ : InjOn γ (Icc 0 S)) (hδ : ContinuousOn δ (Icc 0 1))
    (iδ : InjOn δ (Ico 0 1)) (he : ∀ s ∈ Ioc 0 S, δ 1 ≠ γ s) (start : ∃ s > 0, ∃ t < 1, Lk γ δ 0 0 s t)
    (step : ∀ s ∈ Ioo 0 S, ∀ t < 1, Lk γ δ 0 0 s t → ∃ s' > s, ∃ t' < 1, Lk γ δ s t s' t') : ∃ t < 1, Lk γ δ 0 0 S t := by
  let G : Set ℝ := {s | s ∈ Ioc 0 S ∧ ∃ t < 1, Lk γ δ 0 0 s t}
  -- an agreement on a longer interval gives one on `Icc 0 S` or on a shorter interval
  have low : ∀ {s s' t'}, 0 < s → s ≤ s' → s' ≤ S → t' < 1 → Lk γ δ 0 0 s' t' → ∃ t < 1, Lk γ δ 0 0 s t := fun h0 h1 h2 h3 h4 => by
    obtain ⟨t, ht, k1, -⟩ := h4.cut (hγ.mono (Icc_subset_Icc le_rfl h2)) (iγ.mono (Icc_subset_Icc le_rfl h2))
      (hδ.mono (Icc_subset_Icc le_rfl h3.le)) (iδ.mono (Icc_subset_Ico_right h3)) ⟨h0.le, h1⟩
    exact ⟨t, lt_of_le_of_lt ht.2 h3, k1⟩
  -- a cut which does not need `s' ≤ S`
  have low' : ∀ {s s' t t'}, s < S → s < s' → t' < 1 → 0 ≤ s → Lk γ δ 0 0 s t → Lk γ δ s t s' t' → ∃ r ∈ Ioc s S, ∃ q < 1, Lk γ δ 0 0 r q := by
    intro s s' t t' h1 h2 h3 h0 h4 h5
    by_cases h6 : s' ≤ S
    · exact ⟨s', ⟨h2, h6⟩, t', h3, h4.trans h5⟩
    · push Not at h6
      -- the image of `δ` contains the image of `γ` up to `S`
      have h7 : ∀ u ∈ Icc s S, ∃ q ∈ Icc t t', δ q = γ u := fun u hu => by
        have : γ u ∈ γ '' Icc s s' := ⟨u, ⟨hu.1, hu.2.trans h6.le⟩, rfl⟩
        rw [h5.image] at this; exact this
      have ht0 : 0 ≤ t := h4.let_
      have cδ : ContinuousOn δ (Icc t t') := hδ.mono (Icc_subset_Icc ht0 h3.le)
      have iδ' : InjOn δ (Icc t t') := iδ.mono fun x (hx : x ∈ Icc t t') => (⟨ht0.trans hx.1, lt_of_le_of_lt hx.2 h3⟩ : x ∈ Ico 0 1)
      choose! σ k1 k2 using h7
      have hσc : ContinuousOn σ (Icc s S) := by
        have e : EqOn σ (Function.invFunOn δ (Icc t t') ∘ γ) (Icc s S) := fun u hu =>
          iδ' (k1 u hu) (Function.invFunOn_mem ⟨_, k1 u hu, k2 u hu⟩) ((k2 u hu).trans (Function.invFunOn_eq ⟨_, k1 u hu, k2 u hu⟩).symm)
        refine ContinuousOn.congr ?_ e
        exact ContinuousOn.comp (t := δ '' Icc t t') (cont_invFunOn isCompact_Icc cδ iδ') (hγ.mono (Icc_subset_Icc h0 le_rfl)) fun u hu => ⟨_, k1 u hu, k2 u hu⟩
      have hσi : InjOn σ (Icc s S) := fun x hx y hy hxy => iγ ⟨h0.trans hx.1, hx.2⟩ ⟨h0.trans hy.1, hy.2⟩ (by rw [← k2 x hx, ← k2 y hy, hxy])
      have ms : s ∈ Icc s S := ⟨le_rfl, h1.le⟩
      have mS : S ∈ Icc s S := ⟨h1.le, le_rfl⟩
      have e0 : σ s = t := iδ' (k1 _ ms) ⟨le_rfl, h5.let_⟩ ((k2 _ ms).trans h5.bot)
      have hle : σ s ≤ σ S := by rw [e0]; exact (k1 S mS).1
      have hmo := ContinuousOn.strictMonoOn_of_injOn_Icc h1.le hle hσc hσi
      have him : σ '' Icc s S = Icc (σ s) (σ S) := by
        refine Subset.antisymm ?_ (intermediate_value_Icc h1.le hσc)
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hmo.monotoneOn ms hu hu.1, hmo.monotoneOn hu mS hu.2⟩
      refine ⟨S, ⟨h1, le_rfl⟩, σ S, lt_of_le_of_lt (k1 S mS).2 h3, h4.trans ⟨h1.le, e0 ▸ hle, h5.bot, (k2 S mS).symm, ?_⟩⟩
      rw [show Icc t (σ S) = σ '' Icc s S by rw [him, e0], image_image]
      exact image_congr fun u hu => (k2 u hu).symm
  have hne : G.Nonempty := by
    obtain ⟨s, hs, t, ht, h1⟩ := start
    obtain ⟨r, hr, q, hq, h2⟩ := low' (t := 0) hS hs ht le_rfl (Lk.refl h1.bot) h1
    exact ⟨r, hr, q, hq, h2⟩
  have hbd : BddAbove G := ⟨S, fun s hs => hs.1.2⟩
  set m := sSup G with hm
  have hmS : m ≤ S := csSup_le hne fun s hs => hs.1.2
  have hm0 : 0 < m := by
    obtain ⟨s, hs⟩ := hne
    exact lt_of_lt_of_le hs.1.1 (le_csSup hbd hs)
  have hmG : ∃ t < 1, Lk γ δ 0 0 m t := by
    refine Lk.closed (hγ.mono (Icc_subset_Icc le_rfl hmS)) (iγ.mono (Icc_subset_Icc le_rfl hmS)) hδ iδ hm0 (fun s hs => ?_) (he m ⟨hm0, hmS⟩)
    obtain ⟨s', hs', h1⟩ := exists_lt_of_lt_csSup hne hs.2
    obtain ⟨t', ht', h2⟩ := hs'.2
    exact low hs.1 h1.le hs'.1.2 ht' h2
  rcases hmS.eq_or_lt with h | h
  · rwa [h] at hmG
  · obtain ⟨t, ht, h1⟩ := hmG
    obtain ⟨s', hs', t', ht', h2⟩ := step m ⟨hm0, h⟩ t ht h1
    obtain ⟨r, hr, h3⟩ := low' h hs' ht' hm0.le h1 h2
    exact absurd (le_csSup hbd ⟨⟨hm0.trans hr.1, hr.2⟩, h3⟩) (not_le.2 hr.1)

/-! ### Curves -/

/-- The first parts of a part. -/
theorem part_run (c : Curve) (a b : ℝ) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ u ∈ Icc a b, (c.part a b).run t = c.run u ∧ (c.part a b).run '' Icc 0 t = c.run '' Icc a u := by
  have hG : ContinuousOn (fun s => c.run (a + (b-a)*s)) (Icc 0 1) := ((run_c c).comp (by fun_prop)).continuousOn
  obtain ⟨κ, K⟩ := N62_7Fin.exists_clocked hG
  obtain ⟨t', ht', rfl⟩ := K.surj ht
  have hb : 0 ≤ b - a := sub_nonneg.2 hab
  have him : ∀ x ∈ Icc (0:ℝ) 1, (fun s => a + (b-a)*s) '' Icc 0 x = Icc a (a + (b-a)*x) := fun x hx => by
    rcases hb.eq_or_lt with h | h
    · rw [← h]
      ext y; constructor
      · rintro ⟨s, -, rfl⟩; simp
      · intro hy
        have : y = a := by simpa using hy
        exact ⟨0, ⟨le_rfl, hx.1⟩, by simp [this]⟩
    · ext y; constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by nlinarith [mul_nonneg hb hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 hb]⟩
      · intro hy
        refine ⟨(y-a)/(b-a), ⟨div_nonneg (by linarith [hy.1]) hb, ?_⟩, by field_simp; ring⟩
        rw [div_le_iff₀ h]; linarith [hy.2, mul_comm (b-a) x]
  refine ⟨a + (b-a)*t', ⟨by nlinarith [mul_nonneg hb ht'.1], by nlinarith [mul_le_mul_of_nonneg_left ht'.2 hb]⟩, K.run t' ht', ?_⟩
  rw [← him t' ht', image_image]
  ext p; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := K.surj ⟨hy.1, hy.2.trans ht.2⟩
    rcases le_total u t' with h | h
    · exact ⟨u, ⟨hu.1, h⟩, (K.run u hu).symm⟩
    · have h1 : κ u = κ t' := le_antisymm hy.2 (K.mono ht' hu h)
      exact ⟨t', ⟨ht'.1, le_rfl⟩, by rw [h1]; exact (K.run t' ht').symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans ht'.2⟩
    exact ⟨κ u, ⟨(K.maps hu1).1, K.mono hu1 ht' hu.2⟩, K.run u hu1⟩

variable {c V : Curve} {ψ : SphereMap}

/-- Equal parts run along each other. -/
theorem lk_of_part (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ 1) (h0' : 0 ≤ t₀) (h1' : t₀ ≤ t₁) (h2' : t₁ ≤ 1)
    (hψ : ContinuousOn ψ (c.run '' Icc s₀ s₁)) (h : (c.part s₀ s₁).map ψ = V.part t₀ t₁) : Lk (ψ ∘ c.run) V.run s₀ t₀ s₁ t₁ := by
  have ht : (c.part s₀ s₁).trace = c.run '' Icc s₀ s₁ := N15_1.trace_part c h0 h1 h2
  have hψ' : ContinuousOn ψ (c.part s₀ s₁).trace := ht ▸ hψ
  refine ⟨h1, h1', ?_, ?_, ?_⟩
  · have := congrArg Curve.start h
    rwa [start_map' hψ', N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at this
  · have := congrArg Curve.finish h
    rwa [finish_map' hψ', N47_3Fin.run_part_one, N47_3Fin.run_part_one] at this
  · have := congrArg Curve.trace h
    rwa [trace_map' hψ', ht, N15_1.trace_part V h0' h1' h2', ← image_comp] at this

/-- Curves which run along each other have equal parts. -/
theorem part_of_lk (h : Lk (ψ ∘ c.run) V.run s₀ t₀ s₁ t₁) (h0 : 0 ≤ s₀) (h1 : s₀ < s₁) (h2 : s₁ ≤ 1) (h0' : 0 ≤ t₀) (h1' : t₀ < t₁) (h2' : t₁ ≤ 1)
    (hψ : ContinuousOn ψ (c.run '' Icc s₀ s₁)) (hi : InjOn (ψ ∘ c.run) (Icc s₀ s₁)) (hV : V.Simple) :
    (c.part s₀ s₁).map ψ = V.part t₀ t₁ := by
  have ht : (c.part s₀ s₁).trace = c.run '' Icc s₀ s₁ := N15_1.trace_part c h0 h1.le h2
  have hψ' : ContinuousOn ψ (c.part s₀ s₁).trace := ht ▸ hψ
  have hG : ContinuousOn (fun s => c.run (s₀ + (s₁-s₀)*s)) (Icc 0 1) := ((run_c c).comp (by fun_prop)).continuousOn
  have hsub : ∀ s ∈ Icc (0:ℝ) 1, s₀ + (s₁-s₀)*s ∈ Icc s₀ s₁ := fun s hs =>
    ⟨by nlinarith [mul_nonneg (sub_pos.2 h1).le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_pos.2 h1).le]⟩
  have hs : ((c.part s₀ s₁).map ψ).Simple := by
    have hc : ContinuousOn (ψ ∘ fun s => c.run (s₀ + (s₁-s₀)*s)) (Icc 0 1) :=
      hψ.comp hG fun s hs => ⟨_, hsub s hs, rfl⟩
    have e : (c.part s₀ s₁).map ψ = Curve.ofFun (ψ ∘ fun s => c.run (s₀ + (s₁-s₀)*s)) := N62_7Fin.map_ofFun hG hc
    obtain ⟨κ, K⟩ := N62_7Fin.exists_clocked hc
    rw [e]
    refine K.simple fun x hx y hy hxy => ?_
    have := hi (hsub x hx) (hsub y hy) hxy
    have h3 : s₁ - s₀ ≠ 0 := (sub_pos.2 h1).ne'
    exact mul_left_cancel₀ h3 (by linarith)
  refine (N62_4.ordered_subarc_of_trace hV hs ?_ h0' h1' h2' ?_ ?_).symm
  · rw [trace_map' hψ', ht, ← image_comp, h.image]
    exact image_mono (Icc_subset_Icc h0' h2')
  · rw [start_map' hψ', N47_3Fin.run_part_zero]; exact h.bot.symm
  · rw [finish_map' hψ', N47_3Fin.run_part_one]; exact h.top.symm

/-- Comparable tails: one of the two curves runs along the other to its end. -/
theorem lk_of_comparable {A B : Curve} {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : (A.part s 1).comparable (B.part t 1)) :
    (∃ t' ∈ Icc t 1, Lk A.run B.run s t 1 t') ∨ ∃ s' ∈ Icc s 1, Lk A.run B.run s t s' 1 := by
  have key : ∀ {A B : Curve} {s t : ℝ}, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → (A.part s 1).Prefix (B.part t 1) → ∃ t' ∈ Icc t 1, Lk A.run B.run s t 1 t' := by
    intro A B s t hs ht ⟨r, hr, h⟩
    obtain ⟨u, hu, h1, h2⟩ := part_run B t 1 ht.2 hr
    refine ⟨u, hu, hs.2, hu.1, ?_, ?_, ?_⟩
    · have := congrArg Curve.start h
      rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at this
      rw [← this]
      exact N47_3Fin.run_part_zero B t 1
    · have := congrArg Curve.finish h
      rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at this
      rw [← this, h1]
    · have := congrArg Curve.trace h
      rw [N15_1.trace_part _ le_rfl hr.1 hr.2, h2, N15_1.trace_part A hs.1 hs.2 le_rfl] at this
      exact this.symm
  rcases h with h | h
  · exact Or.inl (key hs ht h)
  · obtain ⟨s', hs', h1⟩ := key ht hs h
    exact Or.inr ⟨s', hs', h1.symm⟩

end IGBlueprint.Lib.N62_6Fin
