import IGBlueprint.Lib.N62_6FinLnk

/-!
# Node 62.6: two curves at a landing which both of them leave

`merge`: the curve `c` (in the coordinates `ψ`) is at the time `s` where `V` is at the time `t`. Suppose that there are pairs `X`, `L` of curves such
that `L` runs along `X` near this point, that right after `s` the curve `c` meets `X`, and that right after `t` the curve `V` meets `L`, each time close
to the point, and that curves which have met stay together. Then `V` runs along `c` for a while.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

/-- One of the two curves runs along the other to its end, from the times `s` and `r` on. -/
def Tails (A B : Curve) (s r : ℝ) : Prop :=
  (∃ t' ∈ Icc r 1, Lk A.run B.run s r 1 t') ∨ ∃ s' ∈ Icc s 1, Lk A.run B.run s r s' 1

/-- Right after the time `s`, before `s + ε`, the curve `A` meets `B`; before that `B` stays in `U`, and after that they stay together. -/
def Caught (A B : Curve) (s ε : ℝ) (U : Set Sph) : Prop :=
  ∃ s₁ ∈ Ioo s (s + ε), s₁ < 1 ∧ ∃ r₁ ∈ Ico (0 : ℝ) 1, B.run '' Icc 0 r₁ ⊆ U ∧ Tails A B s₁ r₁

/-- As long as `X` stays in `Z`, the curve `L` runs along it in the coordinates `ψ`. -/
def Keeps (ψ : SphereMap) (Z : Set Sph) (X L : Curve) : Prop :=
  ∀ r ∈ Ico (0 : ℝ) 1, X.run '' Icc 0 r ⊆ Z → ∃ q < 1, Lk (ψ ∘ X.run) L.run 0 0 r q

theorem Tails.bot {A B : Curve} {s r : ℝ} (h : Tails A B s r) : A.run s = B.run r := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h.bot

theorem Tails.symm {A B : Curve} {s r : ℝ} (h : Tails A B s r) : Tails B A r s := by
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · exact Or.inr ⟨t, ht, h.symm⟩
  · exact Or.inl ⟨t, ht, h.symm⟩

/-- Together up to the time `e` of `A`, if `B` does not end before. -/
theorem Tails.upto {A B : Curve} {s r e : ℝ} (h : Tails A B s r) (hA : A.Simple) (hB : B.Simple) (h0 : 0 ≤ s) (h0' : 0 ≤ r) (he : e ∈ Icc s 1)
    (hn : ∀ x ∈ Ico s e, B.run 1 ≠ A.run x) : ∃ q ∈ Icc r 1, Lk A.run B.run s r e q := by
  have cA : ∀ {K : Set ℝ}, ContinuousOn A.run K := (run_c A).continuousOn
  have cB : ∀ {K : Set ℝ}, ContinuousOn B.run K := (run_c B).continuousOn
  have iA : InjOn A.run (Icc 0 1) := hA
  have iB : InjOn B.run (Icc 0 1) := hB
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · obtain ⟨q, hq, h1, -⟩ := h.cut cA (iA.mono (Icc_subset_Icc h0 le_rfl)) cB
      (iB.mono (Icc_subset_Icc h0' ht.2)) he
    exact ⟨q, ⟨hq.1, hq.2.trans ht.2⟩, h1⟩
  · rcases le_or_gt e t with het | het
    · obtain ⟨q, hq, h1, -⟩ := h.cut cA (iA.mono (Icc_subset_Icc h0 ht.2)) cB
        (iB.mono (Icc_subset_Icc h0' le_rfl)) ⟨he.1, het⟩
      exact ⟨q, hq, h1⟩
    · exact absurd h.top.symm (hn t ⟨ht.1, het⟩)

theorem Lk.comp {ψ : SphereMap} {c X L : ℝ → Sph} {s₀ r₀ q₀ s₁ r₁ q₁ : ℝ} (h : Lk c X s₀ r₀ s₁ r₁) (h' : Lk (ψ ∘ X) L r₀ q₀ r₁ q₁) :
    Lk (ψ ∘ c) L s₀ q₀ s₁ q₁ := by
  refine ⟨h.les, h'.let_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, h.bot]; exact h'.bot
  · rw [Function.comp_apply, h.top]; exact h'.top
  · rw [image_comp, h.image, ← image_comp]; exact h'.image

theorem Lk.trans' {c V L : ℝ → Sph} {s₀ t₀ q₀ s₁ t₁ q₁ : ℝ} (h : Lk c L s₀ q₀ s₁ q₁) (h' : Lk V L t₀ q₀ t₁ q₁) : Lk c V s₀ t₀ s₁ t₁ :=
  ⟨h.les, h'.les, h.bot.trans h'.bot.symm, h.top.trans h'.top.symm, h.image.trans h'.image.symm⟩

variable {ψ : SphereMap} {c V : Curve} {s t : ℝ} {Z : Set Sph}

/-- **Two curves at a landing which both of them leave.** -/
theorem merge (hc : c.Simple) (hV : V.Simple) (hcp : ∀ r ∈ Ico (0 : ℝ) 1, c.run r ≠ pole) (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hin : ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ closure half) (hst : ψ (c.run s) = V.run t) (hZ : Z ∈ 𝓝[closure half] (c.run s)) (hψ : ContinuousOn ψ Z) (iψ : InjOn ψ Z)
    (hV1 : V.run 1 ∉ ψ '' Z)
    (h : ∀ ε > 0, ∀ U ∈ 𝓝[closure half] (c.run s), ∀ U' ∈ 𝓝 (V.run t), ∃ X L : Curve, X.Simple ∧ L.Simple ∧ X.run 1 = pole ∧
      Caught c X s ε U ∧ Caught V L t ε U' ∧ Keeps ψ Z X L) :
    ∃ e ∈ Ioo s 1, ∃ v < 1, Lk (ψ ∘ c.run) V.run s t e v := by
  have ic : InjOn c.run (Icc 0 1) := hc
  have iV : InjOn V.run (Icc 0 1) := hV
  have cc := run_c c
  have cV := run_c V
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hsZ : c.run s ∈ Z := mem_of_mem_nhdsWithin (hin s hs1) hZ
  -- a time `e` up to which `c` stays in `Z`
  obtain ⟨e, he, heZ⟩ : ∃ e ∈ Ioo s 1, c.run '' Icc s e ⊆ Z := by
    have h1 : Tendsto c.run (𝓝[Icc 0 1] s) (𝓝[closure half] (c.run s)) :=
      tendsto_nhdsWithin_iff.2 ⟨(cc.tendsto s).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with r hr using hin r hr⟩
    obtain ⟨O, hO, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1 hZ)
    obtain ⟨l, u, hlu, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
    obtain ⟨e, he⟩ := exists_between (lt_min hlu.2 hs.2)
    refine ⟨e, ⟨he.1, he.2.trans_le (min_le_right _ _)⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h2 ⟨h3 ⟨hlu.1.trans_le hr.1, lt_of_le_of_lt hr.2 (he.2.trans_le (min_le_left _ _))⟩, hs.1.trans hr.1,
      hr.2.trans (he.2.le.trans (min_le_right _ _))⟩
  have he1 : e ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans he.1.le, he.2.le⟩
  have memZ : ∀ {x}, x ∈ Icc s e → c.run x ∈ Z := fun hx => heZ ⟨_, hx, rfl⟩
  have Is : Icc s e ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 he.2.le
  have cψc : ContinuousOn (ψ ∘ c.run) (Icc s e) := hψ.comp cc.continuousOn fun x hx => memZ hx
  have iψc : InjOn (ψ ∘ c.run) (Icc s e) := fun x hx y hy hxy => ic (Is hx) (Is hy) (iψ (memZ hx) (memZ hy) hxy)
  -- the main step, with bounds for the two times
  have key : ∀ ε > 0, ∃ s₂ ∈ Icc s (s+ε), ∃ t₂ ∈ Icc t (t+ε), ∃ v < 1, 0 ≤ v ∧ Lk (ψ ∘ c.run) V.run s₂ t₂ e v := by
    intro ε hε
    -- the neighborhood of the landing point in the picture of `V`
    let K : Set Sph := (ψ ∘ c.run) '' Icc (min (s+ε) e) e
    have hKs : Icc (min (s+ε) e) e ⊆ Icc s e := Icc_subset_Icc (le_min (by linarith) he.1.le) le_rfl
    have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn (cψc.mono hKs)).isClosed
    have hsK : V.run t ∉ K := by
      rintro ⟨x, hx, h1⟩
      have h2 := iψc (hKs hx) ⟨le_rfl, he.1.le⟩ (h1.trans hst.symm)
      have h3 : s < min (s+ε) e := lt_min (by linarith) he.1
      exact absurd hx.1 (not_le.2 (h2 ▸ h3))
    -- the neighborhood of the landing point in the picture of `c`
    let K' : Set Sph := V.run '' Icc (min (t+ε) 1) 1
    have hK' : IsClosed K' := (isCompact_Icc.image cV).isClosed
    have htK : ψ (c.run s) ∉ K' := by
      rintro ⟨x, hx, h1⟩
      have h3 : t < min (t+ε) 1 := lt_min (by linarith) ht.2
      have h2 := iV ⟨ht.1.trans (h3.le.trans hx.1), hx.2⟩ ⟨ht.1, ht.2.le⟩ (h1.trans hst)
      exact absurd hx.1 (not_le.2 (h2 ▸ h3))
    let U : Set Sph := {p | p ∈ Z ∧ ψ p ∉ K'}
    have hU : U ∈ 𝓝[closure half] (c.run s) := by
      have h1 : Tendsto ψ (𝓝[Z] (c.run s)) (𝓝 (ψ (c.run s))) := hψ _ hsZ
      have h2 : ψ ⁻¹' K'ᶜ ∈ 𝓝[Z] (c.run s) := h1 (hK'.isOpen_compl.mem_nhds htK)
      have h3 : ψ ⁻¹' K'ᶜ ∈ 𝓝[closure half] (c.run s) := by
        have h4 : 𝓝[closure half] (c.run s) ≤ 𝓝[Z] (c.run s) := le_inf nhdsWithin_le_nhds (le_principal_iff.2 hZ)
        exact h4 h2
      exact inter_mem hZ h3
    obtain ⟨X, L, hX, hL, hX1, ⟨s₁, hs₁, hs₁1, r₁, hr₁, hXU, hT⟩, ⟨t₁, ht₁, ht₁1, l₁, hl₁, hLU, hT'⟩, hK2⟩ :=
      h (min ε (e - s)) (lt_min hε (sub_pos.2 he.1)) U hU Kᶜ (hK.isOpen_compl.mem_nhds hsK)
    have cX := run_c X
    have cL := run_c L
    have iL : InjOn L.run (Icc 0 1) := hL
    have iX : InjOn X.run (Icc 0 1) := hX
    have b1 : s₁ < e := by linarith [hs₁.2, min_le_right ε (e-s)]
    have b2 : s₁ ≤ s + ε := by linarith [hs₁.2, min_le_left ε (e-s)]
    have b3 : t₁ ≤ t + ε := by linarith [ht₁.2, min_le_left ε (e-s)]
    -- `c` and `X` up to the time `e`
    obtain ⟨re, hre, k1⟩ := hT.upto hc hX (hs.1.trans hs₁.1.le) hr₁.1 (e := e) ⟨b1.le, he.2.le⟩ fun x hx => by
      rw [hX1]; exact (hcp x ⟨(hs.1.trans hs₁.1.le).trans hx.1, hx.2.trans he.2⟩).symm
    have hre1 : re < 1 := lt_of_le_of_ne hre.2 fun h1 => hcp e ⟨he1.1, he.2⟩ (by rw [k1.top, h1, hX1])
    have hXZ : X.run '' Icc 0 re ⊆ Z := by
      rw [← Icc_union_Icc_eq_Icc hr₁.1 hre.1, image_union, ← k1.image]
      exact union_subset (hXU.trans fun p hp => hp.1) ((image_mono (Icc_subset_Icc hs₁.1.le le_rfl)).trans heZ)
    obtain ⟨qe, hqe, k2⟩ := hK2 re ⟨hr₁.1.trans hre.1, hre1⟩ hXZ
    have cψX : ContinuousOn (ψ ∘ X.run) (Icc 0 re) := hψ.comp cX.continuousOn fun x hx => hXZ ⟨x, hx, rfl⟩
    have iψX : InjOn (ψ ∘ X.run) (Icc 0 re) := fun x hx y hy hxy =>
      iX ⟨hx.1, hx.2.trans hre1.le⟩ ⟨hy.1, hy.2.trans hre1.le⟩ (iψ (hXZ ⟨x, hx, rfl⟩) (hXZ ⟨y, hy, rfl⟩) hxy)
    have iLq : InjOn L.run (Icc 0 qe) := iL.mono (Icc_subset_Icc le_rfl hqe.le)
    obtain ⟨q₁, hq₁, -, k3⟩ := k2.cut cψX iψX cL.continuousOn iLq ⟨hr₁.1, hre.1⟩
    have k4 : Lk (ψ ∘ c.run) L.run s₁ q₁ e qe := k1.comp k3
    -- `V` and `L` up to the time `qe` of `L`
    have heq : L.run qe = ψ (c.run e) := k4.top.symm
    have hle : l₁ < qe := by
      by_contra h1
      push Not at h1
      exact hLU ⟨qe, ⟨k2.let_, h1⟩, rfl⟩ (heq ▸ ⟨e, ⟨min_le_right _ _, le_rfl⟩, rfl⟩)
    obtain ⟨ve, hve, k5⟩ := hT'.symm.upto hL hV hl₁.1 (ht.1.trans ht₁.1.le) (e := qe) ⟨hle.le, hqe.le⟩ fun x hx h1 => by
      have h2 : L.run x ∈ (ψ ∘ X.run) '' Icc 0 re := k2.image.symm ▸ ⟨x, ⟨hl₁.1.trans hx.1, hx.2.le⟩, rfl⟩
      obtain ⟨y, hy, h3⟩ := h2
      exact hV1 ⟨X.run y, hXZ ⟨y, hy, rfl⟩, h3.trans h1.symm⟩
    have hve1 : ve < 1 := lt_of_le_of_ne hve.2 fun h1 => hV1 ⟨c.run e, memZ ⟨he.1.le, le_rfl⟩, by rw [← h1, ← k5.top, heq]⟩
    -- from the later one of the two meetings on
    let m := max q₁ l₁
    have hm : m ≤ qe := max_le hq₁.2 hle.le
    have Iv : Icc t₁ ve ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (ht.1.trans ht₁.1.le) hve.2
    have Isc : Icc s₁ e ⊆ Icc s e := Icc_subset_Icc hs₁.1.le le_rfl
    obtain ⟨s₂, hs₂, k6, k7⟩ := k4.symm.cut cL.continuousOn (iLq.mono (Icc_subset_Icc hq₁.1 le_rfl)) (cψc.mono Isc) (iψc.mono Isc)
      (s := m) ⟨le_max_left _ _, hm⟩
    obtain ⟨t₂, ht₂, k8, k9⟩ := k5.cut cL.continuousOn (iLq.mono (Icc_subset_Icc hl₁.1 le_rfl)) cV.continuousOn (iV.mono Iv)
      (s := m) ⟨le_max_right _ _, hm⟩
    refine ⟨s₂, ⟨hs₁.1.le.trans hs₂.1, ?_⟩, t₂, ⟨ht₁.1.le.trans ht₂.1, ?_⟩, ve, hve1, (ht.1.trans ht₁.1.le).trans hve.1, k7.symm.trans' k9.symm⟩
    · rcases max_choice q₁ l₁ with h1 | h1
      · have h2 : ψ (c.run s₂) = ψ (c.run s₁) := by
          have := k6.top; rw [show m = q₁ from h1] at this; exact this.symm.trans k4.bot.symm
        rw [iψc (Isc hs₂) (Isc ⟨le_rfl, b1.le⟩) h2]; exact b2
      · by_contra h3
        push Not at h3
        refine hLU ⟨l₁, ⟨hl₁.1, le_rfl⟩, rfl⟩ ⟨s₂, ⟨(min_le_left _ _).trans h3.le, hs₂.2⟩, ?_⟩
        have := k6.top; rw [show m = l₁ from h1] at this; exact this.symm
    · rcases max_choice q₁ l₁ with h1 | h1
      · by_contra h3
        push Not at h3
        refine (hXU ⟨r₁, ⟨hr₁.1, le_rfl⟩, rfl⟩).2 ⟨t₂, ⟨(min_le_left _ _).trans h3.le, ht₂.2.trans hve.2⟩, ?_⟩
        have := k8.top; rw [show m = q₁ from h1] at this; exact this.symm.trans k3.bot.symm
      · have h2 : V.run t₂ = V.run t₁ := by
          have := k8.top; rw [show m = l₁ from h1] at this; exact this.symm.trans k5.bot
        rw [iV (Iv ht₂) (Iv ⟨le_rfl, hve.1⟩) h2]; exact b3
  obtain ⟨s₂, hs₂, t₂, ht₂, v, hv, hv0, k⟩ := key 1 one_pos
  have hvt : V.run v = ψ (c.run e) := k.top.symm
  refine ⟨e, he, v, hv, Lk.squeeze hst he.1 ?_ fun ε hε => ?_⟩
  · refine lt_of_le_of_ne (ht₂.1.trans k.let_) fun h1 => ?_
    rw [← h1, ← hst] at hvt
    exact he.1.ne (iψc ⟨le_rfl, he.1.le⟩ ⟨he.1.le, le_rfl⟩ hvt)
  · obtain ⟨s', hs', t', ht', v', hv', hv0', k'⟩ := key ε hε
    have : v' = v := iV ⟨hv0', hv'.le⟩ ⟨hv0, hv.le⟩ (k'.top.symm.trans hvt.symm)
    exact ⟨s', hs', t', ht', this ▸ k'⟩

end IGBlueprint.Lib.N62_6Fin
