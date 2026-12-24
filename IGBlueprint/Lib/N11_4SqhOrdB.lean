import IGBlueprint.Lib.N11_4SqhOrd

/-! # Node 11.4, the middle of a walk: order and sides at the new boundary points, two links

`rimO`, `sideS`: the order and the sides are the same at corresponding points of the new lines. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

variable {k : ℝ} {g : ℂ → Sph} {far : Bool} {U U' : Region} {a b a' b' : ChordData} {T T' : Set Sph} {ψ ψ' : SphereMap} {G M G' M' : ℂ → Sph} {O J : Set Sph}

/-- Corresponding points of the new lines which are points of the old lines. -/
structure Cor (J : Set Sph) (O : Region) (a a' : ChordData) (ψ ψ' : SphereMap) (r x r' x' : ℝ) : Prop where
  fst : ψ (realPt r) = realPt x
  snd : ψ' (realPt r') = realPt x'
  bot : (𝓝[wn a O] realPt x).NeBot
  mem : a.f (realPt x) ∈ J
  go : Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 (realPt x'))

theorem ord_iff (L : Lk k g far U a b T ψ G M) {v w x y : ℝ} (h : ψ (realPt v) = realPt x) (h' : ψ (realPt w) = realPt y) : v < w ↔ x < y := by
  refine ⟨L.ord _ _ _ _ h h', fun h1 => ?_⟩
  rcases lt_trichotomy v w with h2 | rfl | h2
  · exact h2
  · rw [rp_inj (h.symm.trans h')] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd (L.ord _ _ _ _ h' h h2) h1.asymm

theorem cor_iff (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (R : RimO J O a a') {r₁ x₁ r₁' x₁' r₂ x₂ r₂' x₂' : ℝ}
    (h₁ : Cor J O a a' ψ ψ' r₁ x₁ r₁' x₁') (h₂ : Cor J O a a' ψ ψ' r₂ x₂ r₂' x₂') : r₁ < r₂ ↔ r₁' < r₂' := by
  rw [ord_iff L h₁.fst h₂.fst, ord_iff L' h₁.snd h₂.snd]
  refine ⟨R _ _ _ _ h₁.bot h₂.bot h₁.mem h₂.mem h₁.go h₂.go, fun h => ?_⟩
  rcases lt_trichotomy x₁ x₂ with h2 | rfl | h2
  · exact h2
  · have := h₁.bot
    rw [rp_inj (tendsto_nhds_unique h₁.go h₂.go)] at h; exact absurd h (lt_irrefl _)
  · exact absurd (R _ _ _ _ h₂.bot h₁.bot h₂.mem h₁.mem h₂.go h₁.go h2) h.asymm

/-- The rails. -/
theorem rail_cor (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hs : g '' rect ⊆ O) (hj : g '' long ⊆ J)
    {t i : ℝ} (ht : t ∈ Ioo (-4 : ℝ) 4) (hi : i = 0 ∨ i = 1) :
    ∃ r x r' x', Cor J O a a' ψ ψ' r x r' x' ∧ M ⟨t, i⟩ = realPt r ∧ M' ⟨t, i⟩ = realPt r' ∧ r ≠ 0 ∧ r' ≠ 0 ∧ x ≠ 0 ∧ x' ≠ 0 := by
  have W := L.gate (hs.trans S.sub)
  have W' := L'.gate (hs.trans S'.sub)
  have hp : (⟨t, i⟩ : ℂ) ∈ long := ⟨abs_le.2 ⟨ht.1.le, ht.2.le⟩, by rcases hi with rfl | rfl <;> norm_num⟩
  have hn : (⟨t, i⟩ : ℂ) ≠ ⟨4, 1/2⟩ := fun e => ht.2.ne (congrArg Complex.re e)
  have hi3 : i = 0 ∨ i = 1 ∨ t = 4 := hi.elim .inl fun h => .inr (.inl h)
  obtain ⟨r, r0, er⟩ := W.mr _ hp hi3 hn
  obtain ⟨r', r0', er'⟩ := W'.mr _ hp hi3 hn
  obtain ⟨x, x0, ex⟩ := W.gr _ hp hi
  obtain ⟨x', x0', ex'⟩ := W'.gr _ hp hi
  obtain ⟨h1, h2⟩ := rail_go L L' S S' hs hp (abs_lt.2 ht)
  rw [ex] at h1 h2; rw [ex'] at h2
  refine ⟨r, x, r', x', ⟨?_, ?_, h1, ?_, h2⟩, er, er', r0, r0', x0, x0'⟩
  · rw [← er, ← ex]; exact W.mp hp
  · rw [← er', ← ex']; exact W'.mp hp
  · rw [← ex, show a.f (G ⟨t, i⟩) = g ⟨t, i⟩ from W.gp hp]; exact hj ⟨_, hp, rfl⟩

theorem zero_real : pt 0 = realPt 0 := by show pt 0 = pt ((0 : ℝ) : ℂ); rw [Complex.ofReal_zero]

/-- **The sides at corresponding points of the new lines.** -/
theorem sideS (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O)
    (hU : O ∩ U = O ∩ U') (hs : Seen g J O) (R : Sid J O a a') : Sid J (O ∩ U) b b' := by
  intro v v' hn hv ht h0 h0'
  have z : ψ (realPt 0) = realPt 0 := by rw [← zero_real]; exact L.zero
  have z' : ψ' (realPt 0) = realPt 0 := by rw [← zero_real]; exact L'.zero
  rcases both L L' S S' hU hs hn ht with ⟨⟨h1, h2⟩, y, hy, e, e'⟩ | ⟨-, x, x', h, h'⟩
  · have W := L.gate (h1.trans S.sub)
    have W' := L'.gate (h1.trans S'.sub)
    have t0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
    obtain ⟨r, x, r', x', c, er, er', r0, r0', x0, x0'⟩ := rail_cor L L' S S' h1 h2 (t := 0) (by norm_num) (rl_or y)
    have A := W.side t0 (rl_or y) hy (W.clear_rl e) er e (w := 0) fun q hq h => by
      obtain ⟨s, s0, es⟩ := W.arm_real t0.1 (rl_or y) hy (W.clear_rl e) q hq
      exact s0 (rp_inj (es.symm.trans h))
    have A' := W'.side t0 (rl_or y) hy (W'.clear_rl e') er' e' (w := 0) fun q hq h => by
      obtain ⟨s, s0, es⟩ := W'.arm_real t0.1 (rl_or y) hy (W'.clear_rl e') q hq
      exact s0 (rp_inj (es.symm.trans h))
    rw [← A.1, ← A'.1, ord_iff L c.fst z, ord_iff L' c.snd z']
    exact R _ _ c.bot c.mem c.go x0 x0'
  · have x0 : x ≠ 0 := by
      rintro rfl
      exact h0 (rp_inj (L.inj (real_cl v) (real_cl 0) (h.1.1.trans z.symm)))
    have x0' : x' ≠ 0 := by
      rintro rfl
      exact h0' (rp_inj (L'.inj (real_cl v') (real_cl 0) (h'.1.1.trans z'.symm)))
    rw [ord_iff L h.1.1 z, ord_iff L' h'.1.1 z']
    exact R _ _ (old_bot L h hn) (by rw [L.img h]; exact hv) (old_go L L' S' hU h h' ht) x0 x0'

/-- A point of the end and an old point. -/
theorem rail_old (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (R : RimO J O a a')
    (hs : g '' rect ⊆ O) (hj : g '' long ⊆ J) {y v v' w x w' x' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (e : M ⟨4, y⟩ = realPt v) (e' : M' ⟨4, y⟩ = realPt v')
    (c : Cor J O a a' ψ ψ' w x w' x') (hw : ∀ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ ≠ realPt w ∧ M' ⟨4, y⟩ ≠ realPt w') : (v < w ↔ v' < w') ∧ (w < v ↔ w' < v') := by
  have W := L.gate (hs.trans S.sub)
  have W' := L'.gate (hs.trans S'.sub)
  obtain ⟨t, ⟨o, o'⟩, ht⟩ := (((W.off_near (rl_or y) hy fun s h => (hw s h).1).and (W'.off_near (rl_or y) hy fun s h => (hw s h).2)).and
    (Ioo_mem_nhdsLT (show (-4 : ℝ) < 4 by norm_num))).exists
  obtain ⟨r, u, r', u', d, er, er', -⟩ := rail_cor L L' S S' hs hj ht (rl_or y)
  have A := W.side ⟨ht.1.le, ht.2.le⟩ (rl_or y) hy (W.clear_rl e) er e o
  have A' := W'.side ⟨ht.1.le, ht.2.le⟩ (rl_or y) hy (W'.clear_rl e') er' e' o'
  rw [← A.1, ← A.2, ← A'.1, ← A'.2]
  exact ⟨cor_iff L L' R d c, cor_iff L L' R c d⟩

/-- **The order at corresponding points of the new lines.** -/
theorem rimO (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O)
    (hU : O ∩ U = O ∩ U') (hs : Seen g J O) (R : RimO J O a a') : RimO J (O ∩ U) b b' := by
  intro v₁ v₂ v₁' v₂' n₁ n₂ j₁ j₂ t₁ t₂ hlt
  have mk : ∀ {v v' x x' : ℝ}, (𝓝[wn b (O ∩ U)] realPt v).NeBot → b.f (realPt v) ∈ J → Tendsto (ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝 (realPt v')) →
      Old ψ v x → Old ψ' v' x' → Cor J O a a' ψ ψ' v x v' x' := fun n j t h h' =>
    ⟨h.1.1, h'.1.1, old_bot L h n, by rw [L.img h]; exact j, old_go L L' S' hU h h' t⟩
  rcases both L L' S S' hU hs n₁ t₁ with ⟨⟨h1, h2⟩, y₁, hy₁, e₁, e₁'⟩ | ⟨q₁, x₁, x₁', h₁, h₁'⟩ <;>
    rcases both L L' S S' hU hs n₂ t₂ with ⟨⟨h1, h2⟩, y₂, hy₂, e₂, e₂'⟩ | ⟨q₂, x₂, x₂', h₂, h₂'⟩
  · have W := L.gate (h1.trans S.sub)
    have W' := L'.gate (h1.trans S'.sub)
    have p0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
    have hn : y₁ ≠ y₂ := by rintro rfl; exact hlt.ne (rp_inj (e₁.symm.trans e₂))
    by_cases hr : rl y₁ = rl y₂
    · obtain ⟨r, x, r', x', c, er, er', -⟩ := rail_cor L L' S S' h1 h2 p0 (rl_or y₂)
      have hj : 1 - rl y₂ = 0 ∨ 1 - rl y₂ = 1 := by rcases rl_or y₂ with h | h <;> rw [h] <;> norm_num
      obtain ⟨s, u, s', u', d, es, es', -⟩ := rail_cor L L' S S' h1 h2 p0 hj
      have I : (if far = true then s < r else r < s) ↔ (if far = true then s' < r' else r' < s') := by
        split_ifs
        · exact cor_iff L L' R d c
        · exact cor_iff L L' R c d
      by_cases hb : y₁ ∈ uIcc (rl y₂) y₂
      · rw [W'.one_rail hy₁ hy₂ e₁' e₂' hr hn hb er' es', ← I, ← W.one_rail hy₁ hy₂ e₁ e₂ hr hn hb er es]; exact hlt
      · have hb' : y₂ ∈ uIcc (rl y₁) y₁ := by
          have k₁ := rl_half hy₁
          have k₂ := rl_half hy₂
          rw [hr] at k₁ ⊢
          have hl := rl_or y₂
          rcases mem_uIcc.1 k₁ with m | m <;> rcases mem_uIcc.1 k₂ with m' | m' <;> rw [mem_uIcc] at hb ⊢ <;> by_contra q <;> push Not at hb q <;>
            rcases hl with hl | hl <;> rw [hl] at m m' hb q <;> grind
        rw [← hr] at er er' es es'
        have K := W.one_rail hy₂ hy₁ e₂ e₁ hr.symm hn.symm hb' er es
        have K' := W'.one_rail hy₂ hy₁ e₂' e₁' hr.symm hn.symm hb' er' es'
        have h3 : ¬ v₂' < v₁' := by rw [K', ← I, ← K]; exact hlt.asymm
        refine lt_of_le_of_ne (not_lt.1 h3) ?_
        rintro rfl
        exact hn (congrArg Complex.im (W'.mi (fin_long hy₁) (fin_long hy₂) (e₁'.trans e₂'.symm)))
    · obtain ⟨r, x, r', x', c, er, er', -⟩ := rail_cor L L' S S' h1 h2 p0 (rl_or y₁)
      obtain ⟨s, u, s', u', d, es, es', -⟩ := rail_cor L L' S S' h1 h2 p0 (rl_or y₂)
      rw [W'.two_rails hy₁ hy₂ e₁' e₂' hr er' es', ← cor_iff L L' R c d, ← W.two_rails hy₁ hy₂ e₁ e₂ hr er es]; exact hlt
  · exact (rail_old L L' S S' R h1 h2 hy₁ e₁ e₁' (mk n₂ j₂ t₂ h₂ h₂') (q₂ h1)).1.1 hlt
  · exact (rail_old L L' S S' R h1 h2 hy₂ e₂ e₂' (mk n₁ j₁ t₁ h₁ h₁') (q₁ h1)).2.1 hlt
  · exact (cor_iff L L' R (mk n₁ j₁ t₁ h₁ h₁') (mk n₂ j₂ t₂ h₂ h₂')).1 hlt

end IGBlueprint.Lib.N11_4Sqh
