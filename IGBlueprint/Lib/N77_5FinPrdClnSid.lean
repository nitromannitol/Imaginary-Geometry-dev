import IGBlueprint.Lib.N77_5FinPrdClnChn

/-!
# 77.5, clean ribbons: the second path near a contact of the first path with its translate

`Sc`: the first path on its lift with its two stubs, confined to the ribbon between its tips. `side_up`, `side_down`: near a contact
one side is in the disk of the ribbon. `near_out`: so the second path comes into the disk just before and just after the contact.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_5FinPrd.Fgo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (deck_add Below lineArc)
open IGBlueprint.Lib.N77_2Fin (Cuts Core cuts_of_ordered core_of_ordered contact_order proper_deck deck_cancel)
open IGBlueprint.Lib.N77_5FinFst.Len
open IGBlueprint.Lib.N77_5Second (gap Triple)

local notation "𝕀" => unitInterval
local notation "ℓt" => N29_5Fin.lt

/-- The first path on its lift, confined to the ribbon between its tips, and the second path. -/
structure Sc (A D : Curve) (a b : Passage) (x : DirectedPair) (α β : ℝ) (B : Ribbon) : Prop where
  ho : orderedLifts a b x
  S : Stb A D a α β
  hB : B.valid
  hF : flankFull B (A.trace ∪ D.trace)
  hR : B.endFlanks ⊆ A.trace ∪ D.trace
  hd : Disjoint B.outer (A.trace ∪ D.trace)
  hAD : Disjoint A.trace D.trace
  mid : ∀ s ∈ Ioo α β, ex a s ∈ B.inner ∪ B.endFlanks

variable {A D : Curve} {a b : Passage} {x : DirectedPair} {α β : ℝ} {B : Ribbon}

theorem time_A (S : Stb A D a α β) {y : ℂ} (h : pt (Complex.exp y) ∈ A.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, s ≤ α ∧ ∃ k : ℤ, y = deck k (a.pos (ℓt s)) := by
  rw [← S.trA] at h
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨h1, h2⟩ := inner (⟨hs.1, hs.2.trans S.mT.2.le⟩ : s ∈ 𝕀) (Complex.exp_ne_zero _) e
  exact ⟨s, h1, hs.2, deck_of_exp h2.symm⟩

theorem time_D (S : Stb A D a α β) {y : ℂ} (h : pt (Complex.exp y) ∈ D.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, β ≤ s ∧ ∃ k : ℤ, y = deck k (a.pos (ℓt s)) := by
  rw [← S.trD] at h
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨h1, h2⟩ := inner (⟨S.mU.1.le.trans hs.1, hs.2⟩ : s ∈ 𝕀) (Complex.exp_ne_zero _) e
  exact ⟨s, h1, hs.1, deck_of_exp h2.symm⟩

theorem lt_lt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : ℓt s < ℓt t ↔ s < t :=
  N29_5Fin.lt_strictMono.lt_iff_lt hs ht

/-- A point over the stubs is on a translate at a stub time. -/
theorem time_R (S : Stb A D a α β) {y : ℂ} (h : pt (Complex.exp y) ∈ A.trace ∪ D.trace) :
    ∃ u ∉ Ioo (ℓt α) (ℓt β), ∃ k : ℤ, y = deck k (a.pos u) := by
  rcases h with h | h
  · obtain ⟨s, hs, h1, k, hk⟩ := time_A S h
    exact ⟨ℓt s, fun h2 => absurd ((lt_lt S.mT hs).1 h2.1) (not_lt.2 h1), k, hk⟩
  · obtain ⟨s, hs, h1, k, hk⟩ := time_D S h
    exact ⟨ℓt s, fun h2 => absurd ((lt_lt hs S.mU).1 h2.2) (not_lt.2 h1), k, hk⟩

theorem Sc.mid' (H : Sc A D a b x α β B) {u : ℝ} (hu : u ∈ Ioo (ℓt α) (ℓt β)) : pt (Complex.exp (a.pos u)) ∈ B.inner ∪ B.endFlanks := by
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
  have := H.mid s ⟨(lt_lt H.S.mT hs).1 hu.1, (lt_lt hs H.S.mU).1 hu.2⟩
  rwa [ex_mid hs] at this

/-- **All higher translates pass through the contact between the tips**: the upper side is in the disk. -/
theorem side_up (H : Sc A D a b x α β B) {t₀ t₁ : ℝ} (e : a.pos t₀ = deck 1 (a.pos t₁)) (hz : pt (Complex.exp (a.pos t₀)) ∈ A.trace ∪ D.trace)
    (hK : ∀ k : ℤ, 1 ≤ k → ∀ u, a.pos t₀ = deck k (a.pos u) → u ∈ Ioo (ℓt α) (ℓt β)) :
    ∃ M ∈ 𝓝 (a.pos t₀), ∀ y ∈ upSet a.pos ∩ M, pt (Complex.exp y) ∈ B.outer := by
  have C := (cuts_of_ordered H.ho).1
  obtain ⟨O, hO, hOK⟩ := off_times C.line (isOpen_Ioo (a := ℓt α) (b := ℓt β)).isClosed_compl {k : ℤ | 1 ≤ k} (w := a.pos t₀)
    fun k hk u hu e' => hu (hK k hk u e'.symm)
  have h1 : ∀ y ∈ upSet a.pos ∩ O, pt (Complex.exp y) ∉ A.trace ∪ D.trace := by
    rintro y ⟨hy, hyO⟩ h
    obtain ⟨u, hu, k, rfl⟩ := time_R H.S h
    rcases le_or_gt 1 k with hk | hk
    · exact hOK _ hyO k hk u hu rfl
    · have h2 := C.le (m := k) (n := 0) (by omega)
      rw [N29_5Fin.deck_zero_comp] at h2
      exact h2.down (proper_deck C.line k) u hy
  refine fill_side H.hB H.hF H.hd C.line (Or.inl ⟨rfl, rfl⟩) hO h1 (fun M hM => ?_) hz
  have hc : ContinuousAt (deck 1 ∘ a.pos) t₁ := (proper_deck C.line 1).cont.continuousAt
  have hw : (deck 1 ∘ a.pos) t₁ = a.pos t₀ := e.symm
  have h2 : ∀ᶠ t in 𝓝 t₁, (deck 1 ∘ a.pos) t ∈ M ∩ O ∧ t ∈ Ioo (ℓt α) (ℓt β) :=
    (hc.eventually_mem (hw ▸ inter_mem hM hO)).and (isOpen_Ioo.mem_nhds (hK 1 le_rfl t₁ e))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨t, ht, ht'⟩ := C.thin t₁ (t₁ + ε) (by linarith)
  obtain ⟨h4, h5⟩ := h3 t (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1], ht.2⟩)
  have h6 : (deck 1 ∘ a.pos) t ∈ upSet a.pos := by
    by_contra hn
    obtain ⟨v, hv⟩ := N29_5Fin.mem_range_of_notMem C.line hn (C.below.up (proper_deck C.line 1) t)
    refine ht' (-1) (by norm_num) ⟨v, ?_⟩
    show deck (-1) (a.pos v) = _
    rw [hv]; exact deck_cancel 1 _
  refine ⟨_, ⟨h6, h4.1⟩, ?_⟩
  have h7 := H.mid' h5
  have h8 : Complex.exp ((deck 1 ∘ a.pos) t) = Complex.exp (a.pos t) := N77_5Tips.exp_deck 1 _
  rw [h8]
  refine h7.resolve_right fun h => h1 _ ⟨h6, h4.2⟩ ?_
  rw [h8]; exact H.hR h

/-- **All lower translates pass through the contact between the tips**: the lower side is in the disk. -/
theorem side_down (H : Sc A D a b x α β B) {t₀ t₁ : ℝ} (e : a.pos t₀ = deck 1 (a.pos t₁)) (hz : pt (Complex.exp (a.pos t₀)) ∈ A.trace ∪ D.trace)
    (hK : ∀ k : ℤ, k ≤ 0 → ∀ u, a.pos t₀ = deck k (a.pos u) → u ∈ Ioo (ℓt α) (ℓt β)) :
    ∃ M ∈ 𝓝 (a.pos t₀), ∀ y ∈ downSet (deck 1 ∘ a.pos) ∩ M, pt (Complex.exp y) ∈ B.outer := by
  have C := (cuts_of_ordered H.ho).1
  obtain ⟨O, hO, hOK⟩ := off_times C.line (isOpen_Ioo (a := ℓt α) (b := ℓt β)).isClosed_compl {k : ℤ | k ≤ 0} (w := a.pos t₀)
    fun k hk u hu e' => hu (hK k hk u e'.symm)
  have h1 : ∀ y ∈ downSet (deck 1 ∘ a.pos) ∩ O, pt (Complex.exp y) ∉ A.trace ∪ D.trace := by
    rintro y ⟨hy, hyO⟩ h
    obtain ⟨u, hu, k, rfl⟩ := time_R H.S h
    rcases le_or_gt k 0 with hk | hk
    · exact hOK _ hyO k hk u hu rfl
    · exact (C.le (m := 1) (n := k) (by omega)).up (proper_deck C.line k) u hy
  have hw : (deck 1 ∘ a.pos) t₁ = a.pos t₀ := e.symm
  rw [← hw] at hO hz ⊢
  refine fill_side H.hB H.hF H.hd (proper_deck C.line 1) (Or.inr ⟨rfl, rfl⟩) hO h1 (fun M hM => ?_) hz
  rw [hw] at hM hO
  have h2 : ∀ᶠ t in 𝓝 t₀, a.pos t ∈ M ∩ O ∧ t ∈ Ioo (ℓt α) (ℓt β) :=
    (C.line.cont.continuousAt.eventually_mem (inter_mem hM hO)).and (isOpen_Ioo.mem_nhds (hK 0 le_rfl t₀ (by simp [deck])))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨t, ht, ht'⟩ := C.thin t₀ (t₀ + ε) (by linarith)
  obtain ⟨h4, h5⟩ := h3 t (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1], ht.2⟩)
  have h6 : a.pos t ∈ downSet (deck 1 ∘ a.pos) := by
    by_contra hn
    exact ht' 1 one_ne_zero (N29_5Fin.mem_range_of_notMem (proper_deck C.line 1) (C.below.down C.line t) hn)
  exact ⟨_, ⟨h6, h4.1⟩, (H.mid' h5).resolve_right fun h => h1 _ ⟨h6, h4.2⟩ (H.hR h)⟩

/-- Near each time the second line is in the gap. -/
theorem near_gap (ho : orderedLifts a b x) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {M : Set ℂ} (hM : M ∈ 𝓝 (b.pos (ℓt τ))) :
    (∀ q > τ, ∃ t ∈ Ioo τ q, t ∈ Ioo (0 : ℝ) 1 ∧ b.pos (ℓt t) ∈ gap a (a.translate 1) ∩ M) ∧
      ∀ p < τ, ∃ t ∈ Ioo p τ, t ∈ Ioo (0 : ℝ) 1 ∧ b.pos (ℓt t) ∈ gap a (a.translate 1) ∩ M := by
  obtain ⟨Tr, -, -⟩ := N77_5Second.triple_of ho
  have hc : ContinuousAt (fun t => b.pos (ℓt t)) τ :=
    (N77_5Second.pl Tr.hb).cont.continuousAt.comp (N29_5Fin.continuousOn_lt.continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually_mem hM).and (Ioo_mem_nhds hτ.1 hτ.2))
  rw [Real.ball_eq_Ioo] at h3
  constructor
  · intro q hq
    set δ := min ε (q - τ) with hδ
    have d1 : 0 < δ := lt_min hε (by linarith)
    have d2 : δ ≤ ε := min_le_left _ _
    have d3 : δ ≤ q - τ := min_le_right _ _
    have h4 := (h3 (τ + δ / 2) ⟨by linarith, by linarith⟩).2
    obtain ⟨t, ht, hg⟩ := N77_5Second.exists_param Tr (p := τ + δ / 4) (q := τ + δ / 2) (by linarith [hτ.1]) (by linarith) h4.2
    have h5 := h3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h5.2, hg, h5.1⟩
  · intro p hp
    set δ := min ε (τ - p) with hδ
    have d1 : 0 < δ := lt_min hε (by linarith)
    have d2 : δ ≤ ε := min_le_left _ _
    have d3 : δ ≤ τ - p := min_le_right _ _
    have h4 := (h3 (τ - δ / 2) ⟨by linarith, by linarith⟩).2
    obtain ⟨t, ht, hg⟩ := N77_5Second.exists_param Tr (p := τ - δ / 2) (q := τ - δ / 4) h4.1 (by linarith) (by linarith [hτ.2])
    have h5 := h3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h5.2, hg, h5.1⟩

/-- **The second path comes into the disk on both sides of the contact**, if the contact is on a stub and at another time between the tips. -/
theorem near_out (H : Sc A D a b x α β B) {s₀ s₁ τ : ℝ} (h0 : s₀ ∈ Ioo (0 : ℝ) 1) (h1 : s₁ ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (e0 : a.pos (ℓt s₀) = b.pos (ℓt τ)) (e1 : deck 1 (a.pos (ℓt s₁)) = b.pos (ℓt τ))
    (hc : (ex b τ ∈ A.trace ∧ (α < s₀ ∨ α < s₁)) ∨ (ex b τ ∈ D.trace ∧ (s₀ < β ∨ s₁ < β))) :
    (∀ q > τ, ∃ t ∈ Ioo τ q, t ∈ 𝕀 ∧ ex b t ∈ B.outer) ∧ ∀ p < τ, ∃ t ∈ Ioo p τ, t ∈ 𝕀 ∧ ex b t ∈ B.outer := by
  have C := (cuts_of_ordered H.ho).1
  have e : a.pos (ℓt s₀) = deck 1 (a.pos (ℓt s₁)) := e0.trans e1.symm
  have hz : pt (Complex.exp (a.pos (ℓt s₀))) = ex b τ := by rw [e0, ex_mid hτ]
  have hzR : pt (Complex.exp (a.pos (ℓt s₀))) ∈ A.trace ∪ D.trace := by rw [hz]; exact hc.imp (·.1) (·.1)
  -- the times of the contact are not on the other stub
  have val : ∀ (k : ℤ) (u : ℝ), a.pos (ℓt s₀) = deck k (a.pos u) → ∃ s ∈ Ioo (0 : ℝ) 1, u = ℓt s ∧ ex a s = ex b τ := by
    intro k u hu
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    refine ⟨s, hs, rfl, ?_⟩
    rw [← hz, ex_mid hs, hu, N77_5Tips.exp_deck]
  have offD : ex b τ ∈ A.trace → ∀ (k : ℤ) (u : ℝ), a.pos (ℓt s₀) = deck k (a.pos u) → u < ℓt β := by
    intro hA k u hu
    obtain ⟨s, hs, rfl, he⟩ := val k u hu
    rw [lt_lt hs H.S.mU]
    by_contra hn
    refine disjoint_left.1 H.hAD hA ?_
    rw [← he, ← H.S.trD]; exact ⟨s, ⟨not_lt.1 hn, hs.2.le⟩, rfl⟩
  have offA : ex b τ ∈ D.trace → ∀ (k : ℤ) (u : ℝ), a.pos (ℓt s₀) = deck k (a.pos u) → ℓt α < u := by
    intro hA k u hu
    obtain ⟨s, hs, rfl, he⟩ := val k u hu
    rw [lt_lt H.S.mT hs]
    by_contra hn
    refine disjoint_left.1 H.hAD ?_ hA
    rw [← he, ← H.S.trA]; exact ⟨s, ⟨hs.1.le, not_lt.1 hn⟩, rfl⟩
  -- one side of the contact
  have side : ∃ M ∈ 𝓝 (a.pos (ℓt s₀)), ∀ y ∈ gap a (a.translate 1) ∩ M, pt (Complex.exp y) ∈ B.outer := by
    have up : (∀ k : ℤ, 1 ≤ k → ∀ u, a.pos (ℓt s₀) = deck k (a.pos u) → u ∈ Ioo (ℓt α) (ℓt β)) →
        ∃ M ∈ 𝓝 (a.pos (ℓt s₀)), ∀ y ∈ gap a (a.translate 1) ∩ M, pt (Complex.exp y) ∈ B.outer := fun hK => by
      obtain ⟨M, hM, h2⟩ := side_up H e hzR hK
      exact ⟨M, hM, fun y hy => h2 y ⟨hy.1.1, hy.2⟩⟩
    have dn : (∀ k : ℤ, k ≤ 0 → ∀ u, a.pos (ℓt s₀) = deck k (a.pos u) → u ∈ Ioo (ℓt α) (ℓt β)) →
        ∃ M ∈ 𝓝 (a.pos (ℓt s₀)), ∀ y ∈ gap a (a.translate 1) ∩ M, pt (Complex.exp y) ∈ B.outer := fun hK => by
      obtain ⟨M, hM, h2⟩ := side_down H e hzR hK
      exact ⟨M, hM, fun y hy => h2 y ⟨hy.1.2, hy.2⟩⟩
    rcases lt_or_gt_of_ne (ne_times e) with hlt | hlt
    · obtain ⟨c1, c2⟩ := chain_up C e hlt
      have hs := (lt_lt h0 h1).1 hlt
      rcases hc with ⟨hA, h2⟩ | ⟨hD, h2⟩
      · refine up fun k hk u hu => ⟨((lt_lt H.S.mT h1).2 ?_).trans_le (c1 k hk u hu), offD hA k u hu⟩
        rcases h2 with h2 | h2 <;> linarith
      · refine dn fun k hk u hu => ⟨offA hD k u hu, (c2 k hk u hu).trans_lt ((lt_lt h0 H.S.mU).2 ?_)⟩
        rcases h2 with h2 | h2 <;> linarith
    · obtain ⟨c1, c2⟩ := chain_down C e hlt
      have hs := (lt_lt h1 h0).1 hlt
      rcases hc with ⟨hA, h2⟩ | ⟨hD, h2⟩
      · refine dn fun k hk u hu => ⟨((lt_lt H.S.mT h0).2 ?_).trans_le (c2 k hk u hu), offD hA k u hu⟩
        rcases h2 with h2 | h2 <;> linarith
      · refine up fun k hk u hu => ⟨offA hD k u hu, (c1 k hk u hu).trans_lt ((lt_lt h1 H.S.mU).2 ?_)⟩
        rcases h2 with h2 | h2 <;> linarith
  obtain ⟨M, hM, h2⟩ := side
  rw [e0] at hM
  obtain ⟨n1, n2⟩ := near_gap H.ho hτ hM
  constructor
  · intro q hq
    obtain ⟨t, ht, htI, hg⟩ := n1 q hq
    exact ⟨t, ht, Ioo_subset_Icc_self htI, by rw [ex_mid htI]; exact h2 _ hg⟩
  · intro q hq
    obtain ⟨t, ht, htI, hg⟩ := n2 q hq
    exact ⟨t, ht, Ioo_subset_Icc_self htI, by rw [ex_mid htI]; exact h2 _ hg⟩

end IGBlueprint.Lib.N77_5FinPrd.Cln
