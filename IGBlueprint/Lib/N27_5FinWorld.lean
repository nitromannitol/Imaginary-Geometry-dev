import IGBlueprint.Lib.N27_5FinIn

/-!
# Node 27.5: the local rule from the facts about pairs of helpers

`rule_fresh`: at a fresh contact without a common incoming piece the rule holds and the pair is realized by a gate
pair. `localRule_of_pairs`: the frozen `LocalRule` at every fresh contact of two passages that have short helpers.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B D : Set ℂ} {c c' : ℕ → Passage}
  {a b a' b' : Passage} {s t p₀ p S q₀ q V : ℝ} {N N' : Set ℂ} {σ τ : ℝ → ℝ}

theorem Cutting.realized (hk : 0 < chi k) (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (pa : IsPath a)
    (pb : IsPath b) (pa' : IsPath a') (pb' : IsPath b')
    (C : Cutting k T h a b a' b' s t N N' p₀ p S q₀ q V σ τ) : RealizedPair k T h a b s t := by
  have hA := C.tail
  have hB := C.tail'
  have hs : s ∈ Ioo p₀ S := ⟨hA.lt₀.trans C.hs.1, C.hs.2⟩
  have ht : t ∈ Ioo q₀ V := ⟨hB.lt₀.trans C.ht.1, C.ht.2⟩
  obtain ⟨g, H', G, r, w, m, n, h1, -, h2, h3, -, h4, la, lb⟩ := C.cut .left
  have hF := hT g H' h2
  refine realized_tr (hA.twin hk.ne' pa pa' hs).symm (hB.twin hk.ne' pb pb' ht).symm
    ⟨g, H', G, h1, h2, h3, h4, ⟨_, la.carries hF.line₁.I ⟨?_, ?_⟩⟩, ⟨_, lb.carries hF.line₂.I ⟨?_, ?_⟩⟩⟩
  · exact hA.track.mono hA.mp (Ioo_subset_Icc_self hs) C.hs.1
  · exact hA.track.mono (Ioo_subset_Icc_self hs) hA.mS C.hs.2
  · exact hB.track.mono hB.mp (Ioo_subset_Icc_self ht) C.ht.1
  · exact hB.track.mono (Ioo_subset_Icc_self ht) hB.mS C.ht.2

/-- The outcome of one cutting. -/
theorem Cutting.dicho (hk : 0 < chi k) (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (pa : IsPath a)
    (pb : IsPath b) (pa' : IsPath a') (pb' : IsPath b')
    (C : Cutting k T h a b a' b' s t N N' p₀ p S q₀ q V σ τ) (hst : a.pos s = b.pos t)
    (hnot : ¬ a.sameIn b s t) (hnr : ¬ Co a.pos (neg b.pos) s (-t)) :
    a.rule b k s t ∨ ∃ s' ∈ Ioo p s, ∃ t' ∈ Ioo q t, (∃ e, a.crossesAt b s' t' e) ∧
      ∀ s'' ∈ Ioo s' S, ∀ t'' ∈ Ioo q V, a.pos s'' = b.pos t'' → ∀ e, ¬ a.crossesAt b s'' t'' e := by
  have hA := C.tail
  have hB := C.tail'
  have i1 : ∀ {y}, y ∈ Ioo p S → y ∈ Ioo p₀ S := fun hy => ⟨hA.lt₀.trans hy.1, hy.2⟩
  have i2 : ∀ {y}, y ∈ Ioo q V → y ∈ Ioo q₀ V := fun hy => ⟨hB.lt₀.trans hy.1, hy.2⟩
  have j1 : ∀ {y}, y ∈ Ioo p S → σ y ∈ Ioo (σ p) (σ S) := fun hy =>
    ⟨hA.track.mono hA.mp (Ioo_subset_Icc_self (i1 hy)) hy.1,
      hA.track.mono (Ioo_subset_Icc_self (i1 hy)) hA.mS hy.2⟩
  have j2 : ∀ {y}, y ∈ Ioo q V → τ y ∈ Ioo (τ q) (τ V) := fun hy =>
    ⟨hB.track.mono hB.mp (Ioo_subset_Icc_self (i2 hy)) hy.1,
      hB.track.mono (Ioo_subset_Icc_self (i2 hy)) hB.mS hy.2⟩
  have tA : ∀ {y}, y ∈ Ioo p S → Twin a a' y (σ y) := fun hy => hA.twin hk.ne' pa pa' (i1 hy)
  have tB : ∀ {y}, y ∈ Ioo q V → Twin b b' y (τ y) := fun hy => hB.twin hk.ne' pb pb' (i2 hy)
  have lift1 : ∀ {z}, z ∈ Ioo (σ p) (σ S) → ∃ y ∈ Ioo p S, σ y = z := fun {z} hz => by
    obtain ⟨y, hy, rfl⟩ := hA.lift (Ioo_subset_Icc_self hz)
    exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact lt_irrefl _ hz.1),
      lt_of_le_of_ne hy.2 (by rintro rfl; exact lt_irrefl _ hz.2)⟩, rfl⟩
  have lift2 : ∀ {z}, z ∈ Ioo (τ q) (τ V) → ∃ y ∈ Ioo q V, τ y = z := fun {z} hz => by
    obtain ⟨y, hy, rfl⟩ := hB.lift (Ioo_subset_Icc_self hz)
    exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact lt_irrefl _ hz.1),
      lt_of_le_of_ne hy.2 (by rintro rfl; exact lt_irrefl _ hz.2)⟩, rfl⟩
  have sub1 : Icc (σ p) (σ S) ⊆ Icc (σ p₀) (σ S) := Icc_subset_Icc (hA.track.maps hA.mp).1 le_rfl
  have sub2 : Icc (τ q) (τ V) ⊆ Icc (τ q₀) (τ V) := Icc_subset_Icc (hB.track.maps hB.mp).1 le_rfl
  have mI1 := sub1.trans hA.fr'.2.1
  have mI2 := sub2.trans hB.fr'.2.1
  have ne1 : σ p ≤ σ S := (hA.track.mono hA.mp hA.mS hA.lt).le
  have ne2 : τ q ≤ τ V := (hB.track.mono hB.mp hB.mS hB.lt).le
  have twA := tA C.hs
  have twB := tB C.ht
  have h0 : a'.pos (σ s) = b'.pos (τ t) := by rw [twA.pos, twB.pos, hst]
  have hnot' : ¬ a'.sameIn b' (σ s) (τ t) := fun hh => hnot (sameIn_tr twA.symm twB.symm hh)
  have hnr' : ¬ Co a'.pos (neg b'.pos) (σ s) (-τ t) := fun hh => hnr
    ((twA.co.trans hh).trans twB.symm.co_neg)
  rcases rule_or_cross hk hT pa' pb' C.cut (pa'.contIcc (mI1 ⟨le_rfl, ne1⟩) (mI1 ⟨ne1, le_rfl⟩))
    (pb'.contIcc (mI2 ⟨le_rfl, ne2⟩) (mI2 ⟨ne2, le_rfl⟩)) ((injOn_fresh hA.fr').mono sub1)
    ((injOn_fresh hB.fr').mono sub2) C.sep C.sep' C.first (j1 C.hs) (j2 C.ht) h0 hnot' hnr' with h1 | h1
  · exact Or.inl (rule_tr twA.symm twB.symm h1)
  · obtain ⟨s', hs', t', ht', -, ⟨e, he⟩, hno⟩ := h1
    obtain ⟨y, hy, rfl⟩ := lift1 ⟨hs'.1, hs'.2.trans (j1 C.hs).2⟩
    obtain ⟨z, hz, rfl⟩ := lift2 ⟨ht'.1, ht'.2.trans (j2 C.ht).2⟩
    have hys : y < s := (hA.lt_iff (Ioo_subset_Icc_self (i1 hy)) (Ioo_subset_Icc_self (i1 C.hs))).1 hs'.2
    have hzt : z < t := (hB.lt_iff (Ioo_subset_Icc_self (i2 hz)) (Ioo_subset_Icc_self (i2 C.ht))).1 ht'.2
    refine Or.inr ⟨y, ⟨hy.1, hys⟩, z, ⟨hz.1, hzt⟩, ⟨e, crosses_tr (tA hy).symm (tB hz).symm he⟩,
      fun y' hy' z' hz' hh e' hx => ?_⟩
    have hy'' : y' ∈ Ioo p S := ⟨hy.1.trans hy'.1, hy'.2⟩
    refine hno (σ y') ⟨hA.track.mono (Ioo_subset_Icc_self (i1 hy)) (Ioo_subset_Icc_self (i1 hy'')) hy'.1,
      (j1 hy'').2⟩ (τ z') (j2 hz') ?_ e' (crosses_tr (tA hy'') (tB hz') hx)
    rw [(tA hy'').pos, (tB hz').pos, hh]

/-- **The rule at a fresh contact without a common incoming piece.** -/
theorem rule_fresh (W : Pairs k T h B c c') (hk : 0 < chi k) (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H')
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) {α β α' β' : ℝ} (ha : Help a c k α β)
    (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t) (hβ' : t < β') (pa : IsPath a)
    (pb : IsPath b) (hs : a.fresh s) (ht : b.fresh t) (hst : a.pos s = b.pos t) (hsB : a.pos s ∈ B)
    (hnot : ¬ a.sameIn b s t) : RealizedPair k T h a b s t ∧ a.rule b k s t := by
  have hnr := no_reversal W hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht hsB
  obtain ⟨i, j, N, N', p₀, p, S, q₀, q, V, σ, τ, w1, -, w3, -, C⟩ := cut_of_not_sameIn W hB hBb ha hb pa pb
    hs ht hst hsB hnot hα hα' hβ hβ'
  refine ⟨C.realized hk hT pa pb (W.path i) (W.path' j), ?_⟩
  rcases C.dicho hk hT pa pb (W.path i) (W.path' j) hst hnot hnr with h1 | h1
  · exact h1
  obtain ⟨s₁, hs₁, t₁, ht₁, -, hno⟩ := h1
  have a1 : α ≤ s₁ := ((w1.trans C.tail.lt₀).trans hs₁.1).le
  have a2 : α' ≤ t₁ := ((w3.trans C.tail'.lt₀).trans ht₁.1).le
  -- cut again after the crossing
  obtain ⟨i', j', N₂, N₂', p₀', p', S', q₀', q', V', σ', τ', w1, -, w3, -, C'⟩ := cut_of_not_sameIn W hB
    hBb (ha.mono a1 le_rfl) (hb.mono a2 le_rfl) pa pb hs ht hst hsB hnot hs₁.2 ht₁.2 hβ hβ'
  rcases C'.dicho hk hT pa pb (W.path i') (W.path' j') hst hnot hnr with h1 | h1
  · exact h1
  obtain ⟨s₂, hs₂, t₂, ht₂, ⟨e, he⟩, -⟩ := h1
  exact absurd he (hno s₂ ⟨(w1.trans C'.tail.lt₀).trans hs₂.1, hs₂.2.trans C.hs.2⟩ t₂
    ⟨ht₁.1.trans ((w3.trans C'.tail'.lt₀).trans ht₂.1), ht₂.2.trans C.ht.2⟩ he.1.2.2 e)

/-- Fresh visits are interior visits of helpers. -/
theorem exists_twin {α β : ℝ} (hc : Help a c k α β) (hα : α < s) (hβ : s < β) (hk : chi k ≠ 0) (pa : IsPath a) (pc : ∀ i, IsPath (c i))
    (hs : a.fresh s) : ∃ i u, (c i).fresh u ∧ Twin a (c i) s u := by
  obtain ⟨p, q, h1, h2, h3, h4, hf⟩ := exists_freshInterval pa hs hα hβ
  obtain ⟨i, p', -, S, -, σ, A, hp', hS, -⟩ := exists_tail (N := univ) hc h1.le h4 pa pc isOpen_univ
    (show p < (p + s) / 2 by linarith) (show (p + s) / 2 < s by linarith) h3 hf (mem_univ _)
    (show (p + s) / 2 < s by linarith)
  have hs' : s ∈ Ioo ((p + s) / 2) S := ⟨by linarith, hS⟩
  exact ⟨i, σ s, A.fr'.2.2 _ (A.track.maps (Ioo_subset_Icc_self hs')), A.twin hk pa (pc i) hs'⟩

/-- **The frozen local rule from the facts about pairs of helpers.** -/
theorem localRule_of_pairs (W : Pairs k T h B c c') (hk : 0 < chi k)
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t)
    (hβ' : t < β') (pa : IsPath a) (pb : IsPath b) (hst : a.freshAt b s t)
    (hsB : a.pos s ∈ B) : LocalRule k T h a b s t := by
  obtain ⟨hs, ht, he⟩ := hst
  have hin : a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t := fun h1 => by
    have h2 := matched_in W ha hb hα hβ hα' hβ' hk.ne' pa pb hs ht h1
    refine ⟨h2, ?_⟩
    obtain ⟨i, u, hu, tA⟩ := exists_twin ha hα hβ hk.ne' pa W.path hs
    obtain ⟨j, v, hv, tB⟩ := exists_twin hb hα' hβ' hk.ne' pb W.path' ht
    exact out_tr tA.symm tB.symm (W.pers i j u v ⟨hu, hv, by rw [tA.pos, tB.pos, he]⟩ (in_tr tA tB h2))
  have hout := fun h1 => rule_fresh W hk hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht he hsB h1
  refine ⟨hin, hout, fun h1 => ?_, fun h1 => no_reversal W hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht hsB
    ((against_iff pa pb (fresh_mem hs) (fresh_mem ht)).1 h1)⟩
  by_cases h2 : a.sameIn b s t
  · exact Or.inl (hin h2).2
  obtain ⟨-, h3⟩ := hout h2
  obtain ⟨e, d, hsg⟩ := h3.1
  obtain ⟨hr, ⟨j, hj⟩, -, h4, h5⟩ := h3.2.1 e d hsg
  obtain ⟨i, hi⟩ := h1
  rcases lt_trichotomy (e.sign * d) 0 with h6 | h6 | h6
  · exfalso
    have hd : d = ((j - i : ℤ) : ℝ) * (2 * π * chi k) := by
      have : period k = 2 * π * chi k := by rw [period_eq_chi]; rfl
      rw [← this]; push_cast; linear_combination hj - hi
    have hpi := Real.pi_pos
    have hP : 0 < 2 * π * chi k := by positivity
    have h7 : -π * chi k < e.sign * d := hr.1
    obtain ⟨n, hn⟩ : ∃ n : ℤ, e.sign * d = n * (2 * π * chi k) := by
      cases e with
      | left => exact ⟨-(j - i), by rw [sign_left, hd]; push_cast; ring⟩
      | right => exact ⟨j - i, by rw [sign_right, hd]; ring⟩
    rw [hn] at h6 h7
    have h8 : (n : ℝ) < 0 := by
      by_contra! h9; exact absurd (mul_nonneg h9 hP.le) (not_le.2 h6)
    have h9 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast h8 : n < 0)
    nlinarith
  · exact Or.inl (h4.1 h6)
  · exact Or.inr ⟨e, (h5.1 h6).1⟩

end IGBlueprint.Lib.N27_5Fin
