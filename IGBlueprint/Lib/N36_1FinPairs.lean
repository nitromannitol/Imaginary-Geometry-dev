import IGBlueprint.Lib.N36_1FinGate

/-!
# Node 36.1: the gate pair from the facts about pairs of helpers

`sideGate_of_pairs`: `SideGate` at every fresh one-sided contact without common pieces of two passages that have short
helpers. This is `N27_5Fin.localRule_of_pairs` with the gate pair kept.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B : Set ℂ} {c c' : ℕ → Passage}
  {a b : Passage} {s t : ℝ} {e : Side}

/-- A two-sided interval in a neighborhood, within given bounds. -/
theorem exists_box {N : Set ℝ} {s α β : ℝ} (hN : N ∈ 𝓝 s) (hα : α < s) (hβ : s < β) :
    ∃ x x', α ≤ x ∧ x < s ∧ s < x' ∧ x' ≤ β ∧ Ioo x x' ⊆ N := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hN (Ioo_mem_nhds hα hβ))
  refine ⟨max l α, min r β, le_max_right _ _, max_lt hl hα, lt_min hr hβ, min_le_right _ _, fun y hy => ?_⟩
  exact (hsub ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩).1

theorem sideGate_of_pairs (W : Pairs k T h B c c') (hk : 0 < chi k)
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t)
    (hβ' : t < β') (pa : IsPath a) (pb : IsPath b) (hst : a.freshAt b s t) (hsB : a.pos s ∈ B)
    (hnot : ¬ a.sameIn b s t) (hon : a.onSide b s t e) (hno : a.noCommonNear b s t) :
    SideGate k T h a b s t e := by
  obtain ⟨hs, ht, he⟩ := hst
  have hnr := no_reversal W hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht hsB
  obtain ⟨N₀, hN₀, M₀, hM₀, near⟩ := onSide_near hon
  obtain ⟨x, x', x1, x2, x3, x4, x5⟩ := exists_box hN₀ hα hβ
  obtain ⟨y, y', y1, y2, y3, y4, y5⟩ := exists_box hM₀ hα' hβ'
  obtain ⟨i, j, N, N', p₀, p, S, q₀, q, V, σ, τ, w1, w2, w3, w4, C⟩ := cut_of_not_sameIn W hB hBb (ha.mono x1 x4)
    (hb.mono y1 y4) pa pb hs ht he hsB hnot x2 y2 x3 y3
  set a' := c i
  set b' := c' j
  have pa' : IsPath a' := W.path i
  have pb' : IsPath b' := W.path' j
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
  have tA : ∀ {y}, y ∈ Ioo p S → N28_2Fin.Twin a a' y (σ y) := fun hy => hA.twin hk.ne' pa pa' (i1 hy)
  have tB : ∀ {y}, y ∈ Ioo q V → N28_2Fin.Twin b b' y (τ y) := fun hy => hB.twin hk.ne' pb pb' (i2 hy)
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
  obtain ⟨g, H', G, r, w, m, n, h1, h2, h3, h4, la, lb, h5⟩ := gate_at hT pa' pb' C.cut
    (pa'.contIcc (mI1 ⟨le_rfl, ne1⟩) (mI1 ⟨ne1, le_rfl⟩))
    (pb'.contIcc (mI2 ⟨le_rfl, ne2⟩) (mI2 ⟨ne2, le_rfl⟩)) ((injOn_fresh hA.fr').mono sub1)
    ((injOn_fresh hB.fr').mono sub2) C.sep C.sep' C.first (j1 C.hs) (j2 C.ht)
    (by rw [twA.pos, twB.pos, he]) (fun hh => hnot (sameIn_tr twA.symm twB.symm hh))
    (fun hh => hnr ((twA.co.trans hh).trans twB.symm.co_neg))
    (fun s' hs' t' ht' e' hx => by
      obtain ⟨y, hy, rfl⟩ := lift1 hs'
      obtain ⟨z, hz, rfl⟩ := lift2 ht'
      have h6 := crosses_tr (tA hy).symm (tB hz).symm hx
      exact not_cross (near y (x5 ⟨(w1.trans hA.lt₀).trans hy.1, hy.2.trans w2⟩) z
        (y5 ⟨(w3.trans hB.lt₀).trans hz.1, hz.2.trans w4⟩) h6.1) h6)
    (onSide_tr twA twB hon) (noCommon_tr twA twB hno)
  have hF := hT g H' h2
  have back : ∀ r' ∈ Ioo p S, ∀ q' ∈ Ioo q V, a.pos r' = b.pos q' → a.signed b k r' q' e (g.height k) :=
    fun r' hr' q' hq' hh => signed_tr (tA hr').symm (tB hq').symm
      (h5 _ (j1 hr') _ (j2 hq') (by rw [(tA hr').pos, (tB hq').pos, hh]))
  exact ⟨g, H', G, r (σ s), w (τ t), n, h1, h2, hF, h3, h4, twA.symm.carries (la.carries hF.line₁.I (j1 C.hs)),
    twB.symm.carries (lb.carries hF.line₂.I (j2 C.ht)), by rw [← hB.off]; exact lb.off, back s C.hs t C.ht he,
    Ioo p S, Ioo_mem_nhds C.hs.1 C.hs.2, Ioo q V, Ioo_mem_nhds C.ht.1 C.ht.2, back⟩

/-- The gate pair of a smaller window is one of a larger window, for a smaller set of tests. -/
theorem SideGate.enlarge {T T' : GatePair → Set HField} {B O : Window} (hB : B ≤ O) {f : Fld O}
    (hT : ∀ g, T g ⊆ T' g) (H : SideGate k T (restrictField B f) a b s t e) : SideGate k T' f a b s t e := by
  obtain ⟨g, H', C, u, v, n, h1, h2, h3, h4, h5, h6⟩ := H
  obtain ⟨h7, h8⟩ := gate_restrict hB k f C h4
  exact ⟨g, H', C, u, v, n, h1, hT g h2, h3, h7, h8.trans h5, h6⟩

end IGBlueprint.Lib.N36_1Fin
