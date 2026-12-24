import IGBlueprint.Lib.N28_2FinCo

/-!
# IG IV, Theorem 1.7: free sub-arcs

`Own x a b S`: near the arc `x '' (a, b)` the set `S` has no other points than those of this arc.
`Thin x S`: every simple arc of the path `x` has a sub-arc which is free of the rest of `S` in this sense.

`thin_arc`: a simple arc is thin. `thin_line`: a path which starts at time `0`, and is locally simple at all later
times, is thin up to any time. `Thin.union`: two thin sets together are thin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib.N28_2Fin

variable {x β : ℝ → ℂ} {a b a' b' c d : ℝ} {S S' : Set ℂ}

/-- Near the arc of `x` over `(a, b)` the set `S` lies on this arc. -/
def Own (x : ℝ → ℂ) (a b : ℝ) (S : Set ℂ) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ x '' Ioo a b ⊆ O ∧ S ∩ O ⊆ x '' Ioo a b

theorem Own.mono (h : Own x a b S) (hS : S' ⊆ S) : Own x a b S' := by
  obtain ⟨O, h1, h2, h3⟩ := h
  exact ⟨O, h1, h2, (inter_subset_inter_left O hS).trans h3⟩

theorem Own.union (h : Own x a b S) (h' : Own x a b S') : Own x a b (S ∪ S') := by
  obtain ⟨O, h1, h2, h3⟩ := h
  obtain ⟨O', h1', h2', h3'⟩ := h'
  refine ⟨O ∩ O', h1.inter h1', subset_inter h2 h2', ?_⟩
  rintro y ⟨hy | hy, hO, hO'⟩
  · exact h3 ⟨hy, hO⟩
  · exact h3' ⟨hy, hO'⟩

theorem Own.shrink (hx : Continuous x) (hi : InjOn x (Icc a b)) (h : Own x a b S) (ha : a ≤ a') (hb : b' ≤ b) :
    Own x a' b' S := by
  obtain ⟨O, h1, h2, h3⟩ := h
  have hK : IsCompact (x '' (Icc a b \ Ioo a' b')) := (isCompact_Icc.diff isOpen_Ioo).image hx
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  refine ⟨O ∩ (x '' (Icc a b \ Ioo a' b'))ᶜ, h1.inter hK.isClosed.isOpen_compl,
    subset_inter ((image_mono hsub).trans h2) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ ⟨s, ⟨hs, hs'⟩, he⟩
    exact hs' (hi hs (Ioo_subset_Icc_self (hsub ht)) he ▸ ht)
  · rintro y ⟨hy, hO, hn⟩
    obtain ⟨t, ht, rfl⟩ := h3 ⟨hy, hO⟩
    by_cases h : t ∈ Ioo a' b'
    · exact ⟨t, h, rfl⟩
    · exact absurd ⟨t, ⟨Ioo_subset_Icc_self ht, h⟩, rfl⟩ hn

/-- A closed set which misses a point of the arc misses a sub-arc. -/
theorem own_of_missed (hx : Continuous x) (hS : IsClosed S) {t : ℝ} (ht : t ∈ Ioo a b) (h : x t ∉ S) :
    ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧ Own x a' b' S := by
  have h1 : Ioo a b ∩ x ⁻¹' Sᶜ ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds ht.1 ht.2) (hx.continuousAt (hS.isOpen_compl.mem_nhds h))
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at h2
  refine ⟨t - ε, t + ε, (h2 ⟨le_rfl, by linarith⟩).1.1, by linarith, (h2 ⟨by linarith, le_rfl⟩).1.2,
    Sᶜ, hS.isOpen_compl, ?_, fun y hy => absurd hy.1 hy.2⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (h2 (Ioo_subset_Icc_self hs)).2

/-- One simple arc. -/
theorem own_arc (hx : Continuous x) (hab : a < b) (hi : InjOn x (Icc a b)) (hβ : ContinuousOn β (Icc c d))
    (hj : InjOn β (Icc c d)) : ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧ Own x a' b' (β '' Icc c d) := by
  have hcl : IsClosed (β '' Icc c d) := (isCompact_Icc.image_of_continuousOn hβ).isClosed
  by_cases hall : ∀ t ∈ Ioo a b, x t ∈ β '' Icc c d
  swap
  · push Not at hall
    obtain ⟨t, ht, h⟩ := hall
    exact own_of_missed hx hcl ht h
  -- the arc lies on the other arc; choose its times there
  obtain ⟨a', ha, hab'⟩ := exists_between hab
  obtain ⟨b', hb, hb'⟩ := exists_between hab'
  have hsub : Icc a' b' ⊆ Ioo a b := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩
  choose! σ hσ hσx using hall
  have hs : ∀ t ∈ Icc a' b', σ t ∈ Icc c d := fun t ht => hσ t (hsub ht)
  have hsx : ∀ t ∈ Icc a' b', β (σ t) = x t := fun t ht => hσx t (hsub ht)
  have hσi : InjOn σ (Icc a' b') := fun s h1 t h2 he =>
    hi (Ioo_subset_Icc_self (hsub h1)) (Ioo_subset_Icc_self (hsub h2)) (by rw [← hsx s h1, ← hsx t h2, he])
  have hσc : ContinuousOn σ (Icc a' b') := by
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    have hK : IsClosed (β '' (Icc c d ∩ Z)) :=
      ((isCompact_Icc.inter_right hZ).image_of_continuousOn (hβ.mono inter_subset_left)).isClosed
    refine ⟨x ⁻¹' (β '' (Icc c d ∩ Z)), hK.preimage hx, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨σ t, ⟨hs t h2, h1⟩, hsx t h2⟩, h2⟩
    · rintro ⟨⟨s, ⟨h1, h3⟩, h4⟩, h2⟩
      refine ⟨?_, h2⟩
      show σ t ∈ Z
      rw [← hj h1 (hs t h2) (h4.trans (hsx t h2).symm)]
      exact h3
  have hopen : IsOpen (σ '' Ioo a' b') := by
    have hle : a' ≤ b' := hb.le
    have hl : a' ∈ Icc a' b' := ⟨le_rfl, hle⟩
    have hr : b' ∈ Icc a' b' := ⟨hle, le_rfl⟩
    rcases hσc.strictMonoOn_of_injOn_Icc' hle hσi with hm | hm
    · have e : σ '' Ioo a' b' = Ioo (σ a') (σ b') := by
        refine Subset.antisymm ?_ (intermediate_value_Ioo hle hσc)
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨hm hl (Ioo_subset_Icc_self ht) ht.1, hm (Ioo_subset_Icc_self ht) hr ht.2⟩
      rw [e]; exact isOpen_Ioo
    · have e : σ '' Ioo a' b' = Ioo (σ b') (σ a') := by
        refine Subset.antisymm ?_ (intermediate_value_Ioo' hle hσc)
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨hm (Ioo_subset_Icc_self ht) hr ht.2, hm hl (Ioo_subset_Icc_self ht) ht.1⟩
      rw [e]; exact isOpen_Ioo
  have hK : IsClosed (β '' (Icc c d \ σ '' Ioo a' b')) :=
    ((isCompact_Icc.diff hopen).image_of_continuousOn (hβ.mono diff_subset)).isClosed
  refine ⟨a', b', ha, hb, hb', (β '' (Icc c d \ σ '' Ioo a' b'))ᶜ, hK.isOpen_compl, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ ⟨s, ⟨h1, h2⟩, he⟩
    have ht' := Ioo_subset_Icc_self ht
    exact h2 (hj h1 (hs t ht') (he.trans (hsx t ht').symm) ▸ mem_image_of_mem σ ht)
  · rintro _ ⟨⟨s, hs1, rfl⟩, hn⟩
    by_cases h : s ∈ σ '' Ioo a' b'
    · obtain ⟨t, ht, rfl⟩ := h
      exact ⟨t, ht, (hsx t (Ioo_subset_Icc_self ht)).symm⟩
    · exact absurd ⟨s, ⟨hs1, h⟩, rfl⟩ hn

/-- Every simple arc of `x` has a sub-arc near which `S` has no other points. -/
def Thin (x : ℝ → ℂ) (S : Set ℂ) : Prop :=
  ∀ a b, a < b → InjOn x (Icc a b) → ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧ Own x a' b' S

theorem Thin.mono (h : Thin x S) (hS : S' ⊆ S) : Thin x S' := fun a b hab hi => by
  obtain ⟨a', b', h1, h2, h3, h4⟩ := h a b hab hi
  exact ⟨a', b', h1, h2, h3, h4.mono hS⟩

theorem Thin.union (hx : Continuous x) (h : Thin x S) (h' : Thin x S') : Thin x (S ∪ S') := fun a b hab hi => by
  obtain ⟨a₁, b₁, h1, h2, h3, h4⟩ := h a b hab hi
  have hi' : InjOn x (Icc a₁ b₁) := hi.mono (Icc_subset_Icc h1.le h3.le)
  obtain ⟨a₂, b₂, k1, k2, k3, k4⟩ := h' a₁ b₁ h2 hi'
  exact ⟨a₂, b₂, h1.trans k1, k2, k3.trans h3, (h4.shrink hx hi' k1.le k3.le).union k4⟩

theorem thin_empty : Thin x ∅ := fun a b hab _ => by
  obtain ⟨a', ha, hab'⟩ := exists_between hab
  obtain ⟨b', hb, hb'⟩ := exists_between hab'
  exact ⟨a', b', ha, hb, hb', univ, isOpen_univ, subset_univ _, fun y hy => hy.1.elim⟩

theorem thin_arc (hx : Continuous x) (hβ : ContinuousOn β (Icc c d)) (hj : InjOn β (Icc c d)) :
    Thin x (β '' Icc c d) := fun _ _ hab hi => own_arc hx hab hi hβ hj

/-- A path which is locally simple on a compact set of times is thin there. -/
theorem thin_compact (hx : Continuous x) {y : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K) (hy : ∀ t ∈ K, LocArc y t) :
    Thin x (y '' K) := by
  refine hK.induction_on (p := fun s => Thin x (y '' s)) ?_ ?_ ?_ ?_
  · rw [image_empty]; exact thin_empty
  · exact fun s t hst ht => ht.mono (image_mono hst)
  · intro s t hs ht; rw [image_union]; exact hs.union hx ht
  · intro t ht
    obtain ⟨d, hd, hc, hi⟩ := hy t ht
    exact ⟨Icc (t - d) (t + d), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      thin_arc hx hc hi⟩

/-- A path which is locally simple after time `0` is thin up to any time. -/
theorem thin_line (hx : Continuous x) {y : ℝ → ℂ} (hy : Continuous y) (hl : ∀ t > 0, LocArc y t) (T : ℝ) :
    Thin x (y '' Icc 0 T) := fun a b hab hi => by
  -- a point of the arc which is not the start of the path
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ Ioo a b, x t ≠ y 0 := by
    obtain ⟨m, h1, h2⟩ := exists_between hab
    obtain ⟨n, h3, h4⟩ := exists_between h2
    by_cases h : x m = y 0
    · refine ⟨n, ⟨h1.trans h3, h4⟩, fun h' => h3.ne ?_⟩
      exact hi ⟨h1.le, h2.le⟩ ⟨(h1.trans h3).le, h4.le⟩ (h.trans h'.symm)
    · exact ⟨m, ⟨h1, h2⟩, h⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), y s ≠ x t := hy.continuousAt.eventually_ne hne.symm
  obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at h1
  have hmiss : x t ∉ y '' Icc 0 δ := by
    rintro ⟨s, hs, he⟩
    exact h1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ he
  obtain ⟨a₁, b₁, h2, h3, h4, h5⟩ := own_of_missed hx (isCompact_Icc.image hy).isClosed ht hmiss
  have hi' : InjOn x (Icc a₁ b₁) := hi.mono (Icc_subset_Icc h2.le h4.le)
  obtain ⟨a₂, b₂, k1, k2, k3, k4⟩ := thin_compact hx (K := Icc δ T) isCompact_Icc
    (fun s hs => hl s (hδ.trans_le hs.1)) a₁ b₁ h3 hi'
  refine ⟨a₂, b₂, h2.trans k1, k2, k3.trans h4,
    ((h5.shrink hx hi' k1.le k3.le).union k4).mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s δ with h | h
  · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
  · exact Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩

end IGBlueprint.PrintedP5
