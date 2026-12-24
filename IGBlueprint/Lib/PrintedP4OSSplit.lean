import IGBlueprint.Lib.PrintedP4OSCore

/-!
# Cutting finitely many arcs so that they do not cross each other

If of any two arcs one does not cross the other away from finitely many points, then after cutting all arcs at
finitely many points any two pieces are either nested or one does not cross the other.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedCore

open Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib.SectorSeparation
  IGBlueprint.Lib.ArcNonconstancy
open scoped Real

/-- Away from finitely many points, no stretch of `α` crosses the arc `β`. -/
def Apart (α β : ℝ → ℂ) : Prop :=
  ∃ Z : Set ℂ, Z.Finite ∧ ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ s ∈ Ioo a b, α s ∉ Z) →
    NonCross (β '' Icc 0 1) (α '' Icc a b) ∨ α '' Icc a b ⊆ β '' Icc 0 1

lemma NonCross.mono {A A' S : Set ℂ} (h : NonCross A S) (hA : A' ⊆ A) : NonCross A' S := fun ε hε => by
  obtain ⟨C, h1, h2, h3, h4⟩ := h ε hε
  exact ⟨C, h1, h2.mono_right hA, h3, h4⟩

/-- A stretch whose inner points miss a set does not cross it. -/
lemma nonCross_of_interior {α : ℝ → ℂ} {u v : ℝ} (huv : u < v) (hc : ContinuousOn α (Icc u v)) {B : Set ℂ}
    (hB : ∀ s ∈ Ioo u v, α s ∉ B) : NonCross B (α '' Icc u v) := by
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  set d := min (δ / 2) ((v - u) / 3) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hd1 : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd2 : d ≤ (v - u) / 3 := min_le_right _ _
  have hsub : Icc (u + d) (v - d) ⊆ Ioo u v := Icc_subset_Ioo (by linarith) (by linarith)
  refine ⟨α '' Icc (u + d) (v - d),
    isPreconnected_Icc.image _ (hc.mono (hsub.trans Ioo_subset_Icc_self)), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    exact hB s (hsub hs)
  · exact (image_mono (hsub.trans Ioo_subset_Icc_self)).trans (self_subset_thickening hε _)
  · rintro _ ⟨s, hs, rfl⟩
    set s' := max (u + d) (min s (v - d)) with hs'
    have m : s' ∈ Icc (u + d) (v - d) := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    refine mem_thickening_iff.2 ⟨α s', mem_image_of_mem α m, huc s hs s' (Ioo_subset_Icc_self (hsub m)) ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : s' ≤ s + d := max_le (by linarith [hs.1]) ((min_le_left _ _).trans (by linarith))
    have h2 : s - d ≤ s' :=
      le_trans (le_min (by linarith) (by linarith [hs.2])) (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩

/-- Consecutive cut points. -/
def Cut (T : Set ℝ) (u v : ℝ) : Prop := u ∈ T ∧ v ∈ T ∧ u < v ∧ ∀ t ∈ T, t ∉ Ioo u v

lemma Cut.disjoint {T : Set ℝ} {u v u' v' : ℝ} (h : Cut T u v) (h' : Cut T u' v') (hne : (u, v) ≠ (u', v')) :
    ∀ s ∈ Ioo u v, s ∉ Icc u' v' := by
  intro s hs hs'
  rcases lt_trichotomy u u' with h1 | h1 | h1
  · have : v ≤ u' := le_of_not_gt fun c => h.2.2.2 u' h'.1 ⟨h1, c⟩
    linarith [hs.2, hs'.1]
  · subst h1
    rcases lt_trichotomy v v' with h2 | h2 | h2
    · exact h'.2.2.2 v h.2.1 ⟨h.2.2.1, h2⟩
    · exact hne (by rw [h2])
    · exact h.2.2.2 v' h'.2.1 ⟨h'.2.2.1, h2⟩
  · have : v' ≤ u := le_of_not_gt fun c => h'.2.2.2 u h.1 ⟨h1, c⟩
    linarith [hs.1, hs'.2]

lemma exists_cut {T : Set ℝ} (hT : T.Finite) (h0 : (0 : ℝ) ∈ T) (h1 : (1 : ℝ) ∈ T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ u v, Cut T u v ∧ s ∈ Icc u v := by
  obtain ⟨u, ⟨hu, hu1, hus⟩, hmax⟩ := Set.exists_max_image (T ∩ (Iio 1 ∩ Iic s)) id
    (hT.inter_of_left _) ⟨0, h0, show (0 : ℝ) < 1 by norm_num, hs.1⟩
  obtain ⟨v, ⟨hv, huv⟩, hmin⟩ := Set.exists_min_image (T ∩ Ioi u) id (hT.inter_of_left _) ⟨1, h1, hu1⟩
  refine ⟨u, v, ⟨hu, hv, huv, fun t ht m => ?_⟩, hus, le_of_not_gt fun c => ?_⟩
  · exact absurd (hmin t ⟨ht, m.1⟩) (not_le.2 m.2)
  · exact absurd (hmax v ⟨hv, c.trans_le hs.2, le_of_lt c⟩) (not_le.2 huv)

/-- A connected stretch of `α` lying on the arc `β` and missing the images of the cut points lies in one piece
of `β` or misses it. -/
lemma piece_or_miss {α β : ℝ → ℂ} (hβc : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    {u v : ℝ} (hαc : ContinuousOn α (Ioo u v)) (hsub : α '' Ioo u v ⊆ β '' Icc 0 1) {T : Set ℝ} {u' v' : ℝ}
    (h' : Cut T u' v') (hu' : u' ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1)
    (hmiss : ∀ s ∈ Ioo u v, ∀ t ∈ T, α s ≠ β t) :
    α '' Ioo u v ⊆ β '' Icc u' v' ∨ ∀ s ∈ Ioo u v, α s ∉ β '' Icc u' v' := by
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set f : Icc (0 : ℝ) 1 → ℂ := (Icc (0 : ℝ) 1).restrict β with hf
  have hfc : Continuous f := continuousOn_iff_continuous_restrict.1 hβc
  have hfi : Function.Injective f := fun a b h => Subtype.ext (hβi a.2 b.2 h)
  have hemb := (hfc.isClosedEmbedding hfi).isEmbedding
  set W : Set ℝ := Subtype.val '' (f ⁻¹' (α '' Ioo u v)) with hW
  have hWc : IsPreconnected W := by
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    refine hemb.isInducing.isPreconnected_image.1 ?_
    have hr : α '' Ioo u v ⊆ range f := by
      intro z hz
      obtain ⟨t, ht, e⟩ := hsub hz
      exact ⟨⟨t, ht⟩, e⟩
    rw [image_preimage_eq_of_subset hr]
    exact isPreconnected_Ioo.image α hαc
  have hWT : ∀ t ∈ T, t ∉ W := by
    rintro t ht ⟨⟨t', ht'⟩, ⟨s, hs, e⟩, rfl⟩
    exact hmiss s hs t' ht e
  have mem : ∀ s ∈ Ioo u v, ∀ t ∈ Icc (0 : ℝ) 1, β t = α s → t ∈ W := by
    intro s hs t ht e
    exact ⟨⟨t, ht⟩, ⟨s, hs, e.symm⟩, rfl⟩
  have hI : Icc u' v' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu'.1 hv'.2
  by_cases h : ∃ w ∈ W, w ∈ Ioo u' v'
  · left
    obtain ⟨w, hw, hwm⟩ := h
    have : W ⊆ Ioo u' v' := by
      intro x hx
      by_contra c
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at c
      rcases c with c | c
      · exact hWT u' h'.1 (hWc.ordConnected.out hx hw ⟨c, le_of_lt hwm.1⟩)
      · exact hWT v' h'.2.1 (hWc.ordConnected.out hw hx ⟨le_of_lt hwm.2, c⟩)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, e⟩ := hsub (mem_image_of_mem α hs)
    exact ⟨t, Ioo_subset_Icc_self (this (mem s hs t ht e)), e⟩
  · right
    rintro s hs ⟨t, ht, e⟩
    have hm := mem s hs t (hI ht) e
    refine h ⟨t, hm, lt_of_le_of_ne ht.1 fun c => ?_, lt_of_le_of_ne ht.2 fun c => ?_⟩
    · exact hWT u' h'.1 (c ▸ hm)
    · exact hWT v' h'.2.1 (c ▸ hm)

variable {U : Set Sph} {F : Sph → Sph}

/-- `one_arc` for arcs which only do not cross each other away from finitely many points. -/
theorem one_arc_apart (hF : Extended F disc U) {β : ℝ → ℂ} (hβ : ∀ t, F (cpt t) = pt (β t)) (hβc : Continuous β)
    {n : ℕ} (α : Fin n → ℝ → ℂ) (hαc : ∀ i, ContinuousOn (α i) (Icc 0 1)) (hαi : ∀ i, InjOn (α i) (Icc 0 1))
    (hαU : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, pt (α i s) ∉ U) (hcov : ∀ t, ∃ i, β t ∈ α i '' Icc 0 1)
    (hap : ∀ i j, i ≠ j → Apart (α i) (α j) ∨ Apart (α j) (α i)) :
    ∃ Q : Set ℝ, Q.Finite ∧ ∀ t ∈ Ico 0 (2 * π), t ∉ Q → ∃ δ > 0, ∃ i, ∃ h : ℝ → ℝ,
      ContinuousOn h (Ioo (t - δ) (t + δ)) ∧ (StrictMonoOn h (Ioo (t - δ) (t + δ)) ∨
        StrictAntiOn h (Ioo (t - δ) (t + δ))) ∧ ∀ t' ∈ Ioo (t - δ) (t + δ), h t' ∈ Ioo (0 : ℝ) 1 ∧ α i (h t') = β t' := by
  classical
  have key : ∀ i j, ∃ Z : Set ℂ, Z.Finite ∧ (Apart (α i) (α j) → ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
      (∀ s ∈ Ioo a b, α i s ∉ Z) →
      NonCross (α j '' Icc 0 1) (α i '' Icc a b) ∨ α i '' Icc a b ⊆ α j '' Icc 0 1) := by
    intro i j
    by_cases h : Apart (α i) (α j)
    · obtain ⟨Z, hZ, hZ'⟩ := h
      exact ⟨Z, hZ, fun _ => hZ'⟩
    · exact ⟨∅, finite_empty, fun c => absurd c h⟩
  choose Z0 hZ0 hZ0' using key
  set Z : Set ℂ := (⋃ i, ⋃ j, Z0 i j) ∪ ⋃ i, {α i 0, α i 1} with hZ
  have hZf : Z.Finite :=
    (finite_iUnion fun i => finite_iUnion fun j => hZ0 i j).union (finite_iUnion fun i => toFinite _)
  set T : Fin n → Set ℝ := fun i => Icc 0 1 ∩ α i ⁻¹' Z with hT
  have hTf : ∀ i, (T i).Finite := fun i =>
    Set.Finite.of_finite_image (hZf.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2))
      ((hαi i).mono inter_subset_left)
  have hT0 : ∀ i, (0 : ℝ) ∈ T i := fun i =>
    ⟨by norm_num, Or.inr (mem_iUnion.2 ⟨i, Or.inl rfl⟩)⟩
  have hT1 : ∀ i, (1 : ℝ) ∈ T i := fun i =>
    ⟨by norm_num, Or.inr (mem_iUnion.2 ⟨i, Or.inr rfl⟩)⟩
  set K := Σ i : Fin n, {p : ℝ × ℝ // Cut (T i) p.1 p.2} with hK
  have hKf : ∀ i, Finite {p : ℝ × ℝ // Cut (T i) p.1 p.2} := fun i => by
    have : {p : ℝ × ℝ | Cut (T i) p.1 p.2}.Finite :=
      ((hTf i).prod (hTf i)).subset fun p hp => ⟨hp.1, hp.2.1⟩
    exact this.to_subtype
  haveI : Finite K := by rw [hK]; infer_instance
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  set γ : K → ℝ → ℂ := fun k s => α k.1 (k.2.1.1 + s * (k.2.1.2 - k.2.1.1)) with hγ
  have huv : ∀ k : K, k.2.1.1 < k.2.1.2 := fun k => k.2.2.2.2.1
  have h01 : ∀ k : K, k.2.1.1 ∈ Icc (0 : ℝ) 1 ∧ k.2.1.2 ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨k.2.2.1.1, k.2.2.2.1.1⟩
  have hsub : ∀ k : K, Icc k.2.1.1 k.2.1.2 ⊆ Icc (0 : ℝ) 1 := fun k => Icc_subset_Icc (h01 k).1.1 (h01 k).2.2
  have haff : ∀ k : K, ∀ s ∈ Icc (0 : ℝ) 1, k.2.1.1 + s * (k.2.1.2 - k.2.1.1) ∈ Icc k.2.1.1 k.2.1.2 := by
    intro k s hs
    have := huv k
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have himg : ∀ k : K, γ k '' Icc 0 1 = α k.1 '' Icc k.2.1.1 k.2.1.2 := by
    intro k
    have hd : 0 < k.2.1.2 - k.2.1.1 := sub_pos.2 (huv k)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, haff k s hs, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(x - k.2.1.1) / (k.2.1.2 - k.2.1.1), ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le,
        (div_le_one hd).2 (by linarith [hx.2])⟩, ?_⟩
      simp only [hγ]
      rw [div_mul_cancel₀ _ hd.ne']
      ring_nf
  have hγc : ∀ k, ContinuousOn (γ k) (Icc 0 1) := fun k =>
    (hαc k.1).comp (by fun_prop) fun s hs => hsub k (haff k s hs)
  have hγi : ∀ k, InjOn (γ k) (Icc 0 1) := by
    intro k s hs s' hs' h
    have := hαi k.1 (hsub k (haff k s hs)) (hsub k (haff k s' hs')) h
    have hd : k.2.1.2 - k.2.1.1 ≠ 0 := (sub_pos.2 (huv k)).ne'
    exact mul_right_cancel₀ hd (add_left_cancel this)
  -- inner points of a piece are not cut points
  have hZm : ∀ k : K, ∀ s ∈ Ioo k.2.1.1 k.2.1.2, α k.1 s ∉ Z := by
    intro k s hs c
    exact k.2.2.2.2.2 s ⟨hsub k (Ioo_subset_Icc_self hs), c⟩ hs
  have inner : ∀ k : K, ∀ B : Set ℂ, (∀ s ∈ Ioo k.2.1.1 k.2.1.2, α k.1 s ∉ B) →
      NonCross B (α k.1 '' Icc k.2.1.1 k.2.1.2) := fun k B h =>
    nonCross_of_interior (huv k) ((hαc k.1).mono (hsub k)) h
  have two : ∀ k l : K, k.1 ≠ l.1 → Apart (α k.1) (α l.1) →
      NonCross (α l.1 '' Icc l.2.1.1 l.2.1.2) (α k.1 '' Icc k.2.1.1 k.2.1.2) ∨
        α k.1 '' Icc k.2.1.1 k.2.1.2 ⊆ α l.1 '' Icc l.2.1.1 l.2.1.2 := by
    intro k l _ h
    have hz0 : ∀ s ∈ Ioo k.2.1.1 k.2.1.2, α k.1 s ∉ Z0 k.1 l.1 := fun s hs c =>
      hZm k s hs (Or.inl (mem_iUnion.2 ⟨k.1, mem_iUnion.2 ⟨l.1, c⟩⟩))
    rcases hZ0' k.1 l.1 h _ _ (h01 k).1.1 (huv k) (h01 k).2.2 hz0 with h1 | h1
    · exact Or.inl (h1.mono (image_mono (hsub l)))
    have hoo : Ioo k.2.1.1 k.2.1.2 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans (hsub k)
    rcases piece_or_miss (hαc l.1) (hαi l.1) ((hαc k.1).mono hoo)
      ((image_mono Ioo_subset_Icc_self).trans h1) l.2.2 (h01 l).1 (h01 l).2
      (fun s hs t ht c => hZm k s hs (c ▸ ht.2)) with h2 | h2
    · right
      have hcl : closure (Ioo k.2.1.1 k.2.1.2) = Icc k.2.1.1 k.2.1.2 := closure_Ioo (huv k).ne
      have hQ : IsClosed (α l.1 '' Icc l.2.1.1 l.2.1.2) :=
        (isCompact_Icc.image_of_continuousOn ((hαc l.1).mono (hsub l))).isClosed
      rw [← hcl]
      exact (ContinuousOn.image_closure (hcl ▸ (hαc k.1).mono (hsub k))).trans (closure_minimal h2 hQ)
    · exact Or.inl (inner k _ h2)
  have hnc : ∀ a b : Fin m, a ≠ b →
      NonCross (γ (e.symm a) '' Icc 0 1) (γ (e.symm b) '' Icc 0 1) ∨
        NonCross (γ (e.symm b) '' Icc 0 1) (γ (e.symm a) '' Icc 0 1) ∨
        γ (e.symm a) '' Icc 0 1 ⊆ γ (e.symm b) '' Icc 0 1 ∨
        γ (e.symm b) '' Icc 0 1 ⊆ γ (e.symm a) '' Icc 0 1 := by
    intro a b hab
    have hkl : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    generalize e.symm a = k at hkl ⊢
    generalize e.symm b = l at hkl ⊢
    rw [himg k, himg l]
    by_cases hi : k.1 = l.1
    · obtain ⟨i, ⟨u, v⟩, hk⟩ := k
      obtain ⟨j, ⟨u', v'⟩, hl⟩ := l
      dsimp only at hi ⊢
      subst hi
      have hne : (u, v) ≠ (u', v') := by
        intro h
        cases h
        exact hkl rfl
      refine Or.inr (Or.inl (inner ⟨i, ⟨u, v⟩, hk⟩ _ fun s hs => ?_))
      rintro ⟨x, hx, ex⟩
      have m1 : x ∈ Icc (0 : ℝ) 1 := hsub ⟨i, ⟨u', v'⟩, hl⟩ hx
      have m2 : s ∈ Icc (0 : ℝ) 1 := hsub ⟨i, ⟨u, v⟩, hk⟩ (Ioo_subset_Icc_self hs)
      exact Cut.disjoint hk hl hne s hs (hαi i m1 m2 ex ▸ hx)
    rcases hap _ _ hi with h | h
    · rcases two k l hi h with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · rcases two l k (Ne.symm hi) h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr h1))
  have hcov' : ∀ t, ∃ a : Fin m, β t ∈ γ (e.symm a) '' Icc 0 1 := by
    intro t
    obtain ⟨i, s, hs, es⟩ := hcov t
    obtain ⟨u, v, hc, hm⟩ := exists_cut (hTf i) (hT0 i) (hT1 i) hs
    refine ⟨e ⟨i, ⟨u, v⟩, hc⟩, ?_⟩
    rw [e.symm_apply_apply, himg]
    exact ⟨s, hm, es⟩
  obtain ⟨Q, hQ, h⟩ := one_arc hF hβ hβc (fun a => γ (e.symm a)) (fun a => hγc _) (fun a => hγi _)
    (fun a s hs => hαU _ _ (hsub _ (haff _ s hs))) hcov' hnc
  refine ⟨Q, hQ, fun t ht htQ => ?_⟩
  obtain ⟨δ, hδ, a, g, hgc, hgm, hg⟩ := h t ht htQ
  set k := e.symm a with hk
  have hd : 0 < k.2.1.2 - k.2.1.1 := sub_pos.2 (huv k)
  refine ⟨δ, hδ, k.1, fun x => k.2.1.1 + g x * (k.2.1.2 - k.2.1.1),
    continuousOn_const.add (hgc.mul continuousOn_const), ?_, fun t' ht' => ?_⟩
  · rcases hgm with hm | hm
    · exact Or.inl fun x hx y hy hxy => by
        have := mul_lt_mul_of_pos_right (hm hx hy hxy) hd
        exact add_lt_add_right this _
    · exact Or.inr fun x hx y hy hxy => by
        have := mul_lt_mul_of_pos_right (hm hx hy hxy) hd
        exact add_lt_add_right this _
  · obtain ⟨⟨g0, g1⟩, ge⟩ := hg t' ht'
    refine ⟨⟨?_, ?_⟩, ge⟩
    · have := mul_pos g0 hd
      linarith [(h01 k).1.1]
    · have := mul_lt_mul_of_pos_right g1 hd
      linarith [(h01 k).2.2]

end IGBlueprint.PrintedIV.OneSidedCore
