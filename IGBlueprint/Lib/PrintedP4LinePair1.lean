import IGBlueprint.Lib.PrintedR6
import IGBlueprint.Lib.PrintedP4NarrowGap
import InteractingSLE.Spec.AuditFix.StrongCross

/-!
# Two boundary lines share only finitely many stretches

For two boundary lines with a narrow angle gap, the set of parameters of the first passage at which it is on
the second one has an interior with finite frontier.

At different angles no stretch of one line lies on the other: lines whose angles are ordered as their starts
have no common arc, and lines which cross have none after their first contact. At one angle two lines which
meet go on together, so the times at which the first line is on a piece of the second one form
two intervals at most.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N5_2 (Regular)
open IGBlueprint.Lib.PrintedR6

/-! ### Sets of reals with a finite frontier -/

private theorem finite_frontier_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    (frontier I).Finite := by
  have key : ∀ a b c : ℝ, a < b → b < c → a ∈ frontier I → b ∈ frontier I → c ∈ frontier I → False := by
    intro a b c hab hbc ha hb hc
    have hsub : Ioo a c ⊆ I := by
      intro z hz
      obtain ⟨p, hp, hpI⟩ := mem_closure_iff.1 ha.1 (Iio z) isOpen_Iio hz.1
      obtain ⟨q, hq, hqI⟩ := mem_closure_iff.1 hc.1 (Ioi z) isOpen_Ioi hz.2
      exact hI.out hpI hqI ⟨le_of_lt hp, le_of_lt hq⟩
    exact hb.2 (interior_maximal hsub isOpen_Ioo ⟨hab, hbc⟩)
  have hcov : frontier I ⊆ {x | x ∈ frontier I ∧ ∀ y ∈ frontier I, x ≤ y} ∪
      {x | x ∈ frontier I ∧ ∀ y ∈ frontier I, y ≤ x} := by
    intro b hb
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hc
    obtain ⟨a, ha, hab⟩ := hc.1 hb
    obtain ⟨c, hc', hbc⟩ := hc.2 hb
    exact key a b c hab hbc ha hb hc'
  refine Finite.subset (Finite.union ?_ ?_) hcov
  · exact Subsingleton.finite fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  · exact Subsingleton.finite fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

private theorem finite_frontier_union {A B : Set ℝ} (hA : (frontier A).Finite) (hB : (frontier B).Finite) :
    (frontier (A ∪ B)).Finite :=
  (hA.union hB).subset ((frontier_union_subset A B).trans
    (union_subset_union inter_subset_left inter_subset_right))

private theorem finite_frontier_interior {A : Set ℝ} (hA : (frontier A).Finite) :
    (frontier (interior A)).Finite :=
  hA.subset frontier_interior_subset

private theorem ordConnected_image {f : ℝ≥0 → ℝ} (hf : Continuous f) {F : Set ℝ≥0} (hF : F.OrdConnected) :
    (f '' F).OrdConnected :=
  (hF.isPreconnected.image f hf.continuousOn).ordConnected

/-! ### A stretch of one path on another one -/

variable {α β : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞}

private theorem compact_preimage (hr : Regular β ξ) {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ξ ∧ β r ∈ K} := by
  have hD : IsClosed {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ξ} :=
    isClosed_le ENNReal.continuous_coe continuous_const
  have hcl : IsClosed {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ξ ∧ β r ∈ K} :=
    hr.1.preimage_isClosed_of_isClosed hD hK.isClosed
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ξ → β r ∈ K → r ≤ M := by
    by_cases hξ : ξ = ⊤
    · have hpt : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
      have hpole : pole ∈ (pt '' K)ᶜ := by
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((hr.2 hξ).eventually (hpt.isOpen_compl.mem_nhds hpole))
      refine ⟨M, fun r _ hrK => le_of_not_ge fun h => hM r h ⟨β r, hrK, rfl⟩⟩
    · refine ⟨ξ.toNNReal, fun r h _ => ?_⟩
      rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hξ]
  exact (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).of_isClosed_subset hcl
    fun r h => ⟨bot_le, hM r h.1 h.2⟩

/-- If a stretch of `α` lies on `β`, then a stretch of `α` is a stretch of `β`, both ending before the
lifetimes. -/
private theorem common_stretch (hα : ContinuousOn α {t | (t : ℝ≥0∞) ≤ ζ})
    (hiα : InjOn α {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) (hβ : Regular β ξ)
    (hiβ : InjOn β {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξ}) {p q : ℝ≥0} (hpq : p < q) (hq : (q : ℝ≥0∞) < ζ)
    (hsub : α '' Icc p q ⊆ β '' {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ξ}) :
    ∃ p₁ q₁ p₂ q₂ : ℝ≥0, p₁ < q₁ ∧ (q₁ : ℝ≥0∞) < ζ ∧ p₂ < q₂ ∧ (q₂ : ℝ≥0∞) < ξ ∧
      α '' Icc p₁ q₁ = β '' Icc p₂ q₂ := by
  have hle : ∀ t : ℝ≥0, t ≤ q → (t : ℝ≥0∞) ≤ ζ := fun t ht => (ENNReal.coe_le_coe.2 ht).trans hq.le
  -- avoid the end point of `β`
  obtain ⟨p₁, q₁, h1, h2, h3, hend⟩ : ∃ p₁ q₁ : ℝ≥0, p ≤ p₁ ∧ p₁ < q₁ ∧ q₁ ≤ q ∧
      ∀ t ∈ Icc p₁ q₁, ∀ r : ℝ≥0, (r : ℝ≥0∞) = ξ → α t ≠ β r := by
    by_cases hc : ∃ t ∈ Icc p q, ∃ r : ℝ≥0, (r : ℝ≥0∞) = ξ ∧ α t = β r
    swap
    · exact ⟨p, q, le_rfl, hpq, le_rfl, fun t ht r hr he => hc ⟨t, ht, r, hr, he⟩⟩
    obtain ⟨t₀, ht₀, r₀, hr₀, he₀⟩ := hc
    have huniq : ∀ t : ℝ≥0, t ≤ q → t ≠ t₀ → ∀ r : ℝ≥0, (r : ℝ≥0∞) = ξ → α t ≠ β r := by
      intro t ht hne r hr he
      have : r = r₀ := ENNReal.coe_injective (hr.trans hr₀.symm)
      exact hne (hiα (hle t ht) (hle t₀ ht₀.2) (by rw [he, he₀, this]))
    rcases ht₀.1.lt_or_eq with h | h
    · obtain ⟨m, hm1, hm2⟩ := exists_between h
      have hmq : m ≤ q := hm2.le.trans ht₀.2
      exact ⟨p, m, le_rfl, hm1, hmq, fun t ht => huniq t (ht.2.trans hmq) (ht.2.trans_lt hm2).ne⟩
    · obtain ⟨m, hm1, hm2⟩ := exists_between hpq
      exact ⟨m, q, hm1.le, hm2, le_rfl, fun t ht => huniq t ht.2 (by rw [← h]; exact (hm1.trans_le ht.1).ne')⟩
  have hI : ∀ t ∈ Icc p₁ q₁, (t : ℝ≥0∞) ≤ ζ := fun t ht => hle t (ht.2.trans h3)
  set K := α '' Icc p₁ q₁ with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hα.mono hI)
  set S := {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ξ ∧ β r ∈ K} with hSdef
  have hS : IsCompact S := compact_preimage hβ hK
  have himg : β '' S = K := by
    refine Subset.antisymm (by rintro z ⟨r, hr, rfl⟩; exact hr.2) ?_
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨r, hr, he⟩ := hsub (mem_image_of_mem α (show t ∈ Icc p q from ⟨h1.trans ht.1, ht.2.trans h3⟩))
    exact ⟨r, ⟨hr, he ▸ mem_image_of_mem α ht⟩, he⟩
  -- the inverse of `β` on the common arc is continuous
  set g : ℂ → ℝ≥0 := Function.invFunOn β S with hgdef
  have hg : ∀ r ∈ S, g (β r) = r := fun r hr =>
    (hiβ.mono fun s hs => hs.1).leftInvOn_invFunOn hr
  have hgc : ContinuousOn g K := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨β '' (S ∩ C), ?_, ?_⟩
    · exact ((hS.inter_right hC).image_of_continuousOn (hβ.1.mono fun r hr => hr.1.1)).isClosed
    · ext z
      constructor
      · rintro ⟨hzC, hzK⟩
        rw [← himg] at hzK
        obtain ⟨r, hr, rfl⟩ := hzK
        rw [mem_preimage, hg r hr] at hzC
        exact ⟨mem_image_of_mem β ⟨hr, hzC⟩, himg ▸ mem_image_of_mem β hr⟩
      · rintro ⟨⟨r, hr, rfl⟩, hzK⟩
        exact ⟨by rw [mem_preimage, hg r hr.1]; exact hr.2, hzK⟩
  have hSg : (g ∘ α) '' Icc p₁ q₁ = S := by
    rw [image_comp, ← hKdef, ← himg, image_image]
    exact (image_congr hg).trans (image_id' S)
  have hSc : IsConnected S := by
    rw [← hSg]
    exact (isConnected_Icc h2.le).image _ (hgc.comp (hα.mono hI) (mapsTo_image α _))
  have hSI : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact hSc hS
  have hmemS : sInf S ≤ sSup S := nonempty_Icc.1 (hSI ▸ hSc.nonempty)
  have hsup : sSup S ∈ S := by
    have : sSup S ∈ Icc (sInf S) (sSup S) := ⟨hmemS, le_rfl⟩
    rwa [← hSI] at this
  have hlt : sInf S < sSup S := by
    refine hmemS.lt_of_ne fun he => ?_
    have h1S : (g ∘ α) p₁ ∈ S := hSg ▸ mem_image_of_mem _ (left_mem_Icc.2 h2.le)
    have h2S : (g ∘ α) q₁ ∈ S := hSg ▸ mem_image_of_mem _ (right_mem_Icc.2 h2.le)
    have hone : ∀ r ∈ S, r = sInf S := by
      intro r hr
      rw [hSI] at hr
      exact le_antisymm (hr.2.trans_eq he.symm) hr.1
    have hback : ∀ z ∈ K, β (g z) = z := by
      intro z hz
      rw [← himg] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      rw [hg r hr]
    have e : α p₁ = α q₁ := by
      have a1 := hback (α p₁) (mem_image_of_mem α (left_mem_Icc.2 h2.le))
      have a2 := hback (α q₁) (mem_image_of_mem α (right_mem_Icc.2 h2.le))
      rw [← a1, ← a2]
      exact congrArg β ((hone _ h1S).trans (hone _ h2S).symm)
    exact h2.ne (hiα (hI p₁ (left_mem_Icc.2 h2.le)) (hI q₁ (right_mem_Icc.2 h2.le)) e)
  refine ⟨p₁, q₁, sInf S, sSup S, h2, (ENNReal.coe_le_coe.2 h3).trans_lt hq, hlt, ?_, ?_⟩
  · refine hsup.1.lt_of_ne fun he => ?_
    obtain ⟨t, ht, e⟩ := hsup.2
    exact hend t ht _ he e
  · rw [← hSI, himg]

/-! ### The passages -/

/-- The part of the proof on one sample: it is enough that no stretch of the first line lies on the second
one, or that the two lines go on together after a contact. -/
private theorem finite_stretches_of_passages {A B : Passage} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hA : (∀ x y : ℝ, A.pos x = A.pos y) ∨ Nonempty (Clocked A η₁ ζ₁))
    (hB : (∀ x y : ℝ, B.pos x = B.pos y) ∨ Nonempty (Clocked B η₂ ζ₂))
    (i₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁}) (i₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂})
    (hcase : (∀ p q : ℝ≥0, p < q → (q : ℝ≥0∞) < ζ₁ →
        ¬ η₁ '' Icc p q ⊆ η₂ '' {r : ℝ≥0 | (r : ℝ≥0∞) ≤ ζ₂}) ∨
      (∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
        AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)) :
    (frontier (interior {s | s ∈ Ioo (0 : ℝ) 1 ∧ A.pos s ∈ B.pos '' Ioo (0 : ℝ) 1})).Finite := by
  set S := {s | s ∈ Ioo (0 : ℝ) 1 ∧ A.pos s ∈ B.pos '' Ioo (0 : ℝ) 1} with hSdef
  have hIoo : (frontier (Ioo (0 : ℝ) 1)).Finite := finite_frontier_of_ordConnected ordConnected_Ioo
  rcases hA with hA | ⟨⟨C₁⟩⟩
  · refine finite_frontier_interior ?_
    by_cases h : ∃ s, s ∈ S
    · obtain ⟨s₀, hs₀⟩ := h
      have : S = Ioo (0 : ℝ) 1 :=
        Subset.antisymm (fun s hs => hs.1) fun s hs => ⟨hs, hA s₀ s ▸ hs₀.2⟩
      rwa [this]
    · have : S = ∅ := eq_empty_of_forall_notMem fun s hs => h ⟨s, hs⟩
      simp [this]
  have hsurj : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, C₁.σ t = s := fun s hs => C₁.surj s hs.1.le hs.2
  by_cases hBc : ∀ x y : ℝ, B.pos x = B.pos y
  · refine finite_frontier_interior (finite_frontier_of_ordConnected (ordConnected_iff.2 ?_))
    intro a ha b hb _ c hc
    have hw : ∀ s ∈ S, A.pos s = B.pos 0 := by
      intro s hs
      obtain ⟨x, -, hx⟩ := hs.2
      rw [← hx, hBc x 0]
    have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
    refine ⟨hc01, ?_⟩
    have : A.pos c = B.pos 0 := by
      rcases hc.1.lt_or_eq with h1 | h1
      swap
      · rw [← h1]; exact hw a ha
      rcases hc.2.lt_or_eq with h2 | h2
      swap
      · rw [h2]; exact hw b hb
      obtain ⟨ta, hta⟩ := hsurj a ha.1
      obtain ⟨tb, htb⟩ := hsurj b hb.1
      obtain ⟨tc, htc⟩ := hsurj c hc01
      have l1 : ta ≤ tc := le_of_not_gt fun h => by
        have := C₁.mono h.le
        rw [htc, hta] at this
        linarith
      have l2 : tc ≤ tb := le_of_not_gt fun h => by
        have := C₁.mono h.le
        rw [htc, htb] at this
        linarith
      have ea : η₁ (clip ζ₁ ta) = B.pos 0 := by rw [← C₁.pos, hta]; exact hw a ha
      have eb : η₁ (clip ζ₁ tb) = B.pos 0 := by rw [← C₁.pos, htb]; exact hw b hb
      have eab : clip ζ₁ ta = clip ζ₁ tb :=
        i₁ (clip_le_life _ _) (clip_le_life _ _) (ea.trans eb.symm)
      have eac : clip ζ₁ tc = clip ζ₁ ta :=
        le_antisymm ((monotone_clip _ l2).trans_eq eab.symm) (monotone_clip _ l1)
      rw [← htc, C₁.pos, eac, ea]
    rw [this, hBc 0 (1 / 2)]
    exact mem_image_of_mem B.pos (by norm_num)
  obtain ⟨C₂⟩ := hB.resolve_left hBc
  set K := B.pos '' Ioo (0 : ℝ) 1 with hKdef
  -- the second passage runs over an interval of times of `η₂`
  set R := clip ζ₂ '' (C₂.σ ⁻¹' Ioo (0 : ℝ) 1) with hRdef
  have hRK : η₂ '' R = K := by
    rw [hRdef, image_image]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨C₂.σ t, ht, C₂.pos t⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, rfl⟩ := C₂.surj s hs.1.le hs.2
      exact ⟨t, hs, (C₂.pos t).symm⟩
  have hRζ : ∀ r ∈ R, (r : ℝ≥0∞) ≤ ζ₂ := by
    rintro r ⟨t, -, rfl⟩
    exact clip_le_life _ _
  have hRo : R.OrdConnected :=
    ((ordConnected_Ioo.preimage_mono C₂.mono).isPreconnected.image _
      (continuous_clip ζ₂).continuousOn).ordConnected
  -- the initial and the final part of the first passage
  set J := C₁.σ '' {t : ℝ≥0 | (t : ℝ≥0∞) < ζ₁} with hJdef
  set T := Ioo (0 : ℝ) 1 \ J with hTdef
  set E := {t : ℝ≥0 | (t : ℝ≥0∞) < ζ₁ ∧ η₁ t ∈ K} with hEdef
  have hpos : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ₁ → A.pos (C₁.σ t) = η₁ t := fun t ht => by
    rw [C₁.pos, clip_of_le ht.le]
  have hsplit : S = (Ioo (0 : ℝ) 1 ∩ C₁.σ '' E) ∪ (S ∩ T) := by
    ext s
    constructor
    · intro hs
      by_cases hsJ : s ∈ J
      · obtain ⟨t, ht, rfl⟩ := hsJ
        exact Or.inl ⟨hs.1, t, ⟨ht, hpos t ht ▸ hs.2⟩, rfl⟩
      · exact Or.inr ⟨hs, hs.1, hsJ⟩
    · rintro (⟨h01, t, ht, rfl⟩ | h)
      · exact ⟨h01, (hpos t ht.1).symm ▸ ht.2⟩
      · exact h.1
  have hTo : T.OrdConnected := by
    refine ordConnected_iff.2 fun a ha b hb _ c hc => ?_
    have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
    refine ⟨hc01, fun hcJ => ?_⟩
    rcases hc.1.lt_or_eq with h1 | h1
    swap
    · exact ha.2 (h1 ▸ hcJ)
    obtain ⟨tc, htc, hσc⟩ := hcJ
    obtain ⟨ta, hta⟩ := hsurj a ha.1
    refine ha.2 ⟨ta, ?_, hta⟩
    have : ta ≤ tc := le_of_not_gt fun h => by
      have := C₁.mono h.le
      rw [hσc, hta] at this
      linarith
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 this) htc
  have hST : (frontier (S ∩ T)).Finite := by
    by_cases h : ∃ s, s ∈ S ∩ T
    · obtain ⟨s₀, hs₀⟩ := h
      have hfin : ∀ s ∈ T, ∀ t, C₁.σ t = s → ζ₁ ≤ t := fun s hs t ht =>
        le_of_not_gt fun h => hs.2 ⟨t, h, ht⟩
      have hconst : ∀ s ∈ T, A.pos s = A.pos s₀ := by
        intro s hs
        obtain ⟨t, ht⟩ := hsurj s hs.1
        obtain ⟨t₀, ht₀⟩ := hsurj s₀ hs₀.2.1
        have e : clip ζ₁ t = clip ζ₁ t₀ := by
          refine ENNReal.coe_injective ?_
          rw [coe_clip, coe_clip, min_eq_left (hfin s hs t ht), min_eq_left (hfin s₀ hs₀.2 t₀ ht₀)]
        rw [← ht, ← ht₀, C₁.pos, C₁.pos, e]
      have : S ∩ T = T :=
        Subset.antisymm inter_subset_right fun s hs => ⟨⟨hs.1, (hconst s hs).symm ▸ hs₀.1.2⟩, hs⟩
      rw [this]
      exact finite_frontier_of_ordConnected hTo
    · have : S ∩ T = ∅ := eq_empty_of_forall_notMem fun s hs => h ⟨s, hs⟩
      simp [this]
  rcases hcase with hno | hmer
  · -- no stretch of the first line lies on the second one
    have hint : interior S ⊆ interior (S ∩ T) := by
      refine interior_maximal (fun s hs => ⟨interior_subset hs, (interior_subset hs : s ∈ S).1, ?_⟩)
        isOpen_interior
      rintro ⟨t, ht, rfl⟩
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hs)
      have h01 : C₁.σ t ∈ Ioo (0 : ℝ) 1 := (interior_subset hs : C₁.σ t ∈ S).1
      obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hlu.1 h01.1)
      obtain ⟨b, hb1, hb2⟩ := exists_between ha2
      have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt ha1, ha2.trans h01.2⟩
      have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha01.1.trans hb1, hb2.trans h01.2⟩
      obtain ⟨ta, hta⟩ := hsurj a ha01
      obtain ⟨tb, htb⟩ := hsurj b hb01
      have hab : ta < tb := lt_of_not_ge fun h => by
        have := C₁.mono h
        rw [hta, htb] at this
        linarith
      have htbt : tb ≤ t := le_of_not_gt fun h => by
        have := C₁.mono h.le
        rw [htb] at this
        linarith
      have htbζ : (tb : ℝ≥0∞) < ζ₁ := (ENNReal.coe_le_coe.2 htbt).trans_lt ht
      refine hno ta tb hab htbζ ?_
      rintro z ⟨v, hv, rfl⟩
      have hvζ : (v : ℝ≥0∞) < ζ₁ := (ENNReal.coe_le_coe.2 hv.2).trans_lt htbζ
      have hσv : C₁.σ v ∈ S := by
        refine interior_subset (hsub ⟨?_, ?_⟩)
        · have := C₁.mono hv.1
          rw [hta] at this
          exact ((le_max_left _ _).trans_lt ha1).trans_le this
        · have := C₁.mono hv.2
          rw [htb] at this
          exact this.trans_lt (hb2.trans hlu.2)
      have hmem : A.pos (C₁.σ v) ∈ K := hσv.2
      rw [hpos v hvζ, ← hRK] at hmem
      obtain ⟨r, hr, he⟩ := hmem
      exact ⟨r, hRζ r hr, he⟩
    have : interior S = interior (S ∩ T) :=
      Subset.antisymm hint (interior_mono inter_subset_left)
    rw [this]
    exact finite_frontier_interior hST
  · -- the two lines go on together after a contact
    refine finite_frontier_interior ?_
    rw [hsplit]
    refine finite_frontier_union ?_ hST
    -- the times at which the first line is at the end point of the second one
    set W := {w : ℝ≥0 | (w : ℝ≥0∞) ≤ ζ₁ ∧ ∃ r : ℝ≥0, (r : ℝ≥0∞) = ζ₂ ∧ η₁ w = η₂ r} with hWdef
    have hW : W.Subsingleton := by
      rintro w ⟨hw, r, hr, he⟩ w' ⟨hw', r', hr', he'⟩
      have : r = r' := ENNReal.coe_injective (hr.trans hr'.symm)
      exact i₁ hw hw' (by rw [he, he', this])
    have hconv : ∀ t ∈ E, ∀ t' ∈ E, (∀ w ∈ W, t ≤ w → t' ≤ w) → ∀ v ∈ Icc t t', v ∈ E := by
      intro t ht t' ht' hw v hv
      have hvζ : (v : ℝ≥0∞) < ζ₁ := (ENNReal.coe_le_coe.2 hv.2).trans_lt ht'.1
      have m1 : η₁ t ∈ η₂ '' R := by rw [hRK]; exact ht.2
      have m2 : η₁ t' ∈ η₂ '' R := by rw [hRK]; exact ht'.2
      obtain ⟨r, hr, e1⟩ := m1
      obtain ⟨r', hr', e2⟩ := m2
      obtain ⟨a, c, hta, haζ, hrc, hcζ, hend, e, he⟩ :=
        hmer t r ht.1.le (hRζ r hr) e1.symm
      have ht'a : (t' : ℝ≥0∞) ≤ a := by
        by_contra hlt
        rw [not_le] at hlt
        have haζ' : a < ζ₁ := hlt.trans ht'.1
        have hc : c = ζ₂ := hend.resolve_left haζ'.ne
        have hafin : a ≠ ⊤ := (hlt.trans_le le_top).ne
        set a' := a.toNNReal with ha'def
        have ha' : (a' : ℝ≥0∞) = a := ENNReal.coe_toNNReal hafin
        have hta' : t ≤ a' := by rwa [← ENNReal.coe_le_coe, ha']
        -- the end of the common stretch is the end of the second line
        set top : {s : ℝ≥0 // t ≤ s ∧ (s : ℝ≥0∞) ≤ a} := ⟨a', hta', ha'.le⟩ with htop
        have hmax : ∀ y : {s : ℝ≥0 // r ≤ s ∧ (s : ℝ≥0∞) ≤ c}, y ≤ e top := by
          intro y
          have : e.symm y ≤ top := by
            show (e.symm y).1 ≤ a'
            rw [← ENNReal.coe_le_coe, ha']
            exact (e.symm y).2.2
          have := e.monotone this
          rwa [e.apply_symm_apply] at this
        have hcle : c ≤ ((e top).1 : ℝ≥0∞) := by
          by_contra hcc
          rw [not_le] at hcc
          obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcc
          have hd : r ≤ d := (e top).2.1.trans (ENNReal.coe_lt_coe.1 hd1).le
          exact absurd (hmax ⟨d, hd, hd2.le⟩) (not_le.2 (ENNReal.coe_lt_coe.1 hd1))
        have hec : ((e top).1 : ℝ≥0∞) = ζ₂ := (le_antisymm (e top).2.2 hcle).trans hc
        have haW : a' ∈ W := ⟨ha'.le.trans haζ, (e top).1, hec, (he top).symm⟩
        have := hw a' haW hta'
        rw [← ENNReal.coe_le_coe, ha'] at this
        exact absurd hlt (not_lt.2 this)
      have htt' : t ≤ t' := hv.1.trans hv.2
      set x0 : {s : ℝ≥0 // t ≤ s ∧ (s : ℝ≥0∞) ≤ a} := ⟨t, le_rfl, hta⟩ with hx0
      set x1 : {s : ℝ≥0 // t ≤ s ∧ (s : ℝ≥0∞) ≤ a} := ⟨t', htt', ht'a⟩ with hx1
      set xv : {s : ℝ≥0 // t ≤ s ∧ (s : ℝ≥0∞) ≤ a} :=
        ⟨v, hv.1, (ENNReal.coe_le_coe.2 hv.2).trans ht'a⟩ with hxv
      have hex0 : (e x0).1 = r := by
        have h1 : e x0 ≤ ⟨r, le_rfl, hrc⟩ := by
          have : x0 ≤ e.symm ⟨r, le_rfl, hrc⟩ := (e.symm _).2.1
          have := e.monotone this
          rwa [e.apply_symm_apply] at this
        exact le_antisymm h1 (e x0).2.1
      have hex1 : (e x1).1 = r' :=
        i₂ ((e x1).2.2.trans hcζ) (hRζ r' hr') ((he x1).trans e2.symm)
      have m0 : (e x0).1 ≤ (e xv).1 := e.monotone (show x0 ≤ xv from hv.1)
      have m1 : (e xv).1 ≤ (e x1).1 := e.monotone (show xv ≤ x1 from hv.2)
      have hmem : (e xv).1 ∈ R := hRo.out hr hr' ⟨hex0.symm.le.trans m0, m1.trans hex1.le⟩
      refine ⟨hvζ, ?_⟩
      rw [← hRK]
      exact ⟨_, hmem, he xv⟩
    have hF : ∀ F : Set ℝ≥0, F.OrdConnected → (frontier (Ioo (0 : ℝ) 1 ∩ C₁.σ '' F)).Finite :=
      fun F hF => finite_frontier_of_ordConnected
        (ordConnected_Ioo.inter (ordConnected_image C₁.cont hF))
    have hE : E = {t | t ∈ E ∧ ∀ w ∈ W, t ≤ w} ∪ {t | t ∈ E ∧ ¬ ∀ w ∈ W, t ≤ w} := by
      ext t
      show t ∈ E ↔ (t ∈ E ∧ ∀ w ∈ W, t ≤ w) ∨ (t ∈ E ∧ ¬ ∀ w ∈ W, t ≤ w)
      by_cases h : ∀ w ∈ W, t ≤ w
      · exact ⟨fun ht => Or.inl ⟨ht, h⟩, fun h' => h'.elim And.left And.left⟩
      · exact ⟨fun ht => Or.inr ⟨ht, h⟩, fun h' => h'.elim And.left And.left⟩
    rw [hE, image_union, inter_union_distrib_left]
    refine finite_frontier_union (hF _ ?_) (hF _ ?_)
    · refine ordConnected_iff.2 fun t ht t' ht' _ v hv => ?_
      exact ⟨hconv t ht.1 t' ht'.1 (fun w hw _ => ht'.2 w hw) v hv,
        fun w hw => hv.2.trans (ht'.2 w hw)⟩
    · refine ordConnected_iff.2 fun t ht t' ht' _ v hv => ?_
      have ht2 := ht.2
      push Not at ht2
      obtain ⟨w, hw, hwt⟩ := ht2
      refine ⟨hconv t ht.1 t' ht'.1 (fun w' hw' h => ?_) v hv, fun h => ?_⟩
      · exact absurd (hW hw' hw ▸ h) (not_le.2 hwt)
      · exact absurd (hv.1.trans (h w hw)) (not_le.2 hwt)

/-! ### The two boundary lines -/

/-- Two boundary lines with a narrow angle gap share only finitely many stretches. -/
theorem linePair_finite_stretches : ∀ (k x y θ φ : ℝ) (b : Steps), flowing k → b.valid →
    NarrowGap x y θ φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField),
      InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      ∀ X Y : Ω → Curve, BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
        ∀ᵐ ω ∂P,
          let u := (boundaryPassage k θ (X ω)).pos
          let v := (boundaryPassage k φ (Y ω)).pos
          (frontier (interior {s | s ∈ Ioo (0 : ℝ) 1 ∧ u s ∈ v '' Ioo (0 : ℝ) 1})).Finite := by
  intro k x y θ φ b hk hb hgap Ω _ P _ h hh X Y hX hY
  obtain ⟨-, η₁, ζ₁, hF₁, hX₁⟩ := hX
  obtain ⟨-, η₂, ζ₂, hF₂, hY₂⟩ := hY
  have hreg : ∀ (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ →
      ∀ᵐ ω ∂P, Regular (η ω) (ζ ω) ∧ InjOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    intro x θ η ζ hF
    filter_upwards [IGBlueprint.Lib.N5_2.ae_continuousOn hF,
      IGBlueprint.Lib.N5_2.transient_all hk.1 b θ P h x η ζ hF,
      InteractingSLE.Theorem15.ae_injOn_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
        hk.1 hk.2 hF] with ω a c d using ⟨⟨a, c⟩, d⟩
  -- ordered starts, the right one with the smaller angle: no common arc
  have hord : ∀ (x₁ θ₁ x₂ θ₂ : ℝ) (α β : Ω → ℝ≥0 → ℂ) (ζ ξ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x₁ θ₁ P h α ζ →
      InteractingSLE.IsFlowLine k b.value b.changes x₂ θ₂ P h β ξ →
      ∀ᵐ ω ∂P, x₂ ≤ x₁ → θ₁ < θ₂ → ∀ p q p' q' : ℝ≥0, p < q → (q : ℝ≥0∞) < ζ ω →
        (q' : ℝ≥0∞) < ξ ω → α ω '' Icc p q ≠ β ω '' Icc p' q' := by
    intro x₁ θ₁ x₂ θ₂ α β ζ ξ hα hβ
    by_cases hc : x₂ ≤ x₁ ∧ θ₁ < θ₂
    swap
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hc
    filter_upwards [(InteractingSLE.IsFlowLine.stays_right_of_lt hk.1 hk.2 b.value b.changes hb
      hc.1 hc.2 hh hα hβ).1,
      InteractingSLE.AuditFix.Cross.w0bStatement_zero_closed k hk.1 hk.2 b.value b.changes hb
        x₁ x₂ θ₁ θ₂ hc.1 hc.2 P h hh α β ζ ξ hα hβ] with ω o w
    intro _ _ p q p' q' hpq hq hq' he
    have hpζ : (q : ℝ≥0∞) < ζ ω := hq
    refine w q q' hpζ hq' (o q q' hpζ hq') ⟨p, q, hpq, le_rfl, ?_⟩
    exact (image_mono Ioo_subset_Icc_self).trans
      (he.le.trans (image_mono (Icc_subset_Icc_left bot_le)))
  -- ordered starts, the right one with the larger angle: no common arc after the first contact
  have hcro : ∀ (x₁ θ₁ x₂ θ₂ : ℝ) (α β : Ω → ℝ≥0 → ℂ) (ζ ξ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x₁ θ₁ P h α ζ →
      InteractingSLE.IsFlowLine k b.value b.changes x₂ θ₂ P h β ξ →
      ∀ᵐ ω ∂P, x₂ < x₁ → θ₂ < θ₁ → θ₁ < θ₂ + π → ∀ p q p' q' : ℝ≥0, p < q → (q : ℝ≥0∞) < ζ ω →
        p' < q' → (q' : ℝ≥0∞) < ξ ω → α ω '' Icc p q ≠ β ω '' Icc p' q' := by
    intro x₁ θ₁ x₂ θ₂ α β ζ ξ hα hβ
    by_cases hc : x₂ < x₁ ∧ θ₂ < θ₁ ∧ θ₁ < θ₂ + π
    swap
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    filter_upwards [(InteractingSLE.IsFlowLine.crosses_of_lt_of_contact hk.1 hk.2 b.value
      b.changes hb hc.1 hc.2.1 hc.2.2 hh hα hβ).1] with ω hω
    intro _ _ _ p q p' q' hpq hq hpq' hq' he
    have hpζ : (p : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hpq.le).trans_lt hq
    have hon : ∀ a ∈ Icc p q, ∃ r ∈ Icc p' q', β ω r = α ω a := fun a ha => by
      have : α ω a ∈ β ω '' Icc p' q' := he ▸ mem_image_of_mem _ ha
      exact this
    have hrξ : ∀ r ∈ Icc p' q', (r : ℝ≥0∞) < ξ ω := fun r hr =>
      (ENNReal.coe_le_coe.2 hr.2).trans_lt hq'
    obtain ⟨r, hr, er⟩ := hon p (left_mem_Icc.2 hpq.le)
    obtain ⟨s₀, t₀, first, -, noarc, -⟩ := hω p r hpζ (hrξ r hr) er.symm
    have hs₀ : s₀ ≤ p := (first.2.2.2 p r hpζ.le (hrξ r hr).le er.symm).1
    refine noarc p q hs₀ hpq hq.le ?_
    rintro z ⟨a, ha, rfl⟩
    have haI : a ∈ Icc p q := Ioo_subset_Icc_self ha
    obtain ⟨r', hr', er'⟩ := hon a haI
    have haζ : (a : ℝ≥0∞) ≤ ζ ω := (ENNReal.coe_le_coe.2 haI.2).trans hq.le
    exact ⟨r', ⟨(first.2.2.2 a r' haζ (hrξ r' hr').le er'.symm).2, hrξ r' hr'⟩, er'⟩
  -- one angle
  have hmer : ∀ᵐ ω ∂P, θ = φ → ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → (t : ℝ≥0∞) ≤ ζ₂ ω →
      η₁ ω s = η₂ ω t →
      InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t := by
    by_cases hθ : θ = φ
    swap
    · exact Eventually.of_forall fun ω h => absurd h hθ
    subst hθ
    rcases le_total y x with hxy | hxy
    · filter_upwards [InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb
        hxy hh hF₁ hF₂] with ω hω _ using hω
    · filter_upwards [InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb
        hxy hh hF₂ hF₁] with ω hω _ s t hs ht he
      exact IGBlueprint.Lib.N5_2.agree_symm (hω t s ht hs he.symm)
  filter_upwards [hX₁, hY₂, hreg x θ η₁ ζ₁ hF₁, hreg y φ η₂ ζ₂ hF₂,
    hord x θ y φ η₁ η₂ ζ₁ ζ₂ hF₁ hF₂, hord y φ x θ η₂ η₁ ζ₂ ζ₁ hF₂ hF₁,
    hcro x θ y φ η₁ η₂ ζ₁ ζ₂ hF₁ hF₂, hcro y φ x θ η₂ η₁ ζ₂ ζ₁ hF₂ hF₁, hmer]
    with ω eX eY ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ o₁ o₂ k₁ k₂ mer
  intro u v
  have hA : (∀ s t : ℝ, (boundaryPassage k θ (X ω)).pos s = (boundaryPassage k θ (X ω)).pos t) ∨
      Nonempty (Clocked (boundaryPassage k θ (X ω)) (η₁ ω) (ζ₁ ω)) := by
    rw [eX]; exact clocked_or_const k θ r₁
  have hB : (∀ s t : ℝ, (boundaryPassage k φ (Y ω)).pos s = (boundaryPassage k φ (Y ω)).pos t) ∨
      Nonempty (Clocked (boundaryPassage k φ (Y ω)) (η₂ ω) (ζ₂ ω)) := by
    rw [eY]; exact clocked_or_const k φ r₂
  refine finite_stretches_of_passages hA hB i₁ i₂ ?_
  by_cases hθ : θ = φ
  · exact Or.inr (mer hθ)
  refine Or.inl fun p q hpq hq hsub => ?_
  obtain ⟨p₁, q₁, p₂, q₂, h1, h2, h3, h4, he⟩ := common_stretch r₁.1 i₁ r₂ i₂ hpq hq hsub
  rcases lt_trichotomy y x with hxy | hxy | hxy
  · rcases lt_or_gt_of_ne hθ with ht | ht
    · exact o₁ hxy.le ht p₁ q₁ p₂ q₂ h1 h2 h4 he
    · exact k₁ hxy ht (hgap.1 hxy) p₁ q₁ p₂ q₂ h1 h2 h3 h4 he
  · rcases lt_or_gt_of_ne hθ with ht | ht
    · exact o₁ hxy.le ht p₁ q₁ p₂ q₂ h1 h2 h4 he
    · exact o₂ hxy.ge ht p₂ q₂ p₁ q₁ h3 h4 h2 he.symm
  · rcases lt_or_gt_of_ne hθ with ht | ht
    · exact k₂ hxy ht (hgap.2 hxy) p₂ q₂ p₁ q₁ h3 h4 h1 h2 he.symm
    · exact o₂ hxy.le ht p₂ q₂ p₁ q₁ h3 h4 h2 he.symm

end IGBlueprint.PrintedIV
