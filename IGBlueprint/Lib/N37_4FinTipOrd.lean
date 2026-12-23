import IGBlueprint.Lib.N37_4FinTipStp
import IGBlueprint.Lib.N37_4FinGrpJn

/-!
# Node 37.4: the ray up to a visit, from the parts in the earlier faces and in the present face

`front_of_parts`: two rays pass through the faces in the same order, have equal parts in the other faces, and equal parts in the face `C` from
the opening up to visits `T` and `T'`. Then their curves from the root up to `T` and `T'` are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

variable {p : Seed} {U C : Window} {a q q' : Ray} {D₀ : Window → SlitFace}

/-- Before a visit of `C` only `C` and the faces before `C` are visited. -/
theorem before_tip (hD : SlitFace.decomposition p U a D₀) (P : Passes U a q D₀) (hC : Face U a C) {T : ℝ} (hT : T ∈ Ray.inFace U q C)
    {V : Window} (hV : Face U a V) {s : ℝ} (hs : s ∈ Ray.inFace U q V) (hsT : s < T) : V = C ∨ (D₀ V).inOrder (D₀ C) := by
  by_contra! h
  rcases hD.2 V C hV hC h.1 with h1 | h1
  · exact h.2 h1
  · exact absurd (P.order C V hC hV h1 T hT s hs) (not_lt.2 hsT.le)

/-- **The part up to a visit gives a change of clock.** -/
theorem clk_part (h : Fine U q) (h' : Fine U q') {T T' : ℝ} (hT : T ∈ Ray.inFace U q C) (hT' : T' ∈ Ray.inFace U q' C)
    (hB : Bt U C q T = Bt U C q' T') : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ray.inFace U q C ∩ Iio T) ∧
      φ '' (Ray.inFace U q C ∩ Iio T) = Ray.inFace U q' C ∩ Iio T' ∧ ∀ t ∈ Ray.inFace U q C ∩ Iio T, posAt U q' (φ t) = posAt U q t := by
  obtain ⟨φ, h1, h2, h3⟩ := clk_of_cuts h h' hT.1 hT'.1 (entry_lt h hT) (entry_lt h' hT') hB
  have m1 : T ∈ Tm (entry U q C) T := visit_Tm hT le_rfl
  have m2 : T' ∈ Tm (entry U q' C) T' := visit_Tm hT' le_rfl
  have hφ : φ T = T' := by
    refine le_antisymm (Tm_le (h2 ▸ mem_image_of_mem φ m1)) ?_
    obtain ⟨s, hs, hsT⟩ : T' ∈ φ '' Tm (entry U q C) T := h2 ▸ m2
    rw [← hsT]; exact h1.monotoneOn hs m1 (Tm_le hs)
  refine ⟨φ, clk_visits hT.1 hT'.1 h1 h2 h3 (fun t ht => ht.2.le) (fun t ht => ht.2.le) fun t ht => ?_⟩
  show t < T ↔ φ t < T'
  rw [← hφ, h1.lt_iff_lt ht m1]

/-- **The curve from the root up to a visit**, from the parts. -/
theorem front_of_parts (h : Fine U q) (h' : Fine U q') (hD : SlitFace.decomposition p U a D₀) (P : Passes U a q D₀) (P' : Passes U a q' D₀)
    (ho : IsOpen (points U \ Ray.rangeAt U 0 a)) (hC : Face U a C) {T T' : ℝ} (hT : T ∈ Ray.inFace U q C) (hT' : T' ∈ Ray.inFace U q' C)
    (hB : Bt U C q T = Bt U C q' T')
    (hV : ∀ V, Face U a V → V ≠ C → Enters U q V → Enters U q' V → resp U q V = resp U q' V) :
    Ray.betweenCuts U q none T = Ray.betweenCuts U q' none T' := by
  let ι := {V : Window // Face U a V ∧ (V = C ∨ (D₀ V).inOrder (D₀ C))}
  have hφ : ∀ V : ι, ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ray.inFace U q V.1 ∩ Iio T) ∧
      φ '' (Ray.inFace U q V.1 ∩ Iio T) = Ray.inFace U q' V.1 ∩ Iio T' ∧ ∀ t ∈ Ray.inFace U q V.1 ∩ Iio T, posAt U q' (φ t) = posAt U q t := by
    rintro ⟨V, hVf, hVC⟩
    by_cases he : V = C
    · subst he; exact clk_part h h' hT hT' hB
    · have hVC' := hVC.resolve_left he
      obtain ⟨e1, l1⟩ := P.before C V hC hVf hVC' ⟨T, hT⟩
      obtain ⟨e2, -⟩ := P'.before C V hC hVf hVC' ⟨T', hT'⟩
      have i1 : Ray.inFace U q V ∩ Iio T = Ray.inFace U q V := inter_eq_left.2 fun s hs => P.order V C hVf hC hVC' s hs T hT
      have i2 : Ray.inFace U q' V ∩ Iio T' = Ray.inFace U q' V := inter_eq_left.2 fun s hs => P'.order V C hVf hC hVC' s hs T' hT'
      rw [i1, i2]
      exact clk_leaves h h' e1 e2 l1 (hV V hVf he e1 e2)
  choose φ h1 h2 h3 using hφ
  have hord : ∀ V W : ι, V ≠ W →
      ((∀ s ∈ Ray.inFace U q V.1 ∩ Iio T, ∀ t ∈ Ray.inFace U q W.1 ∩ Iio T, s < t) ∧
        ∀ s ∈ Ray.inFace U q' V.1 ∩ Iio T', ∀ t ∈ Ray.inFace U q' W.1 ∩ Iio T', s < t) ∨
      ((∀ s ∈ Ray.inFace U q V.1 ∩ Iio T, ∀ t ∈ Ray.inFace U q W.1 ∩ Iio T, t < s) ∧
        ∀ s ∈ Ray.inFace U q' V.1 ∩ Iio T', ∀ t ∈ Ray.inFace U q' W.1 ∩ Iio T', t < s) := fun V W hne => by
    rcases hD.2 V.1 W.1 V.2.1 W.2.1 fun he => hne (Subtype.ext he) with k | k
    · exact Or.inl ⟨fun s hs t ht => P.order _ _ V.2.1 W.2.1 k s hs.1 t ht.1, fun s hs t ht => P'.order _ _ V.2.1 W.2.1 k s hs.1 t ht.1⟩
    · exact Or.inr ⟨fun s hs t ht => P.order _ _ W.2.1 V.2.1 k t ht.1 s hs.1, fun s hs t ht => P'.order _ _ W.2.1 V.2.1 k t ht.1 s hs.1⟩
  have dens : ∀ {q : Ray} {T : ℝ}, Passes U a q D₀ → T ∈ Ray.inFace U q C → Iio T ⊆ closure (⋃ V : ι, Ray.inFace U q V.1 ∩ Iio T) := by
    intro q T P hT
    refine (visits_dense P ho isOpen_Iio fun s hs => low_alive hT.1 (mem_Iic.2 (mem_Iio.1 hs).le)).trans (closure_mono (iUnion_subset fun V t ht => ?_))
    exact mem_iUnion.2 ⟨⟨V.1, V.2.1, before_tip hD P hC hT V.2.1 ht.1 ht.2⟩, ht⟩
  obtain ⟨Φ, k1, k2, k3, -⟩ := join_pieces isOpen_Iio ordConnected_Iio isOpen_Iio ordConnected_Iio
    (fun t ht => (h.walks.continuousAt_pos (low_alive hT.1 (mem_Iio.1 ht).le)).continuousWithinAt)
    (fun t ht => (h'.walks.continuousAt_pos (low_alive hT'.1 (mem_Iio.1 ht).le)).continuousWithinAt)
    (I := fun V : ι => Ray.inFace U q V.1 ∩ Iio T) (I' := fun V : ι => Ray.inFace U q' V.1 ∩ Iio T')
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (dens P hT) (dens P' hT') hord h1 h2 h3
  -- the change of clock up to the end
  let Ψ : ℝ → ℝ := fun t => if t < T then Φ t else T'
  have hΦ : ∀ t < T, Φ t < T' := fun t ht => by
    have : Φ t ∈ Iio T' := k2 ▸ mem_image_of_mem Φ (mem_Iio.2 ht)
    exact this
  have e1 : ∀ t, t < T → Ψ t = Φ t := fun t ht => ite_eq_left ht
  have e2 : Ψ T = T' := ite_eq_right (lt_irrefl _)
  refine front_of_clk h h' hT.1 hT'.1 (φ := Ψ) (fun s hs t ht hst => ?_) (Subset.antisymm ?_ fun w hw => ?_) fun t ht => ?_
  · have hs' : s < T := hst.trans_le ht
    rcases (mem_Iic.1 ht).lt_or_eq with h4 | h4
    · rw [e1 s hs', e1 t h4]; exact k1 hs' h4 hst
    · rw [e1 s hs', h4, e2]; exact hΦ s hs'
  · rintro _ ⟨t, ht, rfl⟩
    rcases (mem_Iic.1 ht).lt_or_eq with h4 | h4
    · rw [e1 t h4]; exact (hΦ t h4).le
    · rw [h4, e2]; exact mem_Iic.2 le_rfl
  · rcases (mem_Iic.1 hw).lt_or_eq with h4 | h4
    · obtain ⟨t, ht, rfl⟩ : w ∈ Φ '' Iio T := k2 ▸ h4
      exact ⟨t, (mem_Iio.1 ht).le, e1 t ht⟩
    · exact ⟨T, mem_Iic.2 le_rfl, e2.trans h4.symm⟩
  · rcases ht.lt_or_eq with h4 | h4
    · rw [e1 t h4]; exact k3 t h4
    · rw [h4, e2]
      have f1 := cut_finish h hT.1 fun s hs => (entry_lt h hT s hs).le
      have f2 := cut_finish h' hT'.1 fun s hs => (entry_lt h' hT' s hs).le
      have f3 : (Bt U C q T).finish = (Bt U C q' T').finish := by rw [hB]
      exact OnePoint.coe_injective (f2.symm.trans (f3.symm.trans f1))

end IGBlueprint.Lib.N37_4Fin
