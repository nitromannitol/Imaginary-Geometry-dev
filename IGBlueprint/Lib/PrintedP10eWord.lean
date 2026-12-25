import IGBlueprint.S72ConeData
import IGBlueprint.S72ThresholdData

/-!
IV Theorem 4.1 (arXiv:1302.4738v2), the form (4.1) of a boundary datum: a datum on the two sides with
finitely many changes whose values are in the ranges is the datum of a word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

private def steps (v : ℝ → ℝ) : ℝ → List ℝ → List (ℝ × ℝ)
  | _, [] => []
  | prev, b :: bs => (b, v b - prev) :: steps v (v b) bs

private lemma fst_steps (v : ℝ → ℝ) (prev : ℝ) (l : List ℝ) : (steps v prev l).map Prod.fst = l := by
  induction l generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [steps, ih]

private lemma sum_steps_zero (v : ℝ → ℝ) (r : ℝ) (prev : ℝ) (l : List ℝ) (h : ∀ b ∈ l, r < b) :
    ((steps v prev l).map fun z => if z.1 ≤ r then z.2 else 0).sum = 0 := by
  induction l generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    simp only [steps, List.map_cons, List.sum_cons]
    rw [if_neg (not_le.2 (h b List.mem_cons_self)),
      ih (v b) fun c hc => h c (List.mem_cons_of_mem _ hc), add_zero]

private lemma sum_steps (v : ℝ → ℝ) (r a : ℝ) (prev : ℝ) (l : List ℝ) (hl : l.Pairwise (· < ·))
    (ha : a ∈ l) (har : a ≤ r) (hmax : ∀ b ∈ l, b ≤ r → b ≤ a) :
    ((steps v prev l).map fun z => if z.1 ≤ r then z.2 else 0).sum = v a - prev := by
  induction l generalizing prev with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.pairwise_cons] at hl
    simp only [steps, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [if_pos har, sum_steps_zero v r (v a) bs fun c hc => ?_, add_zero]
      by_contra h
      exact absurd (hmax c (List.mem_cons_of_mem _ hc) (not_lt.1 h)) (not_le.2 (hl.1 c hc))
    · rw [if_pos ((hl.1 a ha').le.trans har),
        ih (v b) hl.2 ha' fun c hc => hmax c (List.mem_cons_of_mem _ hc)]
      ring

/-- One side, in the distance from the starting point: marks whose partial sums are `g`. -/
private lemma marks_of (g : ℝ → ℝ) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < t)
    (hg : ∀ u u', 0 < u → 0 < u' → (∀ t ∈ uIcc u u', t ∉ T) → g u = g u') :
    ∃ m : List (ℝ × ℝ), m.Pairwise (fun x y => x.1 < y.1) ∧ (∀ z ∈ m, z.1 ∈ insert 0 T) ∧
      (∀ u, 0 < u → u ∉ T → (m.map fun z => if z.1 ≤ u then z.2 else 0).sum = g u) ∧
      (∀ r, 0 ≤ r → ∃ u, 0 < u ∧ u ∉ T ∧ (m.map fun z => if z.1 ≤ r then z.2 else 0).sum = g u) := by
  let mid : ℝ → ℝ := fun a =>
    if h : (T.filter fun t => a < t).Nonempty then (a + (T.filter fun t => a < t).min' h)/2 else a+1
  have hmid : ∀ a, a < mid a ∧ ∀ t ∈ T, a < t → mid a < t := by
    intro a
    by_cases h : (T.filter fun t => a < t).Nonempty
    · have h1 := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
      have e : mid a = (a + (T.filter fun t => a < t).min' h)/2 := dif_pos h
      refine ⟨by rw [e]; linarith, fun t ht hat => ?_⟩
      have h2 := Finset.min'_le _ t (Finset.mem_filter.2 ⟨ht, hat⟩)
      rw [e]; linarith
    · have e : mid a = a+1 := dif_neg h
      exact ⟨by rw [e]; linarith, fun t ht hat => (h ⟨t, Finset.mem_filter.2 ⟨ht, hat⟩⟩).elim⟩
  set l := (insert 0 T).sort (· ≤ ·) with hl
  have hmem : ∀ x, x ∈ l ↔ x ∈ insert 0 T := fun x => Finset.mem_sort _
  have hsort : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have h0 : ∀ a ∈ insert 0 T, 0 ≤ a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact le_rfl
    · exact (hT a h).le
  have hpos : ∀ a ∈ insert 0 T, 0 < mid a ∧ mid a ∉ T := by
    intro a ha
    refine ⟨(h0 a ha).trans_lt (hmid a).1, fun h => ?_⟩
    exact lt_irrefl _ ((hmid a).2 _ h (hmid a).1)
  set v : ℝ → ℝ := fun a => g (mid a) with hv
  have key : ∀ r, 0 ≤ r → ∃ a ∈ insert 0 T, a ≤ r ∧ (∀ b ∈ insert 0 T, b ≤ r → b ≤ a) ∧
      ((steps v 0 l).map fun z => if z.1 ≤ r then z.2 else 0).sum = v a := by
    intro r hr
    have hne : ((insert 0 T).filter fun b => b ≤ r).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hr⟩⟩
    obtain ⟨haT, har⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hmax : ∀ b ∈ insert 0 T, b ≤ r → b ≤ ((insert 0 T).filter fun b => b ≤ r).max' hne :=
      fun b hb hbr => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hb, hbr⟩)
    refine ⟨_, haT, har, hmax, ?_⟩
    rw [sum_steps v r _ 0 l hsort ((hmem _).2 haT) har fun b hb => hmax b ((hmem b).1 hb), sub_zero]
  refine ⟨steps v 0 l, ?_, ?_, ?_, ?_⟩
  · have h := hsort
    rw [← fst_steps v 0 l, List.pairwise_map] at h
    exact h
  · intro z hz
    have : z.1 ∈ (steps v 0 l).map Prod.fst := List.mem_map_of_mem hz
    rw [fst_steps] at this
    exact (hmem _).1 this
  · intro u hu huT
    obtain ⟨a, haT, har, hmax, e⟩ := key u hu.le
    rw [e]
    refine hg _ _ (hpos a haT).1 hu fun t ht htT => ?_
    have htu : t ≠ u := fun h => huT (h ▸ htT)
    have hau : a < u := by
      refine lt_of_le_of_ne har fun h => ?_
      subst h
      rcases Finset.mem_insert.1 haT with h | h
      · linarith
      · exact huT h
    have hat : a < t := by
      rcases le_total (mid a) u with h | h
      · rw [uIcc_of_le h] at ht; exact (hmid a).1.trans_le ht.1
      · rw [uIcc_of_ge h] at ht; exact hau.trans_le ht.1
    rcases le_total (mid a) u with h | h
    · rw [uIcc_of_le h] at ht
      have htlt : t < u := lt_of_le_of_ne ht.2 htu
      exact absurd (hmax t (Finset.mem_insert_of_mem htT) htlt.le) (not_le.2 hat)
    · rw [uIcc_of_ge h] at ht
      exact absurd ((hmid a).2 t htT hat) (not_lt.2 ht.2)
  · intro r hr
    obtain ⟨a, haT, _, _, e⟩ := key r hr
    exact ⟨mid a, (hpos a haT).1, (hpos a haT).2, e⟩

private lemma const_on {S : Set ℝ} {f : ℝ → ℝ} (hc : IsLocallyConstant (Sᶜ.restrict f)) {x y : ℝ}
    (h : ∀ t ∈ uIcc x y, t ∉ S) : f x = f y := by
  have hsub : uIcc x y ⊆ Sᶜ := h
  have hp : IsPreconnected ((Subtype.val : (Sᶜ : Set ℝ) → ℝ) ⁻¹' uIcc x y) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact isPreconnected_uIcc
  exact hc.apply_eq_of_isPreconnected hp (x := ⟨x, hsub left_mem_uIcc⟩) (y := ⟨y, hsub right_mem_uIcc⟩)
    left_mem_uIcc right_mem_uIcc

private lemma sum_get (l : List (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :
    ∑ i : Fin l.length, F (l.get i) = (l.map F).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l F)

/-- **A fully branchable datum is a word**, with its marks at the changes of the datum and at `0`. -/
theorem p10f_word (κ : ℝ) (hκ : 4 < κ) (f : ℝ → ℝ) (S : Finset ℝ)
    (hc : IsLocallyConstant ((S : Set ℝ)ᶜ.domRestrict f))
    (hL : ∀ x ∉ S, x < 0 → f x ∈ Ioo (-lam κ) ((κ-3)*lam κ))
    (hR : ∀ x ∉ S, 0 < x → f x ∈ Ioo ((3-κ)*lam κ) (lam κ)) :
    ∃ w : Word, w.ordered ∧ (∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (-2) (κ-4)) ∧
      (∀ s, w.sites s ⊆ insert 0 (S : Set ℝ)) ∧ ∀ x ∉ S, x ≠ 0 → f x = -w.heights κ x := by
  have hl : 0 < lam κ := div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))
  have hlam : lam κ = π/Real.sqrt κ := rfl
  set TR := S.filter fun x => 0 < x with hTR
  set TL := (S.filter fun x => x < 0).image Neg.neg with hTL
  have memR : ∀ u, 0 < u → (u ∈ TR ↔ u ∈ S) := fun u hu => by simp [hTR, hu]
  have memL : ∀ u, 0 < u → (u ∈ TL ↔ -u ∈ S) := by
    intro u hu
    simp only [hTL, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, _⟩, rfl⟩
      rwa [neg_neg]
    · exact fun h => ⟨-u, ⟨h, by linarith⟩, neg_neg u⟩
  have posR : ∀ t ∈ TR, 0 < t := fun t ht => (Finset.mem_filter.1 ht).2
  have posL : ∀ t ∈ TL, 0 < t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    have := (Finset.mem_filter.1 hx).2
    linarith
  have upos : ∀ u u' t : ℝ, 0 < u → 0 < u' → t ∈ uIcc u u' → 0 < t :=
    fun u u' t hu hu' ht => (lt_min hu hu').trans_le ht.1
  obtain ⟨mR, hR1, hR2, hR3, hR4⟩ := marks_of (fun u => -f u/lam κ - 1) TR posR (by
    intro u u' hu hu' h
    have : f u = f u' := const_on hc fun t ht htS => h t ht ((memR t (upos u u' t hu hu' ht)).2 htS)
    simp only [this])
  obtain ⟨mL, hL1, hL2, hL3, hL4⟩ := marks_of (fun u => f (-u)/lam κ - 1) TL posL (by
    intro u u' hu hu' h
    have : f (-u) = f (-u') := by
      refine const_on hc fun t ht htS => ?_
      have ht' : -t ∈ uIcc u u' := by
        rw [mem_uIcc] at ht ⊢
        rcases ht with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      have htpos := upos u u' _ hu hu' ht'
      exact h _ ht' ((memL _ htpos).2 (by rwa [neg_neg]))
    simp only [this])
  have nnR : ∀ z ∈ mR, 0 ≤ z.1 := fun z hz => by
    rcases Finset.mem_insert.1 (hR2 z hz) with h | h
    · exact h.ge
    · exact (posR _ h).le
  have nnL : ∀ z ∈ mL, 0 ≤ z.1 := fun z hz => by
    rcases Finset.mem_insert.1 (hL2 z hz) with h | h
    · exact h.ge
    · exact (posL _ h).le
  set mL' := mL.map fun z => (-z.1, z.2) with hmL'
  set w : Word := ⟨mL', mR⟩ with hw
  have cumR : ∀ t, w.cum .right t = (mR.map fun z => if z.1 ≤ t then z.2 else 0).sum := by
    intro t
    show ∑ i : Fin mR.length, (if |(mR.get i).1| ≤ t then (mR.get i).2 else 0) = _
    rw [sum_get mR fun z => if |z.1| ≤ t then z.2 else 0]
    exact congrArg List.sum (List.map_congr_left fun z hz => by rw [abs_of_nonneg (nnR z hz)])
  have cumL : ∀ t, w.cum .left t = (mL.map fun z => if z.1 ≤ t then z.2 else 0).sum := by
    intro t
    show ∑ i : Fin mL'.length, (if |(mL'.get i).1| ≤ t then (mL'.get i).2 else 0) = _
    rw [sum_get mL' fun z => if |z.1| ≤ t then z.2 else 0, hmL', List.map_map]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp, abs_neg, abs_of_nonneg (nnL z hz)]
  have pL : mL'.Pairwise (fun x y => y.1 < x.1) := by
    rw [hmL', List.pairwise_map]
    exact hL1.imp fun h => neg_lt_neg h
  have hsites : ∀ s, w.sites s ⊆ insert 0 (S : Set ℝ) := by
    intro s x ⟨b, hb⟩
    cases s
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 (show (x,b) ∈ mL' from hb)
      have ex : -z.1 = x := congrArg Prod.fst e
      rcases Finset.mem_insert.1 (hL2 z hz) with h | h
      · exact Or.inl (by rw [← ex, h, neg_zero])
      · refine Or.inr ?_
        have := (memL _ (posL _ h)).1 h
        rwa [ex] at this
    · rcases Finset.mem_insert.1 (hR2 (x,b) hb) with h | h
      · exact Or.inl h
      · exact Or.inr ((memR _ (posR _ h)).1 h)
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, ?_, hsites, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (List.pairwise_iff_get.1 pL i j h).le
  · intro i
    have : mL'.get i ∈ mL' := List.get_mem _ _
    obtain ⟨z, hz, e⟩ := List.mem_map.1 this
    show (mL'.get i).1 ≤ 0
    rw [← e]
    exact neg_nonpos.2 (nnL z hz)
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (List.pairwise_iff_get.1 hR1 i j h).le
  · intro i
    exact nnR _ (List.get_mem _ _)
  · intro s t ht
    cases s
    · obtain ⟨u, hu, huT, e⟩ := hL4 t ht
      rw [cumL, e]
      have h := hL (-u) (fun h => huT ((memL u hu).2 h)) (by linarith)
      refine ⟨?_, ?_⟩
      · have : -1 < f (-u)/lam κ := by
          rw [lt_div_iff₀ hl]; linarith [h.1]
        linarith
      · have : f (-u)/lam κ < κ-3 := by
          rw [div_lt_iff₀ hl]; linarith [h.2]
        linarith
    · obtain ⟨u, hu, huT, e⟩ := hR4 t ht
      rw [cumR, e]
      have h := hR u (fun h => huT ((memR u hu).2 h)) hu
      refine ⟨?_, ?_⟩
      · have : -f u/lam κ > -1 := by
          rw [gt_iff_lt, lt_div_iff₀ hl]; linarith [h.2]
        linarith
      · have : -f u/lam κ < κ-3 := by
          rw [div_lt_iff₀ hl]; linarith [h.1]
        linarith
  · intro x hx hx0
    show f x = -InteractingSLE.forceBoundaryData κ w.ρL w.ρR w.xL w.xR x
    unfold InteractingSLE.forceBoundaryData
    rw [← hlam]
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [if_pos h, Finset.sum_filter]
      have e : (∑ i : Fin w.left.length, if x < w.xL i then w.ρL i else 0) = f x/lam κ - 1 := by
        show ∑ i : Fin mL'.length, (if x < (mL'.get i).1 then (mL'.get i).2 else 0) = _
        rw [sum_get mL' fun z => if x < z.1 then z.2 else 0, hmL', List.map_map]
        have hux : -x ∉ TL := fun hm => hx (by simpa using (memL (-x) (by linarith)).1 hm)
        have := hL3 (-x) (by linarith) hux
        rw [neg_neg] at this
        rw [← this]
        refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
        have hne : z.1 ≠ -x := by
          intro e
          rcases Finset.mem_insert.1 (hL2 z hz) with h0 | h0
          · exact hx0 (by linarith)
          · exact hux (e ▸ h0)
        have : (x < -z.1) ↔ (z.1 ≤ -x) :=
          ⟨fun h => by linarith, fun h => by linarith [lt_of_le_of_ne h hne]⟩
        simp only [Function.comp, this]
      rw [e]
      field_simp
      ring
    · rw [if_neg (not_lt.2 h.le), Finset.sum_filter]
      have e : (∑ i : Fin w.right.length, if w.xR i ≤ x then w.ρR i else 0) = -f x/lam κ - 1 := by
        show ∑ i : Fin mR.length, (if (mR.get i).1 ≤ x then (mR.get i).2 else 0) = _
        rw [sum_get mR fun z => if z.1 ≤ x then z.2 else 0]
        exact hR3 x h fun hm => hx ((memR x h).1 hm)
      rw [e]
      field_simp
      ring

/-- **A fully branchable datum is a word.** `f` has finitely many changes `S` and satisfies (4.1). -/
theorem p10e_word (κ : ℝ) (hκ : 4 < κ) (f : ℝ → ℝ) (S : Finset ℝ)
    (hc : IsLocallyConstant ((S : Set ℝ)ᶜ.restrict f))
    (hL : ∀ x ∉ S, x < 0 → f x ∈ Ioo (-lam κ) ((κ-3)*lam κ))
    (hR : ∀ x ∉ S, 0 < x → f x ∈ Ioo ((3-κ)*lam κ) (lam κ)) :
    ∃ w : Word, w.ordered ∧ (∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (-2) (κ-4)) ∧
      ∀ x ∉ S, x ≠ 0 → f x = -w.heights κ x := by
  obtain ⟨w, h1, h2, -, h3⟩ := p10f_word κ hκ f S hc hL hR
  exact ⟨w, h1, h2, h3⟩

end IGBlueprint.PrintedIV
