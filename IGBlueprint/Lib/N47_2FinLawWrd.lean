import IGBlueprint.Lib.N47_2FinLawArc
import IGBlueprint.Lib.N47_2FinSliPer

/-!
# Node 47.2, step `LawStep`: the word of a cell

`exists_marks`: marks of weight zero can be added to a word. `Geom.split`: **off finitely many points each side of a cell runs along the
line, or off it, with constant data.** `exists_word`: the word of a cell, with marks at all changes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

/-! ### Marks of weight zero -/

theorem sum_get (l : Marks) (f : ℝ × ℝ → ℝ) : ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map l f)

/-- Marks of weight zero in a list with an order. -/
theorem add_list (r : ℝ → ℝ → Prop) [DecidableRel r] [Std.Total r] [IsTrans ℝ r] (l : Marks) (F : List ℝ) :
    ∃ l' : Marks, l'.Pairwise (fun a b => r a.1 b.1) ∧ (∀ f : ℝ × ℝ → ℝ, (∀ x, f (x, 0) = 0) → (l'.map f).sum = (l.map f).sum) ∧
      ∀ x, x ∈ l'.map Prod.fst ↔ x ∈ l.map Prod.fst ∨ x ∈ F := by
  let R : ℝ × ℝ → ℝ × ℝ → Prop := fun a b => r a.1 b.1
  have hD : DecidableRel R := fun a b => inferInstanceAs (Decidable (r a.1 b.1))
  have hT : Std.Total R := ⟨fun a b => Std.Total.total (r := r) a.1 b.1⟩
  have hR : IsTrans (ℝ × ℝ) R := ⟨fun a b c h1 h2 => _root_.trans (r := r) h1 h2⟩
  have hp := List.perm_insertionSort R (l ++ F.map fun x => (x, 0))
  refine ⟨(l ++ F.map fun x => (x, 0)).insertionSort R, List.pairwise_insertionSort R _, fun f hf => ?_, fun x => ?_⟩
  · rw [(hp.map f).sum_eq, List.map_append, List.sum_append, List.map_map]
    have : (F.map (f ∘ fun x => (x, 0))).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact hf x
    rw [this, add_zero]
  · rw [(hp.map Prod.fst).mem_iff, List.map_append, List.mem_append, List.map_map]
    simp

/-- **Marks of weight zero can be added to a word.** -/
theorem exists_marks (v : Word) (hv : v.ordered) (F : Finset ℝ) :
    ∃ v' : Word, v'.ordered ∧ (∀ s r, v'.cum s r = v.cum s r) ∧ F ⊆ v'.breaks ∧ v.breaks ⊆ v'.breaks := by
  classical
  obtain ⟨l, l1, l2, l3⟩ := add_list (fun a b => b ≤ a) v.left (F.filter (· ≤ 0)).toList
  obtain ⟨q, q1, q2, q3⟩ := add_list (fun a b => a ≤ b) v.right (F.filter (0 ≤ ·)).toList
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨⟨l, q⟩, ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, fun s r => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hij.lt_or_eq with h | rfl
    · exact List.pairwise_iff_get.1 l1 i j h
    · exact le_rfl
  · rcases (l3 (l.get i).1).1 (List.mem_map_of_mem (List.get_mem l i)) with h | h
    · obtain ⟨m, hm, e⟩ := List.mem_map.1 h
      obtain ⟨j, rfl⟩ := List.get_of_mem hm
      show (l.get i).1 ≤ 0
      rw [← e]; exact h2 j
    · exact (Finset.mem_filter.1 (Finset.mem_toList.1 h)).2
  · rcases hij.lt_or_eq with h | rfl
    · exact List.pairwise_iff_get.1 q1 i j h
    · exact le_rfl
  · rcases (q3 (q.get i).1).1 (List.mem_map_of_mem (List.get_mem q i)) with h | h
    · obtain ⟨m, hm, e⟩ := List.mem_map.1 h
      obtain ⟨j, rfl⟩ := List.get_of_mem hm
      show 0 ≤ (q.get i).1
      rw [← e]; exact h4 j
    · exact (Finset.mem_filter.1 (Finset.mem_toList.1 h)).2
  · let f : ℝ × ℝ → ℝ := fun m => if |m.1| ≤ r then m.2 else 0
    have hf : ∀ x, f (x, 0) = 0 := fun x => by simp [f]
    cases s
    · exact (sum_get l f).trans ((l2 f hf).trans (sum_get v.left f).symm)
    · exact (sum_get q f).trans ((q2 f hf).trans (sum_get v.right f).symm)
  · refine Finset.mem_insert_of_mem (List.mem_toFinset.2 ?_)
    rw [List.map_append, List.mem_append]
    rcases le_total x 0 with h | h
    · exact Or.inl ((l3 x).2 (Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hx, h⟩))))
    · exact Or.inr ((q3 x).2 (Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hx, h⟩))))
  · rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · refine Finset.mem_insert_of_mem (List.mem_toFinset.2 ?_)
      have h' := List.mem_toFinset.1 h
      rw [List.map_append, List.mem_append] at h' ⊢
      exact h'.imp (fun h => (l3 x).2 (Or.inl h)) fun h => (q3 x).2 (Or.inl h)

/-! ### Constant data -/

theorem valid_const {b : Steps} (hb : b.valid) {S : Set ℝ} (hS : IsPreconnected S) (hd : Disjoint S (b.changes : Set ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, b.value x = b.value y := by
  intro x hx y hy
  refine hS.induction₂ (P := fun x y => b.value x = b.value y) (fun z hz => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h1 => h1.symm) hx hy
  exact nhdsWithin_le_nhds ((hb z fun h => disjoint_left.1 hd hz h).mono fun u hu => hu.symm)

/-- **An interval of the line** meets its frontier in at most two points. -/
theorem ends_of {S : Set ℝ} (hS : S.OrdConnected) : ∃ F : Finset ℝ, ∀ p q : ℝ, Disjoint (Icc p q) (F : Set ℝ) → Icc p q ⊆ S ∨ Disjoint (Icc p q) S := by
  have hfr : frontier S ⊆ {sInf S, sSup S} := by
    intro x hx
    have hcl := hx.1
    by_cases h1 : ∀ a ∈ S, x ≤ a
    · exact Or.inl ((isGLB_of_mem_closure h1 hcl).csInf_eq (closure_nonempty_iff.1 ⟨x, hcl⟩)).symm
    by_cases h2 : ∀ a ∈ S, a ≤ x
    · exact Or.inr ((isLUB_of_mem_closure h2 hcl).csSup_eq (closure_nonempty_iff.1 ⟨x, hcl⟩)).symm
    push Not at h1 h2
    obtain ⟨u, hu, hux⟩ := h1
    obtain ⟨v, hv, hxv⟩ := h2
    exact absurd (mem_interior.2 ⟨Ioo u v, fun y hy => hS.out hu hv (Ioo_subset_Icc_self hy), isOpen_Ioo, hux, hxv⟩) hx.2
  refine ⟨{sInf S, sSup S}, fun p q hd => ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton] at hd
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  rw [not_disjoint_iff] at h2
  obtain ⟨x, hx, hxS⟩ := h2
  have h3 : ∀ y ∈ Icc p q, y ∈ closure S → y ∈ interior S := fun y hy hyc => by
    by_contra h4
    exact disjoint_left.1 hd hy (hfr ⟨hyc, h4⟩)
  exact h1 ((isPreconnected_Icc.subset_of_closure_inter_subset isOpen_interior ⟨x, hx, h3 x hx (subset_closure hxS)⟩
    fun y hy => h3 y hy.2 (closure_mono interior_subset hy.1)).trans interior_subset)

/-! ### The sides of a cell -/

variable {K : ℝ} {b bC : Steps} {L R c₀ : Curve} {OL OR : Set ℂ} {sp : SphereMap} {g : ℂ → ℂ} {A : Side → Set (Set ℝ)}

/-- **The data in the chart of a cell**: those of the walk at the points of its pieces, those on the line elsewhere. -/
structure Dat (K : ℝ) (b : Steps) (OL OR : Set ℂ) (g : ℂ → ℂ) (bC : Steps) : Prop where
  valid : bC.valid
  val : ∀ s : Side, ∀ x ∈ s.ray, x ∉ bC.changes → (g x ∈ s.select OL OR → bC.value x = -s.sign * lam K) ∧
    (g x ∉ s.select OL OR → bC.value x = b.value (g x).re)

/-- The part of a side of a cell in an interval of the line is an interval. -/
theorem Geom.arc (h : Geom L R sp g) (hf : frontierOrder L R c₀) (s : Side) {a : Set ℝ} (ha : a.OrdConnected)
    (hsub : ((↑) : ℝ → ℂ) '' a ⊆ (s.select L R).finiteTrace) : {x : ℝ | x ∈ s.ray ∧ ∃ u ∈ a, g x = u}.OrdConnected := by
  have hS : (s.select L R).Simple := by cases s; exacts [hf.1, hf.2.1]
  have key : ∀ x ∈ s.ray, ∀ y ∈ s.ray, ∀ z ∈ s.ray, |x| < |z| → |z| < |y| → (∃ u ∈ a, g x = u) → (∃ u ∈ a, g y = u) → ∃ u ∈ a, g z = u := by
    rintro x hx y hy z hz h1 h2 ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    have t1 := h.times hf.1 hf.2.1 s (le_of_lt hx) (le_of_lt hz) h1
    have t2 := h.times hf.1 hf.2.1 s (le_of_lt hz) (le_of_lt hy) h2
    have r1 := N47_2Fin.first_run (h.mem_wall s (le_of_lt hx))
    have r2 := N47_2Fin.first_run (h.mem_wall s (le_of_lt hy))
    have r3 := N47_2Fin.first_run (h.mem_wall s (le_of_lt hz))
    rw [eu] at r1 t1
    rw [ev] at r2 t2
    have hq : ∀ I : Set ℝ, ContinuousOn (fun w : ℝ => pt (w : ℂ)) I := fun I =>
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    have hw : ∃ w ∈ uIcc u v, (s.select L R).run ((s.select L R).firstTime {pt (g z)}) = pt (w : ℂ) := by
      rcases le_total u v with h4 | h4
      · rw [uIcc_of_le h4]
        exact between hS h4 (hq _) (fun w hw => hsub ⟨w, ha.out hu hv hw, rfl⟩) (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _)
          (Or.inl ⟨r1, r2⟩) (t1.trans t2).le _ ⟨t1.le, t2.le⟩
      · rw [uIcc_of_ge h4]
        exact between hS h4 (hq _) (fun w hw => hsub ⟨w, ha.out hv hu hw, rfl⟩) (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _)
          (Or.inr ⟨r1, r2⟩) (t1.trans t2).le _ ⟨t1.le, t2.le⟩
    obtain ⟨w, hw, e⟩ := hw
    exact ⟨w, ha.uIcc_subset hu hv hw, OnePoint.coe_injective (r3.symm.trans e)⟩
  refine ⟨?_⟩
  rintro x ⟨hx, hxa⟩ y ⟨hy, hya⟩ z hz
  have hx' : 0 < s.sign * x := hx
  have hy' : 0 < s.sign * y := hy
  rcases hz.1.lt_or_eq with h1 | rfl
  · rcases hz.2.lt_or_eq with h2 | rfl
    · cases s
      · have hx'' : 0 < (-1 : ℝ) * x := hx
        have hy'' : 0 < (-1 : ℝ) * y := hy
        have hz' : z ∈ Side.left.ray := by show 0 < (-1 : ℝ) * z; linarith
        refine ⟨hz', key y hy x hx z hz' ?_ ?_ hya hxa⟩ <;> rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] <;> linarith
      · have hx'' : 0 < (1 : ℝ) * x := hx
        have hy'' : 0 < (1 : ℝ) * y := hy
        have hz' : z ∈ Side.right.ray := by show 0 < (1 : ℝ) * z; linarith
        refine ⟨hz', key x hx y hy z hz' ?_ ?_ hxa hya⟩ <;> rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] <;> linarith
    · exact ⟨hy, hya⟩
  · exact ⟨hx, hxa⟩

/-- **On a side off the line there is a point off the pieces.** -/
theorem Geom.thin (h : Geom L R sp g) {X O : Set ℂ} {B : Set (Set ℝ)} (hA : Arcs X O B) {p q : ℝ} (hpq : p < q)
    (hr : ∀ x ∈ Ioo p q, (g x).im = 0) : ∃ x ∈ Ioo p q, g x ∉ O ∧ g x ≠ 0 := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hpq
  obtain ⟨l, hl1, hl2⟩ := exists_between hm1
  have hgr : Continuous fun x : ℝ => (g x).re := Complex.continuous_re.comp (h.gcont.comp_continuous Complex.continuous_ofReal real_cl)
  have hre : ∀ x ∈ Ioo p q, g x = ((g x).re : ℝ) := fun x hx => Complex.ext rfl (by simp [hr x hx])
  have hl : l ∈ Ioo p q := ⟨hl1, hl2.trans hm2⟩
  have hm : m ∈ Ioo p q := ⟨hm1, hm2⟩
  have hne : (g l).re ≠ (g m).re := fun e => hl2.ne (Complex.ofReal_injective (h.ginj (real_cl l) (real_cl m) (by rw [hre l hl, hre m hm, e])))
  have hiv : ∀ w ∈ uIcc (g l).re (g m).re, ∃ x ∈ Ioo p q, g x = (w : ℂ) := fun w hw => by
    obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hgr.continuousOn hw
    rw [uIcc_of_le hl2.le] at hx
    have hx' : x ∈ Ioo p q := ⟨hl1.trans_le hx.1, hx.2.trans_lt hm2⟩
    exact ⟨x, hx', by rw [hre x hx']; exact congrArg _ e⟩
  have hthin : ∀ u v : ℝ, u < v → ∃ w ∈ Ioo u v, (w : ℂ) ∉ O ∧ w ≠ 0 := fun u v huv => by
    by_cases h0 : 0 ∈ Ioo u v
    · obtain ⟨w, hw, hwO⟩ := hA.thin 0 v h0.2
      exact ⟨w, ⟨h0.1.trans hw.1, hw.2⟩, hwO, hw.1.ne'⟩
    · obtain ⟨w, hw, hwO⟩ := hA.thin u v huv
      exact ⟨w, hw, hwO, fun e => h0 (e ▸ hw)⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · obtain ⟨w, hw, hwO, hw0⟩ := hthin _ _ h1
    obtain ⟨x, hx, e⟩ := hiv w (by rw [uIcc_of_le h1.le]; exact Ioo_subset_Icc_self hw)
    exact ⟨x, hx, by rw [e]; exact hwO, by rw [e]; exact_mod_cast hw0⟩
  · obtain ⟨w, hw, hwO, hw0⟩ := hthin _ _ h1
    obtain ⟨x, hx, e⟩ := hiv w (by rw [uIcc_of_ge h1.le]; exact Ioo_subset_Icc_self hw)
    exact ⟨x, hx, by rw [e]; exact hwO, by rw [e]; exact_mod_cast hw0⟩

/-- **Off finitely many points each side of a cell runs along the line or off it, with constant data.** -/
theorem Geom.split (h : Geom L R sp g) (hf : frontierOrder L R c₀) (hb : b.valid)
    (hA : ∀ s : Side, Arcs (s.select L R).finiteTrace (s.select OL OR) (A s)) (hs : ∀ s : Side, ∀ a ∈ A s, ∀ x ∈ a, 0 ≤ s.sign * x)
    (hD : Dat K b OL OR g bC) :
    ∃ J : Finset ℝ, bC.changes ⊆ J ∧ ∀ s : Side, ∀ p q : ℝ, p < q → Icc p q ⊆ s.ray → Disjoint (Icc p q) (J : Set ℝ) →
      (∀ x ∈ Icc p q, (g x).im = 0 ∧ (g x).re ∉ b.changes ∧ bC.value x = b.value (g x).re ∧ 0 ≤ s.sign * (g x).re) ∨
      ((∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (g x).im) ∧ ∀ x ∈ Icc p q, bC.value x = -s.sign * lam K) := by
  classical
  have hE : ∀ s : Side, ∀ a : Set ℝ, ∃ F : Finset ℝ, a ∈ A s → ∀ p q : ℝ, Disjoint (Icc p q) (F : Set ℝ) →
      Icc p q ⊆ {x : ℝ | x ∈ s.ray ∧ ∃ u ∈ a, g x = u} ∨ Disjoint (Icc p q) {x : ℝ | x ∈ s.ray ∧ ∃ u ∈ a, g x = u} := fun s a => by
    by_cases ha : a ∈ A s
    · obtain ⟨F, hF⟩ := ends_of (h.arc hf s ((hA s).ord a ha) ((hA s).sub a ha))
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose F hF using hE
  have hgi : Function.Injective fun x : ℝ => g x := fun x y e => Complex.ofReal_injective (h.ginj (real_cl x) (real_cl y) e)
  have hfin : {x : ℝ | g x ∈ ((↑) : ℝ → ℂ) '' (b.changes : Set ℝ)}.Finite := ((Finset.finite_toSet _).image _).preimage hgi.injOn
  refine ⟨bC.changes ∪ (hfin.toFinset ∪ (((hA .left).fin.toFinset.biUnion (F .left)) ∪ ((hA .right).fin.toFinset.biUnion (F .right)))),
    Finset.subset_union_left, fun s p q hpq hray hd => ?_⟩
  have hd0 : Disjoint (Icc p q) (bC.changes : Set ℝ) := hd.mono_right (by exact_mod_cast Finset.subset_union_left)
  have hd1 : ∀ x ∈ Icc p q, g x ∉ ((↑) : ℝ → ℂ) '' (b.changes : Set ℝ) := fun x hx h1 => disjoint_left.1 hd hx (by
    simp only [Finset.coe_union, mem_union]
    exact Or.inr (Or.inl (by simpa using h1)))
  have hd2 : ∀ a ∈ A s, Disjoint (Icc p q) (F s a : Set ℝ) := fun a ha => disjoint_left.2 fun x hx h1 => disjoint_left.1 hd hx (by
    simp only [Finset.coe_union, mem_union]
    refine Or.inr (Or.inr ?_)
    cases s
    · exact Or.inl (Finset.mem_biUnion.2 ⟨a, (hA .left).fin.mem_toFinset.2 ha, h1⟩)
    · exact Or.inr (Finset.mem_biUnion.2 ⟨a, (hA .right).fin.mem_toFinset.2 ha, h1⟩))
  have hconst := valid_const hD.valid isPreconnected_Icc hd0
  have hpp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hgre : Continuous fun x : ℝ => (g x).re := Complex.continuous_re.comp (h.gcont.comp_continuous Complex.continuous_ofReal real_cl)
  by_cases hex : ∃ a ∈ A s, Icc p q ⊆ {x : ℝ | x ∈ s.ray ∧ ∃ u ∈ a, g x = u}
  · obtain ⟨a, ha, hsub⟩ := hex
    have hre : ∀ x ∈ Icc p q, (g x).im = 0 ∧ g x = ((g x).re : ℝ) := fun x hx => by
      obtain ⟨-, u, -, e⟩ := hsub hx
      rw [e]; simp
    have hch : ∀ x ∈ Icc p q, (g x).re ∉ b.changes := fun x hx h1 => hd1 x hx ⟨_, h1, (hre x hx).2.symm⟩
    obtain ⟨y, hy, hyO, -⟩ := h.thin (hA s) hpq fun x hx => (hre x (Ioo_subset_Icc_self hx)).1
    have hy' := Ioo_subset_Icc_self hy
    have h1 := (hD.val s y (hray hy') fun h => disjoint_left.1 hd0 hy' h).2 hyO
    refine Or.inl fun x hx => ⟨(hre x hx).1, hch x hx, ?_, ?_⟩
    swap
    · obtain ⟨-, u, hu, e⟩ := hsub hx
      rw [e]; exact hs s a ha u hu
    rw [hconst x hx y hy', h1]
    have h2 : IsPreconnected ((fun x : ℝ => (g x).re) '' Icc p q) := isPreconnected_Icc.image _ hgre.continuousOn
    refine valid_const hb h2 (disjoint_left.2 ?_) _ (mem_image_of_mem _ hy') _ (mem_image_of_mem _ hx)
    rintro _ ⟨z, hz, rfl⟩ h3
    exact hch z hz h3
  · push Not at hex
    have hdis : ∀ a ∈ A s, Disjoint (Icc p q) {x : ℝ | x ∈ s.ray ∧ ∃ u ∈ a, g x = u} := fun a ha =>
      (hF s a ha p q (hd2 a ha)).resolve_left (hex a ha)
    have hdense : ∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (g x).im := fun p' q' h1 h2 h3 => by
      by_contra hn
      push Not at hn
      have hsub : Ioo p' q' ⊆ Icc p q := fun x hx => ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩
      have hr0 : ∀ x ∈ Ioo p' q', (g x).im = 0 := fun x hx => le_antisymm (hn x hx) (h.gim (real_cl x))
      obtain ⟨y, hy, hyO, hy0⟩ := h.thin (hA s) h2 hr0
      have hyr : g y = ((g y).re : ℝ) := Complex.ext rfl (by simp [hr0 y hy])
      have hyX : ((g y).re : ℂ) ∈ (s.select L R).finiteTrace := by rw [← hyr]; exact h.mem_wall s (le_of_lt (hray (hsub hy)))
      rcases (hA s).cov _ hyX with h4 | h4 | ⟨a, ha, h4⟩
      · exact hyO (by rw [hyr]; exact h4)
      · exact hy0 (by rw [hyr, h4]; rfl)
      · exact disjoint_left.1 (hdis a ha) (hsub hy) ⟨hray (hsub hy), _, h4, hyr⟩
    obtain ⟨y, hy, hyi⟩ := hdense p q le_rfl hpq le_rfl
    have hy' := Ioo_subset_Icc_self hy
    refine Or.inr ⟨hdense, fun x hx => ?_⟩
    rw [hconst x hx y hy']
    exact (hD.val s y (hray hy') fun h => disjoint_left.1 hd0 hy' h).1 ((hA s).up _ (h.mem_wall s (le_of_lt (hray hy'))) hyi)

end IGBlueprint.Lib.N47_2FinLaw
