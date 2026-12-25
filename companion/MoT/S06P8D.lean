import MoT.S06P8AB

/-!
# 6.P8, part D: the thinning of a list of fields, a Borel map up to null sets

`thinList ρ L`: of the fields of the list `L` those whose radial part reaches `ρ`, each seen from its first hit of `ρ`.
`Start ρ K`: `K` is seen from its first hit of `ρ` and has modes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06

abbrev Fl : Type := Fld quantumStrip

/-- The radial part of a field on the strip reaches `ρ`. -/
def Up (ρ : ℝ) (K : Fl) : Prop := ∃ x : ℝ, ρ ≤ mode 0 K x

/-- The thinned list. -/
def thinList (ρ : ℝ) (L : ℕ → Fl) (k : ℕ) : Fl := recenter ρ (L (Nat.nth (fun j => Up ρ (L j)) k))

/-! ## One field -/

/-- If the first hit of `ρ` is at `τ`, the recentered field does not depend on the chart. -/
theorem recenter_slide {ρ τ : ℝ} {K : Fl} (h : IsLeast {x | mode 0 K x = ρ} τ) (c : ℝ) : recenter ρ (slide c K) = slide τ K := by
  have h1 : IsLeast {x | mode 0 (slide c K) x = ρ} (τ - c) := by
    refine ⟨?_, fun x hx => ?_⟩
    · show mode 0 (slide c K) (τ - c) = ρ
      rw [S06O3.mode_slide, sub_add_cancel]; exact h.1
    · have hx : mode 0 (slide c K) x = ρ := hx
      rw [S06O3.mode_slide] at hx
      have := h.2 hx
      linarith
  unfold recenter
  rw [h1.csInf_eq, S06O3.slide_slide, sub_add_cancel]

theorem recenter_eq {ρ τ : ℝ} {K : Fl} (h : IsLeast {x | mode 0 K x = ρ} τ) : recenter ρ K = slide τ K := by
  unfold recenter; rw [h.csInf_eq]

theorem up_slide {ρ : ℝ} {K : Fl} (c : ℝ) : Up ρ (slide c K) ↔ Up ρ K := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x + c, by rwa [S06O3.mode_slide] at hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x - c, by rwa [S06O3.mode_slide, sub_add_cancel]⟩

/-- `K` has modes and is seen from its first hit of `ρ`. -/
structure Start (ρ : ℝ) (K : Fl) : Prop where
  cont : Continuous (mode 0 K)
  zero : mode 0 K 0 = ρ
  neg : ∀ x ≤ 0, mode 0 K x ≤ ρ

/-- The first hit of a higher level, at a positive time. -/
theorem Start.isLeast {ρ ρ' : ℝ} {K : Fl} (h : Start ρ K) (hρ : ρ < ρ') (hu : Up ρ' K) :
    IsLeast {x | mode 0 K x = ρ'} (QuantumZipper.Williams.hitLevel (fun t : ℝ≥0 => mode 0 K t) ρ' : ℝ) := by
  obtain ⟨x, hx⟩ := hu
  have hx0 : 0 < x := by
    by_contra h0
    have := h.neg x (not_lt.1 h0)
    linarith
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hx0.le h.cont.continuousOn (show ρ' ∈ Icc (mode 0 K 0) (mode 0 K x) from ⟨by rw [h.zero]; exact hρ.le, hx⟩)
  have hc : Continuous fun t : ℝ≥0 => mode 0 K t := h.cont.comp NNReal.continuous_coe
  refine ⟨QuantumZipper.Williams.hitLevel_mem hc ⟨⟨y, hy.1⟩, hy'⟩, fun z hz => ?_⟩
  have hz : mode 0 K z = ρ' := hz
  have hz0 : 0 ≤ z := by
    by_contra h0
    have := h.neg z (not_le.1 h0).le
    linarith
  have h1 : QuantumZipper.Williams.hitLevel (fun t : ℝ≥0 => mode 0 K t) ρ' ≤ ⟨z, hz0⟩ := csInf_le (OrderBot.bddBelow _) hz
  exact NNReal.coe_le_coe.2 h1

/-! ## Borel versions -/

/-- The right half of the radial path; zero for fields without modes. -/
def rpath (K : Fl) (t : ℝ≥0) : ℝ := if S06O2.ModeGood K then S06O2.mode 0 K t else 0

theorem continuous_rpath (K : Fl) : Continuous (rpath K) := by
  unfold rpath
  split_ifs with h
  · exact (h.continuous 0).comp NNReal.continuous_coe
  · exact continuous_const

theorem rpath_ind (t : ℝ≥0) : (fun K => rpath K t) = {K : Fl | S06O2.ModeGood K}.indicator fun K => S06O2.mode 0 K (t : ℝ) := by
  funext K
  by_cases hK : S06O2.ModeGood K
  · refine Eq.trans ?_ (indicator_of_mem (s := {K : Fl | S06O2.ModeGood K}) hK _).symm
    exact ite_eq_left hK
  · refine Eq.trans ?_ (indicator_of_notMem (s := {K : Fl | S06O2.ModeGood K}) hK _).symm
    exact ite_eq_right hK

theorem measurable_mode_at (x : ℝ) : Measurable fun K : Fl => S06O2.mode 0 K x := S06P8A.measurable_mode_at x measurable_id

theorem measurable_rpath (t : ℝ≥0) : Measurable fun K => rpath K t := by
  rw [rpath_ind]; exact (measurable_mode_at t).indicator S06O2.measurableSet_modeGood

theorem rpath_eq {K : Fl} (h : S06O2.ModeGood K) : rpath K = fun t : ℝ≥0 => mode 0 K t := by
  funext t; unfold rpath; rw [ite_eq_left h, S06O3.mode_eq h]

/-- "Reaches `ρ`" as a Borel set. -/
def upSetB (ρ : ℝ) : Set Fl := {K | ∃ t, rpath K t = ρ}

theorem measurableSet_upSetB (ρ : ℝ) : MeasurableSet (upSetB ρ) := by
  have e : upSetB ρ = (fun K => fun t => rpath K t - ρ) ⁻¹' QuantumZipper.Williams.zeroSet := by
    ext K
    rw [mem_preimage, QuantumZipper.Williams.mem_zeroSet_iff (show Continuous fun t => rpath K t - ρ from (continuous_rpath K).sub continuous_const)]
    simp only [sub_eq_zero]; rfl
  rw [e]
  exact (measurable_pi_iff.2 fun t => (measurable_rpath t).sub_const ρ) QuantumZipper.Williams.measurableSet_zeroSet

/-- The recentering as a Borel map. -/
def recB (ρ : ℝ) (K : Fl) : Fl := slide (QuantumZipper.Williams.hitLevel (rpath K) ρ : ℝ) K

theorem measurable_recB (ρ : ℝ) : Measurable (recB ρ) :=
  S06O3.measurable_slide.comp (measurable_id.prodMk (measurable_coe_nnreal_real.comp
    (QuantumZipper.Williams.measurable_hitLevel_gen (f := rpath) continuous_rpath measurable_rpath ρ)))

theorem Start.mem_upSetB {ρ ρ' : ℝ} {K : Fl} (h : Start ρ K) (hg : S06O2.ModeGood K) (hρ : ρ < ρ') : K ∈ upSetB ρ' ↔ Up ρ' K := by
  show (∃ t, rpath K t = ρ') ↔ _
  rw [rpath_eq hg]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.ge⟩, fun hu => ⟨_, (h.isLeast hρ hu).1⟩⟩

theorem Start.recB_eq {ρ ρ' : ℝ} {K : Fl} (h : Start ρ K) (hg : S06O2.ModeGood K) (hρ : ρ < ρ') (hu : Up ρ' K) : recB ρ' K = recenter ρ' K := by
  unfold recB
  rw [rpath_eq hg, recenter_eq (h.isLeast hρ hu)]

/-! ## The place of the `k`-th member -/

section Nth
variable {X : Type*} [MeasurableSpace X] {p : ℕ → X → Prop}

theorem measurable_count (hp : ∀ j, MeasurableSet {x | p j x}) (m : ℕ) : Measurable fun x => Nat.count (fun j => p j x) m := by
  induction m with
  | zero =>
    have : (fun x => Nat.count (fun j => p j x) 0) = fun _ => 0 := funext fun _ => Nat.count_zero _
    rw [this]; exact measurable_const
  | succ m ih =>
    have : (fun x => Nat.count (fun j => p j x) (m + 1)) = fun x => Nat.count (fun j => p j x) m + if p m x then 1 else 0 :=
      funext fun x => Nat.count_succ _ _
    rw [this]
    exact ih.add (Measurable.ite (hp m) measurable_const measurable_const)

theorem measurable_nth (hp : ∀ j, MeasurableSet {x | p j x}) (k : ℕ) : Measurable fun x => Nat.nth (fun j => p j x) k := by
  have hQ : ∀ m, MeasurableSet {x | p m x ∧ Nat.count (fun j => p j x) m = k} := fun m =>
    (hp m).inter (measurable_count hp m (measurableSet_singleton k))
  refine measurable_to_countable' fun m => ?_
  have e : (fun x => Nat.nth (fun j => p j x) k) ⁻¹' {m} = {x | p m x ∧ Nat.count (fun j => p j x) m = k} ∪
      ((⋂ n, {x | p n x ∧ Nat.count (fun j => p j x) n = k}ᶜ) ∩ {_x | m = 0}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    by_cases h : ∀ hf : (Set.ofPred fun j => p j x).Finite, k < hf.toFinset.card
    · have h1 := Nat.nth_mem k h
      have h2 := Nat.count_nth h
      constructor
      · rintro rfl; exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, -⟩)
        · exact Nat.count_injective h1 h3 (h2.trans h4.symm)
        · exact absurd ⟨h1, h2⟩ (h3 _)
    · push Not at h
      obtain ⟨hf, h⟩ := h
      have h0 : Nat.nth (fun j => p j x) k = 0 := Nat.nth_of_card_le hf h
      have h1 : ∀ n, ¬(p n x ∧ Nat.count (fun j => p j x) n = k) := fun n ⟨a, b⟩ => by
        have := Nat.count_lt_card hf a
        omega
      rw [h0]
      constructor
      · intro h; exact Or.inr ⟨h1, h.symm⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd h (h1 m)
        · exact h.symm
  rw [e]
  exact (hQ m).union ((MeasurableSet.iInter fun n => (hQ n).compl).inter (MeasurableSet.const _))

end Nth

/-! ## The thinning -/

/-- The thinning as a Borel map. -/
def thinB (ρ : ℝ) (L : ℕ → Fl) (k : ℕ) : Fl := recB ρ (L (Nat.nth (fun j => L j ∈ upSetB ρ) k))

theorem measurable_thinB (ρ : ℝ) : Measurable (thinB ρ) := by
  refine measurable_pi_iff.2 fun k => (measurable_recB ρ).comp ?_
  have h1 : Measurable fun q : (ℕ → Fl) × ℕ => q.1 q.2 := measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h1.comp (measurable_id.prodMk (measurable_nth (p := fun j (L : ℕ → Fl) => L j ∈ upSetB ρ)
    (fun j => (measurable_pi_apply j) (measurableSet_upSetB ρ)) k))

theorem thinB_eq {ρ ρ' : ℝ} (hρ : ρ < ρ') {L : ℕ → Fl} (h : ∀ j, Start ρ (L j) ∧ S06O2.ModeGood (L j)) (hi : {j | Up ρ' (L j)}.Infinite) :
    thinB ρ' L = thinList ρ' L := by
  have e : (fun j => L j ∈ upSetB ρ') = fun j => Up ρ' (L j) := funext fun j => propext ((h j).1.mem_upSetB (h j).2 hρ)
  funext k
  unfold thinB thinList
  rw [e]
  exact (h _).1.recB_eq (h _).2 hρ (Nat.nth_mem_of_infinite hi k)

end MoT.S06P8
