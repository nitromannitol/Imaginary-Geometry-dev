import IGBlueprint.Laws

/-!
# A measurable integer with given jumps

`R` is a record of a sample `x`. Any two samples with the same record differ by an integer `D x y`, and these integers add up:
`D x z = D x y + D y z`. That `D x y = k` is seen by a measurable set `S k` of pairs. Then there is one measurable integer
`N` with `N x - N y = D x y` for any two samples with the same record, off a null set (`exists_cocycle_integer`).

The integer is the smallest most likely value of `D x ·` under the conditional law of the sample given its record. If `x` is
replaced by a `y` with the same record, this law is moved by `D x y`, and so is the integer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace IGBlueprint.PrintedP5

/-- An integer which is found by disjoint measurable sets is measurable. -/
theorem exists_measurable_pick {X : Type*} [MeasurableSpace X] {L : ℤ → Set X} (hL : ∀ k, MeasurableSet (L k))
    (hd : ∀ x k j, x ∈ L k → x ∈ L j → k = j) : ∃ N : X → ℤ, Measurable N ∧ ∀ x k, x ∈ L k → N x = k := by
  let N : X → ℤ := fun x => if h : ∃ k, x ∈ L k then h.choose else 0
  have hN : ∀ x k, x ∈ L k → N x = k := fun x k hk => by
    have h : ∃ k, x ∈ L k := ⟨k, hk⟩
    show (if h : ∃ k, x ∈ L k then h.choose else 0) = k
    rw [dif_pos h]
    exact hd x _ _ h.choose_spec hk
  have h0 : ∀ x, (¬ ∃ k, x ∈ L k) → N x = 0 := fun x h => dif_neg h
  refine ⟨N, measurable_to_countable' fun k => ?_, hN⟩
  have hU : MeasurableSet (⋃ j, L j)ᶜ := (MeasurableSet.iUnion hL).compl
  by_cases hk : k = 0
  · have : N ⁻¹' {k} = L k ∪ (⋃ j, L j)ᶜ := by
      ext x
      constructor
      · intro hx
        by_cases h : ∃ j, x ∈ L j
        · obtain ⟨j, hj⟩ := h
          have h1 : N x = k := hx
          rw [hN x j hj] at h1
          exact Or.inl (h1 ▸ hj)
        · exact Or.inr fun h1 => h (mem_iUnion.1 h1)
      · rintro (hx | hx)
        · exact hN x k hx
        · exact (h0 x fun h => hx (mem_iUnion.2 h)).trans hk.symm
    rw [this]
    exact (hL k).union hU
  · have : N ⁻¹' {k} = L k := by
      ext x
      constructor
      · intro hx
        have h1 : N x = k := hx
        by_cases h : ∃ j, x ∈ L j
        · obtain ⟨j, hj⟩ := h
          rw [hN x j hj] at h1
          exact h1 ▸ hj
        · exact absurd (h1.symm.trans (h0 x h)) hk
      · exact hN x k
    rw [this]
    exact hL k

/-- `k` is the smallest place at which `ν` is largest. -/
def IsMode (ν : ℤ → ℝ≥0∞) (k : ℤ) : Prop :=
  (∀ j, ν j ≤ ν k) ∧ ∀ i < k, ∃ j, ν i < ν j

theorem IsMode.unique {ν : ℤ → ℝ≥0∞} {k j : ℤ} (hk : IsMode ν k) (hj : IsMode ν j) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · obtain ⟨i, hi⟩ := hj.2 k h
    exact absurd (hk.1 i) (not_le.2 hi)
  · exact h
  · obtain ⟨i, hi⟩ := hk.2 j h
    exact absurd (hj.1 i) (not_le.2 hi)

theorem IsMode.shift {ν ν' : ℤ → ℝ≥0∞} {d k : ℤ} (h : ∀ j, ν j = ν' (j - d)) (hk : IsMode ν' k) : IsMode ν (k + d) := by
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · rw [h, h, add_sub_cancel_right]
    exact hk.1 _
  · obtain ⟨j, hj⟩ := hk.2 (i - d) (by linarith)
    refine ⟨j + d, ?_⟩
    rwa [h, h, add_sub_cancel_right]

/-- A summable sequence which is not zero has a smallest place of its largest value. -/
theorem exists_isMode {ν : ℤ → ℝ≥0∞} (hs : ∑' k, ν k ≠ ∞) (h0 : ∃ k, ν k ≠ 0) : ∃ k, IsMode ν k := by
  obtain ⟨k₀, hk₀⟩ := h0
  have hf : {k : ℤ | ν k₀ ≤ ν k}.Finite := ENNReal.finite_const_le_of_tsum_ne_top hs hk₀
  obtain ⟨k₁, hk₁, hmax⟩ := Set.exists_max_image _ ν hf ⟨k₀, le_refl (ν k₀)⟩
  have hk₁' : ν k₀ ≤ ν k₁ := hk₁
  have hall : ∀ j, ν j ≤ ν k₁ := fun j => by
    rcases le_total (ν k₀) (ν j) with h | h
    · exact hmax j h
    · exact h.trans hk₁'
  have hg : {k : ℤ | ν k₁ ≤ ν k}.Finite := hf.subset fun k (hk : ν k₁ ≤ ν k) => hk₁'.trans hk
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image _ (fun k : ℤ => k) hg ⟨k₁, le_refl (ν k₁)⟩
  have hk' : ν k₁ ≤ ν k := hk
  refine ⟨k, fun j => (hall j).trans hk', fun i hi => ⟨k₁, not_le.1 fun h => ?_⟩⟩
  exact absurd (hmin i h) (not_le.2 hi)

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **A measurable integer with given jumps.** -/
theorem exists_cocycle_integer {R : X → Y} (hR : Measurable R) {S : ℤ → Set (X × X)} (hS : ∀ k, MeasurableSet (S k))
    {Ω : Set X} (hΩ : ∀ᵐ x ∂μ, x ∈ Ω) {E : Set Y} {D : X → X → ℤ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, R x = R y → R x ∈ E → ∀ k, (x, y) ∈ S k ↔ k = D x y)
    (hadd : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, R x = R y → R x = R z → R x ∈ E → D x z = D x y + D y z) :
    ∃ N : X → ℤ, Measurable N ∧ ∃ Ω₁ ⊆ Ω, (∀ᵐ x ∂μ, x ∈ Ω₁) ∧
      ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, R x = R y → R x ∈ E → N x - N y = D x y := by
  -- a measurable set of full measure
  set G : Set X := (toMeasurable μ Ωᶜ)ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable μ Ωᶜ).compl
  have hGΩ : G ⊆ Ω := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable μ Ωᶜ h)
  have hG1 : ∀ᵐ x ∂μ, x ∈ G := by
    have h1 : μ Gᶜ = 0 := by
      rw [hG, compl_compl, measure_toMeasurable]
      exact hΩ
    exact h1
  -- the conditional law of the sample given the record
  set κ : Kernel Y X := condDistrib id R μ with hκ
  let A : Set (Y × X) := {z | R z.2 = z.1} ∩ {z | z.2 ∈ G}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst).inter (measurable_snd hGm)
  have h1 : ∀ᵐ z ∂(μ.map R) ⊗ₘ κ, z ∈ A := by
    rw [hκ, compProd_map_condDistrib hR.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hR.prodMk measurable_id).aemeasurable hA).2 ?_
    filter_upwards [hG1] with x hx
    exact ⟨rfl, hx⟩
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ x' ∂κ (R x), R x' = R x ∧ x' ∈ G :=
    ae_of_ae_map hR.aemeasurable (Measure.ae_ae_of_ae_compProd h1)
  let ν : X → ℤ → ℝ≥0∞ := fun x k => κ (R x) (Prod.mk x ⁻¹' S k)
  have hν : ∀ k, Measurable fun x => ν x k := fun k =>
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap R hR) (hS k)
  have hL : ∀ k, MeasurableSet {x | IsMode (ν x) k} := fun k => by
    have e : {x | IsMode (ν x) k} = (⋂ j, {x | ν x j ≤ ν x k}) ∩ ⋂ i, ⋂ (_ : i < k), ⋃ j, {x | ν x i < ν x j} := by
      ext x
      constructor
      · intro hx
        exact ⟨mem_iInter.2 hx.1, mem_iInter.2 fun i => mem_iInter.2 fun hi => mem_iUnion.2 (hx.2 i hi)⟩
      · intro hx
        have h1 := mem_iInter.1 hx.1
        have h2 := fun i hi => mem_iUnion.1 (mem_iInter.1 (mem_iInter.1 hx.2 i) hi)
        exact ⟨h1, h2⟩
    rw [e]
    exact (MeasurableSet.iInter fun j => measurableSet_le (hν j) (hν k)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j =>
        measurableSet_lt (hν i) (hν j))
  obtain ⟨N, hN, hN'⟩ := exists_measurable_pick hL fun x k j hk hj => IsMode.unique hk hj
  refine ⟨N, hN, G ∩ {x | ∀ᵐ x' ∂κ (R x), R x' = R x ∧ x' ∈ G}, fun x hx => hGΩ hx.1, ?_, ?_⟩
  · filter_upwards [hG1, h2] with x h3 h4
    exact ⟨h3, h4⟩
  -- the law of `D x ·` has a mode
  have mode : ∀ x ∈ G, (∀ᵐ x' ∂κ (R x), R x' = R x ∧ x' ∈ G) → R x ∈ E → ∃ k, IsMode (ν x) k := fun x hx hx' hE => by
    let B : Set X := {x' | R x' = R x} ∩ G
    have hB : MeasurableSet B := (measurableSet_eq_fun hR measurable_const).inter hGm
    have hB0 : κ (R x) Bᶜ = 0 := hx'
    let T : ℤ → Set X := fun k => Prod.mk x ⁻¹' S k ∩ B
    have hTm : ∀ k, MeasurableSet (T k) := fun k => (measurable_prodMk_left (hS k)).inter hB
    have key : ∀ x' ∈ B, ∀ k, (x, x') ∈ S k ↔ k = D x x' := fun x' h3 k =>
      hD x (hGΩ hx) x' (hGΩ h3.2) (h3.1 : R x' = R x).symm hE k
    have hTd : Pairwise fun i j => Disjoint (T i) (T j) := fun i j hij => disjoint_left.2 fun x' h3 h4 =>
      hij (((key x' h3.2 i).1 h3.1).trans ((key x' h4.2 j).1 h4.1).symm)
    have hTU : ⋃ k, T k = B := Subset.antisymm (iUnion_subset fun k => inter_subset_right) fun x' h3 =>
      mem_iUnion.2 ⟨D x x', (key x' h3 _).2 rfl, h3⟩
    have hTν : ∀ k, κ (R x) (T k) = ν x k := fun k => measure_inter_conull hB0
    have hsum : ∑' k, ν x k = 1 := by
      rw [← tsum_congr hTν, ← measure_iUnion hTd hTm, hTU]
      exact (prob_compl_eq_zero_iff hB).1 hB0
    refine exists_isMode (by rw [hsum]; exact ENNReal.one_ne_top) ?_
    by_contra h3
    push Not at h3
    rw [tsum_congr h3, tsum_zero] at hsum
    exact zero_ne_one hsum
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy hE
  obtain ⟨k, hk⟩ := mode y hy hy' (hxy ▸ hE)
  have hsh : ∀ j, ν x j = ν y (j - D x y) := fun j => by
    show κ (R x) (Prod.mk x ⁻¹' S j) = κ (R y) (Prod.mk y ⁻¹' S (j - D x y))
    rw [← hxy]
    refine measure_congr ?_
    have hx2 : ∀ᵐ x' ∂κ (R x), R x' = R x ∧ x' ∈ G := hx'
    filter_upwards [hx2] with x' h3
    refine propext ?_
    show (x, x') ∈ S j ↔ (y, x') ∈ S (j - D x y)
    rw [hD x (hGΩ hx) x' (hGΩ h3.2) h3.1.symm hE, hD y (hGΩ hy) x' (hGΩ h3.2) (hxy.symm.trans h3.1.symm) (hxy ▸ hE),
      hadd x (hGΩ hx) y (hGΩ hy) x' (hGΩ h3.2) hxy h3.1.symm hE]
    constructor <;> intro h4 <;> linarith
  rw [hN' x _ (hk.shift hsh), hN' y k hk, add_sub_cancel_left]

end IGBlueprint.PrintedP5
