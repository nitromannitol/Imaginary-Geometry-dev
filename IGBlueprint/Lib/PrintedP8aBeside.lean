/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aSlit

/-!
# Two lines which leave each other's far sides only before their first contact

`crossing_ends_of_sides`: if after the first common point neither line enters one of the sides of the
other, every component of the complement of both which is not a component of the complement of one of
them has finitely many exceptional prime ends. A component on such a side is a component of the
complement of that line and the initial piece of the other one; every other component is between the
two lines.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex Bornology Function
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.PrintedIV

open P8a

variable {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y : ℝ}

/-- If a set `B` leaves a side `R` of `A` only in a set `K`, the component in `R` of the complement of
`K` and `A` is the component of the complement of `A` and `B`. -/
theorem component_beside {A B K L R : Set ℂ} (h : Sides A L R) (hKB : K ⊆ B) (hBR : B ∩ R ⊆ K)
    {z₀ : ℂ} (hz : z₀ ∈ R) (hzB : z₀ ∉ B) :
    connectedComponentIn (H \ (K ∪ A)) z₀ = connectedComponentIn (H \ (A ∪ B)) z₀ := by
  have hzA : z₀ ∈ H \ A := h.union ▸ Or.inr hz
  have hz' : z₀ ∈ H \ (K ∪ A) := ⟨hzA.1, fun hc => hc.elim (fun hk => hzB (hKB hk)) hzA.2⟩
  have hz'' : z₀ ∈ H \ (A ∪ B) := ⟨hzA.1, fun hc => hc.elim hzA.2 hzB⟩
  set D : Set ℂ := connectedComponentIn (H \ (K ∪ A)) z₀ with hD
  have hDsub : D ⊆ H \ (K ∪ A) := connectedComponentIn_subset _ _
  have hDR : D ⊆ R := by
    have hDA : D ⊆ H \ A := hDsub.trans (sdiff_subset_sdiff_right subset_union_right)
    refine (h.subset_or_subset isPreconnected_connectedComponentIn hDA).resolve_left fun hc => ?_
    exact disjoint_left.1 h.disj (hc (mem_connectedComponentIn hz')) hz
  refine Subset.antisymm ?_ (connectedComponentIn_mono z₀ (sdiff_subset_sdiff_right ?_))
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz') fun w hw => ⟨(hDsub hw).1, ?_⟩
    rintro (hA | hB)
    · exact (hDsub hw).2 (Or.inr hA)
    · exact (hDsub hw).2 (Or.inl (hBR ⟨hB, hDR hw⟩))
  · exact union_subset (hKB.trans subset_union_right) subset_union_left

/-- The points of a line in the closure of a side which it enters only up to the time `t₀` are on the
other set or were visited before `t₀`. -/
theorem trace_inter_closure_subset (hη' : GoodLine η' ζ' y) {A L R C : Set ℂ} (hA : IsClosed A)
    (h : Sides A L R) {t₀ : ℝ≥0} (hBR : trace η' ζ' ∩ R ⊆ η' '' Iic t₀) (hC : C ⊆ R) :
    trace η' ζ' ∩ closure C ⊆ A ∪ η' '' Iic t₀ := by
  rintro _ ⟨⟨u, hu, rfl⟩, hcl⟩
  by_cases hbA : η' u ∈ A
  · exact Or.inl hbA
  right
  by_cases hut : u ≤ t₀
  · exact ⟨u, hut, rfl⟩
  exfalso
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl _ hbA
  set V : Set ℂ := ball (η' u) r ∩ {z : ℂ | 0 < z.im} with hV
  have hVH : V ⊆ H \ A := fun z hz => ⟨hz.2, hrA hz.1⟩
  have hVc : IsPreconnected V :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hVR : V ⊆ R := by
    refine (h.subset_or_subset hVc hVH).resolve_left fun hVL => ?_
    obtain ⟨c, hcr, hcC⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
    have hcR := hC hcC
    have hcH : c ∈ H \ A := h.union ▸ Or.inr hcR
    exact disjoint_left.1 h.disj (hVL ⟨hcr, hcH.1⟩) hcR
  have hlt : t₀ < u := not_le.1 hut
  obtain ⟨u', hu', hlo, -, hball, hH⟩ := hη'.exists_mem_H hu (ball_mem_nhds _ hr)
    (δ := (u - t₀) / 2) (half_pos (tsub_pos_of_lt hlt))
  obtain ⟨v, hv, e⟩ := hBR ⟨⟨u', hu', rfl⟩, hVR ⟨hball, hH⟩⟩
  have hvζ : (v : ℝ≥0∞) ≤ ζ' := le_trans (ENNReal.coe_le_coe.2 ((mem_Iic.1 hv).trans hlt.le)) hu
  have hvu : v = u' := hη'.inj hvζ hu' e
  have h1 : u ≤ u' + (u - t₀) / 2 := tsub_le_iff_right.1 hlo
  have h2 : (u : ℝ) ≤ u' + ((u : ℝ) - t₀) / 2 := by
    have := NNReal.coe_le_coe.2 h1
    rwa [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub hlt.le, NNReal.coe_ofNat] at this
  have h3 : (u' : ℝ) ≤ t₀ := by exact_mod_cast hvu ▸ (mem_Iic.1 hv)
  have h4 : (t₀ : ℝ) < u := by exact_mod_cast hlt
  linarith

/-- **Beside a line.** A component on a side `R` of the second line which the first line enters only up
to the time `s₀` of the first common point. -/
theorem beside_finite_exceptional_ends (hη : GoodLine η ζ x) (hη' : GoodLine η' ζ' y) {s₀ : ℝ≥0}
    (hs₀ : (s₀ : ℝ≥0∞) ≤ ζ) (hmeet : η '' Iic s₀ ∩ trace η' ζ' = {η s₀}) {L R : Set ℂ}
    (h : Sides (trace η' ζ') L R) (hR : trace η ζ ∩ R ⊆ η '' Iic s₀) {z₀ : ℂ} (hzR : z₀ ∈ R)
    (hz₀ : z₀ ∉ trace η ζ) {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1)
      (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ trace η' ζ' ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η ζ ∩
            closure (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀) ∩ ball p r ⊆
              trace η' ζ') ∨
          (p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η' ζ' ∩
            closure (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀) ∩ ball p r ⊆
              trace η ζ)) := by
  have hKB : η '' Iic s₀ ⊆ trace η ζ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, le_trans (ENNReal.coe_le_coe.2 (mem_Iic.1 hu)) hs₀, rfl⟩
  have he : connectedComponentIn (H \ (η '' Iic s₀ ∪ trace η' ζ')) z₀ =
      connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ := by
    rw [union_comm (trace η ζ)]
    exact component_beside h hKB hR hzR hz₀
  have hzR' : z₀ ∈ H \ trace η' ζ' := h.union ▸ Or.inr hzR
  obtain ⟨E, hE, hend⟩ := slit_finite_exceptional_ends hη hη' hs₀ hmeet (z₀ := z₀)
    ⟨hzR'.1, fun hc => hc.elim (fun hk => hz₀ (hKB hk)) hzR'.2⟩ (f := f) (he.symm ▸ hf)
  have hCR : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ⊆ R := by
    refine (h.subset_or_subset isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans
        (sdiff_subset_sdiff_right subset_union_right))).resolve_left fun hc => ?_
    exact disjoint_left.1 h.disj
      (hc (mem_connectedComponentIn ⟨hzR'.1, fun hc => hc.elim hz₀ hzR'.2⟩)) hzR
  have hcl := trace_inter_closure_subset hη hη'.isClosed_trace h hR hCR
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, hcase⟩ := hend q hq hqE
  refine ⟨p, hp, ?_⟩
  rcases hcase with ⟨hpB, r, hr, hsub⟩ | ⟨hpK, r, hr, hsub⟩
  · refine Or.inl ⟨hpB, r, hr, fun w hw => ?_⟩
    rcases hcl hw.1 with h' | h'
    · exact h'
    · exact hsub ⟨h', hw.2⟩
  · refine Or.inr ⟨hpK.imp_left (hKB ·), r, hr, fun w hw => ?_⟩
    exact hKB (hsub ⟨hw.1.1, hw.2⟩)

/-- **Crossing lines, the deterministic part.** After the first common point each line stays out of a
side of the other one. -/
theorem crossing_ends_of_sides (hη : GoodLine η ζ x) (hη' : GoodLine η' ζ' y) {s₀ t₀ : ℝ≥0}
    (hs₀ : (s₀ : ℝ≥0∞) ≤ ζ) (ht₀ : (t₀ : ℝ≥0∞) ≤ ζ')
    (hstart : s₀ = 0 ∧ t₀ = 0 ∨ η s₀ = η' t₀)
    (hfirst : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → (t : ℝ≥0∞) ≤ ζ' → η s = η' t → s₀ ≤ s ∧ t₀ ≤ t)
    {LA RA LB RB : Set ℂ} (hA : Sides (trace η ζ) LA RA) (hB : Sides (trace η' ζ') LB RB)
    (hAB : trace η ζ ∩ LB ⊆ η '' Iic s₀) (hBA : trace η' ζ' ∩ RA ⊆ η' '' Iic t₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ H \ (trace η ζ ∪ trace η' ζ'))
    (h1 : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ≠
      connectedComponentIn (H \ trace η ζ) z₀)
    (h2 : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ≠
      connectedComponentIn (H \ trace η' ζ') z₀)
    {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1)
      (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ trace η' ζ' ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η ζ ∩
            closure (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀) ∩ ball p r ⊆
              trace η' ζ') ∨
          (p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η' ζ' ∩
            closure (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀) ∩ ball p r ⊆
              trace η ζ)) := by
  have hzA : z₀ ∉ trace η ζ := fun h => hz₀.2 (Or.inl h)
  have hzB : z₀ ∉ trace η' ζ' := fun h => hz₀.2 (Or.inr h)
  have hAu : z₀ ∈ LA ∪ RA := hA.union.symm ▸ ⟨hz₀.1, hzA⟩
  have hBu : z₀ ∈ LB ∪ RB := hB.union.symm ▸ ⟨hz₀.1, hzB⟩
  -- without a common point the sides are never entered
  have hnone : ∀ {M : ℝ≥0 → ℂ} {ξ : ℝ≥0∞} {w : ℝ}, GoodLine M ξ w → ∀ {R : Set ℂ}, R ⊆ H →
      ∀ {T : Set ℂ}, T ∩ R ⊆ M '' Iic 0 → T ∩ R ⊆ ∅ := by
    intro M ξ w hM R hR T hT z hz
    obtain ⟨v, hv, e⟩ := hT hz
    have hv0 : v = 0 := le_antisymm (mem_Iic.1 hv) zero_le
    have : (0 : ℝ) < z.im := hR hz.2
    rw [← e, hv0, hM.zero] at this
    simp at this
  have hRA : RA ⊆ H := fun z hz => (hA.union ▸ Or.inr hz : z ∈ H \ trace η ζ).1
  have hLB : LB ⊆ H := fun z hz => (hB.union ▸ Or.inl hz : z ∈ H \ trace η' ζ').1
  rcases hAu with hzLA | hzRA
  swap
  · by_cases hm : η s₀ = η' t₀
    swap
    · obtain ⟨-, h0⟩ := hstart.resolve_right hm
      refine absurd ?_ h1
      rw [← component_beside hA (empty_subset _)
        (hnone hη' hRA (h0 ▸ hBA)) hzRA hzB, empty_union]
    have hmeet : η' '' Iic t₀ ∩ trace η ζ = {η' t₀} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨⟨t₀, mem_Iic.2 le_rfl, rfl⟩, ⟨s₀, hs₀, hm⟩⟩)
      rintro _ ⟨⟨v, hv, rfl⟩, ⟨s, hs, e⟩⟩
      have hvζ : (v : ℝ≥0∞) ≤ ζ' := le_trans (ENNReal.coe_le_coe.2 (mem_Iic.1 hv)) ht₀
      rw [le_antisymm (mem_Iic.1 hv) (hfirst s v hs hvζ e).2]
      rfl
    have hu : trace η' ζ' ∪ trace η ζ = trace η ζ ∪ trace η' ζ' := union_comm _ _
    obtain ⟨E, hE, hend⟩ := beside_finite_exceptional_ends hη' hη ht₀ hmeet hA hBA hzRA hzB
      (f := f) (hu.symm ▸ hf)
    refine ⟨E, hE, fun q hq hqE => ?_⟩
    obtain ⟨p, hp, hcase⟩ := hend q hq hqE
    rw [hu] at hcase
    exact ⟨p, hp, hcase.symm⟩
  rcases hBu with hzLB | hzRB
  · by_cases hm : η s₀ = η' t₀
    swap
    · obtain ⟨h0, -⟩ := hstart.resolve_right hm
      refine absurd ?_ h2
      rw [union_comm (trace η ζ), ← component_beside hB.symm (empty_subset _)
        (hnone hη hLB (h0 ▸ hAB)) hzLB hzA, empty_union]
    have hmeet : η '' Iic s₀ ∩ trace η' ζ' = {η s₀} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨⟨s₀, mem_Iic.2 le_rfl, rfl⟩, ⟨t₀, ht₀, hm.symm⟩⟩)
      rintro _ ⟨⟨v, hv, rfl⟩, ⟨t, ht, e⟩⟩
      have hvζ : (v : ℝ≥0∞) ≤ ζ := le_trans (ENNReal.coe_le_coe.2 (mem_Iic.1 hv)) hs₀
      rw [le_antisymm (mem_Iic.1 hv) (hfirst v t hvζ ht e.symm).1]
      rfl
    exact beside_finite_exceptional_ends hη hη' hs₀ hmeet hB.symm hAB hzLB hzA hf
  obtain ⟨E, hE, hend⟩ := between_finite_exceptional_ends hη hη' hs₀ ht₀ hstart hfirst hA hB
    hAB hBA hzLA hzRB hf
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, hcase⟩ := hend q hq hqE
  refine ⟨p, hp, hcase.imp (fun ⟨hp', r, hr, hsub⟩ => ⟨hp', r, hr, fun w hw => ?_⟩)
    (fun ⟨hp', r, hr, hsub⟩ => ⟨hp', r, hr, fun w hw => ?_⟩)⟩
  · exact hsub ⟨hw.1.1, hw.2⟩
  · exact hsub ⟨hw.1.1, hw.2⟩

end IGBlueprint.PrintedIV
