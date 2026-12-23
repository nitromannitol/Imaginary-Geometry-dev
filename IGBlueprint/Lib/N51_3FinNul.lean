import IGBlueprint.Lib.N51_3FinCrs

/-!
# Node 51.3: the complement of a path has few large components

`fin_big`: for a path in the plane and `ε > 0` only finitely many bounded components of the complement have a diameter of at least `ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N51_3Fin

open QuantumZipper.CA.Topo

variable {Z : ℝ → ℂ}

/-- Components which cross a fixed annulus. -/
theorem fin_annulus (hZ : ContinuousOn Z (Icc 0 1)) (a : ℂ) {r1 r2 : ℝ} (h12 : r1 < r2) :
    {V : Set ℂ | ∃ v ∉ Z '' Icc 0 1, V = connectedComponentIn (Z '' Icc 0 1)ᶜ v ∧ Bornology.IsBounded V ∧ ‖v - a‖ < r1 ∧
      ∃ w ∈ V, r2 ≤ ‖w - a‖}.Finite := by
  set X := Z '' Icc 0 1 with hX
  have hXc : IsCompact X := isCompact_Icc.image_of_continuousOn hZ
  -- the pieces
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hZ) ((r2 - r1) / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0:ℝ) < n := (div_pos one_pos hδ).trans hn
  have hnδ : 1 / (n:ℝ) < δ := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  let P : Fin n → Set ℂ := fun k => Z '' Icc ((k:ℝ) / n) (((k:ℝ) + 1) / n)
  have hsub : ∀ k : Fin n, Icc ((k:ℝ) / n) (((k:ℝ) + 1) / n) ⊆ Icc 0 1 := fun k =>
    Icc_subset_Icc (by positivity) ((div_le_one hn0).2 (by exact_mod_cast k.2))
  by_contra hinf
  have hinf : Set.Infinite _ := hinf
  let E := hinf.natEmbedding
  have hE : ∀ i : ℕ, ∃ v ∉ X, (E i : Set ℂ) = connectedComponentIn Xᶜ v ∧ Bornology.IsBounded (E i : Set ℂ) ∧ ‖v - a‖ < r1 ∧
    ∃ w ∈ (E i : Set ℂ), r2 ≤ ‖w - a‖ := fun i => (E i).2
  choose v hv hEv hEb hvr w hw hwr using hE
  have := few_cross (ι := Fin (n + 2)) (κ := Fin n) (X := X) hXc (P := P) (fun k => isPreconnected_Icc.image _ (hZ.mono (hsub k)))
    (fun k => image_mono (hsub k)) (fun x hx => ?_) (a := a) (r1 := r1) (ρ := (r1 + r2) / 2) (r2 := r2) (by linarith) (by linarith) (fun k => ?_)
    (v := fun i => v i) (w := fun i => w i) (fun i => hvr i) (fun i => hwr i) (fun i => hv i) (fun i => by rw [← hEv i]; exact hw i)
    (fun i => by rw [← hEv i]; exact hEb i) (fun i j hij h => ?_)
  · simp only [Fintype.card_fin] at this; omega
  · obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_iUnion]
    rcases ht.2.lt_or_eq with h1 | rfl
    · have h2 : 0 ≤ t * n := mul_nonneg ht.1 hn0.le
      refine ⟨⟨⌊t * n⌋₊, (Nat.floor_lt h2).2 (by nlinarith)⟩, t, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ hn0]; exact Nat.floor_le h2
      · rw [le_div_iff₀ hn0]; exact (Nat.lt_floor_add_one _).le
    · have h3 : 0 < n := by exact_mod_cast hn0
      refine ⟨⟨n - 1, by omega⟩, 1, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_one hn0]; exact_mod_cast Nat.sub_le n 1
      · rw [le_div_iff₀ hn0]; push_cast [Nat.cast_sub h3]; linarith
  · rintro ⟨_, ⟨s, hs, rfl⟩, hsρ⟩ _ ⟨t, ht, rfl⟩
    have h1 : dist t s < δ := by
      refine (Real.dist_le_of_mem_Icc ht hs).trans_lt ?_
      rw [← sub_div]; simpa using hnδ
    have h2 := hu t (hsub k ht) s (hsub k hs) h1
    rw [dist_eq_norm] at h2
    have h3 : ‖Z t - a‖ ≤ ‖Z t - Z s‖ + ‖Z s - a‖ := by rw [show Z t - a = (Z t - Z s) + (Z s - a) by ring]; exact norm_add_le _ _
    have h4 : ‖Z s - a‖ ≤ ‖Z t - Z s‖ + ‖Z t - a‖ := by
      rw [show Z s - a = -(Z t - Z s) + (Z t - a) by ring]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    constructor <;> linarith
  · have h1 := connectedComponentIn_eq h
    rw [← hEv i, ← hEv j] at h1
    exact hij (Fin.ext (E.injective (Subtype.ext h1)))

/-- **Finitely many large components.** -/
theorem fin_big (hZ : ContinuousOn Z (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    {V : Set ℂ | ∃ v ∉ Z '' Icc 0 1, V = connectedComponentIn (Z '' Icc 0 1)ᶜ v ∧ Bornology.IsBounded V ∧
      ∃ x ∈ V, ∃ y ∈ V, ε ≤ ‖x - y‖}.Finite := by
  have hXc : IsCompact (Z '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hZ
  obtain ⟨s, hs, hs'⟩ := hXc.elim_nhds_subcover (fun a => ball a (ε / 8)) fun a _ => ball_mem_nhds a (by positivity)
  refine (s.finite_toSet.biUnion fun a _ => fin_annulus hZ a (r1 := ε / 8) (r2 := ε / 4) (by linarith)).subset ?_
  rintro V ⟨v, hv, hV, hb, x, hx, y, hy, hxy⟩
  have hne : (frontier V).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨x, hx⟩, fun h => ?_⟩
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  obtain ⟨p, hp⟩ := hne
  have hpX : p ∈ Z '' Icc 0 1 := frontier_connectedComponentIn_compl_subset hXc.isClosed v (hV ▸ hp)
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hs' hpX)
  obtain ⟨v', h1, h2⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _ isOpen_ball hpa
  have hV' : V = connectedComponentIn (Z '' Icc 0 1)ᶜ v' := by rw [hV] at h2 ⊢; exact connectedComponentIn_eq h2
  refine mem_iUnion₂.2 ⟨a, ha, v', ?_, hV', hb, by rw [← dist_eq_norm]; exact h1, ?_⟩
  · rw [hV] at h2; exact connectedComponentIn_subset _ _ h2
  · by_contra! h3
    have h4 := h3 x hx
    have h5 := h3 y hy
    have h6 : ‖x - y‖ ≤ ‖x - a‖ + ‖y - a‖ := by
      rw [show x - y = (x - a) - (y - a) by ring]; exact norm_sub_le _ _
    linarith

end IGBlueprint.Lib.N51_3Fin
