import IGBlueprint.Lib.N53_1FinHAcc

/-!
# Node 53.1, `OrderStep`: the set between two arms

**`Between.sub`**: the set between two arms is determined by the samples of the two arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol arc_of_fol)
open IGBlueprint.Lib.N46_2Fin (Arcy)

variable {a b a' b' : OffRay} {P P' B C : Set ℂ}

theorem armPts_sub (ha : Arcy a) (ha' : Arcy a') (e : a.sample = a'.sample) : armPts a ⊆ armPts a' := by
  obtain ⟨φ, h0, -, hm, -, h4⟩ := same_path ha ha' e
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨φ s, by rw [mem_Ici, ← h0]; exact hm.monotoneOn (mem_Ici.2 le_rfl) hs hs, (h4 s hs).symm⟩

theorem armPts_eq (ha : Arcy a) (ha' : Arcy a') (e : a.sample = a'.sample) : armPts a = armPts a' :=
  (armPts_sub ha ha' e).antisymm (armPts_sub ha' ha e.symm)

/-- An arm which runs to infinity is closed. -/
theorem armPts_closed (ha : Arcy a) (h : a.toInfinity) : IsClosed (armPts a) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT⟩ := (h.eventually_ge_atTop (z.re + 1)).exists_forall_of_atTop
  have h1 : armPts a ⊆ a.u '' Icc 0 T ∪ {w : ℂ | z.re + 1 ≤ w.re} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t T with h2 | h2
    · exact .inl ⟨t, ⟨ht, h2⟩, rfl⟩
    · exact .inr (hT t h2)
  have h2 : IsClosed (a.u '' Icc 0 T ∪ {w : ℂ | z.re + 1 ≤ w.re}) :=
    (isCompact_Icc.image ha.1).isClosed.union (isClosed_le continuous_const Complex.continuous_re)
  rcases closure_minimal h1 h2 hz with ⟨t, ht, e⟩ | h3
  · exact ⟨t, ht.1, e⟩
  · have h3 : z.re + 1 ≤ z.re := h3
    linarith

/-- A simple piece of one path is a simple piece of the other path. -/
theorem piece_move (ha : Arcy a) (ha' : Arcy a') (e : a.sample = a'.sample) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂) (hi : InjOn a.u (Icc t₁ t₂)) :
    ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ < s₂ ∧ InjOn a'.u (Icc s₁ s₂) ∧ N28_2Fin.arc a.u t₁ t₂ = N28_2Fin.arc a'.u s₁ s₂ := by
  obtain ⟨φ, h0, hc, hm, -, h4⟩ := same_path ha ha' e
  have hI : Icc t₁ t₂ ⊆ Ici 0 := fun s hs => h1.trans hs.1
  refine ⟨φ t₁, φ t₂, ?_, hm h1 (h1.trans h12.le) h12, ?_, ?_⟩
  · rw [← h0]; exact hm.monotoneOn (mem_Ici.2 le_rfl) h1 h1
  · intro y hy y' hy' h
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h12.le (hc.mono hI) hy
    obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc h12.le (hc.mono hI) hy'
    rw [← h4 s (hI hs), ← h4 s' (hI hs')] at h
    rw [hi hs hs' h]
  · exact arc_of_fol h12 ha.1.continuousOn ha'.1.continuousOn ⟨hc.mono hI, hm.mono hI, fun r hr => (h4 r (hI hr)).symm⟩

/-- A connected set which does not meet the frontier of `P` and meets `P` is in `P`. -/
theorem sub_of_frontier (hC : IsPreconnected C) (h : (C ∩ P).Nonempty) (hF : Disjoint C (frontier P)) : C ⊆ P := by
  have h1 : ∀ w ∈ C, w ∈ closure P → w ∈ interior P := fun w hw hw' => by
    by_contra h2
    exact Set.disjoint_left.1 hF hw ⟨hw', h2⟩
  obtain ⟨w, hw, hwP⟩ := h
  refine (hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun w hw hw' => hw' (subset_closure (interior_subset hw))) (fun w hw => ?_) ⟨w, hw, h1 w hw (subset_closure hwP)⟩).trans interior_subset
  by_cases h2 : w ∈ closure P
  · exact .inl (h1 w hw h2)
  · exact .inr h2

/-- One arm: the bank in `P` gives a bank in `P'`. -/
theorem side_move (ha : Arcy a) (ha' : Arcy a') (e : a.sample = a'.sample) {s : ℝ} (H : BankSide a B P s) (H' : BankSide a' B P' s)
    {t₁ t₂ x r : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂) (hr : 0 < r) (hx : r < |x|) (hi : InjOn a.u (Icc t₁ t₂))
    (hC : bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' C) (hCB : Disjoint C B) (hCP : C ⊆ P) :
    bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' P' := by
  have h2 : bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' Bᶜ := hC.trans (image_mono fun z hz => Set.disjoint_left.1 hCB hz)
  have h3 := (H t₁ t₂ h1 h12 hi x r hr hx h2).1 (hC.trans (image_mono hCP))
  obtain ⟨s₁, s₂, g1, g2, g3, g4⟩ := piece_move ha ha' e h1 h12 hi
  rw [g4] at h2 ⊢
  exact (H' s₁ s₂ g1 g2 g3 x r hr hx h2).2 h3

/-- **The set between two arms is determined by the samples.** -/
theorem Between.sub (ha : Arcy a) (hb : Arcy b) (ha' : Arcy a') (hb' : Arcy b') (h0 : a.u 0 = b.u 0) (ea : a.sample = a'.sample)
    (eb : b.sample = b'.sample) (ia : a.toInfinity) (ib : b.toInfinity) (H : Between a b P) (H' : Between a' b' P') : P ⊆ P' := by
  intro z hz
  obtain ⟨k1, k2, k3, k4⟩ := H'
  rw [← armPts_eq ha ha' ea, ← armPts_eq hb hb' eb] at k1 k2 k3 k4
  set B := armPts a ∪ armPts b with hB
  have hBc : IsClosed B := (armPts_closed ha ia).union (armPts_closed hb ib)
  by_cases hzB : z ∈ B
  · exact k2 hzB
  set C := connectedComponentIn Bᶜ z with hCd
  have c1 : IsOpen C := hBc.isOpen_compl.connectedComponentIn
  have c2 : IsPreconnected C := isPreconnected_connectedComponentIn
  have c3 : z ∈ C := mem_connectedComponentIn hzB
  have c4 : Disjoint C B := Set.disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw
  have c5 : frontier C ⊆ B := QuantumZipper.CA.Topo.frontier_connectedComponentIn_compl_subset hBc z
  have c6 : (frontier C).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨z, c3⟩, fun h => ?_⟩
    exact Set.disjoint_left.1 c4 (h ▸ mem_univ (a.u 0)) (.inl ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have c7 : C ⊆ P := sub_of_frontier c2 ⟨z, c3, hz⟩ (c4.mono_right H.bdry)
  obtain ⟨t₁, t₂, x, r, g1, g2, g3, g4, g5⟩ := exists_bank ha hb h0 c1 c4 c5 c6
  -- a point of the half disk
  have key : ∀ e : Curve, bankDisk e x r ⊆ pt '' C → bankDisk e x r ⊆ pt '' P' → z ∈ P' := fun e e1 e2 => by
    have h1 : e.slitChart (pt (((r / 2 : ℝ) : ℂ) * Complex.I + x)) ∈ bankDisk e x r := ⟨_, hd_mid g3, rfl⟩
    obtain ⟨w, hw, h2⟩ := e1 h1
    obtain ⟨w', hw', h3⟩ := e2 h1
    have h4 : w = w' := OnePoint.coe_injective (h2.trans h3.symm)
    exact sub_of_frontier c2 ⟨w, hw, h4 ▸ hw'⟩ (c4.mono_right k1) c3
  rcases g5 with ⟨g5, g6⟩ | ⟨g5, g6⟩
  · exact key _ g6 (side_move ha ha' ea H.left k3 g1 g2 g3 g4 g5 g6 c4 c7)
  · exact key _ g6 (side_move hb hb' eb H.right k4 g1 g2 g3 g4 g5 g6 c4 c7)

end IGBlueprint.Lib.N53_1Fin
