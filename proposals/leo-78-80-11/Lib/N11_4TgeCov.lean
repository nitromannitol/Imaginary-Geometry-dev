import IGBlueprint.Lib.N11_4TgeCut
import IGBlueprint.Lib.N11_4TfaFat
import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, `HullStep`: finitely many pairs of sets

`cover`: two closed connected sets `R a`, `T a` which depend on a curve `a` of a compact family, are disjoint and close up under limits (`Usc`), are contained in one of
finitely many pairs, and the pair is a Borel function of `a`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4Sqg (Pair)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Near a curve the set stays in a neighbourhood. -/
theorem usc_near {X : Type} [PseudoMetricSpace X] {K : Set X} {R : X → Set Sph} (hR : Usc K R) {a₀ : X} (h₀ : a₀ ∈ K) {U : Set Sph} (hU : IsOpen U) (h : R a₀ ⊆ U) :
    ∃ ε > 0, ∀ a ∈ K, dist a a₀ < ε → R a ⊆ U := by
  by_contra k
  push Not at k
  choose a ha hd hn using fun n : ℕ => k (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp hpU using fun n => not_subset.1 (hn n)
  have hl : Tendsto a atTop (𝓝 a₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨m, -, q, hq, hl'⟩ := hR a a₀ p ha h₀ hl hp
  exact (hU.isClosed_compl.mem_of_tendsto hl' (Eventually.of_forall fun n => hpU _)) (h hq)

/-- One pair near one curve. -/
theorem pair_near {X : Type} [PseudoMetricSpace X] {K : Set X} {R T : X → Set Sph} (hR : Usc K R) (hT : Usc K T) {a₀ : X} (h₀ : a₀ ∈ K)
    (cR : IsPreconnected (R a₀)) (cT : IsPreconnected (T a₀)) (sR : R a₀ ⊆ closure half) (sT : T a₀ ⊆ closure half) (hd : Disjoint (R a₀) (T a₀))
    (lR : ∃ p ∈ R a₀, p ∉ half) (lT : ∃ p ∈ T a₀, p ∉ half) :
    ∃ N C, Pair N C ∧ R a₀ ⊆ N ∧ T a₀ ⊆ C ∧ ∃ ε > 0, ∀ a ∈ K, dist a a₀ < ε → R a ∩ closure half ⊆ N ∧ T a ∩ closure half ⊆ C := by
  have fR := usc_closed hR h₀
  have fT := usc_closed hT h₀
  obtain ⟨U, V, hU, hV, hRU, hTV, hUV⟩ := (T4Space.toNormalSpace.normal _ _ fR fT hd : SeparatedNhds _ _)
  obtain ⟨N, O, n1, n2, n3, n4, n5, n6, o1, o2, o3⟩ := N11_4Tfa.exists_fat fR sR cR (lR.imp fun _ h => h.1) hU hRU
  obtain ⟨C, O', m1, m2, m3, m4, m5, m6, p1, p2, p3⟩ := N11_4Tfa.exists_fat fT sT cT (lT.imp fun _ h => h.1) hV hTV
  obtain ⟨ε, e0, he⟩ := usc_near hR h₀ o1 o2
  obtain ⟨ε', e0', he'⟩ := usc_near hT h₀ p1 p2
  refine ⟨N, C, ⟨n1, m1, n2, m2, n3, m3, n4, m4, hUV.mono n5 m5, lR.imp fun _ h => ⟨n6 h.1, h.2⟩, lT.imp fun _ h => ⟨m6 h.1, h.2⟩⟩, n6, m6, min ε ε', lt_min e0 e0',
    fun a ha hda => ⟨fun q hq => o3 ⟨he a ha (hda.trans_le (min_le_left _ _)) hq.1, hq.2⟩, fun q hq => p3 ⟨he' a ha (hda.trans_le (min_le_right _ _)) hq.1, hq.2⟩⟩⟩

/-- **Finitely many pairs.** -/
theorem cover {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {K : Set X} (hKc : IsCompact K) (hne : K.Nonempty) {R T : X → Set Sph} (hR : Usc K R) (hT : Usc K T)
    (cR : ∀ a ∈ K, IsPreconnected (R a)) (cT : ∀ a ∈ K, IsPreconnected (T a)) (sR : ∀ a ∈ K, R a ⊆ closure half) (sT : ∀ a ∈ K, T a ⊆ closure half)
    (hd : ∀ a ∈ K, Disjoint (R a) (T a)) (lR : ∀ a ∈ K, ∃ p ∈ R a, p ∉ half) (lT : ∀ a ∈ K, ∃ p ∈ T a, p ∉ half) :
    ∃ (n : ℕ) (N C : Fin n → Set Sph) (ix : X → Fin n), Measurable ix ∧ (∀ i, Pair (N i) (C i) ∧ ∃ a ∈ K, R a ⊆ N i ∧ T a ⊆ C i) ∧
      ∀ a ∈ K, R a ⊆ N (ix a) ∧ T a ⊆ C (ix a) := by
  classical
  have key := fun a₀ : K => pair_near hR hT a₀.2 (cR _ a₀.2) (cT _ a₀.2) (sR _ a₀.2) (sT _ a₀.2) (hd _ a₀.2) (lR _ a₀.2) (lT _ a₀.2)
  choose N C h1 h2 h3 ε e0 h4 using key
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun a : K => ball a.1 (ε a)) (fun a => isOpen_ball) fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (e0 _)⟩
  obtain ⟨b, hb⟩ := hne
  let g : ℕ → K := fun j => if h : j < t.card then (t.equivFin.symm ⟨j, h⟩).1 else ⟨b, hb⟩
  have hg : ∀ x ∈ t, ∃ j < t.card, g j = x := fun x hx => by
    refine ⟨t.equivFin ⟨x, hx⟩, (t.equivFin ⟨x, hx⟩).2, ?_⟩
    show (dite _ _ _ : K) = x
    rw [dite_eq_left (t.equivFin ⟨x, hx⟩).2]
    simp
  have hp : ∀ a : X, ∃ j, a ∈ ball (g j).1 (ε (g j)) ∨ j = t.card := fun a => ⟨t.card, Or.inr rfl⟩
  have hm : ∀ j, MeasurableSet {a : X | a ∈ ball (g j).1 (ε (g j)) ∨ j = t.card} := fun j => by
    by_cases h : j = t.card
    · simp only [h, or_true]; exact MeasurableSet.univ
    · simp only [h, or_false]; exact isOpen_ball.measurableSet
  have hle : ∀ a, Nat.find (hp a) ≤ t.card := fun a => Nat.find_min' _ (Or.inr rfl)
  refine ⟨t.card + 1, fun i => N (g i), fun i => C (g i), fun a => ⟨Nat.find (hp a), Nat.lt_succ_of_le (hle a)⟩, ?_, fun i => ⟨h1 _, (g i).1, (g i).2, h2 _, h3 _⟩, fun a ha => ?_⟩
  · have h : Measurable fun a => Nat.find (hp a) := measurable_find hp hm
    refine measurable_to_countable' fun i => ?_
    have e : (fun a => (⟨Nat.find (hp a), Nat.lt_succ_of_le (hle a)⟩ : Fin (t.card + 1))) ⁻¹' {i} = (fun a => Nat.find (hp a)) ⁻¹' {i.1} := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff]
    rw [e]; exact h (measurableSet_singleton _)
  · have h : a ∈ ball (g (Nat.find (hp a))).1 (ε (g (Nat.find (hp a)))) := by
      rcases Nat.find_spec (hp a) with h | h
      · exact h
      · exfalso
        obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (ht ha)
        obtain ⟨j, hj, e⟩ := hg x hx
        have := Nat.find_min' (hp a) (Or.inl (e ▸ hax : a ∈ ball (g j).1 (ε (g j))))
        omega
    obtain ⟨q1, q2⟩ := h4 _ a ha h
    exact ⟨fun p hp => q1 ⟨hp, sR a ha hp⟩, fun p hp => q2 ⟨hp, sT a ha hp⟩⟩

instance : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve

example : OpensMeasurableSpace (Curve × (Side → Curve)) := inferInstance

end IGBlueprint.Lib.N11_4Tge
