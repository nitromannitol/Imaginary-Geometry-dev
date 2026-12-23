import Mathlib

/-!
# Node 10.9: sparse families of events

`Sp μ θ U`: each finite set `S` of indices is bad throughout with (outer) probability at most `θ ^ |S|`.
`Sp.union`: two types of failure. `sp_classes`: indices in boundedly many classes.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N10_9Fin

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Joint failure at each finite set of indices. -/
def Sp (μ : Measure Ω) (θ : ℝ) (U : ι → Ω → Prop) : Prop :=
  ∀ S : Finset ι, μ {ω | ∀ i ∈ S, U i ω} ≤ ENNReal.ofReal (θ ^ S.card)

theorem Sp.mono {θ θ' : ℝ} {U V : ι → Ω → Prop} (h : Sp μ θ U) (h0 : 0 ≤ θ) (hθ : θ ≤ θ')
    (hUV : ∀ᵐ ω ∂μ, ∀ i, V i ω → U i ω) : Sp μ θ' V := fun S =>
  (measure_mono_ae (by filter_upwards [hUV] with ω hω hV i hi using hω i (hV i hi))).trans
    ((h S).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 hθ _)))

/-- **Two types of failure.** -/
theorem Sp.union {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {U V : ι → Ω → Prop} (hU : Sp μ (θ ^ 2) U)
    (hV : Sp μ (θ ^ 2) V) : Sp μ (2 * θ) (fun i ω => U i ω ∨ V i ω) := fun S => by
  classical
  have hcov : {ω | ∀ i ∈ S, U i ω ∨ V i ω} ⊆ ⋃ T ∈ S.powerset, {ω | (∀ i ∈ T, U i ω) ∧ ∀ i ∈ S \ T, V i ω} := by
    intro ω hω
    refine mem_iUnion₂.2 ⟨S.filter fun i => U i ω, Finset.mem_powerset.2 (Finset.filter_subset _ _),
      fun i hi => (Finset.mem_filter.1 hi).2, fun i hi => ?_⟩
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hi
    exact (hω i h2).resolve_left fun h4 => h3 (Finset.mem_filter.2 ⟨h2, h4⟩)
  have key : ∀ T ∈ S.powerset, μ {ω | (∀ i ∈ T, U i ω) ∧ ∀ i ∈ S \ T, V i ω} ≤ ENNReal.ofReal (θ ^ S.card) := by
    intro T hT
    have hTS := Finset.mem_powerset.1 hT
    have hc := Finset.card_sdiff_add_card_eq_card hTS
    rcases le_total S.card (2 * T.card) with h2 | h2
    · refine (measure_mono fun ω hω => hω.1).trans ((hU T).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 h2
    · refine (measure_mono fun ω hω => hω.2).trans ((hV _).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum key).trans ?_))
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by norm_num)]
  simp

/-- **Finitely many types of failure.** -/
theorem sp_iUnion {θ : ℝ} (h0 : 0 < θ) {T : ℕ} : ∃ θ' : ℝ, 0 < θ' ∧ θ' ≤ 1 ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → ι → Ω → Prop},
      (∀ t < T, Sp μ θ' (U t)) → Sp μ θ (fun i ω => ∃ t < T, U t i ω) := by
  induction T generalizing θ with
  | zero =>
    refine ⟨1, one_pos, le_rfl, fun {Ω ι} _ {μ} _ {U} _ S => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · rw [show {ω | ∀ i ∈ S, ∃ t < 0, U t i ω} = ∅ from eq_empty_of_forall_notMem fun ω hω => by
        obtain ⟨t, ht, -⟩ := hω i hi; exact absurd ht (Nat.not_lt_zero t), measure_empty]
      exact zero_le
  | succ T ih =>
    set η := min (θ / 2) 1 with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨θ₁, h1, h2, H⟩ := ih (θ := η ^ 2) (by positivity)
    refine ⟨min θ₁ (η ^ 2), by positivity, (min_le_left _ _).trans h2, fun {Ω ι} _ {μ} _ {U} hU => ?_⟩
    have a1 := H (U := U) fun t ht => (hU t (by omega)).mono (by positivity) (min_le_left _ _)
      (.of_forall fun ω i h => h)
    have a2 : Sp μ (η ^ 2) (U T) := (hU T (by omega)).mono (by positivity) (min_le_right _ _)
      (.of_forall fun ω i h => h)
    refine (Sp.union hη0.le (min_le_right _ _) a1 a2).mono (by positivity)
      (by linarith [min_le_left (θ / 2) 1]) (.of_forall fun ω i => ?_)
    rintro ⟨t, ht, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h3 | rfl
    · exact Or.inl ⟨t, h3, h⟩
    · exact Or.inr h

/-- **Indices in boundedly many classes.** -/
theorem sp_classes {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {M : ℕ} (hM : 0 < M) (κ : ι → Fin M) {U : ι → Ω → Prop}
    (h : ∀ t : Fin M, ∀ S : Finset ι, (∀ i ∈ S, κ i = t) →
      μ {ω | ∀ i ∈ S, U i ω} ≤ ENNReal.ofReal ((θ ^ M) ^ S.card)) : Sp μ θ U := fun S => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Fin M, S.card ≤ M * (S.filter fun i => κ i = t).card := by
    by_contra hn
    push Not at hn
    have h2 := Finset.card_eq_sum_card_fiberwise (f := κ) (s := S) (t := Finset.univ) fun i _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have h3 : M * S.card = ∑ t : Fin M, M * (S.filter fun i => κ i = t).card := by rw [← Finset.mul_sum, ← h2]
    have h4 : ∑ t : Fin M, M * (S.filter fun i => κ i = t).card < ∑ _t : Fin M, S.card :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun t _ => hn t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega
  have hsub : {ω | ∀ i ∈ S, U i ω} ⊆ {ω | ∀ i ∈ S.filter (fun i => κ i = t), U i ω} :=
    fun ω hω i hi => hω i (Finset.mem_filter.1 hi).1
  refine (measure_mono hsub).trans
    ((h t _ fun i hi => (Finset.mem_filter.1 hi).2).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← pow_mul]
  exact pow_le_pow_of_le_one h0 h1 ht

end IGBlueprint.Lib.N10_9Fin
