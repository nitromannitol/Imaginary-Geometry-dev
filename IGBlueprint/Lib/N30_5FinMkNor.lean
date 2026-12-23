import IGBlueprint.Lib.N30_5FinMkDefs
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 30.5, `MarkedOn`: normal variables given a σ-algebra

`Nor` depends only on the trace of the σ-algebra on an event (`nor_local`), it may be glued from countably many
events (`nor_glue`), and it does not change if a known variable is added (`nor_sub`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N30_5Fin

theorem measurable_cis : Measurable cis := by
  unfold cis; fun_prop

theorem integrable_cis {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (t : ℝ) : Integrable (fun x => cis (t * Y x)) P :=
  Integrable.of_bound (measurable_cis.comp_aemeasurable (hY.const_mul t)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (N30_2Ker.norm_cis _).le)

variable {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E E₀ : Set Ω} {Y Y' V V' : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem nor_mono (h : Nor P G E Y V) {E' : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E' → x ∈ E ∧ V x = V' x) :
    Nor P G E' Y V' := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c, hc, fun t => ?_⟩
  filter_upwards [h1 t, hE] with x h2 h3 h4
  rw [h2 (h3 h4).1, (h3 h4).2]

/-- Two σ-algebras with the same trace on `E₀`. -/
theorem nor_local (hG : G ≤ mΩ) (hG' : G' ≤ mΩ) (h₀ : MeasurableSet[G] E₀)
    (ht : ∀ T, MeasurableSet[G] (E₀ ∩ T) ↔ MeasurableSet[G'] (E₀ ∩ T)) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    (he : ∀ᵐ x ∂P, x ∈ E₀ → Y x = Y' x) (h : Nor P G E Y V) (hE : ∀ᵐ x ∂P, x ∈ E → x ∈ E₀) : Nor P G' E Y' V := by
  obtain ⟨c, hc, h1⟩ := h
  have h₀' : MeasurableSet[G'] E₀ := by
    have := (ht univ).1 (by rwa [inter_univ]); rwa [inter_univ] at this
  refine ⟨E₀.indicator c, fun B hB => ?_, fun t => ?_⟩
  · have e : E₀.indicator c ⁻¹' B = (E₀ ∩ c ⁻¹' B) ∪ (E₀ᶜ ∩ {x | (0 : ℝ) ∈ B}) := by
      ext x
      by_cases hx : x ∈ E₀ <;> simp [hx]
    rw [e]
    refine MeasurableSet.union ((ht _).1 (MeasurableSet.inter h₀ (hc hB))) (MeasurableSet.inter h₀'.compl ?_)
    exact MeasurableSet.const _
  · have i1 := integrable_cis hY t
    have i2 := integrable_cis hY' t
    have h2 := (ae_restrict_iff' (hG _ h₀)).1
      (condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := fun y => cis (t * Y y)) hG hG' h₀ ht)
    have h3 := condExp_indicator (μ := P) i1 h₀'
    have h4 := condExp_indicator (μ := P) i2 h₀'
    have h5 : E₀.indicator (fun y => cis (t * Y y)) =ᵐ[P] E₀.indicator fun y => cis (t * Y' y) := by
      filter_upwards [he] with x hx
      by_cases h6 : x ∈ E₀
      · simp only [indicator_of_mem h6, hx h6]
      · simp only [indicator_of_notMem h6]
    have h6 := condExp_congr_ae (m := G') h5
    filter_upwards [h1 t, h2, h3, h4, h6, hE] with x a1 a2 a3 a4 a5 a6 hx
    have hx0 := a6 hx
    rw [indicator_of_mem hx0] at a3 a4 ⊢
    rw [← a4, ← a5, a3, ← a2 hx0]
    exact a1 hx

omit [IsProbabilityMeasure P] in
/-- **Countably many events.** -/
theorem nor_glue {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[G] (A k)) (h : ∀ k, Nor P G (A k ∩ E) Y V)
    (hc : ∀ᵐ x ∂P, x ∈ E → ∃ k, x ∈ A k) : Nor P G E Y V := by
  choose c hcm hce using h
  have hex : ∀ x, ∃ k, x ∈ A k ∨ ∀ l, x ∉ A l := fun x => by
    by_cases hx : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hx; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr fun l hl => hx ⟨l, hl⟩⟩
  refine ⟨fun x => c (Nat.find (hex x)) x, Measurable.find hcm (fun k => ?_) hex, fun t => ?_⟩
  · have e : {x | x ∈ A k ∨ ∀ l, x ∉ A l} = A k ∪ ⋂ l, (A l)ᶜ := by ext x; simp
    rw [e]
    exact (hA k).union (MeasurableSet.iInter fun l => (hA l).compl)
  · filter_upwards [ae_all_iff.2 fun k => hce k t, hc] with x h1 h2 hx
    obtain ⟨k, hk⟩ := h2 hx
    have h3 : x ∈ A (Nat.find (hex x)) := (Nat.find_spec (hex x)).resolve_right fun h => h k hk
    exact h1 _ ⟨h3, hx⟩

/-- **A known variable may be subtracted.** -/
theorem nor_sub (h : Nor P G E Y V) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P) {κ : Ω → ℝ}
    (hκ : Measurable[G] κ) (he : ∀ᵐ x ∂P, Y x = Y' x + κ x) : Nor P G E Y' V := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨fun x => c x - κ x, hc.sub hκ, fun t => ?_⟩
  have e : (fun x => cis (t * Y' x)) =ᵐ[P] fun x => cis (-(t * κ x)) * cis (t * Y x) := by
    filter_upwards [he] with x hx
    rw [← N30_2Ker.cis_add, hx]
    congr 1; ring
  have hm : Measurable[G] fun x => cis (-(t * κ x)) := measurable_cis.comp (hκ.const_mul t).neg
  have h2 : condExp G P (fun x => cis (-(t * κ x)) * cis (t * Y x)) =ᵐ[P]
      fun x => cis (-(t * κ x)) * condExp G P (fun y => cis (t * Y y)) x :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hm.aestronglyMeasurable
      ((integrable_cis hY' t).congr e) (integrable_cis hY t)
  filter_upwards [condExp_congr_ae (m := G) e, h2, h1 t] with x a1 a2 a3 hx
  rw [a1]
  rw [a2, a3 hx, N30_2Ker.charGaussian_eq, N30_2Ker.charGaussian_eq (t * (c x - κ x)), mul_left_comm, ← N30_2Ker.cis_add]
  congr 2; ring

end IGBlueprint.Lib.N30_5FinMk
