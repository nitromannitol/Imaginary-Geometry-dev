import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N29_12FinSelect

/-!
# 77.5, `SecondLaw`: measure theory of a stop which is known only on an event

`cover`: the values of a Borel map on a Borel event are covered, up to a null set, by countably many closed sets of values.
`factor`: a measurable choice of a point of the event with a given value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} {φ : X → Y}

theorem cover (hE : MeasurableSet E) (hφ : Measurable φ) :
    ∃ K : ℕ → Set Y, (∀ n, IsClosed (K n) ∧ K n ⊆ φ '' E) ∧ ∀ᵐ x ∂μ, x ∈ E → ∃ n, φ x ∈ K n := by
  let _ := upgradeStandardBorel X
  set ρ := (μ.restrict E).map φ with hρ
  have hA : NullMeasurableSet (φ '' E) ρ :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet (hE.analyticSet_image hφ) ρ
  obtain ⟨t, ht, htm, hte⟩ := hA.exists_measurable_subset_ae_eq
  have hk : ∀ n : ℕ, ∃ F ⊆ t, IsClosed F ∧ ρ (t \ F) < ((n : ENNReal) + 1)⁻¹ := fun n =>
    htm.exists_isClosed_sdiff_lt (measure_ne_top _ _) (ENNReal.inv_ne_zero.2 (by finiteness))
  choose K hKt hKc hKl using hk
  refine ⟨K, fun n => ⟨hKc n, (hKt n).trans ht⟩, ?_⟩
  have h0 : ρ (t \ ⋃ n, K n) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ENNReal)) (by simpa using hε.ne')
    rw [zero_add]
    refine (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans ((hKl n).le.trans (le_trans ?_ hn.le))
    exact ENNReal.inv_le_inv.2 le_self_add
  have h1 : ∀ᵐ y ∂ρ, y ∈ φ '' E → ∃ n, y ∈ K n := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hte.mem_iff] with y h2 h3 h4
    by_contra hn
    exact h2 ⟨h3.2 h4, fun h => hn (mem_iUnion.1 h)⟩
  have h2 := ae_of_ae_map hφ.aemeasurable h1
  rw [ae_restrict_iff' hE] at h2
  exact h2.mono fun x hx hxE => hx hxE ⟨x, hxE, rfl⟩

theorem factor [Nonempty X] (hE : MeasurableSet E) (hφ : Measurable φ) :
    ∃ h : Y → X, Measurable h ∧ ∀ᵐ x ∂μ, x ∈ E → h (φ x) ∈ E ∧ φ (h (φ x)) = φ x := by
  let _ := upgradeStandardBorel X
  have hR : MeasurableSet {z : Y × X | z.2 ∈ E ∧ φ z.2 = z.1} :=
    (measurable_snd hE).inter (measurableSet_eq_fun (hφ.comp measurable_snd) measurable_fst)
  obtain ⟨h, hh, hs⟩ := N29_12Fin.exists_selection hR.analyticSet ((μ.restrict E).map φ)
  refine ⟨h, hh, ?_⟩
  have h2 := ae_of_ae_map hφ.aemeasurable hs
  rw [ae_restrict_iff' hE] at h2
  exact h2.mono fun x hx hxE => hx hxE ⟨x, hxE, rfl⟩

end IGBlueprint.Lib.N77_5FinPrd
