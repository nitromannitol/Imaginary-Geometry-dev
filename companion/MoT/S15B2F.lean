import MoT.S15A52
import MoT.S15A62

/-!
# 15.B2, part F: `P_W = W_W` for all `W > 0` (15.B1 (a))

From the pieces 15.A1, 15.A41, 15.A52, 15.A62 and 13.1. This is the proof of `Sk15JoinA`, written here again because the join files import the statement of
15.B2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B2

open MoT.Anc MoT.Sk15

theorem eq_of_records {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {μ ν : Measure (Chain (Bead γ))}
    (hμ : ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) μ ∧ ∀ᵐ r ∂ρ, LeftGood γ r)
    (hν : ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) ν ∧ ∀ᵐ r ∂ρ, LeftGood γ r)
    (h : ∀ L : ℝ, 0 < L → μ.map (record γ L) = ν.map (record γ L)) : μ = ν := by
  obtain ⟨hm, ⟨Φ, hΦ, hΦ'⟩, -⟩ := MoT.S15A4.records_aux hγ
  let R : Chain (Bead γ) → ℕ → Chain (Bead γ) := fun C n => record γ n C
  have hR : Measurable R := measurable_pi_iff.2 fun n => hm n
  have key : ∀ κ : Measure (Chain (Bead γ)),
      (∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) κ ∧ ∀ᵐ r ∂ρ, LeftGood γ r) →
      IsProbabilityMeasure κ ∧ (κ.map R).map Φ = κ := by
    rintro κ ⟨ρ, hρ, ⟨h1, rfl⟩, h2⟩
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_map hΦ hR, AEMeasurable.map_map_of_aemeasurable (hΦ.comp hR).aemeasurable h1]
    exact Measure.map_congr (h2.mono fun r hr => hΦ' r hr)
  obtain ⟨pμ, eμ⟩ := key μ hμ
  obtain ⟨pν, eν⟩ := key ν hν
  have hj : μ.map R = ν.map R := by
    have : IsProbabilityMeasure (ν.map R) := inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset ℕ => (ν.map R).map I.restrict) (fun I => ?_) fun I => rfl
    have hI : Measurable (I.restrict : (ℕ → Chain (Bead γ)) → I → Chain (Bead γ)) := I.measurable_restrict
    have hg : Measurable fun (D : Chain (Bead γ)) (i : I) => record γ ((i : ℕ) : ℝ) D := measurable_pi_iff.2 fun i => hm _
    have e : I.restrict ∘ R = (fun (D : Chain (Bead γ)) (i : I) => record γ ((i : ℕ) : ℝ) D) ∘ record γ ((I.sup id + 1 : ℕ) : ℝ) := by
      funext C i
      refine (record_record γ ?_ C).symm
      exact_mod_cast (Finset.le_sup (f := id) i.2).trans (Nat.le_succ _)
    show (μ.map R).map I.restrict = (ν.map R).map I.restrict
    rw [Measure.map_map hI hR, Measure.map_map hI hR, e, ← Measure.map_map hg (hm _), ← Measure.map_map hg (hm _),
      h _ (by exact_mod_cast Nat.succ_pos _)]
  rw [← eμ, ← eν, hj]

theorem aux_thin {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : auxLaw γ w = wedge γ w := by
  obtain ⟨⟨ℓ, hℓ⟩, C, -, hA⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := hA ℓ hℓ
  obtain ⟨hm, -, hg⟩ := MoT.S15A4.records_aux hγ
  have hM : (contactLaw γ w ℓ).real univ ≠ 0 := (ENNReal.toReal_pos h0.ne' h1.ne).ne'
  have ha := hg w hw hw' _ (Or.inl rfl)
  have hb := hg w hw hw' _ (Or.inr rfl)
  have pa : IsProbabilityMeasure (auxLaw γ w) := by
    obtain ⟨ρ, hρ, h, -⟩ := ha
    rw [← h.2]; infer_instance
  refine eq_of_records hγ ha hb fun L hL => ?_
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (hm L) hA, Measure.map_apply (hm L) hA]
  have hi : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hbd : ∃ C, ∀ x, |A.indicator (fun _ => (1 : ℝ)) x| ≤ C := ⟨1, fun x => by
    by_cases hx : x ∈ A <;> simp [hx]⟩
  have h2 := mul_left_cancel₀ hM (tendsto_nhds_unique (MoT.S15A52.arm_zoom hγ hw hw' hℓ L hL _ hi hbd) (MoT.S15A6.poisson_reading hγ hw hw' hℓ L hL _ hi hbd))
  have h3 : ∀ μ : Measure (Chain (Bead γ)), ∫ C, A.indicator (fun _ => (1 : ℝ)) (record γ L C) ∂μ = μ.real (record γ L ⁻¹' A) := fun μ => by
    rw [show (fun C => A.indicator (fun _ => (1 : ℝ)) (record γ L C)) = (record γ L ⁻¹' A).indicator fun _ => (1 : ℝ) from rfl,
      integral_indicator_const _ (hm L hA)]
    simp
  rw [h3, h3] at h2
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h2

/-- **15.B1 (a)**: `P_W = W_W` for all `W > 0`. -/
theorem aux_eq {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : auxLaw γ W = wedge γ W := by
  rcases lt_or_ge W (γ ^ 2 / 2) with h | h
  exacts [aux_thin hγ hW h, (MoT.Sk13.text_13_1 hγ).1 W h]

theorem rep_raw {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : Represents γ W (rawWedge γ W) :=
  ⟨(measurable_plainBeads γ).aemeasurable, (aux_eq hγ hW).symm⟩

end MoT.S15B2
