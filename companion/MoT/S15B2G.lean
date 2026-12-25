import MoT.S15B2F

/-!
# 15.B2, part G: the inner length of the left side is infinite

* `chainSum`: the sum of a size over the beads of an ordered chain, a Borel function of the chain.
* `ae_sum_aux`: the right bank of a chain of law `P_w` has infinite length.
* `cut_facts`: the cut wedge matches, and the right bank of its left side has infinite length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B2

open MoT.Anc MoT.Sk15

/-! ## Sums over the beads of a chain -/

/-- The sum of the size `f` over the objects of an ordered chain. -/
def chainSum {X : Type} (f : X → ℝ≥0∞) : Chain X → ℝ≥0∞ :=
  Quotient.lift (fun r : RawChain X => ∑' n, entry f r n) (by
    rintro r s ⟨e, h1, -⟩
    have key : ∀ r : RawChain X, ∑' n, entry f r n = ∑' n : {n // (r n).isSome}, f ((r n.1).get n.2).2 := fun r => by
      have h : (Function.support fun n => entry f r n) ⊆ {n | (r n).isSome} := fun n hn => by
        by_contra h
        exact hn (by simp [entry, Option.not_isSome_iff_eq_none.1 h])
      rw [← tsum_subtype_eq_of_support_subset h]
      exact tsum_congr fun n => entry_eq f n.2
    show ∑' n, entry f r n = ∑' n, entry f s n
    rw [key, key, ← e.tsum_eq]
    exact tsum_congr fun n => by rw [h1 n])

theorem meas_chainSum {X : Type} [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) : Measurable (chainSum f) := by
  have h2 : Measurable fun r : RawChain X => ∑' n, entry f r n := Measurable.tsum fun n => S15A4.meas_entry hf n
  intro B hB
  exact h2 hB

theorem chainSum_beads {γ : ℝ} (f : Bead γ → ℝ≥0∞) (r : RawChain HField) :
    chainSum f (plainBeads γ r) = ∑' n, if (r n).isSome then f (Bead.of γ (fieldAt r n)) else 0 := by
  show ∑' n, entry f (r.map (Bead.of γ)) n = _
  refine tsum_congr fun n => ?_
  by_cases h : (r n).isSome
  · rw [ite_eq_left h, S15A4.entry_map h]
  · simp [entry, RawChain.map, Option.not_isSome_iff_eq_none.1 h]

/-! ## The inner length is infinite -/

/-- The sum of the lengths of the right banks. -/
abbrev rightSum (γ : ℝ) : Chain (Bead γ) → ℝ≥0∞ := chainSum (beadLen γ .right)

theorem rightSum_beads {γ : ℝ} (r : RawChain HField) :
    rightSum γ (plainBeads γ r) = ∑' n, if (r n).isSome then beadLen γ .right (Bead.of γ (fieldAt r n)) else 0 := chainSum_beads _ r

theorem meas_rightSum (γ : ℝ) : MeasurableSet {C : Chain (Bead γ) | rightSum γ C = ⊤} :=
  meas_chainSum (S15A4.meas_beadLen γ .right) (measurableSet_singleton ⊤)

/-- **The right bank of a chain of law `P_w` has infinite length.** -/
theorem ae_sum_aux {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ C ∂auxLaw γ w, rightSum γ C = ⊤ := by
  suffices h : ∃ ρ : Measure (RawChain HField), Represents γ w ρ ∧ ∀ᵐ r ∂ρ, rightSum γ (plainBeads γ r) = ⊤ by
    obtain ⟨ρ, h1, h2⟩ := h
    rw [← h1.2]
    exact (ae_map_iff h1.1 (meas_rightSum γ)).2 h2
  rcases le_or_gt w (γ ^ 2 / 2) with h | h
  · obtain ⟨ρ, -, h1, h2, -⟩ := MoT.S13P1.middle_regular hγ hw h
    refine ⟨ρ, h1, h2.mono fun r ⟨hr, hi⟩ => ?_⟩
    rw [rightSum_beads, ← hi .right]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hn
      have e : fieldAt r n = g := by simp [fieldAt, hg]
      rw [e]
      exact beadLen_eq fun a ha => S13R3.bank_dil (hr.length n l g hg).1 ha _
    · rfl
  · refine ⟨rawWedge γ w, rep_raw hγ hw, ?_⟩
    have h1 := MoT.GEN.ae_wedge_area_length hγ hw
    have hset : MeasurableSet {r : RawChain HField | rightSum γ (plainBeads γ r) = ⊤} := (measurable_plainBeads γ) (meas_rightSum γ)
    unfold rawWedge at h1 ⊢
    rw [ite_eq_left h.le] at h1 ⊢
    refine (ae_map_iff RawChain.measurable_single.aemeasurable hset).2 ?_
    filter_upwards [ae_of_ae_map RawChain.measurable_single.aemeasurable h1, MoT.GEN.ae_thick_bank hγ h.le] with g h2 h3
    have h4 := (h2 0 0 g rfl).2.1
    show rightSum γ (plainBeads γ (RawChain.single g)) = ⊤
    rw [rightSum_beads, ENNReal.tsum_eq_top_of_eq_top ⟨0, ?_⟩]
    show beadLen γ .right (Bead.of γ g) = ⊤
    rw [beadLen_eq fun a ha => S13R3.bank_dil h4 ha _]
    exact h3.2 .right

/-- **15.B1 for the cut wedge**: the cut matches, and the right bank of the left side has infinite length. -/
theorem cut_facts {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    CutMatches γ (cutWedge γ W₁ W₂) ∧ ∀ᵐ r ∂cutWedge γ W₁ W₂, rightSum γ (sector γ 0 r) = ⊤ := by
  obtain ⟨a1, a2, -⟩ := MoT.Sk13.text_13_3 hγ h₁ h₂ (rep_raw hγ (add_pos h₁ h₂))
  refine ⟨a2, ?_⟩
  have p2 : IsProbabilityMeasure (auxLaw γ W₂) := by rw [aux_eq hγ h₂]; infer_instance
  have h3 : ∀ᵐ p ∂(auxLaw γ W₁).prod (auxLaw γ W₂), rightSum γ p.1 = ⊤ := Measure.quasiMeasurePreserving_fst.ae (ae_sum_aux hγ h₁)
  rw [← a1.2] at h3
  exact ae_of_ae_map a1.1 h3

end MoT.S15B2
