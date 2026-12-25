import MoT.S09D2E
import MoT.S05M4

/-!
# Piece 9g2: the beads of the thin wedge are a good family (`12-inward.tex` lines 88 to 101 and 164 to 170)

Labels, areas and sums over the beads: 4.C2a (`S04J0.labels_sizes_sums_of`) with the tails 4.C1b
(`S04C1.tails`); half area: 5.M4 (`S05M4.bead_gauge`); the rules of 3.1 from 3.A2, 3.A4, 3.A5. What holds for almost every point of the intensity holds
for all beads (`S04J0.ae_mark`). The lists are Borel, because for a good family they are the Borel function `S09D2.lst` of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Sk09

variable {γ : ℝ}

/-- The rules of 3.1 for a field with the good event of 3.A2 and the support of 3.A5. -/
theorem readings (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : Sk03.AreaGood γ h) (D : diffuseSupport (points U) (qArea γ h)) :
    AreaReadings γ h :=
  ⟨H.lim, D, fun _ hu => (S03A2M.area_add hγ H hu).2, fun _ _ hψ => (S03A4.area_chart hγ H hψ).2⟩

/-- Almost every field of the class has the rules of 3.1. -/
theorem ae_readings (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, Sk03.AreaGood γ h ∧ AreaReadings γ h := by
  filter_upwards [S05M4.ae_area hγ hμ, (S03A5.diffuse_support hγ).1 U μ hμ] with h h1 h2
  exact ⟨h1, readings hγ h1 h2⟩

/-- **9g2, the beads of the thin wedge are a good family**, and its lists are measurable. -/
theorem beads_good : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    (∀ᵐ r ∂thinRaw γ w, GoodBeads γ (Entry.before (r := r)) Entry.field) ∧
    ∀ ε : ℝ, 0 < ε → AEMeasurable (rawBig γ ε) (thinRaw γ w) := by
  intro γ w hγ hw hw'
  have hc : 0 < -wedgeDrift γ w := by
    have p2 : w / γ < γ / 2 := by rw [div_lt_iff₀ hγ.1]; nlinarith
    rw [S04J0.drift_eq hγ]; linarith
  have hσ : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) := SRO3.sigmaFinite_beadMeasure hγ hc
  have hL := ((S03S2.fields hγ).2.2.2.2.2.2.1 _ hc).1
  have hmark : ∀ᵐ h ∂beadMeasure γ (-wedgeDrift γ w), AreaReadings γ h ∧
      (∃! x : ℝ, 0 < x ∧ Anc.Gauge.area.size γ univ h x = qArea γ h univ / 2) ∧ 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ := by
    filter_upwards [ae_readings hγ hL, (S05M4.bead_gauge hγ _ hc).2, ((S04C1.tails hγ).2.1 _ hc).1] with h h1 h2 h3
    exact ⟨h1.2, h2.1, h3.1, h3.2.1⟩
  have good : ∀ᵐ r ∂thinRaw γ w, GoodBeads γ (Entry.before (r := r)) Entry.field := by
    filter_upwards [S04J0.ae_mark _ hmark, S04J0.labels_sizes_sums_of @S03A2M.choice_borel @S04C1.tails hγ hw hw'] with r h1 h2
    obtain ⟨-, h3, -, h4⟩ := h2
    have hm : ∀ i : Entry r, _ := fun i => h1 i.1 _ _ (S04J0.eq_some_lab i.2)
    refine ⟨fun i => lt_irrefl _, fun i j k => lt_trans, fun i j => ?_, fun i => (hm i).2.1, fun i => (hm i).2.2.2, fun i => (hm i).2.2.1, fun ε hε i => ?_⟩
    · rcases lt_trichotomy (lab r i.1) (lab r j.1) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext (h3 _ _ i.2 j.2 h)))
      · exact Or.inr (Or.inr h)
    · have h5 := (h4 .area).1 (lab r i.1)
      have h6 := ENNReal.finite_const_le_of_tsum_ne_top h5.ne (ENNReal.ofReal_pos.2 hε).ne'
      refine (h6.preimage (f := (Subtype.val : Entry r → ℕ)) Subtype.val_injective.injOn).subset ?_
      rintro j ⟨hj, hj'⟩
      show ENNReal.ofReal ε ≤ if (r j.1).isSome ∧ lab r j.1 ≤ lab r i.1 then Anc.Gauge.area.total γ (fieldAt r j.1) else 0
      rw [ite_eq_left ⟨j.2, le_of_lt hj⟩]
      exact hj'.le
  exact ⟨good, fun ε _ => ⟨fun r => S09D2.lst γ ε (plainBeads γ r), (S09D2.measurable_lst γ ε).comp (measurable_plainBeads γ),
    good.mono fun r hr => S09D2.rawBig_eq hr ε⟩⟩

end MoT.S09B2B
