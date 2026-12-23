import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Bands
import IGBlueprint.S09Data
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_5Fin
import IGBlueprint.Lib.N10_3Fin
import IGBlueprint.Lib.N10_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.1. The estimate proved together with 9.2. No lower bound on
the left sums apart from the opening test. -/
theorem n10_1 (k B r m : ℝ) (hk : ordinary k) (hB : 0 ≤ B) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ CapPower k B r m a C := by
  exact Lib.N10_1.cap_estimate k B r m hk hB hr

/-- 10.2. Take an index set with one element for a single cut. The cost
is summed before applying the exponential bound. -/
theorem n10_2 (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (k : ℝ) (w : Word), ordinary k → w.ready →
    ∀ {ι : Type} [Countable ι] (R : ι → StripTest) (E : ℝ),
    0 ≤ E → E ≤ 1 → (∀ i, (R i).valid ∧ (R i).disks (chordal k w) C a) →
    (∀ i j, i ≠ j → Disjoint (R i).support (R j).support) →
    (∀ F : Finset ι, ∑ i ∈ F, (R i).cost ≤ E) →
    (E = 0 → ∀ i, (R i).area = ∅) ∧
    (0 < E → (chordal k w).real {γ | ∃ i, enters γ (R i).area} ≤ K * Real.exp (-c/E)) := by
  obtain ⟨C₀, hC₀, hext⟩ := Lib.N10_2Ext.exists_ext
  exact Lib.N10_2.n10_2_of_ext hC₀ hext C a hC ha

/-- 10.3. Position uniformity, including an omitted mark. -/
theorem n10_3 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (ε : ℝ) (he : 0 < ε) :
    (∃ K, compactCurves K ∧ (∀ c ∈ K, halfChord c ∧ c.Simple) ∧
      ∀ w : Word, w.single l r → (chordal k w).real Kᶜ < ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (w : Word) (s : Side) (h : ℝ),
      w.single l r → w.protects k s → (chordal k w).real (nearUnit s h δ) < ε) := by
  exact Lib.N10_3Fin.n10_3 k l r hk hl hr ε he

/-- 10.4. Includes the continuation domain, with newly exposed bank images.
Width, opposite clearance and weights are fixed before choosing δ. -/
theorem n10_4 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (b d ε : ℝ) (hb : 0 < b) (hd : 0 < d) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (w : Word) (s : Side) (h : ℝ) (f : SphereMap), w.single l r → w.protects k s →
      ContinuationChart f → (chordal k w).real {c | CloseToBank f s h b d δ c} < ε := by
  exact Lib.N10_4Fin.n10_4 k l r hk hl hr b d ε hb hd he

/-- 10.5. Joint probability, before any conditioning on termination. -/
theorem n10_5 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
      (stageLaw k w).real {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧
        R*b < ‖a.η t‖} ≤ C*R^(-c) := by
  exact IGBlueprint.Lib.N10_5.n10_5_of_width hk fun hr =>
    IGBlueprint.Lib.N10_5.widthTail_surv hk.1 hk.2 hr

end IGBlueprint
