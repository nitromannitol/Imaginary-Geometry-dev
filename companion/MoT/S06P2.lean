import MoT.S06P2H

/-!
# P2: the observation times and the trial times (text §6.2, `09-marks.tex` lines 86 to 102 and 156 to 167)

Proved. "Is a stopping time" is `StopAE`: almost surely equal to a stopping time of `𝒢⁺`, because the σ-algebra of `Ω` need not be complete.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0}
  {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-! ## Words -/

/-- An event which compares the observation with a block end is known at the observation. -/
theorem lt_block (E : Exploration γ w P 𝒢 D S H pos) {τ : Ω → WithTop ℝ≥0} (h : IsStoppingTime (plus P 𝒢) τ) (j : ℕ) :
    MeasurableSet[h.measurableSpace] {ω | τ ω < S j ω} := lt_block' E h j

/-! ## The area observations -/

/-- **"These times in succession are stopping times."** -/
theorem obs_stop (E : Exploration γ w P 𝒢 D S H pos) {ε : ℝ} (hε : 0 < ε) (i : ℕ) : StopAE P 𝒢 (obs D S H γ ε i) := obs_stop' E hε i

/-- **What the area observations are.** Almost surely: each is a legal cut with left area `ε`; they increase strictly; only finitely many come
before a block end; and they are exactly one in each gap whose component has area larger than `ε`, and none in the other gaps. -/
theorem obs_spec (E : Exploration γ w P 𝒢 D S H pos) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, (∀ i, obs D S H γ ε i ω ≠ ⊤ →
        ω ∈ Legal D S (obs D S H γ ε i) ∧ leftArea H γ (tm (obs D S H γ ε i) ω) ω = ENNReal.ofReal ε ∧
        obs D S H γ ε i ω < obs D S H γ ε (i + 1) ω) ∧
      (∀ j, {i | obs D S H γ ε i ω < S j ω}.Finite) ∧
      (∀ g : Gap D S ω, ENNReal.ofReal ε < g.area γ H → ∃! i, ∃ t ∈ Ioo g.1.1 g.1.2, obs D S H γ ε i ω = t) ∧
      ∀ (g : Gap D S ω) (i : ℕ), ∀ t ∈ Ioo g.1.1 g.1.2, obs D S H γ ε i ω = t → ENNReal.ofReal ε < g.area γ H := by
  filter_upwards [ae_path E] with ω p using p.obs_spec hε

/-! ## The later times in the same gap -/

theorem hit_stop (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : StopAE P 𝒢 σ) : StopAE P 𝒢 (hit D S H r σ) := hit_stop' E r hσ

theorem wait_stop (E : Exploration γ w P 𝒢 D S H pos) (l : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : StopAE P 𝒢 σ) :
    StopAE P 𝒢 (wait D S pos l σ) := wait_stop' E l hσ

/-- **What the waiting time is**: from every legal cut it is finite, in the same gap, and the cut has moved by exactly `l`. -/
theorem wait_spec (E : Exploration γ w P 𝒢 D S H pos) :
    ∀ᵐ ω ∂P, ∀ l : ℝ, 0 ≤ l → ∀ σ : Ω → WithTop ℝ≥0,
      (wait D S pos l σ ω ≠ ⊤ ↔ ω ∈ Legal D S σ) ∧
      (ω ∈ Legal D S σ → ω ∈ Legal D S (wait D S pos l σ) ∧ σ ω ≤ wait D S pos l σ ω ∧
        Together D S ω (tm σ ω) (tm (wait D S pos l σ) ω) ∧ pos (tm (wait D S pos l σ) ω) ω - pos (tm σ ω) ω = l) := by
  filter_upwards [ae_path E] with ω p l hl σ using ⟨⟨legal_of_wait, fun h => (p.wait_spec hl h).1.1⟩, p.wait_spec hl⟩

/-! ## The trials -/

/-- **"These are stopping times."** -/
theorem trial_stop (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : StopAE P 𝒢 σ) (k : ℕ) :
    StopAE P 𝒢 (trial D S H pos r σ k) := by
  induction k with
  | zero => exact hit_stop E r hσ
  | succ k ih => exact hit_stop E r (wait_stop E 3 ih)

end MoT.S06P2
