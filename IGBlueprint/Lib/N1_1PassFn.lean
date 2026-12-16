import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Factor

/-!
# Node 1.1, step 4: first-passage stops of a clock read along good curves

Let `F c u` be a clock of the curve `c` at its time `u ∈ [0, 1]` (for step 4, the s-clock
`∫ dt / X²` up to the capacity time of `u`). On a measurable set `E` of good curves, suppose the
clock at a cut depends only on the cut: two curves of `E` with the same prefix at the same
rational length have the same clock there. Then (`exists_prefix_clock`) there are measurable
functionals `Ψ r` of prefixes with `Ψ r (c.part 0 (r / L c)) = F c (r / L c)` on `E`
(`exists_measurable_factor`). Their envelope `envL Ψ` gives valid first-passage stops for all
curves (`passStop_envL_valid`), and along each curve of `E` on which `F c` is nondecreasing and
left-continuous it is `F c` itself (`envL_part_of`). So the stop cuts the curves of `E` at the
first passage of their own clock (`passT_envL_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- **A clock that depends only on the prefix is read by measurable prefix functionals.** -/
theorem exists_prefix_clock {E : Set Curve} (hE : MeasurableSet E) {F : Curve → ℝ → ℝ≥0∞}
    (hF : ∀ r : ℚ, Measurable fun c => F c (r / Lc c))
    (hcons : ∀ r : ℚ, 0 ≤ (r : ℝ) → ∀ c ∈ E, ∀ c' ∈ E, (r : ℝ) ≤ Lc c → (r : ℝ) ≤ Lc c' →
      c.part 0 (r / Lc c) = c'.part 0 (r / Lc c') → F c (r / Lc c) = F c' (r / Lc c')) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ r, Measurable (Ψ r)) ∧
      ∀ c ∈ E, ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ Lc c →
        Ψ r (c.part 0 (r / Lc c)) = F c (r / Lc c) := by
  have h : ∀ r : ℚ, ∃ h : Curve → ℝ≥0∞, Measurable h ∧
      ∀ c ∈ E ∩ {c | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc c}, F c (r / Lc c) = h (c.part 0 (r / Lc c)) :=
    fun r => exists_measurable_factor
      (measurable_part_of (show Measurable fun a : Curve => (r : ℝ) / Lc a from
        measurable_Lc.const_div _)) (hF r)
      (hE.inter ((MeasurableSet.const (0 ≤ (r : ℝ))).inter
        (measurableSet_le measurable_const measurable_Lc)))
      fun c hc c' hc' hcc' => hcons r hc.2.1 c hc.1 c' hc'.1 hc.2.2 hc'.2.2 hcc'
  choose Ψ hΨm hΨ using h
  exact ⟨Ψ, hΨm, fun c hc r hr0 hrL => (hΨ r c ⟨hc, hr0, hrL⟩).symm⟩

/-- **The envelope stop cuts a good curve at the first passage of its own clock.** -/
theorem passT_envL_eq {Ψ : ℚ → Curve → ℝ≥0∞} {c : Curve} (hL : 0 < Lc c) {φ : ℝ → ℝ≥0∞}
    (hφ : ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ Lc c → Ψ r (c.part 0 (r / Lc c)) = φ (r / Lc c))
    (hmono : MonotoneOn φ I) (hlc : ∀ u ∈ I, 0 < u → φ u ≤ ⨆ w ∈ Ico (0 : ℝ) u, φ w)
    (ℓ : ℝ≥0∞) : passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ φ u}) := by
  unfold passT passSet
  congr 2
  ext u
  simp only [mem_setOf_eq]
  exact and_congr_right fun hu => by rw [envL_part_of hL hφ hmono hlc hu]

end IGBlueprint.Lib.N1_1
