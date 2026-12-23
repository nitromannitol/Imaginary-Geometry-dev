import IGBlueprint.Lib.N33_1FinISlv
import IGBlueprint.Lib.N24_1FinMean
import InteractingSLE.Spec.Supplement.SB2CfHull

/-!
# Node 33.1: domain, map and mean of the radial path in the chart

`dom_iff`: a point of the disk survives the radial path at `s` iff its image under `dh u` survives the chord at `tm s`.
`fwd_chart`, `log_chart`: the maps and the derivative logarithms. `mean_chart`: the mean of the survivors of the radial
path is the mean of the chord in the chart, with the argument of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open IGBlueprint.Lib.N24_1Fin (ang cHarm hp arg_mob_pos arg_mob_neg harmonic_atCut logDeriv_window ang_add_turn)
open scoped NNReal ENNReal Real Interval Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {W : ℝ → ℝ} {u : ℂ} {τ : ℝ}

namespace Blow

variable (h : Blow W u τ)
include h

theorem driver_eqOn {S : ℝ} (hS : 0 ≤ S) :
    EqOn (SW.chordDriver (rA W u) (rC W u) (rTh W u) (rW W u) (tm W u) S) W (Icc 0 (tm W u S)) :=
  fun _ hv => h.chord_eq hS hv

/-- The hull of the window driver before the horizon. -/
theorem hull_eq {S s : ℝ} (hs : 0 ≤ s) (hsS : s < S) :
    fwdHull (SW.chordDriver (rA W u) (rC W u) (rTh W u) (rW W u) (tm W u) S) (tm W u s) = fwdHull W (tm W u s) :=
  InteractingSLE.Theorem14.SB.Cf.fwdHull_congr (h.tm_nonneg hs) (h.tm_strict hs (hs.trans hsS.le) hsS)
    fun _ hv => h.driver_eqOn (hs.trans hsS.le) hv

/-- **The surviving points.** -/
theorem dom_iff (s : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    z ∈ radialDomain (rW W u) s ↔ dh u z ∉ fwdHull W (tm W u s) := by
  have hS : (0 : ℝ) ≤ s + 1 := by positivity
  rw [(h.window hS).mem_radialDomain_iff (t := s) (by linarith) hz, h.chart_zero (one_sub_ne hz),
    h.hull_eq s.coe_nonneg (by linarith)]

omit h in
theorem dom_sub (s : ℝ≥0) {z : ℂ} (hz : z ∈ radialDomain (rW W u) s) : z ∈ D := RadSew.radialDomain_subset_D hz

/-- **The chart of the maps.** -/
theorem fwd_chart (s : ℝ≥0) {z : ℂ} (hz : z ∈ radialDomain (rW W u) s) :
    fwdMap W (tm W u s) (dh u z) = SW.mob (rA W u s) (rC W u s) (cis (rTh W u s)) (radialMap (rW W u) s z) -
      ((rA W u s * SW.zc (rTh W u) (rW W u) s + rC W u s : ℝ) : ℂ) := by
  have h1 := (h.window s.coe_nonneg).fwdMap_chart (t := s) le_rfl hz
  rw [h.chart_zero (one_sub_ne (dom_sub s hz))] at h1
  exact (InteractingSLE.Ito.fwdMap_congr_of_eqOn (h.driver_eqOn s.coe_nonneg)).symm.trans h1

/-- **The derivative logarithms.** -/
theorem log_chart (s : ℝ≥0) {z : ℂ} (hz : z ∈ radialDomain (rW W u) s) :
    (logDerivFwd W (tm W u s) (dh u z)).im =
      (logDeriv (radialDomain (rW W u) s) (radialMap (rW W u) s) s z).im -
        (rTh W u s + 2 * ang (rTh W u s) (radialMap (rW W u) s z)) + (2 * π + 2 * (1 - z).arg) := by
  have h1 := logDeriv_window (h.window s.coe_nonneg) (t := s) le_rfl hz
  rw [h.chart_zero (one_sub_ne (dom_sub s hz)),
    InteractingSLE.Ito.logDerivFwd_congr_of_eqOn (h.driver_eqOn s.coe_nonneg) (h.tm_nonneg s.coe_nonneg) le_rfl] at h1
  have e1 : (Complex.log (1 - hp (rW W u) (rTh W u) z s)).im = ang (rTh W u s) (radialMap (rW W u) s z) := by
    rw [Complex.log_im, hp, Real.toNNReal_coe]; rfl
  have e2 : (Complex.log (1 - hp (rW W u) (rTh W u) z 0)).im = (1 - z).arg := by
    obtain ⟨y, hy⟩ := N24_1Fin.dom_of_le hz ⟨le_rfl, s.coe_nonneg⟩
    have hz0 : radialMap (rW W u) (0 : ℝ).toNNReal z = z := by
      rw [radialMap_eq hy, Real.toNNReal_zero, NNReal.coe_zero, hy.1]
    have hc : cis (-(2 * π)) = 1 := by
      unfold cis; push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [Complex.log_im, hp, hz0, h.at_zero.2.2, show fullTurn = 2 * π from rfl, hc, mul_one]
  rw [h1, e1, e2, h.at_zero.2.2]
  rfl

end Blow

/-! ### Sums over the marks -/

/-- The index of a mark of the circular word. -/
def ix (w : Word) (K : ℝ) (u : ℂ) : Fin (seeded w).right.length ⊕ (Unit ⊕ Fin (seeded w).left.length) →
    (w.circular K u).Idx
  | .inl j => ⟨j.val, by have := circ_length w K u; have := j.2; omega⟩
  | .inr (.inl _) => ⟨(seeded w).right.length, by have := circ_length w K u; omega⟩
  | .inr (.inr j) => ⟨(seeded w).right.length + (seeded w).left.length - j.val, by
      have := circ_length w K u; have := j.2; omega⟩

theorem ix_bij (w : Word) (K : ℝ) (u : ℂ) : Function.Bijective (ix w K u) := by
  constructor
  · rintro (i | i | i) (j | j | j) e <;> have e' := congrArg Fin.val e <;> simp only [ix] at e'
    · exact congrArg _ (Fin.ext e')
    · have := i.2; omega
    · have := i.2; have := j.2; omega
    · have := j.2; omega
    · rfl
    · have := j.2; omega
    · have := i.2; have := j.2; omega
    · have := i.2; omega
    · refine congrArg _ (congrArg _ (Fin.ext ?_))
      have := i.2; have := j.2; omega
  · intro i
    obtain ⟨j, e, -⟩ | ⟨e, -⟩ | ⟨j, e, -⟩ := circ_cases w K u i
    · exact ⟨.inl j, Fin.ext e.symm⟩
    · exact ⟨.inr (.inl ()), Fin.ext e.symm⟩
    · exact ⟨.inr (.inr j), Fin.ext e.symm⟩

theorem ix_rho (w : Word) (K : ℝ) (u : ℂ) : (∀ j, (w.circular K u).ρ (ix w K u (.inl j)) = (seeded w).ρR j) ∧
    (w.circular K u).ρ (ix w K u (.inr (.inl ()))) = w.balance K ∧
    ∀ j, (w.circular K u).ρ (ix w K u (.inr (.inr j))) = (seeded w).ρL j := by
  have hr : ∀ i, (w.circular K u).ρ i = ((w.circular K u).data.get i).2.1 := fun _ => rfl
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩ <;> rw [hr]
  · obtain ⟨j', e, e'⟩ | ⟨e, -⟩ | ⟨j', e, -⟩ := circ_cases w K u (ix w K u (.inl j)) <;> simp only [ix] at e
    · rw [e', Fin.ext e]
    · have := j.2; omega
    · have := j.2; have := j'.2; omega
  · obtain ⟨j', e, -⟩ | ⟨-, e⟩ | ⟨j', e, -⟩ := circ_cases w K u (ix w K u (.inr (.inl ())))
    · have := j'.2; simp only [ix] at e; omega
    · rw [e]
    · have := j'.2; simp only [ix] at e; omega
  · obtain ⟨j', e, -⟩ | ⟨e, -⟩ | ⟨j', e, e'⟩ := circ_cases w K u (ix w K u (.inr (.inr j))) <;> simp only [ix] at e
    · have := j.2; have := j'.2; omega
    · have := j.2; omega
    · have : j' = j := Fin.ext (by have := j.2; have := j'.2; omega)
      rw [e', this]

/-- **A sum over the marks of the circular word.** -/
theorem circ_sum (w : Word) (K : ℝ) (u : ℂ) (G : ℕ → ℝ) :
    ∑ i : (w.circular K u).Idx, (w.circular K u).ρ i * G i.val =
      (∑ j : Fin (seeded w).right.length, (seeded w).ρR j * G j) + w.balance K * G (seeded w).right.length +
      ∑ j : Fin (seeded w).left.length, (seeded w).ρL j * G ((seeded w).right.length + (seeded w).left.length - j) := by
  rw [← (Equiv.ofBijective _ (ix_bij w K u)).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  obtain ⟨h1, h2, h3⟩ := ix_rho w K u
  simp only [Equiv.ofBijective_apply, h1, h2, h3, Finset.univ_unique, Finset.sum_singleton]
  rfl

end IGBlueprint.Lib.N33_1Fin
