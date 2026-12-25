import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 11.S2, part B: the left force point, seen from the driver, is `0₋` of the reversed driver
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord IsForwardSol fwdMap fwdHull revHull zeroMinus IsSimpleCurveHull)
open scoped NNReal ENNReal

namespace MoT.S11S2

/-! ## The force point -/

/-- The supremum in `IsLeftForceImage` from `0` is `0₋` of the reversed driver, if no real point is swallowed. -/
theorem sSup_eq {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 < T)
    (hK : IsSimpleCurveHull (revHull (QuantumZipper.B2.vrev W T) T)) (hal : ∀ x : ℝ, x ≠ 0 → ∃ v, IsForwardSol W (x : ℂ) T v) :
    sSup {c : ℝ | ∃ y : ℝ, y < 0 ∧ (∃ u, IsForwardSol W (y : ℂ) T u) ∧ c = (fwdMap W T (y : ℂ)).re} =
      zeroMinus (QuantumZipper.B2.vrev W T) T := by
  have hval : ∀ y : ℝ, y < 0 → (fwdMap W T y).re < 0 := fun y hy => by
    obtain ⟨u, hu⟩ := hal y hy.ne
    have h := QuantumZipper.re_pos_isForwardSol_real hW.neg hT.le (x := -y) (v := fun t => -u t)
      (by have := QuantumZipper.RS.isForwardSol_neg hu; rwa [← Complex.ofReal_neg] at this)
      (by rw [Pi.neg_apply, hW0, neg_zero]; linarith) T ⟨hT.le, le_rfl⟩
    rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨hT.le, le_rfl⟩]
    simp only [Complex.neg_re] at h
    linarith
  have hmono : MonotoneOn (fun x : ℝ => (fwdMap W T x).re) (Iio 0) := fun x hx y hy hxy => by
    rcases hxy.lt_or_eq with h | h
    · obtain ⟨u₁, h1⟩ := hal x (ne_of_lt hx)
      obtain ⟨u₂, h2⟩ := hal y (ne_of_lt hy)
      show (fwdMap W T x).re ≤ (fwdMap W T y).re
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol h1 ⟨hT.le, le_rfl⟩, QuantumZipper.F1.fwdMap_eq_of_isForwardSol h2 ⟨hT.le, le_rfl⟩]
      exact (QuantumZipper.F1.isForwardSol_lt_of_lt hT.le h h1 h2 T ⟨hT.le, le_rfl⟩).le
    · rw [h]
  have hlim := hmono.tendsto_nhdsLT ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hval y hy).le⟩
  rw [← QuantumZipper.B5.sideImages_fst_eq_zeroMinus_vrev hW hW0 hT hK hal]
  refine Eq.trans (congrArg sSup ?_) hlim.limUnder_eq.symm
  ext c
  constructor
  · rintro ⟨y, hy, -, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, hal y (ne_of_lt hy), rfl⟩

/-- **The force point is `0₋`.** -/
theorem force_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) {T : ℝ≥0} (hT : 0 < T) {v : ℝ≥0 → ℝ}
    (hv : InteractingSLE.IsLeftForceImage (a.stopW T) 0 v)
    (hK : IsSimpleCurveHull (revHull (QuantumZipper.B2.vrev a.realDriver T) T)) (hal : ∀ x : ℝ, x ≠ 0 → a.toDrive.exposed x T) :
    v T - a.W T = zeroMinus (QuantumZipper.B2.vrev a.realDriver T) T := by
  obtain ⟨-, -, -, h⟩ := hv
  set W' : ℝ → ℝ := fun s => a.stopW T s.toNNReal with hW'
  have hT' : (0 : ℝ) < T := hT
  have hc' : Continuous W' := hW.comp (continuous_const.min continuous_real_toNNReal)
  have he : ∀ s ∈ Icc (0 : ℝ) T, W' s = a.realDriver s := fun s hs => by
    show a.W (min T s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have hrev : QuantumZipper.B2.vrev W' T = QuantumZipper.B2.vrev a.realDriver T := by
    funext s
    have hs : min (max s 0) (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_min (le_max_right _ _) hT'.le, min_le_right _ _⟩
    simp only [QuantumZipper.B2.vrev]
    rw [he _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, he _ ⟨hT'.le, le_rfl⟩]
  have h0 : W' 0 = 0 := by rw [he 0 ⟨le_rfl, hT'.le⟩]; show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hW0]
  have h1 := sSup_eq hc' h0 hT' (by rw [hrev]; exact hK) fun x hx => by
    obtain ⟨u, hu1, hu2⟩ := hal x hx
    refine ⟨u, hu1, fun t ht => ⟨(hu2 t ht).1, ?_⟩⟩
    rw [he t ht]; exact (hu2 t ht).2
  have h2 : a.stopW T T = a.W T := by show a.W (min T T) = _; rw [min_self]
  rw [h T, h2, add_sub_cancel_left, ← hrev, ← h1]

end MoT.S11S2
