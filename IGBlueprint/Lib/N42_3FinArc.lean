import IGBlueprint.Lib.N42_3FinAsm
import IGBlueprint.Lib.N40_1FinTip

/-!
# Node 42.3: no forced arc after a first piece

After an available cut at an interior tip no mark of the new word is at `0`, so the new data just to the right of `0` are
`λ - φ χ`. For an ordinary angle `φ` this exceeds `-λ + π χ / 2`, so there are no roots on a forced arc (`arcRoots_empty`).
The strand must be regular, which holds almost surely (`arcRoots_empty_ae`, for all times at once).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin
open IGBlueprint.Lib.N42_1Fin (Reg lam_pos heights_cum)

variable {k : ℝ} {b : Steps} {c : SwitchState} {φ : ℝ} {s : ℝ≥0}

/-- The word after an available cut is ordered and has no label at `0` on the right. -/
theorem cut_word (ha : c.available k (φ, fun _ _ => (s : ℝ≥0∞))) (hr : Reg (c.turn k φ) (c.strand k φ)) :
    (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).w.ordered ∧ (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).w.cum .right 0 = 0 := by
  obtain ⟨W, -, -, -, -, -, -, h1⟩ := hr.alive (tm_pos ha) (tm_lt ha).le
  refine ⟨h1 ha.1.2.1, ?_⟩
  show ((c.strand k φ).reword (c.turn k φ) (tm c k (φ, fun _ _ => (s : ℝ≥0∞)))).cum .right 0 = 0
  rw [N4_6TipClass.cum_right_open]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right ((no_collision hr (tm_lt ha) (im_tm ha)).2 j)

/-- The data just to the right of `0`. -/
theorem dat_right {v : Word} (ho : v.ordered) (h0 : v.cum .right 0 = 0) (ℓ : ℝ) :
    N5_2Fin.limR (dat k v ℓ).value 0 = lam k - ℓ * chi k := by
  have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∉ v.marks := by
    have h2 : (v.marks \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      ((N5_2Fin.finite_marks v).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz0 hm
    exact hz ⟨hm, ne_of_gt hz0⟩
  refine N5_2Fin.limR_eq ?_
  filter_upwards [h1, N5_2Fin.eventually_cum v .right 0, self_mem_nhdsWithin] with z a1 a2 a3
  have a3' : 0 < z := a3
  show v.heights k z + -ℓ * chi k = _
  rw [heights_cum ho (s := .right) (by show 0 < (1 : ℝ) * z; linarith) a1, abs_of_pos a3', a2, h0]
  show (1 : ℝ) * lam k * (1 + 0) + -ℓ * chi k = _
  ring

/-- **No forced arc after a first piece.** For any state, so for a root state. -/
theorem arcRoots_empty (hk : flowing k) (hφ : φ ∈ ordinaryAngles) (ha : c.available k (φ, fun _ _ => (s : ℝ≥0∞)))
    (hr : Reg (c.turn k φ) (c.strand k φ)) :
    InteractingSLE.lowerArcRoots k (dat k (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).w φ).value
      (dat k (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).w φ).changes = ∅ := by
  obtain ⟨h1, h2⟩ := cut_word ha hr
  have h3 := dat_right (k := k) h1 h2 φ
  have hl := lam_pos hk.1
  have h4 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
  have hc : 0 < chi k := by
    have h5 : 0 < π * chi k := by rw [h4]; exact mul_pos (by linarith [hk.2]) hl
    exact (pos_iff_pos_of_mul_pos h5).1 Real.pi_pos
  have h6 : φ * chi k < π / 2 * chi k := mul_lt_mul_of_pos_right hφ.2 hc
  have h7 : 0 < k / 2 * lam k := mul_pos (by linarith [hk.1]) hl
  unfold InteractingSLE.lowerArcRoots
  refine ite_eq_right fun h => ?_
  have h8 : lam k - φ * chi k - π / 2 * chi k ≤ -lam k := by rw [← h3]; exact h
  nlinarith

/-- **From the start, almost surely, for all times.** -/
theorem arcRoots_empty_ae (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (hφ : φ ∈ ordinaryAngles) :
    ∀ᵐ h ∂b.law, ∀ s : ℝ≥0, (SwitchState.start k b x₀ h).available k (φ, fun _ _ => (s : ℝ≥0∞)) →
      InteractingSLE.lowerArcRoots k
        (dat k (cut (SwitchState.start k b x₀ h) k (φ, fun _ _ => (s : ℝ≥0∞))).w φ).value
        (dat k (cut (SwitchState.start k b x₀ h) k (φ, fun _ _ => (s : ℝ≥0∞))).w φ).changes = ∅ := by
  filter_upwards [ae_rg hk hb x₀ (cs [(φ, 1)]) fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    exact N40_1Fin.valid_const _] with h h2 s ha
  exact arcRoots_empty hk hφ ha (h2 [] _ [] rfl trivial ha.1).1

end IGBlueprint.Lib.N42_3Fin
