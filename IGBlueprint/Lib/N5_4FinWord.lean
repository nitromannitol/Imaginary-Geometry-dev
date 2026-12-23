import IGBlueprint.Lib.N5_4FinPull
import IGBlueprint.Lib.N5_4FinDil
import IGBlueprint.Lib.N5_4FinSteer
import IGBlueprint.Lib.N5_4Restart
import IGBlueprint.Lib.N5_4FinArc

/-!
# Node 5.4: the marks after steering

`word_of_reach`: after a steered start the restarted word has its marks of `(0, x₀)` clustered near
`L`, all others far away, and the reading of the cluster is the reading of `w` at `x₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint QuantumZipper

theorem cum_reword_levels {w : Word} {a : Stage} {t : ℝ≥0} {x y : ℝ}
    (h : ∀ j : Fin w.right.length, (|w.xR j| ≤ x ↔ |a.toDrive.right w j t - a.W t| ≤ y)) :
    (a.reword w t).cum .right y = w.cum .right x := by
  have e1 : (a.reword w t).cum .right y = ∑ j : Fin (a.reword w t).right.length,
      if |(a.reword w t).xR j| ≤ y then (a.reword w t).ρR j else 0 := rfl
  have e2 : w.cum .right x = ∑ j : Fin w.right.length,
      if |w.xR j| ≤ x then w.ρR j else 0 := rfl
  rw [e1, e2]
  refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun j => ?_
  rw [N15_1M.xR_rw, N15_1M.ρR_rw, finCongr_apply]
  exact ite_congr (propext (h _).symm) (fun _ => rfl) fun _ => rfl

variable {γ : ℝ → ℂ} {x₀ : ℝ} {b : Stage} {w : Word} {t : ℝ≥0} {T' : Set ℂ} {L m R ε : ℝ}

/-- **The marks after steering.** -/
theorem word_of_reach (h : Arc γ x₀) (hR : Reach b.realDriver (pocket γ) T' t L m (5 * R + 1) ε)
    (hL : 0 < L) (hε1 : ε < 1) (hR2 : 2 ≤ R) (hW : Continuous b.W) (hW0 : b.W 0 = 0)
    (htl : (t : ℝ≥0∞) < b.life) (htr : b.toDrive.transports w) (hw : w.ordered)
    (hrd : (b.reword w t).ordered) (hx₀ : (x₀ : ℂ) ∈ T')
    (hmk : ∀ d, ∀ p ∈ w.atSide d, ((p.1 : ℝ) : ℂ) ∉ T') :
    (∀ p ∈ (b.reword w t).left, p.1 ≤ -((5 * R + 1) * L)) ∧
      (∀ p ∈ (b.reword w t).right, |p.1 - L| ≤ ε * L ∨ (5 * R + 1) * L ≤ p.1) ∧
      (b.reword w t).cum .right (2 * L) = w.cum .right x₀ := by
  obtain ⟨⟨-, hl0⟩, ⟨-, hr0⟩⟩ := (N7_1K.ordered_iff _).1 hrd
  have hright : ∀ j : Fin w.right.length,
      (w.xR j < x₀ ∧ |b.toDrive.right w j t - b.W t - L| ≤ ε * L) ∨
        (x₀ < w.xR j ∧ (5 * R + 1) * L ≤ |b.toDrive.right w j t - b.W t|) := by
    intro j
    have hn : ((w.xR j : ℝ) : ℂ) ∉ T' := hmk .right _ (List.get_mem _ j)
    have hal := hR.alive _ (by simp) hn
    have he := right_eq htr hW hW0 htl j hal
    have hne : w.xR j ≠ x₀ := fun e => hn (e ▸ hx₀)
    have h0 : w.xR j ≠ 0 := by
      intro e
      rw [e] at hal
      have := (InteractingSLE.Exist.StagedLaw.isRealFlow_fwd
        (hW.comp continuous_real_toNNReal : Continuous b.realDriver)
        (by simp [hW0]) t.coe_nonneg).1.1
      exact this hal
    have hpos : 0 < w.xR j := lt_of_le_of_ne (hw.2.2.2 j) h0.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have := hR.pocket _ (h.real_mem_pocket.2 ⟨hpos, hlt⟩) (by simp) hn
      rw [← he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      exact ⟨hlt, this⟩
    · right
      have := hR.outer _ (fun hp => (h.real_mem_pocket.1 hp).2.not_gt hgt) (by simp) hn
      rw [← he, Complex.norm_real, Real.norm_eq_abs] at this
      exact ⟨hgt, this⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, cum_reword_levels fun j => ?_⟩
  · have hp0 := hl0 p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    set i' : Fin w.left.length := Fin.cast N15_1M.length_left_rw i with hi'
    have e : ((b.reword w t).left.get i).1 = b.toDrive.left w i' t - b.W t := N15_1M.xL_rw i
    rw [e] at hp0 ⊢
    have hn : ((w.xL i' : ℝ) : ℂ) ∉ T' := hmk .left _ (List.get_mem _ i')
    have he := left_eq htr hW hW0 htl i' (hR.alive _ (by simp) hn)
    have := hR.outer _ (fun hq => (h.real_mem_pocket.1 hq).1.not_ge (hw.2.1 i')) (by simp) hn
    rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hp0] at this
    linarith
  · have hp0 := hr0 p hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
    have e : ((b.reword w t).right.get j).1 =
      b.toDrive.right w (Fin.cast N15_1M.length_right_rw j) t - b.W t := N15_1M.xR_rw j
    rw [e] at hp0 ⊢
    rcases hright (Fin.cast N15_1M.length_right_rw j) with h1 | h1
    · exact Or.inl h1.2
    · right
      rw [abs_of_nonneg hp0] at h1
      exact h1.2
  · rw [abs_of_nonneg (hw.2.2.2 j)]
    rcases hright j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fun _ => ?_, fun _ => h1.le⟩
      have h3 := abs_le.1 h2
      have : ε * L ≤ L := by nlinarith
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨fun h => absurd h (not_le.2 h1), fun h => ?_⟩
      exfalso
      nlinarith

end IGBlueprint.Lib.N5_4Fin
