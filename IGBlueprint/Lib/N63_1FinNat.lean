import IGBlueprint.Lib.N63_1FinStp
import IGBlueprint.Lib.N36_2FinLaw

/-!
# Node 63.1: the native heights of the upper disk

`nat_bare`: the boundary values of the outward field of the unweighted word, at the two angles. `up_ae`: an almost sure property of the unweighted
field holds for the field of the upper disk of each clean host (34.4). `natStep`: the step `NatStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (plaw sd)
open IGBlueprint.Lib.N19_1Cor (outS outS_valid outS_pos outS_neg heights_left heights_right)
open IGBlueprint.Lib.N17_1Fin (chi_crit)
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)

variable {K : ℝ}

theorem cum_bare (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  cases s <;> exact Finset.sum_eq_zero fun i _ => absurd i.2 (Nat.not_lt_zero _)

theorem marks_bare {x : ℝ} : x ∈ Word.bare.marks ↔ x = 0 := by
  rw [N7_1H.mem_marks]
  simp [Word.bare]

/-- The outward data of the unweighted word. -/
theorem val_bare (hK : narrow K) {s : Side} {y : ℝ} (h : 0 < s.sign * y) :
    (outS K Word.bare).value y = -(s.sign * (InteractingSLE.sleLambda K * (crit K + 1))) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hχ := chi_crit hK0
  cases s
  · have hy : y < 0 := by have : 0 < (-1 : ℝ) * y := h; linarith
    rw [outS_neg hy, heights_right N1_3.ordered_bare (by have := inv_lt_zero.2 hy; linarith), cum_bare, hχ]
    show _ = -((-1 : ℝ) * _); ring
  · have hy : 0 < y := by have : 0 < (1 : ℝ) * y := h; linarith
    have hi := inv_pos.2 hy
    rw [outS_pos hy, heights_left N1_3.ordered_bare (by linarith) (by rw [marks_bare]; linarith), cum_bare, hχ]
    show _ = -((1 : ℝ) * _); ring

/-- **The native heights** of the unweighted field, at the two angles. -/
theorem nat_bare (hK : narrow K) : ∀ᵐ g ∂Word.bare.field K, ∀ s s' : Side,
    boundaryValue (shift (centeredOut (dual K) g) (s.θ*chi (dual K))) s'.ray (nativeHeight (dual K) (s.θ+π) s') := by
  have hlaw := N47_2Fin.Pie.out_law K Word.bare
  rw [← N47_2Fin.outS_eq] at hlaw
  have h0 : ∀ᵐ h ∂(outS K Word.bare).law, ∀ s s' : Side, boundaryValue (shift h (s.θ*chi (dual K))) s'.ray (nativeHeight (dual K) (s.θ+π) s') := by
    filter_upwards [bv_ae (b := outS K Word.bare) outS_valid] with h hh s s'
    obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
    have h1 := hh s'.ray (-(s'.sign * (InteractingSLE.sleLambda K * (crit K + 1)))) ?_ fun x hx => val_bare hK hx
    · have h2 := N62_8Fin.bv_shift (c := s.θ * chi (dual K)) h1
      convert h2 using 1
      have e4 : (s.θ + π - π / 2) * chi (dual K) = s.θ * chi (dual K) + l * (crit K + 2) / 2 := by rw [← e3]; ring
      have e5 : period (dual K) = 2 * (l * (crit K + 2)) := by
        rw [show l * (crit K + 2) = 2 * (l * (crit K + 2) / 2) by ring, ← e3]; unfold period; ring
      unfold nativeHeight
      rw [e4, e5, e2, e1]
      cases s'
      · show -(l * (4 + crit K) / 2) + 2 * (l * (crit K + 2)) / 2 + _ = -((-1 : ℝ) * _) + _; ring
      · show l * (4 + crit K) / 2 - 2 * (l * (crit K + 2)) + _ = -((1 : ℝ) * _) + _; ring
    · refine disjoint_left.2 fun x hx hx' => ?_
      have hx0 : x = 0 := by
        rcases Finset.mem_insert.1 hx' with h | h
        · exact h
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
          have hy' : y ∈ Word.bare.marks := by rw [← N7_1H.coe_marksF]; exact hy
          rw [marks_bare.1 hy']; simp
      have hx1 : 0 < s'.sign * x := hx
      rw [hx0, mul_zero] at hx1
      exact lt_irrefl _ hx1
  rw [← hlaw.2] at h0
  exact ae_of_ae_map hlaw.1 h0

/-- **The field of the upper disk of a clean host.** -/
theorem up_ae (h3 : N34_5Fin.Open34_3) (h4 : Open34_4) (hK : narrow K) {Ψ : HField → Prop} (hΨ : ∀ᵐ g ∂Word.bare.field K, Ψ g)
    {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) : Cln K z L R fun d => Ψ d.g := by
  filter_upwards [ae_all_iff.2 fun i => N36_2Fin.ae_fit h3 h4 hK.1 (hR.two i) hΨ] with h H i j hc
  exact H i _ ⟨hc.2.1, hc.2.2.1⟩

/-- **Step `NatStep`.** -/
theorem natStep : NatStep := by
  intro I K z L R hK hR
  filter_upwards [up_ae I.h343 I.h344 hK (nat_bare hK) hR] with h H i j hc s s'
  have h1 := H i j hc s s'
  have e : (hst K z L R h i j).native s = shift (centeredOut (dual K) (hst K z L R h i j).g) (s.θ * chi (dual K)) := by
    show shift (centeredOut (dual K) (hst K z L R h i j).g) ((s.θ + π - π) * chi (dual K)) = _
    rw [add_sub_cancel_right]
  rw [e]
  exact h1

end IGBlueprint.Lib.N63_1Fin
