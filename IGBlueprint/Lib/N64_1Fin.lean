import IGBlueprint.Lib.N64_1FinSgn
import IGBlueprint.Lib.N64_1FinCov
import IGBlueprint.Lib.N64_1FinBdv
import IGBlueprint.Lib.N61_2FinAsm
import IGBlueprint.Lib.N60_2Fin

/-!
# Node 64.1: force side from the last turn

`statement_of`: the assembly of the steps of Lib/N64_1FinDefs.lean. `n64_1_of`: 64.1 (`Statement`), from
35.3 alone. 58.1, 60.2 and 63.7 are not used as inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N62_7Fin (up_inj up_shift)

/-- The force side is right when all gaps vanish at the fusion, otherwise all gaps are full turns. -/
theorem side_gaps {d : Fusion} (hm : Fusion.marked d) :
    (Fusion.side d = .right → ∀ i, (Fusion.r d).gap d.a i (Fusion.time d) = 0) ∧
      (Fusion.side d = .left → ∀ i, (Fusion.r d).gap d.a i (Fusion.time d) = fullTurn) := by
  have h := hm.2.2.2.2.2.2
  exact ⟨fun e i => by have := h i; rw [e] at this; exact this, fun e i => by have := h i; rw [e] at this; exact this⟩

/-- The two lifts of the end point of the past, and the force side. -/
theorem shifts {d : Fusion} {p : ℝ≥0} (e1 : rMinus d = spot d p) (e2 : rPlus d = spot d (Fusion.time d))
    (hL : radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + (Fusion.side d).sign * (2 * π)) :
    (coverShift 1 (rMinus d) = rPlus d ↔ Fusion.side d = .right) ∧ (coverShift (-1) (rMinus d) = rPlus d ↔ Fusion.side d = .left) := by
  have key : ∀ n : ℤ, coverShift n (rMinus d) = rPlus d ↔ ((Fusion.side d).sign : ℂ) = n := fun n => by
    rw [e1, e2]
    unfold spot
    rw [up_shift]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := up_inj h
      rw [hL] at h1
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination -h1)
    · congr 1
      rw [hL, h]; ring
  rw [key, key]
  cases Fusion.side d <;> simp only [Side.sign] <;> norm_num

/-- The heights on a straight root ray. -/
theorem ray_heights {d : Fusion} (h : boundaryValue (Fusion.unsigned d) univ ((Fusion.side d).rootHeight d.K)) (θ : ℝ) :
    let k := dual d.K
    let a := rootRay d θ
    let c := (Fusion.side d).select (-lam d.K) (lam d.K-period k) + θ*chi k
    (∀ x, a.angleData.value x = c) ∧ boundaryValue a.angleField univ c := by
  have e : (Fusion.side d).rootHeight d.K - period (dual d.K) + θ * chi (dual d.K) =
      (Fusion.side d).select (-lam d.K) (lam d.K - period (dual d.K)) + θ * chi (dual d.K) := by
    unfold Side.rootHeight Side.select
    split_ifs <;> ring
  refine ⟨fun x => e, ?_⟩
  have h1 := N62_8Fin.bv_shift (c := θ * chi (dual d.K)) (N62_8Fin.bv_shift (c := -period (dual d.K)) h)
  rw [← sub_eq_add_neg, e] at h1
  exact h1

/-- **64.1 from the steps.** -/
theorem statement_of (sG : SignStep) (sM : MinusStep) (sL : LapStep) (sH : HeightStep) : Open35_3 → Statement := by
  intro h35 K w u hK hw hu
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  filter_upwards [hgood, N60_2Fin.n60_2 K w u hK hw hu, N51_1Fin.markStep h35 K w hK hw u hu,
    N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hw u hu, sH h35 K w u hK hw hu] with g ⟨hR, hv, hC, hG⟩ hone hmark ⟨_, h0⟩ hbv
  set d := fusedAt K w g u with hd
  have hne : (w.circular K u).data ≠ [] := by simp [Word.circular]
  obtain ⟨p, hp, hpT, e1, e2⟩ := sM d hu hR h0 hv.1 hone
  obtain ⟨s1, s2⟩ := sG (w.circular K u) (Fusion.r d) hne (N51_1Fin.circ_off w K u)
    (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) hR hC p hp hpT
  obtain ⟨g1, g2⟩ := side_gaps hmark
  have hL : radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + (Fusion.side d).sign * (2 * π) := by
    cases hs : Fusion.side d with
    | right => refine (s1 (g1 hs)).trans ?_; simp only [Side.sign]; push_cast; ring
    | left => refine (s2 (g2 hs)).trans ?_; simp only [Side.sign]; push_cast; ring
  refine ⟨hone, hmark, (shifts e1 e2 hL).1, (shifts e1 e2 hL).2, ?_, ray_heights hbv⟩
  rintro s I T' ⟨-, -, hst, hfi, -, -, hmap, -, -, htr⟩
  have h3 := sL d s I p hu hR h0 (htr ▸ fun x hx => hx.2.1) (hst.trans e2) (hfi.trans e1) hmap
  rw [hL] at h3
  have h4 : (Fusion.side d).sign = s.sign := by
    have h5 := mul_right_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne') (add_left_cancel h3)
    exact_mod_cast h5
  revert h4
  cases Fusion.side d <;> cases s <;> simp only [Side.sign] <;> norm_num

/-- **64.1, force side from the last turn**, from 35.3. -/
theorem n64_1_of (h35 : Open35_3) : ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, turned (fusedAt K w g u) := statement_of signStep minusStep lapStep heightStep h35

example (h35 : Open35_3) : Statement := n64_1_of h35

end IGBlueprint.Lib.N64_1Fin
