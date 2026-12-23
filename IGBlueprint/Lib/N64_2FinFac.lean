import IGBlueprint.Lib.N64_2FinBan
import IGBlueprint.Lib.N64_2FinRtr
import IGBlueprint.Lib.N64_1Fin
import IGBlueprint.Lib.N58_1Fin
import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N49_4FinBra
import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N51_3FinBrb

/-!
# Node 64.2: **`factStep : FactStep`**

The facts on the paths, from the proofs of 35.3-conditional nodes: 49.3, 51.1, 57.2 (`inRootStep`), 58.1, 60.2, 61.2, 64.1. Only 35.3 is a
hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

variable {K : ℝ} {w : Word} {e : Sph} {g : HField} {u : ℂ}

/-- What is used of the interior target. -/
structure Aim (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop where
  run : Run (w.circular K u) (radialTarget K w u g)
  w0 : (radialTarget K w u g).W 0 = 2 * u.arg
  cut : N51_1Fin.Tre.Cut (targetBranch K w (pt u) g) (Fusion.past (fusedAt K w g u)) u
  root : inRoot (fusedAt K w g u)
  hgt : boundaryValue (Fusion.unsigned (fusedAt K w g u)) univ ((Fusion.side (fusedAt K w g u)).rootHeight K)
  dbl : ∃ p < Fusion.time (fusedAt K w g u), (radialTarget K w u g).tip p = (radialTarget K w u g).tip (Fusion.time (fusedAt K w g u))
  turn : ∀ p < Fusion.time (fusedAt K w g u), (radialTarget K w u g).tip p = (radialTarget K w u g).tip (Fusion.time (fusedAt K w g u)) →
    radialCoverTip (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) =
      radialCoverTip (radialTarget K w u g).W p + (Fusion.side (fusedAt K w g u)).sign * (2 * π)

theorem aim_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Aim K w u g := by
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  filter_upwards [hgood, N60_2Fin.n60_2 K w u hK hw hu, N51_1Fin.markStep h35 K w hK hw u hu,
    N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hw u hu, N64_1Fin.heightStep h35 K w u hK hw hu, N51_1Fin.Tre.cut_ae h35 hK hw hu,
    N57_2Fin.inRootStep h35 K w hK hw u hu] with g ⟨hR, hv, hC, hG⟩ hone hmark ⟨_, h0⟩ hbv ⟨_, _, hcut⟩ hroot
  have hne : (w.circular K u).data ≠ [] := by simp [Word.circular]
  obtain ⟨p, hp, hpT, -, -⟩ := N64_1Fin.minusStep (fusedAt K w g u) hu hR h0 hv.1 hone
  refine ⟨hR, h0, hcut, hroot, hbv, ⟨p, hp, hpT⟩, fun p hp hpT => ?_⟩
  obtain ⟨s1, s2⟩ := N64_1Fin.signStep (w.circular K u) (Fusion.r (fusedAt K w g u)) hne (N51_1Fin.circ_off w K u)
    (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) hR hC p hp hpT
  obtain ⟨g1, g2⟩ := N64_1Fin.side_gaps hmark
  cases hs : Fusion.side (fusedAt K w g u) with
  | right => refine (s1 (g1 hs)).trans ?_; show radialCoverTip (radialTarget K w u g).W p + 2 * (π : ℂ) = _; simp only [Side.sign]; push_cast; ring
  | left => refine (s2 (g2 hs)).trans ?_; show radialCoverTip (radialTarget K w u g).W p - 2 * (π : ℂ) = _; simp only [Side.sign]; push_cast; ring

/-- The branch to a boundary point starts at the origin and stays in the closed half-plane. -/
theorem Typ.branch (h : Typ K w e g) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    (targetBranch K w e g).start = pt 0 ∧ (targetBranch K w e g).trace ⊆ closure half := by
  have ht := turn_f (d := TargetFrame.mk K w e g) he h0
  have h1 : targetBranch K w e g = (crd K w e g).map (TargetFrame.mk K w e g).f := by
    rw [show targetBranch K w e g = X (TargetFrame.mk K w e g) from rfl, ← h.x_map he h0]
    have hs := N47_2Fin.strip_roundIn I_mem
    show ((graphPath K (wordAt K w e) _).map _).map _ = _
    rw [h.path]
    have hm : MapsTo (roundIn Complex.I) (closure half) (closure disc) := fun x hx => by
      rw [(N38_1Fin.frontier_strip hs).2.1]; exact mem_image_of_mem _ hx
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact h.crd_chord.2.2 hs.1.1.2 hm (par_cont he h0).continuousOn]
    refine N17_2Chart.map_congr h.crd_chord.2.2 fun x hx => ?_
    show TargetFrame.f _ (diskToHalf _ (roundIn _ x)) = _
    rw [(N47_2Fin.dth_roundIn I_mem hx).2]
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := crd K w e g) ht.cont.continuousOn ht.inj.injOn
  rw [h1]
  refine ⟨?_, ?_⟩
  · rw [hσ.start, h.crd_chord.1]
    unfold TargetFrame.f
    split_ifs with h2
    · rfl
    · exact N51_3Fin.target_zero (N47_2Fin.value_ne_zero he h0 h2)
  · rw [hσ.trace]; exact image_subset_iff.2 fun x hx => ht.maps' (h.crd_chord.2.2 hx)

theorem amb_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, Amb K w e u g (targetBranch K w e g) := by
  have hne : e ≠ pt u := fun h => by
    rw [N1_1.isOpen_half.frontier_eq] at he; exact he.2 (h ▸ ⟨u, hu, rfl⟩)
  filter_upwards [aim_ae h35 hK hw hu, typ_ae hK hw he h0, N51_1Fin.Tre.branch_runs hK hw he h0,
    N51_1Fin.Tre.split_ae h35 hK hw (frontier_subset_closure he) (subset_closure (show pt u ∈ half from ⟨u, hu, rfl⟩)) hne,
    rtr_ae h35 hK hw hu] with g g1 g2 g3 g4 g5
  exact ⟨hu, he, g1.run, g1.w0, g1.cut, g1.root, g1.hgt, g1.dbl, g1.turn, g4, g3, (g2.branch he h0).1, (g2.branch he h0).2, g5⟩

/-- **The facts on the paths.** -/
theorem factStep : FactStep := by
  intro h35 K w hK hw u hu
  refine ⟨fun e he h0 => amb_ae h35 hK hw hu he h0, fun hf => ?_⟩
  have hK0 : 0 < K := by linarith [hK.1]
  have hP := N7_1F.isProb_word K w
  obtain ⟨E, hE⟩ := N51_3Fin.exists_good
  have hEo : E.original := ⟨hE.1, hE.2.2⟩
  have hid : HasLawOn (w.field K) (fun g => g) (w.field K) := ⟨aemeasurable_id, Measure.map_id⟩
  have hT : ∀ᵐ g ∂w.field K, ∀ i, targetBranch K w (E i) g = (graphPath K w g).through {E i} :=
    ae_all_iff.2 fun i => N49_4Fin.targetStep h35 K w hK hf _ (hE.1 (mem_range_self i))
  filter_upwards [amb_ae h35 hK hw hu pole_frontier (fun e => OnePoint.coe_ne_infty _ e.symm), path_ae hK0 hw.1.1 hid, N49_4Fin.chd_ae hK hf, hT,
    (N58_1Fin.n58_1_of h35 K w E hK hw hEo).1 u hu] with g g1 g2 g3 g4 ⟨_, a, b, hab, ⟨_, ⟨x, hx, rfl⟩, i, hi⟩, hwit⟩
  have e1 : targetBranch K w pole g = graphPath K w g := by
    unfold targetBranch
    rw [ite_eq_right (fun e => OnePoint.coe_ne_infty _ e.symm), ite_eq_left rfl]
  rw [e1, g2] at g1
  rw [g2] at g3 g4
  refine ⟨g1, g3.bd, ?_⟩
  obtain ⟨-, w2, w3, -⟩ := hwit (E i) ⟨⟨x, hx, hi.symm⟩, i, rfl⟩
  obtain ⟨⟨t, ht, e2⟩, hne⟩ := (w3 : (Fusion.past (fusedAt K w g u)).StrictPrefix (targetBranch K w (E i) g))
  change (targetBranch K w (E i) g).part 0 t = _ at e2
  change _ ≠ targetBranch K w (E i) g at hne
  rw [g4 i] at e2 hne
  have hs := N4_1.firstTime_mem (jointGraph ((K, w), g)) {E i}
  set s := (jointGraph ((K, w), g)).firstTime {E i} with hsd
  have e3 : (jointGraph ((K, w), g)).through {E i} = (jointGraph ((K, w), g)).part 0 s := rfl
  rw [e3] at e2 hne
  rw [N1_1.part_part _ hs ht] at e2
  refine ⟨s * t, ⟨mul_nonneg hs.1 ht.1, ?_⟩, e2⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · exact (mul_le_of_le_one_left ht.1 hs.2).trans_lt h1
  · exfalso
    rw [h1, mul_one] at e2
    exact hne e2.symm

end IGBlueprint.Lib.N64_2Fin
