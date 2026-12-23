import IGBlueprint.Lib.N66_1FinOcc
import IGBlueprint.Lib.N65_2Fin
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N64_6Fin

/-!
# Node 66.1: the glued banks are the geometric banks (`ShapeStep`)

`base_ae`: the facts of 64.5 and 64.6 on the glued banks. `rooted_occ`: the intrinsic banks occupy their cover (57.2). `shapeStep`: with `joined_occ`
and the uniqueness of the lift the glued banks have all clauses of `properShape`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (intrinsic)
open IGBlueprint.Lib.N64_6Fin (Base)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Fusion (X)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem neg_inv_I : -Complex.I⁻¹ = Complex.I := by simp

theorem base_ae (hi : Inputs) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Base (fusedAt K w g u) := by
  filter_upwards [hi.h645 K w u hK hw hu, N64_6Fin.innerGraphStep hi.h35 hi.h57 K w u hK hw hu, hi.h646 K w u hK hw hu] with g g1 g2 g3
  exact ⟨g1, g2.1.1, g2.1.2.1, g2.1.2.2, g3.2.1⟩

/-- **The intrinsic banks occupy their cover**, by 57.2. -/
theorem rooted_occ (h35 : Open35_3) (h57 : N57_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    (intrinsic (fusedAt K w g u)).occupiedAt Complex.I (Y (fusedAt K w g u)) := by
  refine N65_3Fin.root_law h35 hK hw hu (p := fun s h => (N57_2Fin.rootBanks K s Complex.I h).occupiedAt Complex.I
    (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h))) fun s => ?_
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  obtain ⟨hE, hL, -⟩ := ((h57 K hK).1 s Complex.I hI).1
  have h5 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0),
      N57_2Fin.properShape K (s.rootWord K) (-Complex.I⁻¹) g (N57_2Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) g) := by
    rw [hL.2]; exact hE.1.2.2.mono fun g hg => hg.1
  filter_upwards [ae_of_ae_map hL.1 h5] with h hh
  have h1 := hh.2.2.2.2
  unfold N57_2Fin.rootBanks
  rw [neg_inv_I] at h1 ⊢
  exact h1

/-- **`ShapeStep`.** -/
theorem shapeStep : ShapeStep := by
  intro hi K w u hK hw hu
  filter_upwards [base_ae hi hK hw hu, rooted_occ hi.h35 hi.h57 hK hw hu, N51_1Fin.markStep hi.h35 K w hK hw u hu,
    N60_2Fin.pathStep (N51_1Fin.diskLaw hi.h35) K w hK hw u hu, hi.h647 K w u hK hw hu] with g g1 g2 g3 ⟨g4, g5⟩ g6
  set d := fusedAt K w g u with hd
  have hX : X d = N57_2Fin.liftC (N33_1Rep.radialTarget K w u g) := N57_2Fin.trace_eq g4.whole g4.gen u g5
  obtain ⟨l1, l2, l3, -, -⟩ := N57_2Fin.lift_ok g4.whole g4.gen u g5
  refine ⟨?_, ?_, ?_, fun Y' hY' => ?_, joined_occ g1 g2 hu g3.2.1.2 g6⟩
  · show (X d).liftsFrom u (N33_1Rep.radialTarget K w u g).path; rw [hX]; exact l1
  · show (X d).finish = _; rw [hX]; exact l2
  · show (X d).times _ = _; rw [hX]; exact l3
  · show X d = _; rw [hX]; exact (N57_2Fin.lift_unique g4.whole g4.gen u g5 hY').symm

end IGBlueprint.Lib.N66_1Fin
