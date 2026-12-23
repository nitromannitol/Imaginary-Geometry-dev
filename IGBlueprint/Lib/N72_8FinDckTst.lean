import IGBlueprint.Lib.N72_8FinDckPrg
import IGBlueprint.Lib.N72_8FinMirTst

/-!
# Node 72.8, the deck lemma: the moved tests

`dS S k ψ`: the tests on the fields for which the lowered field passes `S` for the moved plan, and for which the walks of the program and of all its beginnings are the walks of
the moved program; the walk begins at `0` and stays in the closed half-plane. `full_dS`: they are full.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

/-- The moved tests. -/
def dS (S : WalkTests) (k ψ : ℝ) : WalkTests := fun b u => {g | shift g (-(ψ * chi k)) ∈ S (low k ψ b) (raise ψ u) ∧
  ((Outward.result k b u g).state.past.run 0 = pt 0 ∧ (Outward.result k b u g).state.past.trace ⊆ closure half) ∧
  ∀ n, (Outward.result k (low k ψ b) (raise ψ (u.take n)) (shift g (-(ψ * chi k)))).state.past = (Outward.result k b (u.take n) g).state.past}

/-- **The moved tests are full.** -/
theorem full_dS {S : WalkTests} {k : ℝ} (hk : flowing k) (hS : Full k S) (ψ : ℝ) : Full k (dS S k ψ) := by
  intro b u hb hu ha
  have h1 := hS (low k ψ b) (raise ψ u) (low_valid hb) (raise_valid hu) (raise_permits ha)
  have h0 : (low k ψ b).law = b.law.map fun g => shift g (-(ψ * chi k)) := (N42_4Fin.law_height hb _).symm
  rw [h0] at h1
  have h2 : ∀ n, ∀ᵐ g ∂b.law, (Outward.result k (low k ψ b) (raise ψ (u.take n)) (shift g (-(ψ * chi k)))).state.past = (Outward.result k b (u.take n) g).state.past := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_of_all _ fun g => by rw [List.take_zero, show raise ψ [] = [] from rfl, Mi.empty_result, Mi.empty_result]
    · filter_upwards [ae_sh (ψ := ψ) hk hb (Mi.take_valid hu hn) (N47_2Fin.permits_mono ha fun i hi => List.mem_of_mem_take hi)] with g hg using (sh_result hg).past
  filter_upwards [ae_of_ae_map (N42_4Fin.meas_shift _).aemeasurable h1, ae_all_iff.2 h2, N42_1Fin.ae_path hk hb hu ha] with g h3 h4 h5 using
    ⟨h3, ⟨(h5.st _).tame.start, (h5.st _).tame.sub⟩, h4⟩

end IGBlueprint.Lib.N72_8Fin.Dck
