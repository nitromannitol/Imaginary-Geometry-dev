import IGBlueprint.Lib.N56_4FinOne
import IGBlueprint.Lib.N22_1Local

/-!
# Node 56.4: step 3: the plane ray

`rayStep`: on the space of fields the ray of the inward graph has the lift between the two walls (56.2, 55.1, 56.3); almost sure statements pass to
the law of the ray, measurable or not. The single access is 38.6, with the maximum of step 4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (wa wc par_r lt_J_iff)

/-- What the field gives of one ray. -/
def Rd (K ρ : ℝ) (e : PlaneRay) : Prop := ∃ (a c : Passage) (j : ℤ), Lf K ρ a c (e.logInward j) ∧ Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) ∧
  (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn) ∧ ¬ (e.logInward j).openEnd

/-- **Step 3.** -/
theorem rayStep : RayStep := by
  intro hInw K ρ μ hK hr h0
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  obtain ⟨hp, hlow, eρ, eμ⟩ := src μ hK hr
  set p := counterSource K ρ μ with hpd
  have hpr : p.r = (ρ + 2) * lam K := par_r hK4
  have hin := hInw K p hK hp
  obtain ⟨hX, hXl⟩ := ray_law hin
  obtain ⟨hq, -, -, -, -, -, -, -, hae, -⟩ := hin
  have h1J : 1 < bankJ K ρ := two_le_J hr hK4 h0
  have hprob := N42_4Fin.prob_wp hp
  have key : ∀ᵐ x ∂wpField p.r, Rd K ρ (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [N56_2Fin.dataStep K p hK hp hlow, N55_1Fin.viewStep K p hp, N55_1Fin.contactStep K p hp hlow, walls_cl hp hlow, hae]
      with x a1 ⟨a2, _⟩ a3 a4 ⟨⟨j, b1, b2, b3, b4, b5⟩, _⟩
    rw [conical_low hK] at a2
    set e := planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)
    have hs : lowStrip K p x.rep = N48_4Fin.strip (e.logInward j).L := b1.symm.trans (N48_4Fin.packed_strip e j)
    rw [hs] at a1 a2
    have hj : ∀ j : ℕ, j < bankJ K ρ → j * p.r - period p.q / 2 < 2 * lp p.q := fun j h => by
      rw [hpr]; exact (lt_J_iff hK4 hr j).1 h
    have hd : ∀ j : ℕ, oneSidedDimension p.q (j * p.r - period p.q / 2) = circleDimension K ρ j := fun j => by
      rw [hpr]; exact side_dim hK4 ρ j
    have L : Lf K ρ (wa p x.rep) (wc p x.rep) (e.logInward j) := lf_of hK b2 a1 a2
      (fun i n h1 h2 => by rw [← hd]; exact (a4 i n h1 (hj n h2)).1) (fun i n h1 h2 => by rw [← hd]; exact (a4 i n h1 (hj n h2)).2)
    have R : Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) := ⟨b2, b3, b4⟩
    exact ⟨_, _, j, L, R, b5, not_open L R (a3.some 1 le_rfl (hj 1 h1J))⟩
  have h3 := N27_3Fin.ae_map_std' (N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)) hX (hXl ▸ N22_1Local.stdAe_rayLaw hq) key
  rw [hXl] at h3
  have e3 : (p.exteriorSeed K).rayLaw = wpLaw K ρ μ := by
    show wpLaw K (p.r / lam K - 2) (-p.b / Real.sqrt K) = _
    rw [eρ, eμ]
  rw [e3] at h3
  filter_upwards [h3, N38_6Fin.wp_reg μ hK0 hρ, (N38_6Fin.n38_6 K ρ μ _ hK4 hr (rimStep hInw K ρ μ hK hr h0)).2 0]
    with e ⟨a, c, j, L, R, S, O⟩ h5 h6
  exact ⟨a, c, j, L, R, S, O, acc_of h5.1 R h6.2⟩

end IGBlueprint.Lib.N56_4Fin
