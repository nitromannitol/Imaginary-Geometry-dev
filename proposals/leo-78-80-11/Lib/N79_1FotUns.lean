import IGBlueprint.Lib.N79_1FotOwn
import IGBlueprint.Lib.N52_1FinHeiTop
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N54_2FinTwo
import IGBlueprint.Lib.N37_1FinGood

/-!
# Node 79.1, second line: the contacts of the two lines are not seen (52.1)

`ae_unseen`: for almost every field the two lines are nice, and the contacts of all their lifts have harmonic measure zero from both sides of the lifts of the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Fog
open IGBlueprint.Lib.N29_11Fin (line line_deck)

variable {p : Seed}

/-- 52.1 for two angles of one field. -/
theorem seen_pair (hp : p.good) (hk : p.q < 4) {S : ℝ → PlaneField → Ray} (F : N54_2Fin.Frame p (planeVersion p) S) (α β : ℝ) :
    ∀ᵐ h ∂plaw p, ∀ i j : ℤ, α * p.σ + i * p.r < β * p.σ + j * p.r →
      dimensionLaw p.q (sheets p α (S α h) i) (sheets p β (S β h) j) :=
  N52_1Fin.n52_1 p (plaw p) ![α, β] id (fun h => ![S α h, S β h]) hp hk (N54_2Fin.frame_pair hp F α β)

/-- The two lines of the angles `0`, `β` have different heights on all sheets when `0 < β σ < r`. -/
theorem ae_unseen_plane (hp : p.good) (hk : p.q < 4) {β : ℝ} (hβ : β * p.σ ∈ Ioo 0 p.r) :
    ∀ᵐ h ∂plaw p, Nice (con (planeVersion p) 0 h) ∧ Nice (con (planeVersion p) β h) ∧
      Unseen (con (planeVersion p) 0 h) (con (planeVersion p) β h) := by
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  choose S hS using fun α => N40_3Fin.exists_wall hp hk α
  have F : N54_2Fin.Frame p (planeVersion p) S := ⟨hΦ, fun α => (hS α).1⟩
  filter_upwards [ae_con hp hk hΦ 0, ae_con hp hk hΦ β, (hS 0).1.seq, (hS β).1.seq, seen_pair hp hk F 0 β, seen_pair hp hk F β 0]
    with h n0 n1 ⟨a, ha⟩ ⟨b, hb⟩ c1 c2
  refine ⟨n0, n1, fun i j => ?_⟩
  have e0 : (sheets p 0 (S 0 h) (i - a)).pos = line (con (planeVersion p) 0 h) i := by
    have := lf_eq n0 ha (i - a); rwa [add_sub_cancel] at this
  have e1 : (sheets p β (S β h) (j - b)).pos = line (con (planeVersion p) β h) j := by
    have := lf_eq n1 hb (j - b); rwa [add_sub_cancel] at this
  have hr := N21_2.seed_r_pos hp
  rcases lt_trichotomy (0 * p.σ + ((i - a : ℤ) : ℝ) * p.r) (β * p.σ + ((j - b : ℤ) : ℝ) * p.r) with h1 | h1 | h1
  · have h2 := (c1 _ _ h1).1
    rw [e0, e1] at h2
    exact N55_1Fin.hn_congr (by rw [e0]; rfl) h2
  · exfalso
    have h2 : β * p.σ = (((i - a) - (j - b) : ℤ) : ℝ) * p.r := by push_cast at h1 ⊢; linarith
    rw [h2] at hβ
    have h3 : (0 : ℝ) < (((i - a) - (j - b) : ℤ) : ℝ) := pos_of_mul_pos_left hβ.1 hr.le
    have h4 : (((i - a) - (j - b) : ℤ) : ℝ) < 1 := by
      by_contra h5
      have := mul_le_mul_of_nonneg_right (not_lt.1 h5) hr.le
      linarith [hβ.2]
    have h5 : 0 < (i - a) - (j - b) := by exact_mod_cast h3
    have h6 : (i - a) - (j - b) < 1 := by exact_mod_cast h4
    omega
  · have h2 := (c2 _ _ h1).2.1
    rw [e0, e1, inter_comm] at h2
    exact N55_1Fin.hn_congr (by rw [e0]; rfl) h2

/-- **The contacts of the two lines of the pair are not seen.** -/
theorem ae_unseen {p : PairParameters} (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, Nice (one p k) ∧ Nice (two p k) ∧ Unseen (one p k) (two p k) := by
  have hg := ps_good hp
  have hr := N21_2.seed_r_pos hg
  have hσ : (ps p).σ ≠ 0 := N27_1.Q025.Items.chi_ne_zero_of_flowing (k := p.q) hp.1
  have hrr : (ps p).r = p.r := by
    have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
    change (p.left + p.right + 2 + 2) * lam p.q = p.r
    unfold PairParameters.left PairParameters.right
    field_simp; ring
  have h1 := N40_3Fin.of_plaw hg (ae_unseen_plane hg hp.1.2 (β := p.d / (ps p).σ) (by rw [div_mul_cancel₀ _ hσ, hrr]; exact hp.2))
  filter_upwards [h1] with k h2
  have e0 : con (planeVersion (ps p)) 0 k.rep = one p k := by
    unfold con one
    rw [N37_1Fin.nf_zero, zero_mul, N21_2.shift_zero, N21_2.reduce_rep hr]
  have e1 : con (planeVersion (ps p)) (p.d / (ps p).σ) k.rep = two p k := by
    unfold con two
    rw [N37_1Fin.nf_zero, div_mul_cancel₀ _ hσ]; rfl
  rwa [e0, e1] at h2

end IGBlueprint.Lib.N79_1Fot
