import IGBlueprint.Lib.N79_1FogeoLin
import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N54_2FinFib
import IGBlueprint.Lib.N54_2FinTwo
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N37_1FinGood
import IGBlueprint.Lib.N43_1Fin

/-!
# `GeoStep` of 79.1, part 11: the sample

`ae_mid`: almost surely a sheet of the second line lies between the first line and its next sheet, and the number of the sheet is measurable (29.5).
`ae_gap`: the gap is in `(0, 2π)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog
open IGBlueprint.Lib.N29_5Fin (lines_of)

/-- A pair of 29.5 gives the order of the lines. -/
theorem mid_of {p : Seed} {θ φ : ℝ} {a b : PlaneRay} (hP : N29_8Geo.Pair p θ φ a b) : Mid a.tipLog b.tipLog where
  la := hP.old.line
  lb := hP.new.line
  lo := hP.below.1
  hi := hP.below.2
  na := fun i _ _ hst => hP.noarc i hst
  nb := fun i _ _ hst => N54_2Fin.noarc' hP i hst

/-- The two lines of one plane field. -/
theorem ae_mid_plane {p : Seed} (hp : p.good) (hk : p.q < 4) {β : ℝ} (hβ : β ∈ Ioo 0 (p.r / p.σ)) :
    ∃ n : PlaneField → ℤ, AEMeasurable n (plaw p) ∧ ∀ᵐ h ∂plaw p, Fine (con (planeVersion p) 0 h) ∧ Fine (con (planeVersion p) β h) ∧
      Mid (con (planeVersion p) 0 h).tipLog (deck (n h) ∘ (con (planeVersion p) β h).tipLog) := by
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  choose S hS using fun α => N40_3Fin.exists_wall hp hk α
  have F : N54_2Fin.Frame p (planeVersion p) S := ⟨hΦ, fun α => (hS α).1⟩
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk (N54_2Fin.frame_pair hp F 0 β)
  have he : ∀ m : Fin 2, ∀ᵐ h ∂plaw p, e h m = con (planeVersion p) ((![0, β] : Fin 2 → ℝ) m) h := fun m => by
    have h1 := hΦ.2
    rw [← (T.law m).2] at h1
    filter_upwards [ae_of_ae_map (T.law m).1 h1] with h h2
    exact h2.symm
  refine ⟨fun h => j h 1 - j h 0, (T.int 1).sub (T.int 0), ?_⟩
  filter_upwards [he 0, he 1, T.nice, T.nu_fine, T.frozen,
    N29_8Geo.ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk
      T.fam (by simpa using hβ)] with h e0 e1 h2 h3 h4 h5
  have h6 := mid_of (h5 _ _ (h2 0).2 h3 h4.1 h4.2.1)
  rw [N54_2Fin.nu_line, e0, e1] at h6
  exact ⟨e0 ▸ (h2 0).2, e1 ▸ (h2 1).2, h6⟩

/-- **The two lines of the pair.** -/
theorem ae_mid {p : PairParameters} (hp : p.good) : ∃ n : Smp p → ℤ, Measurable n ∧ ∀ᵐ k ∂wpField (ps p).r,
    Fine (one p k) ∧ Fine (two p k) ∧ Mid (one p k).tipLog (deck (n k) ∘ (two p k).tipLog) := by
  have hg := ps_good hp
  have hr := N21_2.seed_r_pos hg
  have hσ : 0 < (ps p).σ := N43_1Fin.chi_pos hp.1
  have hrr : (ps p).r = p.r := by
    have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
    change (p.left + p.right + 2 + 2) * lam p.q = p.r
    unfold PairParameters.left PairParameters.right
    field_simp; ring
  obtain ⟨n, hn, h1⟩ := ae_mid_plane hg hp.1.2 (β := p.d / (ps p).σ) ⟨div_pos hp.2.1 hσ, by rw [hrr]; exact div_lt_div_of_pos_right hp.2.2 hσ⟩
  have h2 := N40_3Fin.of_plaw hg (h1.and hn.ae_eq_mk)
  refine ⟨fun k => hn.mk n k.rep, hn.measurable_mk.comp (N21_2.measurable_rep hr), ?_⟩
  filter_upwards [h2] with k h3
  have e0 : con (planeVersion (ps p)) 0 k.rep = one p k := by
    unfold con one
    rw [N37_1Fin.nf_zero, zero_mul, N21_2.shift_zero, N21_2.reduce_rep hr]
  have e1 : con (planeVersion (ps p)) (p.d / (ps p).σ) k.rep = two p k := by
    unfold con two
    rw [N37_1Fin.nf_zero, div_mul_cancel₀ _ hσ.ne']; rfl
  rw [e0, e1, h3.2] at h3
  exact h3.1

/-- **The gap is strictly between `0` and `2π`.** -/
theorem ae_gap {p : PairParameters} (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, gap p k ∈ Ioo 0 (2 * π) := by
  have h1 := (N20_0.gapLaw_probability (μ := (ps p).μ) (ps_good hp).1 (ps_good hp).2).2
  rw [← gap_law hp] at h1
  exact ae_of_ae_map (measurable_gap hp).aemeasurable (mem_ae_iff.2 h1)

end IGBlueprint.Lib.N79_1Fogeo
