import IGBlueprint.Lib.N79_1FcvCor
import IGBlueprint.Lib.N79_1FogeoSmp
import IGBlueprint.Lib.N79_1FogeoRds
import IGBlueprint.Lib.N79_1ForTxt
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.Lib.N29_1AlignmentOrbit

/-!
# `ForeCoverStep` of 79.1: the sample

`ae_sheet`: for the indices `i`, `j` with which the two lines are aligned with their fields, the sheet `j - i` of the second line is between the first line and its
next sheet. `along`: the lifted tip goes to this sheet. `foreCoverStep` is the open part 2 of `ForeRunStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog
open IGBlueprint.Lib.N79_1Fogeo
open IGBlueprint.Lib.N29_1 (logPath_sequence)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N76_10Fin (Flow)

/-- The index of an aligned lift is unique. -/
theorem index_unique {e : PlaneRay} {p : Seed} (he : Fine e) (hr : 0 < p.r) {i j : ℤ} {h : PlaneField} (hi : (e.addIndex i).aligned p h)
    (hj : (e.addIndex j).aligned p h) : j = i := by
  have h1 := N29_1.aligned_index_add (k := 0) (gen_disk he.gen 0) hr hi (by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]; exact hj)
  omega

/-- The two lines of one plane field, with the indices of their fields. -/
theorem ae_sheet_plane {p : Seed} (hp : p.good) (hk : p.q < 4) {β : ℝ} (hβ : β ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ h ∂plaw p, Fine (con (planeVersion p) 0 h) ∧ Fine (con (planeVersion p) β h) ∧
      ∀ i j : ℤ, ((con (planeVersion p) 0 h).addIndex i).aligned p (moveField ⊤ 0 (0 * p.σ) h) →
        ((con (planeVersion p) β h).addIndex j).aligned p (moveField ⊤ 0 (β * p.σ) h) →
        Mid (con (planeVersion p) 0 h).tipLog (deck (j - i) ∘ (con (planeVersion p) β h).tipLog) := by
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  have hr := N21_2.seed_r_pos hp
  choose S hS using fun α => N40_3Fin.exists_wall hp hk α
  have F : N54_2Fin.Frame p (planeVersion p) S := ⟨hΦ, fun α => (hS α).1⟩
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk (N54_2Fin.frame_pair hp F 0 β)
  have he : ∀ m : Fin 2, ∀ᵐ h ∂plaw p, e h m = con (planeVersion p) ((![0, β] : Fin 2 → ℝ) m) h := fun m => by
    have h1 := hΦ.2
    rw [← (T.law m).2] at h1
    filter_upwards [ae_of_ae_map (T.law m).1 h1] with h h2
    exact h2.symm
  filter_upwards [he 0, he 1, T.nice, T.nu_fine, T.frozen, T.al,
    N29_8Geo.ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk
      T.fam (by simpa using hβ)] with h e0 e1 h2 h3 h4 hal h5
  have h6 := mid_of (h5 _ _ (h2 0).2 h3 h4.1 h4.2.1)
  rw [N54_2Fin.nu_line, e0, e1] at h6
  have f0 : Fine (con (planeVersion p) 0 h) := e0 ▸ (h2 0).2
  have f1 : Fine (con (planeVersion p) β h) := e1 ▸ (h2 1).2
  have a0 := hal 0
  have a1 := hal 1
  rw [e0] at a0
  rw [e1] at a1
  refine ⟨f0, f1, fun i' j' hi hj => ?_⟩
  rw [index_unique f0 hr a0 hi, index_unique f1 hr a1 hj]
  exact h6

/-- **The sheet of the aligned lifts.** -/
theorem ae_sheet {p : PairParameters} (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, Fine (one p k) ∧ Fine (two p k) ∧
    ∀ i j : ℤ, ((one p k).addIndex i).aligned (ps p) k.rep → ((two p k).addIndex j).aligned (ps p) (shift k.rep p.d) →
      Mid (one p k).tipLog (deck (j - i) ∘ (two p k).tipLog) := by
  have hg := ps_good hp
  have hr := N21_2.seed_r_pos hg
  have hσ : 0 < (ps p).σ := N43_1Fin.chi_pos hp.1
  have hrr : (ps p).r = p.r := by
    have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
    change (p.left + p.right + 2 + 2) * lam p.q = p.r
    unfold PairParameters.left PairParameters.right
    field_simp; ring
  have h2 := N40_3Fin.of_plaw hg
    (ae_sheet_plane hg hp.1.2 (β := p.d / (ps p).σ) ⟨div_pos hp.2.1 hσ, by rw [hrr]; exact div_lt_div_of_pos_right hp.2.2 hσ⟩)
  filter_upwards [h2] with k h3
  have mv : ∀ c, moveField ⊤ 0 c k.rep = shift k.rep c := fun c => by rw [N29_12Fin.move_zero le_rfl, N28_2Fin.restrict_self]
  have e0 : con (planeVersion (ps p)) 0 k.rep = one p k := by
    unfold con one
    rw [N37_1Fin.nf_zero, zero_mul, N21_2.shift_zero, N21_2.reduce_rep hr]
  have e1 : con (planeVersion (ps p)) (p.d / (ps p).σ) k.rep = two p k := by
    unfold con two
    rw [N37_1Fin.nf_zero, div_mul_cancel₀ _ hσ.ne']; rfl
  rw [e0, e1, mv, mv, zero_mul, N21_2.shift_zero, div_mul_cancel₀ _ hσ.ne'] at h3
  exact h3

/-- The shift between the lifted tip and the cover of the chart. -/
def off (p : PairParameters) (v : ℝ) (k : Smp p) : ℝ := -(one p k).U 1 - (one p k).X 1 - v

theorem off_eq (p : PairParameters) (v : ℝ) (k : Smp p) (i : ℤ) : off p v k = rot p v k - 2 * π * N79_1For.whole p k i + 2 * π * i := by
  unfold off rot N79_1For.whole PlaneRay.v PlaneRay.w
  field_simp; ring

theorem cis_off (p : PairParameters) (v : ℝ) (k : Smp p) (z : ℂ) :
    cis (v - (one p k).v 1) * cexp (I * (z + (off p v k : ℂ))) = cexp (I * z) := by
  obtain ⟨N, hN⟩ := N79_1For.whole_int k 0
  have h1 := off_eq p v k 0
  rw [hN] at h1
  have h2 : ((off p v k : ℝ) : ℂ) = ((one p k).v 1 : ℂ) - v - 2 * π * N := by
    rw [h1]; unfold rot; push_cast; ring
  rw [h2, cis, ← Complex.exp_add]
  rw [show ((v - (one p k).v 1 : ℝ) : ℂ) * I + I * (z + (((one p k).v 1 : ℂ) - v - 2 * π * N)) = I * z + ((-N : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable {p : PairParameters} {v : ℝ} {k : Smp p} {Y : Radial} {T : ℝ≥0 → ℝ}

/-- The chart in the cover. -/
theorem chart_lft (hc : Continuous Y.W) (hg : ∀ t, diskGenerated Y.W t) (h1 : Fine (one p k)) {t : ℝ≥0}
    (hv : Vis (one p k) 1 (lft Y.W (off p v k) t)) : chart p v k (radialTip Y.W t) = cexp (Psi (one p k) 1 (lft Y.W (off p v k) t)) := by
  rw [← chart_cover (v := v) h1.gen hv, lft, cis_off, radialCoverTip_exp hc (hg t)]

/-- **The lifted tip goes along the sheet.** -/
theorem along (hC : Carries p v k Y) (h1 : Fine (one p k)) (h2 : Fine (two p k)) {n : ℤ}
    (hM : Mid (one p k).tipLog (deck n ∘ (two p k).tipLog)) (hTc : ContinuousOn T (Ioi 0)) (hTm : StrictMonoOn T (Ioi 0))
    (hT : ∀ t : ℝ≥0, 0 < t → radialTip Y.W t ∈ D \ {0} → chart p v k (radialTip Y.W t) = (two p k).η (T t)) :
    Flow Y.W ∧ ∀ t, 0 < t → Vis (one p k) 1 (lft Y.W (off p v k) t) ∧
      Psi (one p k) 1 (lft Y.W (off p v k) t) = deck n ((two p k).tipLog (T t)) := by
  have hc : Continuous Y.W := hC.marked.1.1
  refine core h1 hC.mem hM ⟨hc, hC.gen, hTc, hTm, fun t ht hD => ?_⟩ ?_
  · rw [← chart_lft hc hC.gen h1 (vis_of_pos h1.gen 1 (lft_H hc hC.gen hD)), hT t ht hD]
    show _ = cexp (deck n ((two p k).tipLog (T t)))
    rw [exp_deck, h2.exp]
  · rw [show Y.W 0 = v from hC.marked.2.2.1]; unfold off; ring

/-- **`ForeCoverStep`: the sheet of the second line.** -/
theorem foreCoverStep : N79_1For.ForeCoverStep := by
  intro p hp v Y _ hY
  filter_upwards [hY, ae_sheet hp, N79_1For.ae_two hp (N28_4Fin.ae_nice (ps_good hp) hp.1.2)] with k hC h1 hN i j hi hj T hTc hTm hT t ht hD
  obtain ⟨f1, f2, hM⟩ := h1
  obtain ⟨-, h2⟩ := along hC f1 f2 (hM i j hi hj) hTc hTm hT
  obtain ⟨hv, h3⟩ := h2 t ht
  have hc : Continuous (Y k).W := hC.marked.1.1
  have hH := lft_H (c := off p v k) hc hC.gen hD
  rw [logPath_sequence (N79_1For.props_of_nice hN), chart_lft hc hC.gen f1 hv]
  unfold N79_1For.outLog
  rw [(N29_8Fin.logs_cover f1.gen 1 hH).1, h3]
  have e1 : (lft (Y k).W (off p v k) t).re = (radialCoverTip (Y k).W t).re + off p v k := by simp [lft]
  have e2 : (deck (j - i) ((two p k).tipLog (T t)) - ((1 : ℝ) : ℂ) + I * lft (Y k).W (off p v k) t).im =
      ((two p k).tipLog (T t)).im + 2 * π * (j - i) + (lft (Y k).W (off p v k) t).re := by simp [deck, fullTurn]
  rw [e2, e1, off_eq p v k i, deck_im]
  ring

end IGBlueprint.Lib.N79_1Fcv
