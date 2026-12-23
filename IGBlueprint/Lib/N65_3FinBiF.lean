import IGBlueprint.Lib.N65_3FinPlt
import IGBlueprint.Lib.N65_4FinISpl
import IGBlueprint.Lib.N64_1Fin

/-!
# Node 65.3, `MatchStep`: the chart of a time through the chart of an earlier time

`ph_add`: the lifted chart of the time `t + s` is the chart of `t` after the chart of the later path at `s`. `sign_real`: a real preimage of a point of the past, moved by one turn,
is on the side of this turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverInv_add radialCoverTip radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (Later Ph ph wp lc wp_ne wc_wp wp_wc wc_im coverTip_turn Ph_zero)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The lifted chart of a turned path. -/
theorem coverInv_turn {W W' : Angle} (hA : AllGen W) (hA' : AllGen W') {c : ℝ} (h : ∀ t, W' t = c + W t) (s : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) :
    radialCoverInv W' s (z + c) = radialCoverInv W s z + c := by
  have h1 := radialCoverInv_spec hA.cont (hA.gen0 s)
  have h2 := radialCoverInv_spec hA'.cont (hA'.gen0 s)
  have e : W' = fun s => c + W s := funext h
  have him : ∀ z : ℂ, (z + c).im = z.im := fun z => by simp
  set f : ℂ → ℂ := fun z => radialCoverInv W' s (z + c) - radialCoverInv W s z - c with hf
  have hfc : ContinuousOn f {z : ℂ | 0 ≤ z.im} :=
    ((h2.1.comp (continuous_id.add continuous_const).continuousOn fun z hz => by show 0 ≤ (z + c).im; rw [him]; exact hz).sub h1.1).sub continuousOn_const
  have hP : IsClosed (range fun n : ℤ => ((2 * π * n : ℝ) : ℂ)) := by
    have := (Int.isClosedEmbedding_coe_real.isClosedMap.isClosed_range).preimage (f := fun z : ℝ => z / (2 * π)) (by fun_prop)
    have h3 : range (fun n : ℤ => ((2 * π * n : ℝ) : ℂ)) = Complex.ofReal '' ((fun z : ℝ => z / (2 * π)) ⁻¹' range fun n : ℤ => (n : ℝ)) := by
      ext z; constructor
      · rintro ⟨n, rfl⟩; exact ⟨2 * π * n, ⟨n, by field_simp⟩, rfl⟩
      · rintro ⟨x, ⟨n, hn⟩, rfl⟩; exact ⟨n, congrArg Complex.ofReal (by have : (n : ℝ) = x / (2 * π) := hn; rw [this]; field_simp)⟩
    rw [h3]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ this
  have hH : ∀ z ∈ H, f z ∈ range fun n : ℤ => ((2 * π * n : ℝ) : ℂ) := fun z hz => by
    have hz0 : 0 ≤ z.im := le_of_lt hz
    have h5 : ‖Complex.exp (Complex.I * z)‖ < 1 := by
      rw [Complex.norm_exp]; simpa using (show 0 < z.im from hz)
    have h3 : Complex.exp (Complex.I * radialCoverInv W' s (z + c)) = Complex.exp (Complex.I * (radialCoverInv W s z + c)) := by
      rw [h2.2.2.2.2.2.1 _ (by rw [him]; exact hz0), mul_add, mul_add, Complex.exp_add, Complex.exp_add, h1.2.2.2.2.2.1 _ hz0, e]
      have h4 := N20_1.radialInv_rotate hA.cont (t := s) (z := Complex.exp (Complex.I * z)) (by rw [D, mem_ball_zero_iff]; exact h5) c
      have h6 : cis c = Complex.exp (Complex.I * c) := by unfold cis; rw [mul_comm]
      rw [mul_comm (Complex.exp (Complex.I * z)), ← h6, h4, mul_comm]
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h3
    exact ⟨n, by simp only [hf]; rw [hn]; push_cast; ring⟩
  have hall : ∀ z ∈ {z : ℂ | 0 ≤ z.im}, f z ∈ range fun n : ℤ => ((2 * π * n : ℝ) : ℂ) := fun z hz => by
    have h3 : z ∈ closure H := by rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
    have h4 : f z ∈ closure (f '' H) := ContinuousWithinAt.mem_closure_image ((hfc z hz).mono (s := H) (fun w (hw : 0 < w.im) => le_of_lt hw)) h3
    have h5 : closure (f '' H) ⊆ range fun n : ℤ => ((2 * π * n : ℝ) : ℂ) := closure_minimal (image_subset_iff.2 hH) hP
    exact h5 h4
  have h0 : f (W s) = 0 := by
    have h3 := coverTip_turn hA hA' h s
    unfold radialCoverTip at h3
    simp only [hf]
    rw [show ((W s : ℝ) : ℂ) + c = ((W' s : ℝ) : ℂ) by rw [h]; push_cast; ring, h3]; ring
  have h5 := N63_7Fin.const_of (convex_halfSpace_im_ge 0).isPreconnected (Complex.continuous_re.comp_continuousOn hfc) Real.two_pi_pos (fun w hw => by
    obtain ⟨n, hn⟩ := hall w hw
    exact ⟨n, by show (f w).re = _; rw [← hn, Complex.ofReal_re]; ring⟩) hz (show ((W s : ℝ) : ℂ) ∈ {w : ℂ | 0 ≤ w.im} by simp)
  have h6 : (f z).re = 0 := h5.trans (by show (f (W s)).re = 0; rw [h0]; rfl)
  obtain ⟨n, hn⟩ := hall z hz
  have h7 : f z = 0 := by rw [← hn, Complex.ofReal_re] at h6; rw [← hn]; simp [h6]
  simp only [hf] at h7
  linear_combination h7

variable {r r' : Radial} {t : ℝ≥0}

/-- **The lifted chart of a time through the chart of an earlier time.** -/
theorem ph_add (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' t) (s : ℝ≥0) {w : ℂ} (hw : 0 ≤ w.im) : ph r.W (t + s) w = ph r.W t (ph r'.W s w) := by
  obtain ⟨c, hc⟩ := hL
  have hS : AllGen (shiftW r.W t) := N28_1Fin.allGen_shift hA t
  have h1 := coverInv_turn hS hA' (c := c) (fun u => by rw [hc u]; show _ = c + r.W (t + u); ring) s (z := w + r.W (t + s)) (by simpa using hw)
  have h2 := radialCoverInv_add hA.cont (hA.gen0 t) (hA.gen t s) (hA.gen0 _) (z := w + r.W (t + s)) (by simpa using hw)
  unfold ph
  rw [h2]
  congr 2
  rw [show w + (r'.W s : ℂ) = w + r.W (t + s) + c by rw [hc]; push_cast; ring, h1, hc 0, add_zero]
  push_cast; ring

theorem Ph_add (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' t) (s : ℝ≥0) {x : Sph} (hx : x ∈ closure half) :
    Ph r.W (t + s) x = Ph r.W t (Ph r'.W s x) := by
  by_cases h0 : x = pt 0
  · rw [h0, Ph_zero, Ph_zero, Ph_zero]
  · unfold Ph
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (wp_ne _), wc_wp, ph_add hA hA' hL s (wc_im h0 hx)]

/-- **The turn at a real preimage.** The past up to `t` is seen from a time `p ≤ t` at the real point `x`, on the right of the tip within one turn: then the lift is the tip of the time `p`
or its first turn to the right. `ξ` is the access of a free point. -/
theorem right_turn {W : Angle} (hA : AllGen W) {p : ℝ≥0} (hpt : p ≤ t) {α ξ : ℝ} (hα : N49_3Fin.Free W t α) (hξ : radialInv W t (cis ξ) = cis α)
    (h1 : W t < ξ) (h2 : ξ < W t + 2 * π) {x : ℝ} (h3 : 0 < x) (h4 : x < 2 * π) (htip : radialTip W p = radialInv W t (cis (W t + x))) :
    radialCoverInv W t ((W t + x : ℝ) : ℂ) = radialCoverTip W p ∨ radialCoverInv W t ((W t + x : ℝ) : ℂ) = radialCoverTip W p + 2 * π := by
  have hpi := Real.pi_pos
  have hs := radialCoverInv_spec hA.cont (hA.gen0 t)
  have hx : W t + x ≠ ξ := fun e => by
    rw [e, hξ] at htip
    exact hα.1 p hpt htip
  rcases lt_or_gt_of_ne hx with h | h
  · left
    have h5 := N64_1Fin.turn hA (c := W t) (e := W t + x) (by linarith) hα hξ (fun y hy => N64_1Fin.cis_ne_of (-1) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]))
      le_rfl hpt ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ rfl htip
    have h6 : radialCoverInv W t ((W t : ℝ) : ℂ) = radialCoverTip W t := rfl
    rw [h6] at h5
    linear_combination -h5
  · right
    have h7 : radialTip W t = radialInv W t (cis (W t + 2 * π)) := by
      rw [show W t + 2 * π = W t + fullTurn from rfl, N61_2Fin.cis_two_pi]; rfl
    have h5 := N64_1Fin.turn hA (c := W t + x) (e := W t + 2 * π) (by linarith) hα hξ (fun y hy => N64_1Fin.cis_ne_of 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]))
      le_rfl hpt ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ h7 htip
    have h6 : radialCoverInv W t ((W t + 2 * π : ℝ) : ℂ) = radialCoverTip W t + 2 * π := by
      have := hs.2.2.2.2.2.2 (W t : ℂ) 1
      push_cast at this ⊢; rw [mul_one] at this; exact this
    rw [h6] at h5
    linear_combination -h5

/-- **The side of the turn.** `x` is a real preimage, within one turn, of the tip of the time `p ≤ t`, moved by one turn to the side `σ`: then `x` is on this side. -/
theorem sign_real {W : Angle} (hA : AllGen W) {p : ℝ≥0} (hpt : p ≤ t) {α ξ : ℝ} (hα : N49_3Fin.Free W t α) (hξ : radialInv W t (cis ξ) = cis α)
    (h1 : W t < ξ) (h2 : ξ < W t + 2 * π) {σ : Side} {x : ℝ} (h3 : |x| < 2 * π) (h0 : x ≠ 0)
    (h : ph W t x = radialCoverTip W p + σ.sign * (2 * π) - W 0) : 0 < σ.sign * x := by
  have hpi := Real.pi_pos
  have hs := radialCoverInv_spec hA.cont (hA.gen0 t)
  have e1 : radialCoverInv W t ((W t + x : ℝ) : ℂ) = radialCoverTip W p + σ.sign * (2 * π) := by
    unfold ph at h
    rw [show ((W t + x : ℝ) : ℂ) = x + W t by push_cast; ring]
    linear_combination h
  have hc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have tip : ∀ n : ℤ, radialTip W p = radialInv W t (cis (W t + (x + 2 * π * n))) := fun n => by
    have h5 : radialCoverInv W t ((W t + (x + 2 * π * n) : ℝ) : ℂ) = radialCoverTip W p + σ.sign * (2 * π) + 2 * π * n := by
      rw [← e1, ← hs.2.2.2.2.2.2]; push_cast; congr 1; ring
    rw [← N64_1Fin.exp_inv hA, h5, ← N64_1Fin.exp_path hA]
    have h6 : ∃ k : ℤ, (σ.sign : ℂ) = k := by cases σ <;> [exact ⟨-1, by simp [Side.sign]⟩; exact ⟨1, by simp [Side.sign]⟩]
    obtain ⟨k, hk⟩ := h6
    rw [hk, show Complex.I * (radialCoverTip W p + k * (2 * π) + 2 * π * n) = Complex.I * radialCoverTip W p + ((k + n : ℤ) : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨h5, h6⟩ := abs_lt.1 h3
  rcases lt_or_gt_of_ne h0 with hx | hx
  · have h7 := right_turn hA hpt hα hξ h1 h2 (x := x + 2 * π * ((1 : ℤ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith) (tip 1)
    have h8 : radialCoverInv W t ((W t + (x + 2 * π * ((1 : ℤ) : ℝ)) : ℝ) : ℂ) = radialCoverTip W p + σ.sign * (2 * π) + 2 * π := by
      have := hs.2.2.2.2.2.2 ((W t + x : ℝ) : ℂ) 1
      rw [e1] at this
      rw [show ((W t + (x + 2 * π * ((1 : ℤ) : ℝ)) : ℝ) : ℂ) = ((W t + x : ℝ) : ℂ) + 2 * π * ((1 : ℤ) : ℂ) by push_cast; ring, this]; push_cast; ring
    rw [h8] at h7
    cases σ with
    | left => simp only [Side.sign]; linarith
    | right =>
      exfalso
      simp only [Side.sign] at h7
      rcases h7 with h7 | h7
      · exact hc (by push_cast at h7; linear_combination h7 / 2)
      · exact hc (by push_cast at h7; linear_combination h7)
  · have h7 := right_turn hA hpt hα hξ h1 h2 hx h6 (by have := tip 0; simpa using this)
    rw [e1] at h7
    cases σ with
    | right => simp only [Side.sign]; linarith
    | left =>
      exfalso
      simp only [Side.sign] at h7
      rcases h7 with h7 | h7
      · exact hc (by push_cast at h7; linear_combination -h7)
      · exact hc (by push_cast at h7; linear_combination -h7 / 2)

end IGBlueprint.Lib.N65_3Fin
