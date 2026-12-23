import IGBlueprint.Lib.N79_1FcvSde
import IGBlueprint.Lib.N79_1FshEnd
import IGBlueprint.Lib.N79_1FsvClk
import IGBlueprint.Lib.N79_1FobUnq

/-!
# `HeightStep` of 79.1: the end

`diff_eq`: in the cover the difference of the two means is the difference of two terms with limits on the banks and the argument of the derivative of `GG`.
`heightStep`: the exact text of `N79_1FobTxt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fbi
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N79_1Fsl (Along low_info high_info runs_low runs_high)
open IGBlueprint.Lib.N79_1Fsv (clk Hull clockStep)
open IGBlueprint.Lib.N79_1F

variable {p : PairParameters} {v : ℝ} {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} {t : ℝ≥0} {a : ℝ}

theorem slo_val (hp : p.good) : (2 + (p.right + 2 + p.left)) / (2 * Real.sqrt p.q) = slo p := by
  have hq := (Real.sqrt_pos.2 hp.1.1).ne'
  have hpi := Real.pi_pos.ne'
  have e : (ps p).r = (p.left + p.right + 2 + 2) * lam p.q := rfl
  rw [slo_eq, e]
  unfold lam InteractingSLE.sleLambda
  field_simp
  ring

theorem d_val (hp : p.good) : p.d = lam p.q * (p.right + 2) := by
  have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
  unfold PairParameters.right
  field_simp; ring

/-- The part of the survivor mean with a limit on the banks. -/
def wpt (p : PairParameters) (r : Radial) (t : ℝ≥0) (x : ℂ) : ℝ :=
  (wrd (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) p.right p.left).harmonic p.q (cst p) (cexp (I * x)) + (2 + (p.right + 2 + p.left)) / (2 * Real.sqrt p.q) * x.re

/-- **The difference of the two means.** -/
theorem diff_eq (hp : p.good) {i j : ℤ} (h : Along p v k r T (j - i)) (ho : Out p v k r t a) {x : ℂ} (hx : x ∈ H) :
    lineMean p v k i j a (r.inv t (cexp (I * x))) - r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t (r.inv t (cexp (I * x))) =
      lpt p k a (GG p v k r t (j - i) a x) - wpt p r t x - chi p.q * argA p v k r t (j - i) a x := by
  obtain ⟨g1, g2⟩ := GG_spec h ho hx
  rw [line_eq (x := (radialCoverInv r.W t x).re) hp.1.1 h.one.gen h.two.gen (chart_zet h hx) (zet_H h hx) g1 (by simp [zet]) g2]
  unfold fore
  rw [surv_eq h.flow.cont (h.flow.gen t) _ _ _ _ _ _ hx]
  unfold lpt wpt argA
  rw [slo_val hp, show (ps p).σ = chi p.q from rfl]
  ring

/-- The limits in the cover give the limits in the disc. -/
theorem same_of (hp : p.good) {i j : ℤ} (h : Along p v k r T (j - i)) (ho : Out p v k r t a) {θ L : ℝ}
    (h1 : Tendsto (fun x => lpt p k a (GG p v k r t (j - i) a x)) (𝓝[H] (θ : ℂ)) (𝓝 L)) (h2 : Tendsto (argA p v k r t (j - i) a) (𝓝[H] (θ : ℂ)) (𝓝 0))
    (h3 : Tendsto (wpt p r t) (𝓝 (θ : ℂ)) (𝓝 L)) :
    Same r t θ (lineMean p v k i j a) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) := by
  have h4 := (h1.sub (h3.mono_left (nhdsWithin_le_nhds (s := H)))).sub (h2.const_mul (chi p.q))
  rw [sub_self, mul_zero, sub_zero] at h4
  refine ech_back θ ?_
  have h5 : Tendsto (fun w : ℂ => (θ : ℂ) + w) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[H] (θ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    · have := (continuous_const_add (θ : ℂ)).tendsto ((0 : ℝ) : ℂ)
      rw [Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hw' : 0 < w.im := hw
      show 0 < ((θ : ℂ) + w).im
      simpa using hw'
  refine (h4.comp h5).congr' ?_
  filter_upwards [h5 self_mem_nhdsWithin] with w hw
  have e : ech θ w = cexp (I * ((θ : ℂ) + w)) := by
    unfold ech cis
    rw [← Complex.exp_add]; congr 1; ring
  simp only [Function.comp_apply]
  rw [e, diff_eq hp h ho hw]

/-- **One sample.** -/
theorem height_of (hp : p.good) (hM : Marked r (fore p v (gap p k))) {i j : ℤ} (h : Along p v k r T (j - i)) (ho : Out p v k r t a) {θ : ℝ} {u : ℝ≥0}
    (hb : Born r t θ u) (ha : T u < a) : Same r t θ (lineMean p v k i j a) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) := by
  have hW := h.flow.cont
  have hg := h.flow.gen
  obtain ⟨o1, o2, o3, o4⟩ := order hM t
  have hpi := Real.pi_pos
  have hd := d_val hp
  have hr : (ps p).r = (p.left + p.right + 2 + 2) * lam p.q := rfl
  have hc : cst p = π * chi p.q / 2 - (p.left + p.right + 2) * lam p.q / 2 + p.d := rfl
  obtain ⟨hu, -, ⟨hθ, he⟩ | ⟨hθ, he⟩⟩ := hb
  · have h0 : ∀ x : ℝ, ∃ s : ℝ≥0, x ∈ Ioo (r.W t) (r.V 0 t) → (0 < s ∧ s < t ∧ radialCoverInv r.W t x = radialCoverTip r.W s) ∧ N79_1Fsl.Runs r.W t x 0 s := fun x => by
      by_cases hx : x ∈ Ioo (r.W t) (r.V 0 t)
      · obtain ⟨s, a1, a2, a3, a4⟩ := low_info hM hg hx
        exact ⟨s, fun _ => ⟨⟨a1, a2, a3⟩, a4⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose S hS using h0
    have hSu : S θ = u := h.tip_inj (hS θ hθ).1.1 hu ((hS θ hθ).1.2.2.symm.trans he)
    obtain ⟨l1, l2⟩ := line_low h hp ho isOpen_Ioo (S := S) (fun x hx => ⟨(hS x hx).1.1, (hS x hx).1.2.1, by rw [(hS x hx).1.2.2]; simp⟩)
      (fun x hx y hy hxy => by
        rcases hxy.lt_or_eq with h1 | rfl
        · exact runs_low hW h1 (hS x hx).2 (hS y hy).2
        · exact le_rfl) hθ (by rw [hSu]; exact ha)
    refine same_of hp h ho l1 l2 ?_
    have h3 := val_of (α := p.right) (β := p.left) hp.1.1 (cst p) (x := θ) (a := r.W t) (b := r.V 0 t) (c := r.V 1 t) (d := r.V 2 t) (-1) (-1) 0
      (by push_cast; constructor <;> linarith [hθ.1, hθ.2]) (by push_cast; constructor <;> linarith [hθ.1, hθ.2])
      (by push_cast; constructor <;> linarith [hθ.1, hθ.2]) (by push_cast; constructor <;> linarith [hθ.1, hθ.2])
    have e : cst p + lam p.q + (lam p.q * p.right * (1 / 2 + ((-1 : ℤ) : ℝ)) + lam p.q * 2 * (1 / 2 + ((-1 : ℤ) : ℝ)) + lam p.q * p.left * (1 / 2 + ((0 : ℤ) : ℝ))) =
        lam p.q + π * chi p.q / 2 := by rw [hc, hd]; push_cast; ring
    rw [e] at h3
    exact h3
  · have h0 : ∀ x : ℝ, ∃ s : ℝ≥0, x ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) →
        (0 < s ∧ s < t ∧ radialCoverInv r.W t x = radialCoverTip r.W s + 2 * π) ∧ N79_1Fsl.Runs r.W t x (2 * π) s := fun x => by
      by_cases hx : x ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π)
      · obtain ⟨s, a1, a2, a3, a4⟩ := high_info hM hg hx
        exact ⟨s, fun _ => ⟨⟨a1, a2, a3⟩, a4⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose S hS using h0
    have hSu : S θ = u := h.tip_inj (hS θ hθ).1.1 hu (add_right_cancel ((hS θ hθ).1.2.2.symm.trans he))
    obtain ⟨l1, l2⟩ := line_high h hp ho isOpen_Ioo (S := S) (fun x hx => ⟨(hS x hx).1.1, (hS x hx).1.2.1, by rw [(hS x hx).1.2.2]; simp⟩)
      (fun x hx y hy hxy => by
        rcases hxy.lt_or_eq with h1 | rfl
        · exact runs_high hW h1 (hS x hx).2 (hS y hy).2
        · exact le_rfl) hθ (by rw [hSu]; exact ha)
    refine same_of hp h ho l1 l2 ?_
    have h3 := val_of (α := p.right) (β := p.left) hp.1.1 (cst p) (x := θ) (a := r.W t) (b := r.V 0 t) (c := r.V 1 t) (d := r.V 2 t) 0 0 1
      (by push_cast; constructor <;> linarith [hθ.1, hθ.2]) (by push_cast; constructor <;> linarith [hθ.1, hθ.2])
      (by push_cast; constructor <;> linarith [hθ.1, hθ.2]) (by push_cast; constructor <;> linarith [hθ.1, hθ.2])
    have e : cst p + lam p.q + (lam p.q * p.right * (1 / 2 + ((0 : ℤ) : ℝ)) + lam p.q * 2 * (1 / 2 + ((0 : ℤ) : ℝ)) + lam p.q * p.left * (1 / 2 + ((1 : ℤ) : ℝ))) =
        -lam p.q + π * chi p.q / 2 + (ps p).r := by rw [hc, hd, hr]; push_cast; ring
    rw [e] at h3
    exact h3

/-- **`HeightStep`, in its exact words.** -/
theorem heightStep : HeightStep := by
  intro p hp v Y hYm hY
  filter_upwards [hY, ae_sheet hp, N79_1Fsh.hullStep p hp v Y hYm hY, clockStep p hp v Y hYm hY] with k hk ⟨f1, f2, hM⟩ hh hcl i j ⟨hi, hj⟩ T hT t θ u hb a ha1 ha2
  obtain ⟨h1, h2⟩ := along hk f1 f2 (hM i j hi hj) hT.1 hT.2.1 hT.2.2
  have hA : Along p v k (Y k) T (j - i) := ⟨f1, f2, h1, hT.1, hT.2.1, fun s hs => (h2 s hs).1, fun s hs => (h2 s hs).2⟩
  have ht : 0 < t := hb.1.trans hb.2.1
  have hct : clk p v Y k t = T t := hcl _ _ (Classical.epsilon_spec (p := Clock p v k (Y k)) ⟨T, hT⟩) hT t ht
  refine height_of hp hk.marked hA (fun z hz => ?_) hb ha1
  have h3 : chart p v k z ∈ pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t)) := (hh t ht) ▸ mem_image_of_mem _ hz
  rw [hct] at h3
  refine connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono ?_)) h3
  exact (insert_subset_insert (image_mono (Iic_subset_Iic.2 ha2.le))).trans subset_union_right

end IGBlueprint.Lib.N79_1Fcv
