import IGBlueprint.Lib.N72_7FinCcbPth
import IGBlueprint.Lib.N72_7FinCcbTri
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N63_6FinPre

/-!
# Node 72.7, `CcpBank`: the chord as the path from `v`

`kc_cont`, `circ_cont` (ADAPTED COPY from `N72_7FinAbkMob`), `circ_inj`: the coordinates are continuous, `circ` is one to one. `whole_tr`: if the path from `v` to the collision is the
whole chord, the traces agree in the coordinate of the chord and the chord ends at the angle `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T)
open IGBlueprint.Lib.N72_5Fin (mE mE_cont)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)
open IGBlueprint.Lib.RadSew (shiftW)

variable {ρ τ y : ℝ}

/-- The half disc of radius `2`. -/
def hd2 : Set Sph := pt '' Metric.ball 0 2 ∩ closure half

theorem hd2_mem {q : Sph} (hq : q ∈ hd2) : ∃ z : ℂ, q = pt z ∧ 0 ≤ z.im ∧ ‖z‖ < 2 := by
  obtain ⟨⟨z, hz, rfl⟩, h⟩ := hq
  refine ⟨z, rfl, ?_, mem_ball_zero_iff.1 hz⟩
  rcases N1_1.mem_cl_cases h with h1 | ⟨u, hu, h1⟩
  · exact absurd h1 (OnePoint.coe_ne_infty z)
  · have h2 : u = z := OnePoint.coe_injective (by first | exact h1 | exact h1.symm)
    exact h2 ▸ hu

theorem kc_cont (h0 : 0 < ρ) (h1 : ρ < 1) (hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) : ContinuousOn (kc ρ τ) hd2 := by
  have h2 : ContinuousOn hdc hd2 := by
    have h3 : ContinuousOn (fun q => mE (pt (value q / (16 - 2 * value q)))) hd2 := by
      refine mE_cont.comp ?_ fun q hq => ?_
      · intro q hq
        obtain ⟨z, rfl, hz, hz1⟩ := hd2_mem hq
        have hn : 16 - 2 * z ≠ 0 := fun e => by
          have h2 : z = 8 := by linear_combination -(1 / 2 : ℂ) * e
          rw [h2] at hz1; norm_num at hz1
        have hv : ContinuousAt value (pt z) := N59_2Fin.continuousAt_value
        exact (OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.div hv (continuousAt_const.sub (continuousAt_const.mul hv)) hn)).continuousWithinAt
      · obtain ⟨z, rfl, hz, hz1⟩ := hd2_mem hq
        refine N4_1.pt_mem_closure_half ?_
        show 0 ≤ (z / (16 - 2 * z)).im
        have h2 : (z / (16 - 2 * z)).im = 16 * z.im / Complex.normSq (16 - 2 * z) := by
          rw [Complex.div_im]
          have a1 : (16 - 2 * z).re = 16 - 2 * z.re := by simp
          have a2 : (16 - 2 * z).im = -(2 * z.im) := by simp
          rw [a1, a2]; ring
        rw [h2]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
    refine h3.congr fun q hq => ?_
    obtain ⟨z, rfl, hz, hz1⟩ := hd2_mem hq
    exact jb_eq fun e => by
      have h2 : z = 8 := by linear_combination -(1 / 2 : ℂ) * e
      rw [h2] at hz1; norm_num at hz1
  intro q hq
  have hd : hdc q ∈ N6_3Nest.cdisk 1 := by obtain ⟨z, rfl, hz, hz1⟩ := hd2_mem hq; exact hdc_disk hz hz1
  have h4 : ContinuousWithinAt (fun q => Complex.tan (ρ * hdc q / 2)) hd2 q :=
    ContinuousAt.comp_continuousWithinAt (g := Complex.tan) (f := fun q => (ρ : ℂ) * hdc q / 2) (Complex.continuousAt_tan.2 (cos_ne h0 h1 hd)) ((continuousWithinAt_const.mul (h2 q hq)).div_const _)
  exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (h4.div (continuousWithinAt_const.sub (continuousWithinAt_const.mul h4)) (tan_ne h0 h1 hc hd))

/-! ### `circ` -/

theorem sub_ne : (τ : ℂ) - Complex.I ≠ 0 := fun h => by
  have h2 := congrArg Complex.im h
  simp at h2

theorem circ_pole (y τ : ℝ) : circ y τ pole = pt (cis y * ((τ + Complex.I) / (τ - Complex.I))) := by
  unfold circ; rw [ite_eq_left rfl]

theorem circ_inj {q : Sph} (hq : q ∈ closure half) {w : ℂ} (hw : 0 ≤ w.im) (h : circ y τ q = circ y τ (pt w)) : q = pt w := by
  have hc : cis y ≠ 0 := Complex.exp_ne_zero _
  rcases N1_1.mem_cl_cases hq with rfl | ⟨u, hu, rfl⟩
  · rw [circ_pole, circ_mb] at h
    have h1 := (mul_left_cancel₀ hc (OnePoint.coe_injective h)).symm
    unfold mb at h1
    rw [div_eq_div_iff (den_ne hw) sub_ne] at h1
    have h2 : (2 * Complex.I) * (1 : ℂ) = 0 := by linear_combination -h1 - (2 * w + 0) * (Complex.I_sq) + 2 * w * Complex.I_sq
    simp at h2
  · rw [circ_mb, circ_mb] at h
    rw [mb_inj hu hw (mul_left_cancel₀ hc (OnePoint.coe_injective h))]

theorem circ_cont (y τ : ℝ) : ContinuousOn (circ y τ) (closure half) := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  rcases N1_1.mem_cl_cases hq with rfl | ⟨u, hu, rfl⟩
  · have h1 : ContinuousAt (fun m : ℂ => pt (cis y * ((m - τ - Complex.I) / (m - τ + Complex.I)))) (value (exchange pole)) := by
      refine OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
      rw [N33_1Fin.exchange_pole]
      show (0 : ℂ) - τ + Complex.I ≠ 0
      intro h; have := congrArg Complex.im h; simp at this
    have h2 : ContinuousAt (fun z => value (exchange z)) pole := N72_3Fin.Lap.cu_cont fun h => OnePoint.infty_ne_coe _ h
    refine (ContinuousAt.comp (f := fun z => value (exchange z)) (g := fun m : ℂ => pt (cis y * ((m - τ - Complex.I) / (m - τ + Complex.I)))) h1 h2).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show pole ∈ ({pt 0} : Set Sph)ᶜ from fun h => OnePoint.infty_ne_coe _ h)] with z hz
    induction z using OnePoint.rec with
    | infty =>
      show pt (cis y * ((value (exchange pole) - τ - Complex.I) / (value (exchange pole) - τ + Complex.I))) = circ y τ pole
      rw [circ_pole, N33_1Fin.exchange_pole]
      show pt (cis y * (((0 : ℂ) - τ - Complex.I) / ((0 : ℂ) - τ + Complex.I))) = _
      rw [show (0 : ℂ) - τ - Complex.I = -(τ + Complex.I) by ring, show (0 : ℂ) - τ + Complex.I = -(τ - Complex.I) by ring, neg_div_neg_eq]
    | coe w =>
      have hw : w ≠ 0 := fun e => hz (by rw [e]; rfl)
      show pt (cis y * ((value (exchange (pt w)) - τ - Complex.I) / (value (exchange (pt w)) - τ + Complex.I))) = circ y τ (pt w)
      rw [circ_mb, N33_1Fin.exchange_pt hw]
      show pt (cis y * ((-w⁻¹ - τ - Complex.I) / (-w⁻¹ - τ + Complex.I))) = _
      have h3 : -w⁻¹ - τ - Complex.I = (1 + τ * w + Complex.I * w) * (-w⁻¹) := by field_simp; ring
      have h4 : -w⁻¹ - τ + Complex.I = (1 + τ * w - Complex.I * w) * (-w⁻¹) := by field_simp; ring
      rw [h3, h4, mul_div_mul_right _ _ (neg_ne_zero.2 (inv_ne_zero hw))]; rfl
  · have h1 : ContinuousAt (fun m : ℂ => pt (cis y * mb τ m)) (value (pt u)) :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (mb_cont hu))
    refine (ContinuousAt.comp (g := fun m : ℂ => pt (cis y * mb τ m)) h1 (N59_2Fin.continuousAt_value (z := u))).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show pt u ∈ ({pole} : Set Sph)ᶜ from OnePoint.coe_ne_infty u)] with z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w => exact (circ_mb y τ w).symm

/-- **The path from `v` in the coordinate of the chord.** -/
theorem whole_tr {r : Radial} {v S : ℝ≥0} (hS : 0 < S) (hA : N23_1Fin.AllGen (shiftW r.W v)) {L R Y : Curve} (h : Tri L R Y)
    (e : (r.rest v).arc S = Y.map (circ y τ ∘ exchange)) :
    radialTip (shiftW r.W v) S = cis y ∧
    (∀ w ∈ (Y.map exchange).finiteTrace, ∃ u ≤ S, cis y * mb τ w = radialTip (shiftW r.W v) u) ∧
    ∀ u ≤ S, ∀ w : ℂ, 0 ≤ w.im → cis y * mb τ w = radialTip (shiftW r.W v) u → w ∈ (Y.map exchange).finiteTrace := by
  obtain ⟨a, ha, rfl⟩ := h.nice
  have k1 := (N42_4Fin.nice_ok ha).1
  have k2 : (a.path.map exchange).trace = exchange '' a.path.trace := N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  have hmap : MapsTo exchange a.path.trace (closure half) := fun q hq => k1 (by rw [k2]; exact ⟨q, hq, rfl⟩)
  have hfc : ContinuousOn (circ y τ ∘ exchange) a.path.trace := (circ_cont y τ).comp N17_2Rev.continuous_exchange.continuousOn hmap
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' ha.1 ha.2.1
  have ht : Continuous fun s : ℝ => pt (radialTip (shiftW r.W v) ((S : ℝ) * s).toNNReal) :=
    OnePoint.continuous_coe.comp ((N50_2Fin.cont_tip (r := r.rest v) hA).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have e' : Curve.ofFun (fun s : ℝ => pt (radialTip (shiftW r.W v) ((S : ℝ) * s).toNNReal)) = a.path.map (circ y τ ∘ exchange) := e
  have t1 : (fun s : ℝ => pt (radialTip (shiftW r.W v) ((S : ℝ) * s).toNNReal)) '' unitInterval = (circ y τ ∘ exchange) '' a.path.trace := by
    rw [← N30_2Trace.trace_ofFun ht.continuousOn, e', N53_2Fin.trace_map_on hfc]
  have hSr : (0 : ℝ) < S := hS
  refine ⟨?_, fun w hw => ?_, fun u hu w hw ew => ?_⟩
  · have h1 := congrArg Curve.finish e'
    rw [N63_6Fin.finish_mapK hfc, hfin] at h1
    obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked ht.continuousOn (F := fun s : ℝ => pt (radialTip (shiftW r.W v) ((S : ℝ) * s).toNNReal))
    have h2 := hκ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hκ.one] at h2
    have h3 := h2.symm.trans h1
    rw [mul_one, Real.toNNReal_coe] at h3
    have h4 : circ y τ (exchange pole) = pt (cis y) := by rw [N33_1Fin.exchange_pole, circ_mb, mb_zero, mul_one]
    exact OnePoint.coe_injective (h3.trans h4)
  · have h1 : pt w ∈ exchange '' a.path.trace := by rw [← k2]; exact hw
    obtain ⟨q, hq, eq⟩ := h1
    have h2 : (circ y τ ∘ exchange) q ∈ (circ y τ ∘ exchange) '' a.path.trace := ⟨q, hq, rfl⟩
    rw [← t1] at h2
    obtain ⟨s, hs, h3⟩ := h2
    refine ⟨((S : ℝ) * s).toNNReal, Real.toNNReal_le_iff_le_coe.2 (by nlinarith [hs.2]), ?_⟩
    have h4 : pt (radialTip (shiftW r.W v) ((S : ℝ) * s).toNNReal) = circ y τ (exchange q) := h3
    rw [eq, circ_mb] at h4
    exact (OnePoint.coe_injective h4).symm
  · have h1 : pt (radialTip (shiftW r.W v) u) ∈ (circ y τ ∘ exchange) '' a.path.trace := by
      rw [← t1]
      refine ⟨(u : ℝ) / S, ⟨by positivity, (div_le_one hSr).2 (by exact_mod_cast hu)⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ hSr.ne', Real.toNNReal_coe]
    obtain ⟨q, hq, e1⟩ := h1
    have e2 : circ y τ (exchange q) = circ y τ (pt w) := by rw [circ_mb, ew]; exact e1
    have e3 := circ_inj (hmap hq) hw e2
    show pt w ∈ (a.path.map exchange).trace
    rw [k2]; exact ⟨q, hq, e3⟩

end IGBlueprint.Lib.N72_7Fin.Ccb
