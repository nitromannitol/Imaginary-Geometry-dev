import IGBlueprint.Lib.N11_1RepConvHid
import IGBlueprint.Lib.N11_1RepConvCut
import InteractingSLE.Spec.Sec7.ContinuityProb2Join

/-! # Node 11.1, `Conv`: the hidden angle tends to zero at the last time, so the angle of the tip converges -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

/-- A driver with its trace, a last time `τ` and a point which is not swallowed before `τ`. -/
structure Run (W : ℝ → ℝ) (η : ℝ → ℂ) (τ : ℝ≥0∞) (z : ℂ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  tr : IsLoewnerTrace W η
  pos : 0 < τ
  off : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z ∈ QuantumZipper.H \ fwdHull W s
  fin : (τ = ⊤ ∧ Tendsto (fun t => ‖η t‖) atTop atTop) ∨ ∃ t : ℝ≥0, τ = t ∧ η t ≠ z

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {τ : ℝ≥0∞} {z : ℂ}

theorem Run.mem_Hbar (h : Run W η τ z) {t : ℝ} (ht : 0 ≤ t) : η t ∈ Hbar :=
  Sec7.IsLoewnerTraceLT.mem_Hbar (toLT h.tr (t + 1)) h.cont h.zero ht (lt_add_one t)

/-- The angle at which the points hidden between `u` and `s` are seen. -/
def hid (W : ℝ → ℝ) (z : ℂ) (u s : ℝ) : ℝ :=
  (fwdMap W s z - (bp (shiftDrive W u) (s - u) : ℝ)).arg - (fwdMap W s z - (bm (shiftDrive W u) (s - u) : ℝ)).arg

theorem add_I_ne {w : ℂ} (h : w ∈ Hbar) : w + Complex.I ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.im h0
  have h2 : 0 ≤ w.im := h
  simp at h1; linarith

theorem one_le_add_I {w : ℂ} (h : w ∈ Hbar) : 1 ≤ ‖w + Complex.I‖ := by
  have h2 : 0 ≤ w.im := h
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith)]
  linarith

/-- The choice of the smallness in the barrier bound. -/
theorem small_of_barrier {x L R δ ε : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hR : 0 < R) (hδ : δ = R * Real.exp (-(L / ε + 1)))
    (h : x * Real.log (R / δ) ≤ L) : x ≤ ε := by
  have h1 : Real.log (R / δ) = L / ε + 1 := by
    rw [hδ, Real.exp_neg, div_mul_eq_div_div, div_self hR.ne', one_div, inv_inv, Real.log_exp]
  rw [h1] at h
  by_contra hn
  have h2 : ε < x := not_le.1 hn
  have h3 : 0 < L / ε + 1 := by positivity
  have h4 := mul_lt_mul_of_pos_right h2 h3
  have h5 : ε * (L / ε + 1) = L + ε := by field_simp
  linarith

theorem Run.hid_small (h : Run W η τ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ≥0 in tail τ, ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → hid W z u s ≤ ε := by
  have hzH : z ∈ QuantumZipper.H := (h.off 0 (by simpa using h.pos)).1
  have hD : ∀ s : ℝ≥0, ∀ w ∈ QuantumZipper.H \ fwdHull W s, w ∈ Hbar := fun s w hw => QuantumZipper.H_subset_Hbar hw.1
  -- the common last step
  have key : ∀ (u s : ℝ≥0), u ≤ s → (s : ℝ≥0∞) < τ → ∀ (B : ℂ → ℂ) (R L c : ℝ), 0 < R → 0 < c → c ≤ ‖B z‖ → 0 ≤ L →
      Real.pi * Real.log (R / c) ≤ L →
      DifferentiableOn ℂ B (QuantumZipper.H \ fwdHull W s) → (∀ w ∈ QuantumZipper.H \ fwdHull W s, B w ≠ 0) →
      (∀ w ∈ QuantumZipper.H \ fwdHull W s, ‖B w‖ ≤ R) → (∀ t ∈ Icc (u : ℝ) s, ContinuousAt B (η t)) →
      (∀ t ∈ Icc (u : ℝ) s, ‖B (η t)‖ ≤ R * Real.exp (-(L / ε + 1))) → hid W z u s ≤ ε := by
    intro u s hus hs B R L c hR hc hcB hL hRL h1 h2 h3 h4 h5
    have hzs := h.off s hs
    have hexp : Real.exp (-(L / ε + 1)) < 1 := by
      have : 0 ≤ L / ε := by positivity
      exact (Real.exp_lt_exp.2 (show -(L / ε + 1) < 0 by linarith)).trans_eq Real.exp_zero
    refine small_of_barrier hε hL hR rfl ((hid_le h.tr h.cont h.zero u.coe_nonneg (NNReal.coe_le_coe.2 hus)
      (by positivity) (mul_lt_of_lt_one_right hR hexp) h1 h2 h3 h4 h5
      (QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont s.coe_nonneg hzs)).trans (le_trans ?_ hRL))
    rw [QuantumZipper.RS.fwdMapInv_fwdMap h.cont h.zero s.coe_nonneg hzs]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) Real.pi_pos.le
    · exact div_pos hR (hc.trans_le hcB)
    · exact div_le_div_of_nonneg_left hR.le hc hcB
  rcases h.fin with ⟨rfl, hinf⟩ | ⟨T, rfl, hT⟩
  · set L := Real.pi * Real.log ‖z + Complex.I‖ with hL
    have hL0 : 0 ≤ L := mul_nonneg Real.pi_pos.le (Real.log_nonneg (one_le_add_I (QuantumZipper.H_subset_Hbar hzH)))
    have hn : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne (QuantumZipper.H_subset_Hbar hzH))
    obtain ⟨A, hA⟩ := eventually_atTop.1 (hinf.eventually_ge_atTop (Real.exp (L / ε + 1) + 1))
    filter_upwards [tail_ge (τ := ⊤) (t := A.toNNReal) ENNReal.coe_lt_top] with u hu s hus hs
    refine key u s hus hs (fun w => (w + Complex.I)⁻¹) 1 L ‖z + Complex.I‖⁻¹ one_pos (inv_pos.2 hn)
      (by rw [norm_inv]) hL0 (by rw [one_div, inv_inv]) ?_ ?_ ?_ ?_ ?_
    · exact (differentiableOn_id.add_const _).inv fun w hw => add_I_ne (hD s w hw)
    · exact fun w hw => inv_ne_zero (add_I_ne (hD s w hw))
    · intro w hw
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (one_le_add_I (hD s w hw))
    · intro t ht
      exact (continuousAt_id.add continuousAt_const).inv₀ (add_I_ne (h.mem_Hbar (u.coe_nonneg.trans ht.1)))
    · intro t ht
      have h1 := hA t (((Real.le_coe_toNNReal A).trans (NNReal.coe_le_coe.2 hu)).trans ht.1)
      have h2 : ‖η t‖ ≤ ‖η t + Complex.I‖ + 1 := by
        have := norm_sub_le (η t + Complex.I) Complex.I
        rwa [add_sub_cancel_right, Complex.norm_I] at this
      rw [one_mul, norm_inv, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
  · have hTr : 0 < (T : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 h.pos)
    have hcη := h.tr.2.1
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (hcη.mono fun _ h => h.1)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, T.coe_nonneg⟩)
    set d := ‖η T - z‖ with hd
    have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hT)
    have hn : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne (QuantumZipper.H_subset_Hbar hzH))
    set c := d / 2 / ‖z + Complex.I‖ with hc
    have hc0 : 0 < c := by positivity
    set R := M + 2 with hR
    have hR0 : 0 < R := by linarith
    set L := max 0 (Real.pi * Real.log (R / c)) with hL
    set δ := R * Real.exp (-(L / ε + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨ρ, hρ, hρη⟩ := Metric.continuousWithinAt_iff.1 (hcη T T.coe_nonneg) (min (δ / 2) (d / 2)) (by positivity)
    have hlt : (T - ρ / 2 : ℝ).toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
      exact max_lt (by linarith) hTr
    filter_upwards [tail_ge (ENNReal.coe_lt_coe.2 hlt), tail_lt (T : ℝ≥0∞)] with u hu huT s hus hs
    have hsT : (s : ℝ) < T := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hs)
    have hnear : ∀ t ∈ Icc (u : ℝ) s, dist (η t) (η T) < min (δ / 2) (d / 2) := fun t ht => by
      refine hρη (show (0 : ℝ) ≤ t from u.coe_nonneg.trans ht.1) ?_
      have h1 : (T - ρ / 2 : ℝ) ≤ u := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hu)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have huI : (u : ℝ) ∈ Icc (u : ℝ) s := ⟨le_rfl, NNReal.coe_le_coe.2 hus⟩
    refine key u s hus hs (fun w => (w - η u) / (w + Complex.I)) R L c hR0 hc0 ?_ (le_max_left _ _) (le_max_right _ _)
      ?_ ?_ ?_ ?_ ?_
    · rw [norm_div]
      refine div_le_div_of_nonneg_right ?_ hn.le
      have h1 := (hnear u huI).trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (η T) (η u) z
      rw [norm_sub_rev (η T) (η u), norm_sub_rev (η u) z] at h2
      linarith
    · exact (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) fun w hw => add_I_ne (hD s w hw)
    · intro w hw
      refine div_ne_zero (sub_ne_zero.2 fun e => hw.2 ?_) (add_I_ne (hD s w hw))
      rw [h.tr.2.2 s s.coe_nonneg, e]
      exact ⟨e ▸ hw.1, Or.inl (subset_closure ⟨u, ⟨u.coe_nonneg, huI.2⟩, rfl⟩)⟩
    · intro w hw
      have h1 := one_le_add_I (hD s w hw)
      rw [norm_div, div_le_iff₀ (by linarith)]
      have h2 := hM u ⟨u.coe_nonneg, huI.2.trans hsT.le⟩
      have h3 : ‖w - η u‖ ≤ ‖w + Complex.I‖ + (1 + M) := by
        have := norm_sub_le (w + Complex.I) (Complex.I + η u)
        rw [show w + Complex.I - (Complex.I + η u) = w - η u by ring] at this
        have h4 := norm_add_le Complex.I (η u)
        rw [Complex.norm_I] at h4
        linarith
      nlinarith
    · intro t ht
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne (h.mem_Hbar (u.coe_nonneg.trans ht.1)))
    · intro t ht
      have h1 := one_le_add_I (h.mem_Hbar (u.coe_nonneg.trans ht.1))
      rw [norm_div]
      refine (div_le_self (norm_nonneg _) h1).trans ?_
      have h2 := (hnear t ht).trans_le (min_le_left _ _)
      have h3 := (hnear u huI).trans_le (min_le_left _ _)
      rw [← dist_eq_norm]
      have := dist_triangle_right (η t) (η u) (η T)
      linarith

end IGBlueprint.Lib.N11_1Rep
