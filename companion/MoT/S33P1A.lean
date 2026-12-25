import MoT.S03A4E
import MoT.S35S4BB

/-!
# 33.P1, part A: the length in the charts `z ↦ a z + b`, with existence and end bands only

For these charts the approximants are carried along exactly, so the uniform test estimate of 3.A4 is not needed. What remains of the good
event, `S03A1B.EdgeEvent` (the limit exists, the end bands vanish), is a Borel set of fields (`S33P1AM`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A4 MoT.S03A1B For MoT.S35S4B

variable {γ : ℝ}

theorem flat_half {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem aff_deriv (a b : ℝ) (z : ℂ) : deriv (affChart a b) z = a := by
  have h : HasDerivAt (affChart a b) (a * 1) z := ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  simpa using h.deriv

/-- The test at `x` in the new chart is the test at `a x + b`, at the scale `s - log a`. -/
theorem aff_test {a : ℝ} (b : ℝ) (ha : 0 < a) (h : HField) (s x : ℝ) :
    chg γ hWin (affChart a b) h (asTest hWin (atScale edgeBump x s)) =
      h (asTest hWin (atScale edgeBump ((a * x + b : ℝ) : ℂ) (s - Real.log a))) + Q γ * Real.log a := by
  have hC := (confOnto_aff b ha).conf
  obtain ⟨P, h1, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hC.diff hC.inj hC.maps (hC.corr_cont γ)
  have hcoe : ∀ s t : ℝ, ∀ y, (asTest hWin (atScale edgeBump (t : ℂ) s)) y = atScale edgeBump (t : ℂ) s y := S10.edT_coe
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  unfold chg
  rw [h2]
  congr 1
  · congr 1
    ext w
    rw [hcoe]
    by_cases hw : w ∈ points hWin
    · obtain ⟨z, hz, rfl⟩ := (confOnto_aff b ha).2.surjOn hw
      have h5 := h4 (asTest hWin (atScale edgeBump x s)) z hz
      rw [hcoe, aff_deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h5
      have e1 : Real.exp (s - Real.log a) = Real.exp s / a := by rw [Real.exp_sub, Real.exp_log ha]
      have e2 : ((Real.exp (s - Real.log a) : ℝ) : ℂ) * (affChart a b z - ((a * x + b : ℝ) : ℂ)) = (Real.exp s : ℂ) * (z - x) := by
        rw [e1]; unfold affChart; push_cast; field_simp; ring
      have e3 : atScale edgeBump ((a * x + b : ℝ) : ℂ) (s - Real.log a) (affChart a b z) * a ^ 2 = atScale edgeBump x s z := by
        unfold atScale
        rw [e2, e1]
        field_simp
      have : (0 : ℝ) < a ^ 2 := by positivity
      exact mul_right_cancel₀ this.ne' (h5.trans e3.symm)
    · have z1 : ∀ φ : Test hWin, φ w = 0 := fun φ => image_eq_zero_of_notMem_tsupport fun hs => hw (φ.tsupport_subset hs)
      rw [z1, ← hcoe, z1]
  · have e : (fun z => corr γ (affChart a b) z * (asTest hWin (atScale edgeBump x s)) z) =
        fun z => (Q γ * Real.log a) * atScale edgeBump x s z := by
      funext z
      rw [hcoe, corr, aff_deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    rw [e, integral_const_mul]
    have hint : ∫ z, atScale edgeBump (x : ℂ) s z = 1 := by
      have := S03A1A.integral_atScale edgeBump x s fun _ => 1
      simpa [S10.edgeBump_integral] using this
    rw [hint, mul_one]

/-- The density of the length in the new chart, exactly. -/
theorem aff_dens (hγ : γ ∈ Ioo 0 2) {a : ℝ} (b : ℝ) (ha : 0 < a) (h : HField) (s x : ℝ) :
    edgeDens γ (chg γ hWin (affChart a b) h) s x = a * edgeDens γ h (s - Real.log a) (a * x + b) := by
  rw [edgeDens_half, edgeDens_half]
  unfold lenDens
  rw [aff_test b ha]
  have h0 := hγ.1.ne'
  have hq : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
    unfold Q QuantumZipper.Qc; field_simp; ring
  have e : a = Real.exp (Real.log a) := (Real.exp_log ha).symm
  conv_rhs => rw [e, Real.log_exp]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [← e]
  linear_combination Real.log a * hq

/-- **The length in the chart `z ↦ a z + b`**, from existence and the end bands alone. -/
theorem aff_event (hγ : γ ∈ Ioo 0 2) {J : Set ℝ} (hJ : IsOpen J) {h : HField} (H : EdgeEvent γ J h) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    EdgeEvent γ ((fun x => a * x + b) ⁻¹' J) (chg γ hWin (affChart a b) h) ∧
      edgeLen γ ((fun x => a * x + b) ⁻¹' J) (chg γ hWin (affChart a b) h) = (edgeLen γ J h).map fun x => (x - b) / a := by
  set τ : ℝ → ℝ := fun x => a * x + b with hτ
  set I := τ ⁻¹' J with hI
  have hc0 : Continuous τ := by fun_prop
  have hIo : IsOpen I := hJ.preimage hc0
  have hinj : Function.Injective τ := fun x y h => by
    have : a * x = a * y := add_right_cancel h
    exact mul_left_cancel₀ ha.ne' this
  have hd : ∀ x, HasDerivAt τ a x := fun x => by
    have h := ((hasDerivAt_id x).const_mul a).add_const b
    rw [mul_one] at h
    exact h
  have hinv : ∀ y, τ ((y - b) / a) = y := fun y => by simp only [hτ]; field_simp; ring
  have hc : Chart volume I J τ (fun _ => ENNReal.ofReal a) (fun _ => Real.log a) :=
    { openV := hIo
      maps := fun x hx => hx
      cont := hc0.continuousOn
      inj := hinj.injOn
      opn := fun B _ hB => by
        have : τ '' B = (fun y => (y - b) / a) ⁻¹' B := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            have : (τ x - b) / a = x := by simp only [hτ]; field_simp; ring
            simpa [this] using hx
          · intro hy; exact ⟨_, hy, hinv y⟩
        rw [this]; exact hB.preimage (by fun_prop)
      contL := continuousOn_const
      jac := fun B _ hB F _ => by
        rw [lintegral_image_eq_lintegral_abs_deriv_mul hB (fun x _ => (hd x).hasDerivWithinAt) hinj.injOn, abs_of_pos ha] }
  have hF := edgeS_fits γ (flat_half hJ)
  have hF' := edgeS_fits γ (flat_half hIo)
  have hC : Cmp I τ (fun _ => ENNReal.ofReal a) (fun _ => Real.log a) (den' (edgeS γ) h) (den' (edgeS γ) (chg γ hWin (affChart a b) h)) := by
    intro K _ _ δ _
    refine Eventually.of_forall fun s x _ => ?_
    have e : den' (edgeS γ) (chg γ hWin (affChart a b) h) s x = ENNReal.ofReal a * den' (edgeS γ) h (s - Real.log a) (τ x) := by
      unfold den'
      rw [edgeS_D, edgeS_D, aff_dens hγ b ha, ENNReal.ofReal_mul ha.le]
    have h1 : ∀ y : ℝ≥0∞, y ≤ (1 + δ) * y := fun y => by
      calc y = 1 * y := (one_mul y).symm
        _ ≤ _ := by gcongr; exact le_self_add
    rw [e]
    exact ⟨h1 _, h1 _⟩
  have hB := bd_iff.1 ((edge_bd γ h J).2 H.bands)
  obtain ⟨ν, hν, hνB⟩ := limit_chart hc (meas_den' h) (meas_den' _) hC hB ((edge_rep γ h J).locFin hF) (hasAvg hF (edge_rep γ h J))
    (hasAvg hF' (edge_rep γ (chg γ hWin (affChart a b) h) I)) H.lim
  have e : edgeLen γ I (chg γ hWin (affChart a b) h) = ν := (edgeLen_spec hν).unique hIo hν
  refine ⟨⟨edgeLen_spec hν, (edge_bd γ _ I).1 (bd_iff.2 (bands_chart hc (meas_den' h) (meas_den' _) hC hB))⟩, ?_⟩
  rw [e]
  have hm : Measurable fun x : ℝ => (x - b) / a := by fun_prop
  have hinv' : ∀ x, (τ x - b) / a = x := fun x => by simp only [hτ]; field_simp; ring
  ext B hBm
  rw [Measure.map_apply hm hBm, ← measure_inter_add_sdiff B hIo.measurableSet,
    ← measure_inter_add_sdiff ((fun x => (x - b) / a) ⁻¹' B) hJ.measurableSet]
  congr 1
  · rw [hνB _ inter_subset_right (hBm.inter hIo.measurableSet)]
    congr 1
    ext y; constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨by simpa [hinv'] using hx, hx'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨h1, by show τ _ ∈ J; rw [hinv]; exact h2⟩, hinv y⟩
  · rw [measure_mono_null (fun x hx => hx.2) hν.1, measure_mono_null (fun x hx => hx.2) H.lim.1]

end MoT.S33P1
