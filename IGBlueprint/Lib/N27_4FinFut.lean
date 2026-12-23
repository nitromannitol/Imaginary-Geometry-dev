import IGBlueprint.Lib.N27_4FinTime
import IGBlueprint.Lib.N27_4FinLand
import IGBlueprint.Lib.N4_6PathTip

/-!
# Node 27.4: the future at a landing

`landing_futures`: at every landing the lifted future is the path of a stage whose trace the zipper
carries to the future of the strand. `path_exit`: a rescaled path up to its first exit from the
unit disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open QuantumZipper (Hbar)

/-- `b` is the future of `a` after the time `t`. -/
structure Later (a : Stage) (t : ℝ≥0) (b : Stage) : Prop where
  gen : b.generated
  drv : Continuous b.W
  zero : b.W 0 = 0
  life : b.life = a.life - t
  shift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t + u) - a.W t
  path : b.path = a.liftedFuture t

theorem landing_futures {k m : ℝ} (hk : 0 < k) (hm : -2 < m) (s : Side) :
    ∀ᵐ p ∂coupled k (Word.one s 0 m), ∀ t : ℝ≥0, p.1.landingEnd (Word.one s 0 m) s m t →
      ∃ b : Stage, Later p.1 t b := by
  have h := N4_6BoundaryFamily.ae_boundary_receiving_family (ι := Empty) (s := s) (v := m) hk
    (N4_6.ready_one s hm).1 (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim)
  filter_upwards [h] with p hp t ht
  obtain ⟨K, b, -, -, h1, h2, h3, h4, h5, h6, -⟩ := hp t ht
  exact ⟨b, h1, h2, h3, h4, h5, h6⟩

/-- The zipper carries the trace of the future to the later trace. -/
theorem Later.tip {a b : Stage} {t : ℝ≥0} (h : Later a t b) {w : Word} (ha : N42_1Fin.Reg w a)
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (s : ℝ≥0) : zipMap a t (b.η s) = a.η (t + s) := by
  have h1 := N4_6PathTip.tip_eq_all ha.gen h.gen ha.fr.1 h.drv ha.zero h.zero ht0 ht h.life h.shift s
  unfold zipMap
  rw [h1]; rfl

variable {b : Stage}

theorem gen_far (hb : b.generated) (hl : b.life = ⊤) : Tendsto (fun s => ‖b.η s‖) atTop atTop :=
  norm_of_pole (hb.2.2.2 hl)

/-- **A path up to its first exit.** -/
theorem path_exit (hb : b.generated) {c : ℝ} (hc : 0 < c) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : ‖b.η s‖ = c) (hl : ∀ r < s, ‖b.η r‖ < c) :
    (b.path.map (dilation c⁻¹)).through (outerCircle 1) =
      Curve.ofFun fun u => pt (((c⁻¹ : ℝ) : ℂ) * b.η ((s : ℝ) * u).toNNReal) := by
  have hci : (0 : ℝ) < c⁻¹ := inv_pos.2 hc
  have hs0' : (0 : ℝ) < s := hs0
  have hη : Continuous b.η := N2_5.continuous_eta_of_generated hb
  have hD : Continuous (dilation c⁻¹) := N1_1.continuous_dilation' hci.ne'
  have hG := N4_3Start.fromTime_continuousOn hb
  let q : RawCurve := N1_1.rawOf hG
  let p : RawCurve := ⟨fun u => dilation c⁻¹ (q u), hD.comp q.continuous⟩
  have hpq : ∀ u : unitInterval, (u : ℝ) < 1 →
      p u = pt (((c⁻¹ : ℝ) : ℂ) * b.η ((u : ℝ) / (1 - u)).toNNReal) := by
    intro u hu
    show dilation c⁻¹ (b.fromTime u) = _
    unfold Stage.fromTime
    rw [ite_eq_left hu]
    rfl
  have hmap : b.path.map (dilation c⁻¹) = Curve.ofRaw p := by
    rw [show b.path = Curve.ofRaw q from N1_1.ofFun_eq_rawOf hG,
      N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hD.continuousOn]
    rfl
  have h1s : (0 : ℝ) < 1 + s := by positivity
  let σ : unitInterval := ⟨s / (1 + s), by positivity, by rw [div_le_one h1s]; linarith⟩
  have hσ1 : (σ : ℝ) < 1 := by show (s : ℝ) / (1 + s) < 1; rw [div_lt_one h1s]; linarith
  have hσs : (σ : ℝ) / (1 - σ) = s := by
    show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
    field_simp; ring
  have hnorm : ∀ z : ℂ, ‖((c⁻¹ : ℝ) : ℂ) * z‖ = c⁻¹ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hci]
  have hmem : ∀ z : ℂ, pt z ∈ outerCircle 1 ↔ 1 ≤ ‖z‖ := by
    intro z
    unfold outerCircle
    have h1 : pt z ∈ pt '' Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 :=
      ⟨fun ⟨w, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩
    rw [mem_compl_iff, h1, mem_ball_zero_iff, not_lt]
  have hpσ : p σ = pt (((c⁻¹ : ℝ) : ℂ) * b.η s) := by rw [hpq σ hσ1, hσs, Real.toNNReal_coe]
  have hη0 : b.η 0 = 0 := hb.1.1
  have hp0 : p 0 = pt 0 := by
    rw [hpq 0 (by simp)]
    simp [hη0]
  have hin : p σ ∈ outerCircle 1 := by
    rw [hpσ, hmem, hnorm, hs, inv_mul_cancel₀ hc.ne']
  have hmin : ∀ u, p u ∈ outerCircle 1 → σ ≤ u := by
    intro u hu
    by_contra hcon
    have h1 : (u : ℝ) < σ := not_le.1 hcon
    have h2 : (u : ℝ) < 1 := h1.trans hσ1
    rw [hpq u h2, hmem, hnorm] at hu
    have h3 : ((u : ℝ) / (1 - u)).toNNReal < s := by
      rw [Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 (by linarith)), ← hσs,
        div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h4 := hl _ h3
    have h5 : c⁻¹ * ‖b.η ((u : ℝ) / (1 - u)).toNNReal‖ < 1 := by
      rw [inv_mul_lt_iff₀ hc, mul_one]; exact h4
    linarith
  have hL : 0 < Curve.clock p 1 := by
    refine N6_3.clock_pos_of_ne (u := σ) fun h => ?_
    rw [hp0] at h
    rw [h, hmem, norm_zero] at hin
    linarith
  rw [hmap, N6_3.through_ofRaw hL hin hmin]
  have hcont : ContinuousOn (fun u : ℝ => ((c⁻¹ : ℝ) : ℂ) * b.η ((s : ℝ) * u).toNNReal) (Icc 0 1) :=
    (continuous_const.mul (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id)))).continuousOn
  let ψ : ℝ → ℝ := fun u => (σ * u) / (1 - σ * u) / s
  have hσ0 : (0 : ℝ) < σ := by show (0 : ℝ) < s / (1 + s); positivity
  have hden : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - σ * u := fun u hu => by nlinarith [hu.1, hu.2]
  rw [← ofFun_reparam (f := fun u => ((c⁻¹ : ℝ) : ℂ) * b.η ((σ * u) / (1 - σ * u) : ℝ).toNNReal)
    (ψ := ψ) hcont ?_ ?_ ?_]
  · refine (N1_2.ofFun_eq_ofRaw fun u => ?_).symm
    rw [N6_3.cutR_apply, hpq _ (lt_of_le_of_lt (N6_3.tmul_le σ u) hσ1)]
    rfl
  · intro u hu v hv huv
    refine div_le_div_of_nonneg_right ?_ hs0'.le
    rw [div_le_div_iff₀ (hden u hu) (hden v hv)]
    nlinarith [mul_le_mul_of_nonneg_left huv hσ0.le]
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨div_nonneg (div_nonneg (mul_nonneg hσ0.le hu.1) (hden u hu).le) hs0'.le, ?_⟩
      show _ / (s : ℝ) ≤ 1
      rw [div_le_one hs0', ← hσs, div_le_div_iff₀ (hden u hu) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hu.2 hσ0.le]
    · have h1 : (0 : ℝ) < 1 + s * x := by nlinarith [hx.1]
      refine ⟨s * x / (1 + s * x) / σ, ⟨div_nonneg (div_nonneg (mul_nonneg hs0'.le hx.1) h1.le) hσ0.le, ?_⟩, ?_⟩
      · rw [div_le_one hσ0]
        show s * x / (1 + s * x) ≤ (s : ℝ) / (1 + s)
        rw [div_le_div_iff₀ h1 h1s]
        nlinarith [mul_le_mul_of_nonneg_left hx.2 hs0'.le]
      · show (σ : ℝ) * (s * x / (1 + s * x) / σ) / (1 - σ * (s * x / (1 + s * x) / σ)) / s = x
        rw [mul_div_cancel₀ _ hσ0.ne']
        field_simp
        ring
  · intro u hu
    show ((c⁻¹ : ℝ) : ℂ) * _ = ((c⁻¹ : ℝ) : ℂ) * b.η ((s : ℝ) * ((σ * u) / (1 - σ * u) / s)).toNNReal
    rw [mul_div_cancel₀ _ hs0'.ne']

end IGBlueprint.Lib.N27_4Fin
