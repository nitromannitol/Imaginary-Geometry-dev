import IGBlueprint.Lib.N2_6Psi

/-!
# Node 2.6: from a moment bound at the exit time to `ClockBound`

The clock `log (G_t/G_0)` is nondecreasing (the right force process increases, the companion
decreases), so the clock event at level `M` forces the clock at the exit time
`σ = inf {s ≤ T : ratio ≤ ε} ∧ T` to be at least `M` (`clock_le_exit`). Markov's inequality then
reduces `ClockBound` to a first moment bound of the clock at `σ`, uniform in `ε` and `T`
(`clockBound_of_exit_moment`). That moment bound is what optional stopping for the function `Ψ`
of `N2_6Psi` gives.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

/-- The exit time: the first time by `T` at which the ratio is at most `ε`, else `T`. -/
def exitTime (W VP VM : ℝ≥0 → ℝ) (ε : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  sInf ({s | s ≤ T ∧ ratio W VP VM s ≤ ε} ∪ {T})

theorem exitTime_le (W VP VM : ℝ≥0 → ℝ) (ε : ℝ) (T : ℝ≥0) : exitTime W VP VM ε T ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ rfl)

/-- A time by `T` before which the ratio stays above `ε` is at most the exit time. -/
theorem le_exitTime {W VP VM : ℝ≥0 → ℝ} {ε : ℝ} {T t : ℝ≥0} (htT : t ≤ T)
    (hr : ∀ s ≤ t, ε < ratio W VP VM s) : t ≤ exitTime W VP VM ε T := by
  unfold exitTime
  refine le_csInf ⟨T, Set.mem_union_right _ rfl⟩ ?_
  intro s hs
  rcases hs with hs | hs
  · by_contra h
    push_neg at h
    exact absurd hs.2 (not_le.2 (hr s h.le))
  · rw [Set.mem_singleton_iff] at hs
    rw [hs]
    exact htT

/-- The clock is nondecreasing. -/
theorem clock_mono {VP VM : ℝ≥0 → ℝ} (hP : Monotone VP) (hM : Antitone VM) (h0 : VM 0 ≤ VP 0) :
    Monotone (clock VP VM) := by
  intro s t hst
  unfold clock
  rcases h0.lt_or_eq with h | h
  · have hG : 0 < VP 0 - VM 0 := sub_pos.2 h
    have h0s : (0 : ℝ≥0) ≤ s := zero_le
    have hs : VP 0 - VM 0 ≤ VP s - VM s := by
      linarith [hP h0s, hM h0s]
    have hst' : VP s - VM s ≤ VP t - VM t := by linarith [hP hst, hM hst]
    exact Real.log_le_log (div_pos (by linarith) hG) (div_le_div_of_nonneg_right hst' hG.le)
  · rw [h, sub_self, div_zero, div_zero]

/-- **The clock event forces the clock at the exit time.** -/
theorem clock_le_exit {W VP VM : ℝ≥0 → ℝ} {ε M : ℝ} {T : ℝ≥0} (hP : Monotone VP)
    (hM : Antitone VM) (h0 : VM 0 ≤ VP 0) (hev : clockEvent W VP VM ε T M) :
    M ≤ clock VP VM (exitTime W VP VM ε T) := by
  obtain ⟨t, htT, hr, hc⟩ := hev
  exact hc.trans (clock_mono hP hM h0 (le_exitTime htT hr))

/-- **A right force process is nondecreasing** on an infinite lifetime (its equation has
integrand `2/(V - W) ≥ 0`), and right of the driver. -/
theorem right_of_path {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (j : Fin w.right.length) :
    Monotone (a.V .right j) ∧ ∀ t, a.W t ≤ a.V .right j t := by
  obtain ⟨-, -, -, -, -, -, -, -, hRle, -, -, hintR, -, -, hvReq, -⟩ := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hle : ∀ t, a.W t ≤ a.V .right j t := fun t => hRle t (hlt t) j
  refine ⟨fun s t hst => ?_, hle⟩
  set g : ℝ → ℝ := fun u => 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) with hg
  have hgi : ∀ t : ℝ≥0, IntervalIntegrable g volume 0 t := by
    intro t
    have h1 := (hintR t (hlt t) j).const_mul (-2)
    have hfun : g = fun u => -2 * (a.W u.toNNReal - a.V .right j u.toNNReal)⁻¹ := by
      funext u
      simp only [hg]
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hsub := intervalIntegral.integral_interval_sub_left (hgi t) (hgi s)
  have hpos : 0 ≤ ∫ u in (s : ℝ)..t, g u :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) (fun u _ => by
      simp only [hg]
      exact div_nonneg zero_le_two (sub_nonneg.2 (hle _)))
  have e1 : a.V .right j s = w.xR j + ∫ u in (0 : ℝ)..s, g u := hvReq s (hlt s) j
  have e2 : a.V .right j t = w.xR j + ∫ u in (0 : ℝ)..t, g u := hvReq t (hlt t) j
  linarith

/-- The right force process facts almost surely on a run. -/
theorem ae_right {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (j : Fin w.right.length) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ →
      Monotone ((X ω).V .right j) ∧ ∀ t, (X ω).W t ≤ (X ω).V .right j t := by
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨-, hevo⟩ := hEv
  filter_upwards [hevo.2.2.2.2] with ω hp hl
  exact right_of_path (a := (X ω).toDrive) hp hl j

/-- **Markov's inequality** in the form used. -/
theorem tail_of_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f μ) {C M : ℝ} (hM : 0 < M)
    (hmom : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal C) :
    μ {ω | M ≤ f ω} ≤ ENNReal.ofReal (C / M) := by
  have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  calc μ {ω | M ≤ f ω} ≤ μ {ω | ENNReal.ofReal M ≤ ENNReal.ofReal (f ω)} :=
        measure_mono fun ω h => ENNReal.ofReal_le_ofReal h
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) / ENNReal.ofReal M :=
        meas_ge_le_lintegral_div hf.ennreal_ofReal hM0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal M := ENNReal.div_le_div_right hmom _
    _ = ENNReal.ofReal (C / M) := (ENNReal.ofReal_div_of_pos hM).symm

/-- The clock at the exit time on an infinite lifetime, `0` otherwise. -/
def exitClock {Ω : Type} (X : Ω → Stage) (i j : ℕ) (ε : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  Set.indicator {ω | (X ω).life = ⊤}
    (fun ω => clock ((X ω).V .right i) ((X ω).V .left j)
      (exitTime (X ω).W ((X ω).V .right i) ((X ω).V .left j) ε T)) ω

/-- **`ClockBound` from the first moment at the exit time.** -/
theorem clockBound_of_exit_moment {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (i : Fin w.right.length) (j : Fin w.left.length) (C : ℝ)
    (hmeas : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, AEMeasurable (exitClock X i j ε T) e.law)
    (hmom : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (exitClock X i j ε T ω) ∂e.law ≤ ENNReal.ofReal C) :
    ClockBound e.law X i := by
  refine clockBound_of_markov hR i j C fun ε hε T M hM => ?_
  refine (measure_mono_ae ?_).trans (tail_of_moment (hmeas ε hε T) hM (hmom ε hε T))
  filter_upwards [ae_companion hR j, ae_right hR i] with ω h1 h2
  intro hmem
  obtain ⟨hl, hev⟩ := hmem
  obtain ⟨-, hanti, hle⟩ := h1 hl
  obtain ⟨hmono, hge⟩ := h2 hl
  have h0 : (X ω).V .left j 0 ≤ (X ω).V .right i 0 := (hle 0).trans (hge 0)
  show M ≤ exitClock X i j ε T ω
  unfold exitClock
  rw [Set.indicator_of_mem (show ω ∈ {ω | (X ω).life = ⊤} from hl)]
  exact clock_le_exit hmono hanti h0 hev

end IGBlueprint.Lib.N2_6
