import IGBlueprint.Lib.ExtZhanFlow
import IGBlueprint.Lib.BesselRec
import QuantumZipper.Proofs.RS.RealAlive

/-! # The one force point process from the force point at `0⁺`, pathwise -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (IsForwardSol fwdMap drive)
open QuantumZipper.RS (ae_real_alive)
open InteractingSLE.Bessel
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- A Bessel path started at a positive level whose Loewner flow is alive stays positive. -/
theorem bes_pos {y : ℝ} {b Y : ℝ≥0 → ℝ} (hc : 0 < c) (hy : 0 < y) (h : IsBesselPath c y b Y)
    (hb0 : b 0 = 0) (hal : Alive (fun r => √(2 / c) * -(b r.toNNReal))) (t : ℝ≥0) : 0 < Y t := by
  set σ := √(2 / c) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (div_pos two_pos hc)
  set W := fun r : ℝ => σ * -(b r.toNNReal) with hW
  by_contra hcon
  have hz : Y t = 0 := le_antisymm (not_lt.1 hcon) (h.2.1 t)
  let S : Set ℝ := {r ∈ Icc (0 : ℝ) t | Y r.toNNReal = 0}
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_eq h.continuous_real continuous_const)) fun _ hr => hr.1
  have hSn : S.Nonempty := ⟨t, ⟨t.coe_nonneg, le_rfl⟩, by simpa using hz⟩
  obtain ⟨τ, ⟨⟨hτ0, -⟩, hτz⟩, hmin⟩ := hSc.exists_isLeast hSn
  have hY0 : Y 0 = y := by have := h.2.2.2.2 0; simpa [hb0] using this
  have hτ : 0 < τ := lt_of_le_of_ne hτ0 fun h0 => by rw [← h0] at hτz; simp [hY0] at hτz; exact hy.ne' hτz
  have hpos : ∀ r ∈ Ico 0 τ, 0 < Y r.toNNReal := fun r hr => by
    refine lt_of_le_of_ne (h.2.1 _) fun h0 => ?_
    exact absurd (hmin (show r ∈ S from ⟨⟨hr.1, hr.2.le.trans (hmin (show (t : ℝ) ∈ S from
      ⟨⟨t.coe_nonneg, le_rfl⟩, by simpa using hz⟩))⟩, h0.symm⟩)) (not_le.2 hr.2)
  have hyσ : 0 < σ * y := mul_pos hσ0 hy
  have heq : ∀ r ∈ Ico 0 τ, σ * Y r.toNNReal = X W (σ * y) r := fun r hr => by
    have hs := BesselRec.isForwardSol_of_bessel hc h (n := r) fun q hq => hpos q ⟨hq.1, hq.2.trans_lt hr.2⟩
    have := InteractingSLE.fwdMap_eq_of_isForwardSol hal.cont hs ⟨hr.1, le_rfl⟩
    rw [X, this]; exact (Complex.ofReal_re _).symm
  have hcl : ∀ r ∈ closure (Ico 0 τ), σ * Y r.toNNReal = X W (σ * y) r := by
    have c1 : ContinuousOn (fun r : ℝ => σ * Y r.toNNReal) (closure (Ico 0 τ)) :=
      (continuous_const.mul h.continuous_real).continuousOn
    have c2 : ContinuousOn (X W (σ * y)) (closure (Ico 0 τ)) := by
      rw [closure_Ico hτ.ne]; exact (hal.contOn hyσ).mono Icc_subset_Ici_self
    exact fun r hr => (show EqOn _ _ _ from heq).of_subset_closure c1 c2 subset_closure subset_rfl hr
  have h1 := hcl τ (by rw [closure_Ico hτ.ne]; exact ⟨hτ0, le_rfl⟩)
  rw [hτz, mul_zero] at h1
  exact (hal.X_pos hyσ hτ0).ne h1

/-- **The Bessel process of dimension at least two from `0` is positive at positive times.** -/
theorem ae_bessel_pos (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 1 / 2 ≤ c) :
    ∀ᵐ ω ∂P, IsBesselPath c 0 (fun t => B t ω) (fun t => besselProc c 0 B t ω) ∧
      ∀ t : ℝ≥0, 0 < t → 0 < besselProc c 0 B t ω := by
  have hP := hB.isGaussianProcess.isProbabilityMeasure
  have hc0 : 0 < c := by linarith
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ, Alive (fun r => √(2 / c) *
      -((fun u => B ((q : ℝ).toNNReal + u) ω - B (q : ℝ).toNNReal ω) r.toNNReal)) := by
    refine ae_all_iff.2 fun q => ?_
    set s0 := (q : ℝ).toNNReal
    have hs : IsPreBrownianReal (fun t ω => -(B (s0 + t) ω - B s0 ω)) P := (hB.shift s0).neg
    have hsc : ∀ ω, Continuous fun t => -(B (s0 + t) ω - B s0 ω) := fun ω =>
      (((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg
    filter_upwards [ae_real_alive ⟨hs, ae_of_all _ hsc⟩ (div_pos two_pos hc0)
      (by rw [div_le_iff₀ hc0]; linarith)] with ω hω
    refine ⟨continuous_const.mul ((hsc ω).comp continuous_real_toNNReal), by simp,
      fun x hx T hT => hω x hx.ne' T hT⟩
  filter_upwards [h1, ae_isBesselPath hB hBc hBm hc0 le_rfl] with ω hω hbes
  refine ⟨hbes, fun t ht => ?_⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hae := hbes.ae_pos
  obtain ⟨s, hs, hsp⟩ : ∃ s ∈ Ioo (0 : ℝ) t, 0 < besselProc c 0 B s.toNNReal ω := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo (0 : ℝ) t ⊆ {s | ¬ (0 ≤ s → 0 < besselProc c 0 B s.toNNReal ω)} :=
      fun s hs h => (hcon s hs).not_gt (h hs.1.le)
    have := measure_mono_null hsub (ae_iff.1 hae)
    simp only [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
    exact ht'.not_ge this
  have ho : IsOpen (Ioo (0 : ℝ) t ∩ {s : ℝ | 0 < besselProc c 0 B s.toNNReal ω}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hbes.continuous_real)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨s, hs, hsp⟩
  have hqt : (q : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hq.1.2.le
  have := bes_pos hc0 hq.2 (BesselRec.IsBesselPath.shift hbes (q : ℝ).toNNReal) (by simp) (hω q)
    (t - (q : ℝ).toNNReal)
  simpa [add_tsub_cancel_of_le hqt] using this

/-- Pathwise description of the limit process: `U` is the gap to the force point, `W` the driver. -/
structure LimP (c : ℝ) (β U W : ℝ → ℝ) : Prop where
  contU : Continuous U
  contW : Continuous W
  U0 : U 0 = 0
  W0 : W 0 = 0
  pos : ∀ t, 0 < t → 0 < U t
  int : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 1 / U s) volume 0 t
  eqU : ∀ t, 0 ≤ t → U t = -β t + c * ∫ s in (0 : ℝ)..t, 1 / U s
  eqW : ∀ t, 0 ≤ t → W t = 2 * (∫ s in (0 : ℝ)..t, 1 / U s) - U t

variable {β U W : ℝ → ℝ}

theorem LimP.nonneg (h : LimP c β U W) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ U t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.U0.ge
  · exact (h.pos t ht).le

/-- Every positive point survives and stays to the right of the force point. -/
theorem LimP.sol (h : LimP c β U W) {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    ∃ u : ℝ → ℝ, IsForwardSol W (x : ℂ) T (fun t => (u t : ℂ)) ∧ ∀ t ∈ Icc 0 T, U t ≤ u t := by
  obtain ⟨δ, hδ, hδT, hWδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∀ t ∈ Icc 0 δ, W t ≤ x / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), W t < x / 2 :=
      h.contW.continuousAt.eventually_lt_const (by rw [h.W0]; linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ε / 2) T, lt_min (by linarith) hT, min_le_right _ _, fun t ht => (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left (ε / 2) T)]
  obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc (a := δ) (b := T)).exists_isMinOn (nonempty_Icc.2 hδT)
    h.contU.continuousOn
  have hm := h.pos s0 (hδ.trans_le hs0.1)
  set ε := min (x / 2) (U s0) with hεd
  have hε : 0 < ε := lt_min (by linarith) hm
  have hw : Continuous fun t => -W t := h.contW.neg
  set u := regSol 2 ε x (fun t => -W t) with hu
  have hueq : ∀ t, 0 ≤ t → u t = x - W t + ∫ s in (0 : ℝ)..t, regDrift 2 ε (u s) := fun t ht => by
    rw [hu, regSol_eq hw zero_le_two hε x ht]; ring
  have hdr0 : ∀ y, 0 ≤ regDrift 2 ε y := regDrift_nonneg zero_le_two hε
  have huc : ContinuousOn u (Icc 0 T) := (continuousOn_regUnc hw zero_le_two hε hT.le x).add hw.continuousOn
  have hdc : ContinuousOn (fun s => regDrift 2 ε (u s)) (Icc 0 T) :=
    continuousOn_const.div (huc.sup continuousOn_const) fun s _ => (hε.trans_le (le_max_right _ _)).ne'
  have hdi : IntervalIntegrable (fun s => regDrift 2 ε (u s)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT.le])
  have hu2 : ∀ t ∈ Icc 0 δ, ε ≤ u t := fun t ht => by
    rw [hueq t ht.1]
    have := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ => hdr0 (u s)
    linarith [hWδ t ht, min_le_left (x / 2) (U s0)]
  have hUi : IntervalIntegrable (fun s => 2 / U s) volume 0 T := by
    simpa [div_eq_mul_inv] using (h.int T hT.le).const_mul 2
  have hle : ∀ t ∈ Icc 0 T, U t ≤ u t := by
    refine le_of_sub_eq_integral h.contU.continuousOn huc hUi hdi ?_ (fun t ht => ?_)
      (ae_of_all _ fun s hs hlt => ?_)
    · rw [h.U0]; exact hε.le.trans (hu2 0 ⟨le_rfl, hδ.le⟩)
    · have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2
      rw [intervalIntegral.integral_sub (hUi.mono_set hsub) (hdi.mono_set hsub), hueq t ht.1,
        hueq 0 le_rfl, h.U0, h.W0]
      have e : (∫ s in (0 : ℝ)..t, 2 / U s) = 2 * ∫ s in (0 : ℝ)..t, 1 / U s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [e]; simp only [intervalIntegral.integral_same]
      linarith [h.eqW t ht.1]
    · have hεU : ε ≤ U s := by
        rcases le_total s δ with h1 | h1
        · exact (hu2 s ⟨hs.1, h1⟩).trans hlt.le
        · exact (min_le_right _ _).trans (hmin ⟨h1, hs.2⟩)
      exact div_le_div_of_nonneg_left zero_le_two (hε.trans_le (le_max_right _ _)) (max_le hlt.le hεU)
  have hge : ∀ t ∈ Icc 0 T, ε ≤ u t := fun t ht => by
    rcases le_total t δ with h1 | h1
    · exact hu2 t ⟨ht.1, h1⟩
    · exact ((min_le_right _ _).trans (hmin ⟨h1, ht.2⟩)).trans (hle t ht)
  refine ⟨u, ⟨Complex.continuous_ofReal.comp_continuousOn huc, fun t ht => ⟨?_, ?_⟩⟩, hle⟩
  · exact Complex.ofReal_ne_zero.2 (hε.trans_le (hge t ht)).ne'
  · have e : ∫ s in (0 : ℝ)..t, (2 : ℂ) / (u s : ℂ) =
        ((∫ s in (0 : ℝ)..t, regDrift 2 ε (u s) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [regDrift, max_eq_left (hge s ⟨hs.1, hs.2.trans ht.2⟩)]
      push_cast; rfl
    show (u t : ℂ) = _
    rw [e, hueq t ht.1]; push_cast; ring

theorem LimP.alive (h : LimP c β U W) : Alive W :=
  ⟨h.contW, h.W0, fun x hx T hT => by
    obtain ⟨u, hu, -⟩ := h.sol hx (T := T + 1) (by linarith)
    exact ⟨_, hu.1.mono (Icc_subset_Icc le_rfl (by linarith)), fun t ht => hu.2 t ⟨ht.1, by linarith [ht.2]⟩⟩⟩

theorem LimP.le_X (h : LimP c β U W) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : U t ≤ X W x t := by
  obtain ⟨u, hu, hle⟩ := h.sol hx (T := t + 1) (by linarith)
  have := InteractingSLE.fwdMap_eq_of_isForwardSol h.contW hu ⟨ht, by linarith⟩
  rw [X, this]
  exact hle t ⟨ht, by linarith⟩

end IGBlueprint.Lib.ExtZhan
