import IGBlueprint.Lib.N38_3FinDefs
import IGBlueprint.Lib.N20_2Cont
import IGBlueprint.Lib.N20_2WinC
import IGBlueprint.Lib.ChartFinC
import InteractingSLE.Spec.Supplement.GW0

/-!
# Node 38.3: the driver of one window is the chordal driver

The driver of the canonical window of the radial process with force at `0⁻` is, on the clock of the window, minus the driver
`cD q ρ` of one Brownian path, with the gap `cT q ρ` (`ae_fit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto IGBlueprint.Lib.ChartInst

/-- Driver and gap are read from the Brownian path. -/
theorem ae_eq_pair {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B W U : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → ℝ} (hbm : ∀ t, Measurable (b t))
    (hbc : ∀ ω, Continuous (b · ω)) (hbB : IsPreBrownianReal b P) (hbe : ∀ᵐ ω ∂P, ∀ t, b t ω = B t ω)
    (hU : ∀ᵐ ω ∂P, Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * B t ω)) (fun t => U t ω))
    (hW : ∀ᵐ ω ∂P, ∀ t, W t ω = 2 / (ρ + 2) * (U t ω + √κ * B t ω) - U t ω) :
    ∀ᵐ ω ∂P, (W · ω) = cD κ ρ (toCPath b hbc ω) ∧ (U · ω) = cT κ ρ (toCPath b hbc ω) := by
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hc : 0 < (ρ + 2) / κ := div_pos h2 hκ
  filter_upwards [Bessel.ae_isBesselPath hbB.neg (fun ω => (hbc ω).neg)
      (fun r => (hbm r).neg) hc le_rfl, hU, hbe, ae_eq_cD hκ hρ hbm hbc hbB hbe hU hW] with ω h h3 h4 h5
  refine ⟨h5, ?_⟩
  have h' := h.const_mul hsκ
  rw [Real.sq_sqrt hκ.le, mul_div_cancel₀ _ hκ.ne', mul_zero] at h'
  have e : (fun t => √κ * (-b) t ω) = fun t => -(√κ * B t ω) := by
    funext t; simp [h4 t]
  rw [e] at h'
  have h7 := h'.eq h2 h3
  funext t
  exact (congrFun h7 t).symm

section Fit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The driver of every canonical window shorter than `cap` is, up to sign, a path with the property `pr`. -/
def Fit (pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ W₀ U₀, pr W₀ U₀ ∧
      (∀ v : ℝ≥0, (v : ℝ) ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 →
        W₀ v = -chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 v) ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T0 →
        (U₀ (up (a0 ω) p.ε (y0 p w ω) (rp w ω) t).toNNReal = 0 ↔ Real.sin (rp g ω t / 2) = 0)

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

/-- The driver and the gap of the window evolution are the driver and the gap of one chordal path. -/
theorem ae_chord (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) [IsProbabilityMeasure P] (hρ : -2 < ρ)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G) (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0)
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = 0)
    {pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop} (hp : Pair q ρ pr) :
    ∀ᵐ ω ∂P, ∃ W₀ U₀, pr W₀ U₀ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < τE p cap a0 w G ω →
      W₀ t = -WE q ρ p cap a0 w g βt G t ω ∧
        U₀ t = WE q ρ p cap a0 w g βt G t ω - VE q ρ p cap a0 w g βt G t ω := by
  have hE := h.isSLEEvolutionUpTo_left hρ hPG hgap hneg hx
  have hF : IsOrderedForceWord ![(0 : ℝ)] (![] : Fin 0 → ℝ) :=
    ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => by fin_cases i; simp,
      fun i => i.elim0, fun i => i.elim0⟩
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord ![ρ] (![] : Fin 0 → ℝ)
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![]
        (T3 p cap a0 w G) ω) := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hneg ω hω).ne
    have hd := hcp.Vh_le_Wh (hneg ω hω) (h.S3_mem hcap hy4 hω)
    have hd' := h.VE_sub_WE_T3 hcap hy4 hω
    refine ⟨fun _ j => j.elim0, ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_,
      fun i => i.elim0, fun i => i.elim0⟩, not_threshold_one' hρ _ _ _⟩
    simp only [Sec2.Assembly2.contWord]
    rw [hd']
    linarith
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  obtain ⟨𝓖, W₀, VL₀, VR₀, B₀, ζ₀, hI, hag, -⟩ := N20_2.exists_continuation_of_stop h.hq hE
    (h.isStoppingTime_T3_aug hcap hy4) (h.T3_pos hcap hy4) hTτ hgood
  have hlife : ∀ᵐ ω ∂P, ζ₀ ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hF
      (fun j _ => by
        have e : (Finset.univ.filter fun i : Fin 1 => i ≤ j) = {0} := by
          ext i; simp [Subsingleton.elim i j]
        rw [e]; simpa using hρ)
      (fun j => j.elim0) hI
  have hI' := hI.reflect
  have hpath : ∀ᵐ ω ∂P, Continuous ((-W₀) · ω) ∧ (-W₀) 0 ω = 0 ∧
      Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√q * (-B₀) t ω)) (fun t => (-VL₀ 0) t ω - (-W₀) t ω) ∧
      ∀ t, (-W₀) t ω = 2 / (ρ + 2) * (((-VL₀ 0) t ω - (-W₀) t ω) + √q * (-B₀) t ω) -
        ((-VL₀ 0) t ω - (-W₀) t ω) := by
    filter_upwards [hlife, hI'.2.2.2.2] with ω h1 h2
    rw [h1] at h2
    exact bessel_of_path hρ (by simp) (fun i => i.elim0) (by simp) h2
  obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hI'.1.1
  have hD := ae_eq_pair (W := -W₀) (U := fun t ω => (-VL₀ 0) t ω - (-W₀) t ω) h.hq hρ hbm hbc
    hbB.toIsPreBrownianReal hbe (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  have hν := QuantumZipper.RS.isBrownianReal_canonBM hbB.toIsPreBrownianReal hbm hbc
  have hpr := ae_of_ae_map (measurable_toCPath hbm hbc).aemeasurable (hp _ hν)
  filter_upwards [hD, hpr, hag] with ω h1 h2 h3
  refine ⟨_, _, h2, fun t ht => ?_⟩
  obtain ⟨h4, h5, -⟩ := h3.2 t ht
  rw [← h1.1, ← h1.2]
  simp only [Pi.neg_apply]
  rw [h4, ← h5 0]
  exact ⟨rfl, by ring⟩

/-- **The window theorem for one event of the starting data.** -/
theorem ae_fit (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) [IsProbabilityMeasure P] (hρ : -2 < ρ)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G) (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0)
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = 0)
    {pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop} (hp : Pair q ρ pr) :
    ∀ᵐ ω ∂P, ω ∈ G → Fit pr p cap a0 w g ω := by
  filter_upwards [ae_chord h hρ hPG hcap hy4 hgap hneg hx hp] with ω ⟨W₀, U₀, h1, h2⟩ hω T0 hT0 hTc hin
  refine ⟨W₀, U₀, h1, ?_⟩
  have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hneg ω hω).ne
  have hw := continuous_rp h.hwc ω
  have hεπ : p.ε < π := by linarith [h.hε4, h.hε]
  have hA0 := h.a0_pos hω
  have hmono := up_strictMonoOn (y0 := y0 p w ω) hw h.hε hεπ hA0
  have hTS := h.lt_S2_of_inside hω hT0 hTc hin
  have hS0 : (0 : ℝ) ≤ S2 p w G cap ω := NNReal.coe_nonneg _
  have hu0 : 0 ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 := up_nonneg hw h.hε hεπ hA0 hT0
  have huTS : up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 <
      up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω) := hmono hT0 hS0 hTS
  have hlt : ∀ v : ℝ≥0, (v : ℝ) ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 →
      (v : ℝ≥0∞) < τE p cap a0 w G ω := fun v hv => by
    rw [h.ae_mem_lt hω, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (hu0.trans_lt huTS)).2 (hv.trans_lt huTS)
  refine ⟨fun v hv => ?_, fun t ht => ?_⟩
  · rw [(h2 v (hlt v hv)).1, neg_inj]
    have hcU : ContinuousOn (up (a0 ω) p.ε (y0 p w ω) (rp w ω)) (Icc 0 T0) := fun x hx =>
      (hasDerivWithinAt_up hw h.hε hεπ hT0 hx).continuousWithinAt
    obtain ⟨hi1, hi2⟩ := IGBlueprint.Lib.SW.invClock_spec hT0 hcU
      (up_zero (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω) (w := rp w ω))
      (⟨NNReal.coe_nonneg v, hv⟩ : (v : ℝ) ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0))
    have hτu := h.ut_tauW (βt := βt) hω (v := v) (hv.trans huTS.le)
    have heq : (tauW q ρ p cap a0 w g βt G v ω : ℝ) =
        IGBlueprint.Lib.SW.invClock (up (a0 ω) p.ε (y0 p w ω) (rp w ω)) T0 v :=
      hmono.injOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 hi1.1) (Eq.trans hτu hi2.symm)
    simp only [WE]
    rw [chD, max_eq_right (le_min hT0 hi1.1), min_eq_right hi1.2, heq]
    rfl
  · have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have htS : (t : ℝ) ≤ S2 p w G cap ω := ht.trans hTS.le
    have hut : up (a0 ω) p.ε (y0 p w ω) (rp w ω) t ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 :=
      hmono.monotoneOn ht0 hT0 ht
    have hvr : (((up (a0 ω) p.ε (y0 p w ω) (rp w ω) t).toNNReal : ℝ≥0) : ℝ) =
      up (a0 ω) p.ε (y0 p w ω) (rp w ω) t := Real.coe_toNNReal _ (up_nonneg hw h.hε hεπ hA0 ht0)
    have hv := hvr.trans_le hut
    have htv : (tauW q ρ p cap a0 w g βt G (up (a0 ω) p.ε (y0 p w ω) (rp w ω) t).toNNReal ω : ℝ) = t :=
      hmono.injOn (NNReal.coe_nonneg _) ht0
        (Eq.trans (h.ut_tauW (βt := βt) hω (v := (up (a0 ω) p.ε (y0 p w ω) (rp w ω) t).toNNReal)
          (hv.trans huTS.le)) hvr)
    rw [(h2 _ (hlt _ hv)).2]
    simp only [VE, WE]
    rw [htv, ← neg_sub, neg_eq_zero, hcp.Vh_sub_Wh_eq ⟨ht0, htS⟩]
    have hY := hcp.inside t ⟨ht0, htS⟩
    have hYs : Real.sin (Yp p.ε (y0 p w ω) (rp w ω) t / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hY.1, h.hε]) (by linarith [hY.2, h.hε])).ne'
    have hD := mul_ne_zero (hcp.sin_ne ⟨ht0, htS⟩) hYs
    rw [div_eq_zero_iff, or_iff_left hD, mul_eq_zero, or_iff_right (Ap_pos hA0 _).ne']

end Fit

/-- **One event of the starting data, under the original measure.** -/
theorem ae_fit_event {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
    {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω} (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π)
    (hρ : -2 < ρ) (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w)
    (hwc : ∀ ω, Continuous (w · ω)) (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    {pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop} (hp : Pair q ρ pr) (m : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m false 0 → Fit pr p cap (a0F p w g) w g ω := by
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m false 0 with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m false 0
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq hε hεπ) cap
  have : IsProbabilityMeasure Q := hQ.isProb
  by_cases hQE : Q E = 0
  · have hPE : P E = 0 := hQ.ac' hQE
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hPE
    filter_upwards [this] with ω hω h using absurd h hω
  refine hQ.ac'.ae_le (ae_of_cond hEm ?_)
  have : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hQE
  have hBc := AuditFix.Markov.isFilteredBrownianReal_cond hβt hE0 hQE
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : ChartInst.WinHyp 𝓗 (Q[|E]) q μ ρ p cap (a0F p w g) w g β βt ((m : ℝ) + 1) E :=
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
      ha := measurable_a0F hwm hgm, hB := hBc, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hE0
      good := fun ω hω =>
        { path := hpath ω hω.1
          gir := fun t ht => hgir ω t ht
          y0mem := by
            have := hω.2.1
            exact ⟨by linarith [this.1, hε], by linarith [this.2, hε]⟩
          a0mem := hω.2.2.1 } }
  refine ae_fit hW hρ (ae_cond_mem hEm) hcap (fun ω hω => hω.2.1)
    (fun ω hω => hgap ω hω.1 _ (NNReal.coe_nonneg _)) (fun ω hω => ?_) (fun ω hω => ?_) hp
  · rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
  · rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2

end IGBlueprint.Lib.N38_3Fin
