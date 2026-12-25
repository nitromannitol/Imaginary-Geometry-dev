import InteractingSLE.Spec.Supplement.GW2GmSlit
import InteractingSLE.Spec.Supplement.LPTrace
import InteractingSLE.Spec.Sec7.A136BdryCont
import InteractingSLE.Spec.Sec7.LocalExtGChart
import InteractingSLE.Foundations.Loewner.TraceClose

/-!
# The end of a curve whose driver continues after some time as a driver with a trace

Suppose that after a time `τ` the driver is the value at `τ` plus a driver with a generating trace.
Then the curve before the lifetime is the concatenation of its part up to `τ` with that trace, so it
has a limit at a finite lifetime, and it goes to infinity if the lifetime is infinite and the trace
goes to infinity.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar fwdHull fwdMapInv)
open InteractingSLE InteractingSLE.LoewnerConcat InteractingSLE.Sec7.StripSideHeightProb

namespace IGBlueprint.PrintedIV.EndCurve

/-- A generating trace only reads the driver before the horizon. -/
theorem trace_congr {w w' : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h : IsGeneratingTrace w T η)
    (e : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → w' s = w s) : IsGeneratingTrace w' T η := by
  refine ⟨h.1, h.2.1, fun t ht => ?_⟩
  obtain ⟨t', htt', ht'T⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hK : fwdHull (fun s : ℝ => w' s.toNNReal) (t : ℝ)
      = fwdHull (fun s : ℝ => w s.toNNReal) (t : ℝ) := by
    refine InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt (t' := (t' : ℝ)) t.coe_nonneg
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 htt')) fun r hr => e _ ?_
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)) ht'T
  rw [hK]
  exact h.2.2 t ht

theorem trace_mono {w : ℝ≥0 → ℝ} {T T' : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h : IsGeneratingTrace w T η)
    (hT : T' ≤ T) : IsGeneratingTrace w T' η :=
  ⟨h.1, h.2.1.mono fun _ ht => le_trans ht hT, fun t ht => h.2.2 t (lt_of_lt_of_le ht hT)⟩

theorem continuous_of_trace_top {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (h : IsGeneratingTrace w ⊤ η) :
    Continuous η :=
  continuousOn_univ.1 (h.2.1.mono fun x _ => show (x : ℝ≥0∞) ≤ ⊤ from le_top)

variable {w f : ℝ≥0 → ℝ} {η γ : ℝ≥0 → ℂ} {ζ Tf : ℝ≥0∞} {τ : ℝ≥0}

theorem cont_frozen (hw : ContinuousOn w {s | (s : ℝ≥0∞) < ζ}) (hτ : (τ : ℝ≥0∞) < ζ) :
    Continuous fun t => w (min t τ) :=
  hw.comp_continuous (continuous_id.min continuous_const) fun t =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right t τ)) hτ

theorem trace_frozen (hη : ∀ T : ℝ≥0∞, T < ζ → IsGeneratingTrace w T η)
    (hτ : (τ : ℝ≥0∞) < ζ) : IsGeneratingTrace (fun t => w (min t τ)) τ η :=
  trace_congr (hη τ hτ) fun s hs => by rw [min_eq_left (ENNReal.coe_lt_coe.1 hs).le]

/-- **A finite lifetime**: the curve has a limit there. -/
theorem exists_limit (hw : ContinuousOn w {s | (s : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (hη : ∀ T : ℝ≥0∞, T < ζ → IsGeneratingTrace w T η) (hτ : (τ : ℝ≥0∞) < ζ)
    (hf : Continuous f) (hf0 : f 0 = 0) (htr : IsGeneratingTrace f Tf γ)
    (hfr : ∀ r : ℝ≥0, ((τ + r : ℝ≥0) : ℝ≥0∞) < ζ → w (τ + r) = w τ + f r)
    (hlife : ζ ≤ τ + Tf) {S : ℝ≥0} (hS : (S : ℝ≥0∞) = ζ) :
    ∃ y : ℂ, Tendsto η (𝓝[<] S) (𝓝 y) := by
  have hτS : τ < S := ENNReal.coe_lt_coe.1 (hS ▸ hτ)
  set b : ℝ≥0 := S - τ with hb
  have hbτ : τ + b = S := add_tsub_cancel_of_le hτS.le
  have hbf : (b : ℝ≥0∞) ≤ Tf := by
    rw [hb, ENNReal.coe_sub, hS]
    exact tsub_le_iff_left.2 hlife
  set g : ℝ≥0 → ℝ := catPath f b (fun _ => 0) with hg
  have h00 : (fun _ : ℝ≥0 => (0 : ℝ)) 0 = 0 := rfl
  have hgc : Continuous g := continuous_catPath hf continuous_const h00
  have hg0 : g 0 = 0 := catPath_zero hf0
  have hgtr := isGeneratingTrace_catPath_bdry hf hf0 continuous_const h00 (trace_mono htr hbf)
    InteractingSLE.Theorem14.GW2TipSystem.Gm.isGeneratingTrace_zero_slit
  rw [← hg] at hgtr
  set w₀ : ℝ≥0 → ℝ := fun t => w (min t τ) with hw₀
  have hw₀c : Continuous w₀ := cont_frozen hw hτ
  have hw₀0 : w₀ 0 = 0 := by simp [hw₀, hw0]
  have h2 := isGeneratingTrace_catPath_bdry hw₀c hw₀0 hgc hg0 (trace_frozen hη hτ) hgtr
  set η₂ := joinedTrace w₀ η τ (joinedTrace f γ b
    InteractingSLE.Theorem14.GW2TipSystem.Gm.slitTrace) with hη₂
  have hagree : ∀ s : ℝ≥0, s < S → catPath w₀ τ g s = w s := by
    intro s hs
    rcases le_or_gt s τ with h | h
    · rw [catPath_of_le h]
      simp only [hw₀, min_eq_left h]
    · have hsr : τ + (s - τ) = s := add_tsub_cancel_of_le h.le
      have hsb : s - τ ≤ b := tsub_le_tsub_right hs.le τ
      have e : catPath w₀ τ g s = w₀ τ + g (s - τ) := by
        simp only [catPath, not_le.2 h, if_false]
      rw [e, hg, catPath_of_le hsb]
      simp only [hw₀, min_self]
      have := hfr (s - τ) (by rw [hsr, ← hS]; exact ENNReal.coe_lt_coe.2 hs)
      rw [hsr] at this
      exact this.symm
  have heq : ∀ t : ℝ≥0, t < S → η t = η₂ t := by
    intro t ht
    obtain ⟨T, htT, hTS⟩ := exists_between ht
    have hTζ : (T : ℝ≥0∞) < ζ := hS ▸ ENNReal.coe_lt_coe.2 hTS
    have h3 : IsGeneratingTrace w T η₂ :=
      trace_congr (trace_mono h2 le_top) fun s hs =>
        (hagree s ((ENNReal.coe_lt_coe.1 hs).trans hTS)).symm
    exact (hη T hTζ).eq_of_le h3
      (hw.mono fun s hs => lt_trans (show (s : ℝ≥0∞) < T from hs) hTζ) hw0
      (ENNReal.coe_le_coe.2 htT.le)
  refine ⟨η₂ S, ?_⟩
  refine ((continuous_of_trace_top h2).continuousWithinAt).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq t ht).symm

/-- **An infinite lifetime**: the curve goes to infinity if the later trace does. -/
theorem tendsto_norm (hw : ContinuousOn w {s | (s : ℝ≥0∞) < ⊤}) (hw0 : w 0 = 0)
    (hη : ∀ T : ℝ≥0∞, T < ⊤ → IsGeneratingTrace w T η)
    (hf : Continuous f) (hf0 : f 0 = 0) (htr : IsGeneratingTrace f ⊤ γ)
    (hfr : ∀ r : ℝ≥0, w (τ + r) = w τ + f r) (hγ : Tendsto (fun r => ‖γ r‖) atTop atTop) :
    Tendsto (fun t => ‖η t‖) atTop atTop := by
  have hτ : (τ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  set w₀ : ℝ≥0 → ℝ := fun t => w (min t τ) with hw₀
  have hw₀c : Continuous w₀ := cont_frozen hw hτ
  have hw₀0 : w₀ 0 = 0 := by simp [hw₀, hw0]
  have hpre := trace_frozen hη hτ
  have h2 := isGeneratingTrace_catPath_bdry hw₀c hw₀0 hf hf0 hpre htr
  set η₂ := joinedTrace w₀ η τ γ with hη₂
  have hagree : ∀ s : ℝ≥0, catPath w₀ τ f s = w s := by
    intro s
    rcases le_or_gt s τ with h | h
    · rw [catPath_of_le h]
      simp only [hw₀, min_eq_left h]
    · have hsr : τ + (s - τ) = s := add_tsub_cancel_of_le h.le
      have e : catPath w₀ τ f s = w₀ τ + f (s - τ) := by
        simp only [catPath, not_le.2 h, if_false]
      rw [e]
      simp only [hw₀, min_self]
      rw [← hfr, hsr]
  have heq : ∀ t : ℝ≥0, η t = η₂ t := by
    intro t
    have hT : ((t + 1 : ℝ≥0) : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have h3 : IsGeneratingTrace w (t + 1 : ℝ≥0) η₂ :=
      trace_congr (trace_mono h2 le_top) fun s _ => (hagree s).symm
    exact (hη _ hT).eq_of_le h3
      (hw.mono fun s _ => ENNReal.coe_lt_top) hw0
      (ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one))
  have hW : Continuous (InteractingSLE.Ito.rpath w₀) := hw₀c.comp continuous_real_toNNReal
  have hW0 : InteractingSLE.Ito.rpath w₀ 0 = 0 := by
    simpa only [InteractingSLE.Ito.rpath, Real.toNNReal_zero] using hw₀0
  obtain ⟨M, -, hM⟩ := InteractingSLE.exists_abs_le_of_continuous hW (τ : ℝ)
  have hbd : ∀ x ∈ Hbar, ‖extendFrom H (fwdMapInv (InteractingSLE.Ito.rpath w₀) τ) x - x‖
      ≤ 24 * M + 8 * Real.sqrt τ + 0 := by
    intro x hx
    rw [add_zero]
    rcases eq_or_lt_of_le (show 0 ≤ τ from bot_le) with h0 | h0
    · have hx' : extendFrom H (fwdMapInv (InteractingSLE.Ito.rpath w₀) τ) x = x := by
        refine extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hx) ?_
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [← h0]
        exact (InteractingSLE.fwdMapInv_zero_time hW hW0 hz).symm
      rw [hx', sub_self, norm_zero]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, τ.coe_nonneg⟩)
      positivity
    · have hτR : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast h0
      have hb : InteractingSLE.HasBdryLimits (fwdMapInv (InteractingSLE.Ito.rpath w₀) τ) :=
        InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT
          (isLoewnerTraceLT_prefix hpre) hW hW0 hτR (continuousOn_prefix hpre)
      exact InteractingSLE.Sec7.A136.norm_extendFrom_fwdMapInv_sub_le hW hW0 τ.coe_nonneg hM hb hx
  have hsub : Tendsto (fun t : ℝ≥0 => t - τ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + τ, fun t ht => le_tsub_of_add_le_right ht⟩
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop
    (-(24 * M + 8 * Real.sqrt τ + 0)) (hγ.comp hsub))
  filter_upwards [eventually_gt_atTop τ] with t ht
  have e : η₂ t = extendFrom H (fwdMapInv (InteractingSLE.Ito.rpath w₀) τ) (γ (t - τ)) := by
    conv_lhs => rw [← add_tsub_cancel_of_le ht.le]
    exact joinedTrace_add (tsub_pos_of_lt ht)
  have h4 := hbd _ (trace_mem_Hbar_bdry hf hf0 htr (t - τ))
  rw [← e, ← heq t] at h4
  have h5 := norm_le_norm_add_norm_sub (η t) (γ (t - τ))
  simp only [Function.comp_apply]
  linarith

end IGBlueprint.PrintedIV.EndCurve
