import IGBlueprint.Lib.N45_1FinLift
import IGBlueprint.Lib.N26_1FinPast

/-! # Node 45.1: the driver and the separator are read from the past

Equal logarithms up to the level `s` give equal regions, charts, impressions and copies of the prefix up to `s`. The flow then sees the
driver, and the impression clause fixes its lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

variable {d b : InwardLift} {w u : ℝ → ℝ} {s : ℝ}

section Same
variable (hc : d.clock) (hd : d.valid) (hc' : b.clock) (hb : b.valid) (h : EqOn d.liftAt b.liftAt (Iic s))
include hc hd hc' hb h

theorem same_region {r : ℝ} (hr : r ≤ s) : d.regionAt r = b.regionAt r := by
  rw [regionAt_eq hc hd, regionAt_eq hc' hb, (h.mono (Iic_subset_Iic.2 hr)).image_eq]

theorem same_f {r : ℝ} (hr : r ≤ s) : d.f r = b.f r := by
  simp only [InwardLift.f, same_region hc hd hc' hb h hr]

theorem same_impression {r : ℝ} (hr : r ≤ s) : d.impression r = b.impression r := by
  funext x; simp only [impression, same_f hc hd hc' hb h hr]

omit hd hb in
theorem same_prefix {r : ℝ} (hr : r ≤ s) : d.prefixCopy r = b.prefixCopy r := by
  funext j; rw [prefixCopy_eq hc, prefixCopy_eq hc', (h.mono (Iic_subset_Iic.2 hr)).image_eq]

theorem same_flow (hw : d.drives w) (hu : b.drives u) {r : ℝ} {t : ℝ≥0} (hr : r + t ≤ s) :
    EqOn (radialInv (drv w r) t) (radialInv (drv u r) t) D := fun z hz => by
  have hr' : r ≤ s := (le_add_of_nonneg_right t.2).trans hr
  have h1 := (drives_pre hw).read r t z (subset_closure hz)
  have h2 := (drives_pre hu).read r t z (subset_closure hz)
  rw [← same_f hc hd hc' hb h hr, ← same_f hc hd hc' hb h hr', h1] at h2
  refine chart_inj (chart hc r).norm (radialInv_mem_D ((drives_pre hw).allGen r).cont hz)
    (radialInv_mem_D ((drives_pre hu).allGen r).cont hz) (congrArg value h2)

end Same

/-- **The driver is read from the past.** -/
theorem pastStep : PastStep := by
  intro d b w u hd hb hw hu s h
  have hc := hw.1
  have hc' := hu.1
  have key : ∀ r < s, w r = u r := fun r hr => by
    have h0 : (0 : ℝ≥0) < (s - r).toNNReal := Real.toNNReal_pos.2 (sub_pos.2 hr)
    have hle : ∀ t ≤ (s - r).toNNReal, r + (t : ℝ) ≤ s := fun t ht => by
      have := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal _ (sub_pos.2 hr).le)
      linarith
    have h1 := N26_1Fin.cis_eq_local h0 (fun t _ => ((drives_pre hw).allGen r).gen0 t)
      (fun t _ => ((drives_pre hu).allGen r).gen0 t) fun t ht => same_flow hc hd hc' hb h hw hu (hle t ht)
    have h2 : cis (w r) = cis (u r) := by
      have h3 : cis (-w r) = cis (-u r) := by simpa [drv] using h1
      have h4 : ∀ x, cis x = (cis (-x))⁻¹ := fun x => by
        rw [cis, cis, ← Complex.exp_neg]; push_cast; ring_nf
      rw [h4, h4 (u r), h3]
    refine (hu.2.2 r).2.2.1 (w r) h2 ?_
    rw [← same_impression hc hd hc' hb h hr.le, ← h hr.le]
    exact (hw.2.2 r).2.1
  have h1 : EqOn w u (closure (Iio s)) := EqOn.closure (fun r hr => key r hr) hw.2.1 hu.2.1
  rwa [closure_Iio] at h1

/-- **The separator is read from the past.** -/
theorem sepPastStep : SepPastStep := by
  intro d b w u hd hb hw hu s h v t hv ht
  have hc := hw.1
  have hc' := hu.1
  have hwu := pastStep d b w u hd hb hw hu s h
  obtain ⟨⟨-, hvc, -⟩, -, hv⟩ := hv
  obtain ⟨⟨-, htc, -⟩, -, ht⟩ := ht
  have hreg := fun r (hr : r ≤ s) => same_region hc hd hc' hb h hr
  rcases hv with ⟨hv0, hv⟩ | ⟨hv0, hv⟩ <;> rcases ht with ⟨ht0, ht⟩ | ⟨ht0, ht⟩
  · intro r hr
    obtain ⟨h1, h2⟩ := hv r
    obtain ⟨h3, h4⟩ := ht r
    rw [← same_f hc hd hc' hb h hr, h1] at h3
    rw [← hwu hr] at h4
    have h5 : cis (v r) = cis (t r) := OnePoint.coe_injective (singleton_injective h3)
    rw [cis, cis, Complex.exp_eq_exp_iff_exists_int] at h5
    obtain ⟨n, hn⟩ := h5
    have h6 : v r = t r + n * (2 * π) := by
      have h7 : ((v r : ℝ) : ℂ) = ((t r + n * (2 * π) : ℝ) : ℂ) := by
        push_cast
        exact mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring))
      exact_mod_cast h7
    have hf : fullTurn = 2 * π := rfl
    rw [hf] at h2 h4
    have hp := Real.pi_pos
    have h8 : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2]
    have h9 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h8)
    rw [h6, h9]; simp
  · exact absurd (hreg s le_rfl ▸ ht0.1 s) (hv0 s)
  · exact absurd (hreg s le_rfl ▸ hv0.1 s) (ht0 s)
  · have h1 : ∀ r ∈ Iio s ∩ {r | ∃ x, d.test r (w r) x}, v r = t r := by
      rintro r ⟨hr, x, hx⟩
      have h2 : b.test r (u r) x := by
        have hr' : r ≤ s := le_of_lt hr
        simpa only [test, same_impression hc hd hc' hb h hr', same_prefix hc hc' h hr', hwu hr'] using hx
      rw [hv r x hx, ht r x h2]
    have h2 := EqOn.closure (f := v) (g := t) h1 (continuousOn_univ.1 hvc) (continuousOn_univ.1 htc)
    refine h2.mono fun r hr => ?_
    rw [← closure_Iio] at hr
    exact closure_minimal (fun y hy => hv0.2.open_subset_closure_inter isOpen_Iio hy) isClosed_closure hr

end IGBlueprint.Lib.N45_1Fin
