import IGBlueprint.Lib.N72_7FinAbtDefs
import IGBlueprint.Lib.N72_7FinAbtWay
import IGBlueprint.Lib.N72_3FinEas

/-!
# Node 72.7, `AbvTurn` from its parts

`abvTurn_of`: the walk and the bank have the same turn (`calibrate`), by the access path of `way`. The parts are `AbtNul`, `AbtSheet` and `AbtField`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_im coverInv_step)
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_5Fin (mE passageField)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real mu_mem)
open QuantumZipper (Hbar)

/-- An interval without a point and with a point beyond it is beyond it. -/
theorem beyond {a b c t : ℝ} (ht : t ∈ Icc a b) (hct : c ≤ t) (h : ∀ θ ∈ Icc a b, θ ≠ c) : ∀ θ ∈ Icc a b, c < θ := fun θ hθ => by
  by_contra! hle
  exact h c ⟨hθ.1.trans hle, hct.trans ht.2⟩ rfl

theorem below {a b c t : ℝ} (ht : t ∈ Icc a b) (hct : t ≤ c) (h : ∀ θ ∈ Icc a b, θ ≠ c) : ∀ θ ∈ Icc a b, θ < c := fun θ hθ => by
  by_contra! hle
  exact h c ⟨ht.1.trans hct, hle.trans hθ.2⟩ rfl

theorem cis_two (θ : ℝ) : cis (θ + 2 * π) = cis θ := by
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
  push_cast; ring

/-- **`AbvTurn` from its parts.** -/
theorem abvTurn_of (h1 : AbtNul) (h2 : AbtSheet) (h3 : AbtField) : AbvTurn := by
  intro p hp hc S _
  filter_upwards [h1 p hp hc, N72_3Fin.pairStep p hp _ (h2 p hp hc), h3 p hp, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x g1 g2 g3 hg hf hs d hd t ht hte v y ρ f hv hN hL
  have hG : Good p x.1 := hg hf
  have hA := hG.sound.gen
  set θ := x.1.W with hθ
  set τ := T p x.1 with hτ
  have hv' : (v : ℝ≥0) ≤ τ := le_of_lt hv
  obtain ⟨ω, w1, w2, w3, w4, w5, w6⟩ := way hG hp hs hd hv' (g1 hf hs d hd.rcd hd.glu hd.root) ht hte
  obtain ⟨s, hs0, e1, e2⟩ := hL
  have hs' : |s| < 1 / 2 := abs_lt.2 ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  -- the sheet
  set ξ := coverStep θ v τ (θ τ) with hξ
  have e3 : Complex.exp (Complex.I * ξ) = Complex.exp (Complex.I * ((y : ℝ) + (ρ : ℝ) * mu s)) := by
    have h4 : (x.1.rest v).tip (τ - v) = Complex.exp (Complex.I * ξ) := by
      rw [hξ, ← N23_1Fin.tip_step (W := θ) (v : ℝ≥0) τ hv']
      exact (N23_1.radialCoverTip_exp (RadSew.continuous_shiftW hA.cont _) (hA.gen _ _)).symm
    rw [← h4]; exact e2
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
  have e4 : ξ = yy ((y : ℝ) + 2 * π * m) ρ s := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    unfold yy; push_cast; ring
  set y' : ℝ := (y : ℝ) + 2 * π * m with hy'
  have hN' : Near p x v y' ρ f := near_turn hN m
  have hρ : 0 < (ρ : ℝ) := hN.pos
  obtain ⟨m1, m2⟩ := mu_real hs'
  have hξi : ξ.im = 0 := by rw [e4, yy_im, m1, mul_zero]
  have hξr : ξ.re = y' + ρ * (mu s).re := by rw [e4]; unfold yy; simp
  have hmem : ξ.re ∈ Icc (y' - ρ) (y' + ρ) := by
    rw [hξr]; have := abs_lt.1 m2
    constructor <;> nlinarith
  obtain ⟨k1, k2⟩ := g2 hf v hv hξi
  have hwin : ∀ θ' ∈ Icc (y' - ρ) (y' + ρ), (∀ i : (markedWord p).Idx, x.1.V i v < θ') ∧ θ' < θ v + 2 * π := fun θ' hθ' =>
    ⟨fun i => beyond hmem (k1 i) (fun a ha e => hN'.mark a ha i (by rw [e])) θ' hθ',
      below hmem k2 (fun a ha e => hN'.tip a ha (by rw [e, cis_two])) θ' hθ'⟩
  -- the chart
  have hs1 : (0:ℝ) ≤ (s : ℂ).im := by simp
  have e5 : f (pt s) = dn (radialCoverInv θ v (yy y' ρ s)) := by
    have h5 : f (pt (s : ℂ)) = d.embed (pt ((0:ℝ) : ℂ)) := e1.trans (lap_start hd.rcd).1
    rw [h5, Fnr.emb_pt hG hd.rcd (by rw [Complex.ofReal_im]), ← e4, hξ, ← coverInv_step hA hv' (by rw [Complex.ofReal_im])]
    unfold N72_3Fin.Lap.em; rw [Complex.ofReal_zero, mul_zero, add_zero]
  have hch := chart_id hA hN' hs1 e5
  have hcov := cov (v := v) hA
  obtain ⟨J, j1, j2, j3⟩ := N72_6Fin.joint hcov.plate
  obtain ⟨b1, b2⟩ := N72_8Fin.bank_half hs .left
  refine ⟨aa θ v y' ρ, aa_lift hA hρ hch, g3 v y ρ m f hv hN' hwin, fun R hR hR' l hl r hr q w hq hqw hw e => ?_⟩
  obtain ⟨α, β, c1, c2, t', ht', u', hu', c3, c4⟩ := calibrate hcov j1 j2 j3 hρ hN.chart.1.2 hch b1 b2 ht w1 w2 w3 w4 hs0 (w5.trans e4) w6 hR hR' hl hr hq hqw hw e
  refine ⟨α, β, c1, c2, t', ht', u', hu', c3, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, c5⟩ := c4 ε hε
  refine ⟨δ, hδ, fun a ha a' ha' o ho o' ho' q1 q2 z hz hzd => ?_⟩
  rw [← tn_diag j3 hρ hz]
  exact c5 a ha a' ha' o ho o' ho' q1 q2 z hz hzd

end IGBlueprint.Lib.N72_7Fin.Abt
