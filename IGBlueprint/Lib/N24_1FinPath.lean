import IGBlueprint.Lib.N24_1FinPole
import InteractingSLE.Spec.Restart.FlowStopIdentGRule
import InteractingSLE.Spec.Sec5.Aux61GInstMean

/-!
# Node 24.1: the survivor mean of the opening is the reference mean plus the pole potential

`mean_path`: read through the opening chart, with the calibrated change of mean, the survivor mean
at a time before the exit is the mean `meanF` of the converse, for the cutoff of the pole profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW
open QuantumZipper (fwdMap fwdHull H Hbar)
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW)
open InteractingSLE.Restart.DomainMarkov (bheProc isBoundedHarmonicExtension_bheProc)
open InteractingSLE.Sec5.Aux61Win (meanF)
open InteractingSLE.GB7a (greenPot greenPot0)

variable {o : Opening} {r : Radial}

/-- The cutoff of the pole profile of an opening. -/
def Fo (g : Geo o) (q b : ℝ) : Restart.FlowStopIdentCMI.CMCut :=
  poleCut o.R (o.a.strength q) b o.z g.R_pos g.pole_far

/-- The change of mean of the chart, on the whole half-plane. -/
def cH (g : Geo o) (q b C : ℝ) (w : ℂ) : ℝ :=
  o.word.mean q w + (Fo g q b).f w - o.a.harmonic q C (o.f w)

theorem cH_eq (hv : o.valid) (q b C : ℝ) {w : ℂ} (hw : ‖w‖ < 3 * o.R) (hwi : 0 < w.im) :
    cH (geo_of_valid hv) q b C w = o.correction q b w - o.calibration q b C := by
  have h1 := cal_eq hv q b C hw hwi
  have h2 := poleCut_eq (α := o.a.strength q) (b := b) (geo_of_valid hv).R_pos
    (geo_of_valid hv).pole_far hw
  unfold cH Fo
  rw [h2]
  linarith

namespace Reg

variable (h : Reg o r) (g : Geo o)
include h g

theorem So_zero : So o r 0 = 0 := by
  have hw := h.win g
  have := h.So_u g (s := 0) ⟨le_rfl, (o.time r).coe_nonneg⟩
  rwa [hw.u_zero] at this

/-- The frozen chordal driver is constant at negative times. -/
theorem Do_toNNReal (v : ℝ) : Do o r (v.toNNReal : ℝ) = Do o r v := by
  rcases le_or_gt 0 v with hv | hv
  · rw [Real.coe_toNNReal _ hv]
  · rw [Real.toNNReal_of_nonpos hv.le, NNReal.coe_zero]
    have h1 : invClock (Uo o r.W) (o.time r) v = v := by unfold invClock; rw [if_pos hv]
    have h0 : invClock (Uo o r.W) (o.time r) 0 = 0 := h.So_zero g
    unfold Do chordDriver
    rw [h1, h0, max_eq_left ((min_le_right _ _).trans hv.le), max_eq_left (min_le_right _ _)]

theorem coe_u {t : ℝ≥0} (ht : t ≤ o.time r) : (((Uo o r.W t).toNNReal : ℝ≥0) : ℝ) = Uo o r.W t :=
  Real.coe_toNNReal _ (h.u_mem g ⟨t.coe_nonneg, ht⟩).1

/-- The reference extension at the time of the clock is the half-plane form of the marks. -/
theorem bhe_eq {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) {S : Type*} {W : ℝ≥0 → S → ℝ}
    {x : S} (hW : ∀ v : ℝ≥0, W v x = Do o r v) (hWc : ∀ ω, Continuous (W · ω)) {t : ℝ≥0}
    (ht : t ≤ o.time r) {Φ : ℂ} (hΦ : Φ ∈ H) :
    bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL) (geomRW W fun _ => o.word.xR) x
        (Uo o r.W t).toNNReal Φ =
      lHarm q o.a.ρ (Rt o) (relMark r o.a (Θo o r.W) (Ao o r.W) t) Φ := by
  have hts : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  have hz := g.z_big
  have hR := g.R_pos
  have hord := word_ordered o g.z_pos g.marks g.ordered
  have hreal : Bessel.realPath W x = Do o r := by
    funext v
    rw [Bessel.realPath, hW, h.Do_toNNReal g]
  have hrealN : Bessel.realPath (fun t ω => -W t ω) x = fun v => -Do o r v := by
    funext v
    rw [Bessel.realPath, hW, h.Do_toNNReal g]
  set v := Uo o r.W t with hv
  rw [lHarm_word o g.gap_ne q (x := relMark r o.a (Θo o r.W) (Ao o r.W) t)
    (gL := fun ξ => -InteractingSLE.MartChar.RealFlow.rightImg (fun v => -Do o r v) (-ξ) v - Do o r v)
    (gR := fun ξ => InteractingSLE.MartChar.RealFlow.rightImg (Do o r) ξ v - Do o r v)
    (fun i hi => by
      rw [relMark_eq h hz hR g.ordered hs i hts, (mark_right h hz hR g.ordered hs hi hts).2,
        Vh_zero_eq o h hz hR g.marks hs])
    (fun i hi => by
      rw [relMark_eq h hz hR g.ordered hs i hts, (mark_left h hz hR g.ordered g.marks hs hi hts).2,
        Vh_zero_eq o h hz hR g.marks hs]),
    Sec4.eq_meanHarmonic_of_isBoundedHarmonicExtension q o.word.ρL o.word.ρR
      (isBoundedHarmonicExtension_bheProc x v.toNNReal) hΦ]
  have hvn : ((v.toNNReal : ℝ≥0) : ℝ) = v := h.coe_u g ht
  have hWv : W v.toNNReal x = Do o r v := by rw [hW, hvn]
  have hL : ∀ j, geomLW W (fun _ => o.word.xL) j v.toNNReal x - W v.toNNReal x =
      -InteractingSLE.MartChar.RealFlow.rightImg (fun v => -Do o r v) (-o.word.xL j) v - Do o r v := fun j => by
    rw [hWv]
    show -InteractingSLE.MartChar.RealFlow.rightImg (Bessel.realPath (fun t ω => -W t ω) x) (-o.word.xL j)
      (v.toNNReal : ℝ) - _ = _
    rw [hrealN, hvn]
  have hR' : ∀ j, geomRW W (fun _ => o.word.xR) j v.toNNReal x - W v.toNNReal x =
      InteractingSLE.MartChar.RealFlow.rightImg (Do o r) (o.word.xR j) v - Do o r v := fun j => by
    rw [hWv]
    show InteractingSLE.MartChar.RealFlow.rightImg (Bessel.realPath W x) (o.word.xR j) (v.toNNReal : ℝ) - _ = _
    rw [hreal, hvn]
  congr 1
  · funext j
    rw [min_eq_right (by linarith [Sec7.PocketTraversal.geomLW_le hWc (fun _ => o.word.xL) x v.toNNReal j]),
      hL]
  · funext j
    rw [max_eq_right (by linarith [Sec7.PocketTraversal.le_geomRW hWc (fun _ => o.word.xR) x v.toNNReal j]),
      hR']

/-- **The survivor mean in the chart.** -/
theorem mean_path {q μ : ℝ} (b C : ℝ) {B : Angle} (hs : r.solves q μ o.a B) {S : Type*}
    {W : ℝ≥0 → S → ℝ} {x : S} (hW : ∀ v : ℝ≥0, W v x = Do o r v) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} (ht : t ≤ o.time r) {y : ℂ} (hy : y ∈ H \ fwdHull (Do o r) (Uo o r.W t)) :
    r.survivorMean o.a q b C t (o.f y) + cH g q b C y =
      meanF q (bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL)
        (geomRW W fun _ => o.word.xR) x (Uo o r.W t).toNNReal) (Fo g q b).f (Fo g q b)
        (Do o r) (Uo o r.W t) y := by
  have hw := h.win g
  have hz := g.z_big
  have hz0 := g.z_pos
  have hR := g.R_pos
  have hts : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  have hA0 := Ao_zero hz hR h.cont h.zero
  have hC0 := Co_zero hz hR h.cont h.zero
  have hθ0 := cis_Θo_zero hz hR h.cont h.zero
  have hyH : 0 < y.im := hy.1
  have hmob : mob (Ao o r.W 0) (Co o r.W 0) (cis (Θo o r.W 0)) (o.f y) = y := by
    rw [hA0, hC0, hθ0, ← inv_eq o (f_ne_pole hz0 hyH.le), inv_f hz0 hyH.le]
  have hdom : o.f y ∈ radialDomain r.W t := by
    rw [hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz0 hyH), hmob]
    exact hy.2
  have hut := h.u_mem g hts
  have hDc := Do_cont h hz hR
  have hD0 := Do_zero h hz hR
  have hPh : ∀ s, Ph r.W (o.time r) (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) (o.f y) s =
      fwdMap (Do o r) (Uo o r.W s) y := fun s => by rw [Ph, hmob]; rfl
  have hmem : fwdMap (Do o r) (Uo o r.W t) y ∈ H :=
    QuantumZipper.FwdHolo.mapsTo_fwdMap hDc hut.1 hy
  have h0 : relMark r o.a (Θo o r.W) (Ao o r.W) 0 = o.location := by
    funext i
    rw [relMark_eq h hz hR g.ordered hs i ⟨le_rfl, (o.time r).coe_nonneg⟩, Vh_zero_eq o h hz hR g.marks hs,
      hw.u_zero, hD0, sub_zero]
  have hPh0 : Ph r.W (o.time r) (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) (o.f y) 0 = y := by
    rw [hPh, hw.u_zero]
    have := unc_zero hDc hut.1 hy
    rw [unc, hD0] at this
    simpa using this
  have key := survivorMean_window hw (polePos h hz hR g.ordered g.marks hs) h.zero
    (V_zero h hz hR hs) q b C (t := t) ht hdom
  rw [h0, hPh0, hPh, hmob] at key
  have hpz : mob (Ao o r.W 0) (Co o r.W 0) (cis (Θo o r.W 0)) 0 = o.z := by
    have hp0 := pole_ne_zero hz0
    rw [hA0, hC0, hθ0, ← inv_eq o hp0.symm, Opening.inv]
    field_simp
    ring
  rw [hpz] at key
  have hF : greenPot (Do o r) (dens (Fo g q b)) (Uo o r.W t) y =
      (Fo g q b).f y + poleInt (Do o r) o.z (o.a.strength q) b (Uo o r.W t) y := by
    rcases eq_or_lt_of_le hut.1 with hu0 | hu0
    · rw [← hu0] at hy ⊢
      have e1 : poleInt (Do o r) o.z (o.a.strength q) b 0 y = 0 := by
        unfold poleInt; exact intervalIntegral.integral_same
      rw [e1, add_zero]
      exact Sec5.Aux61GInst.greenPot_zero (Fo g q b) hD0 hyH
    · exact (h.poleHyp g (o.a.strength q) b).greenPot_eq ⟨hu0, hut.2⟩ hy
  have hb := h.bhe_eq g hs hW hWc ht hmem
  have hmu := word_mean_eq g q hyH
  have key' : r.survivorMean o.a q b C t (o.f y) =
      o.a.harmonic q C (o.f y) - lHarm q o.a.ρ (Rt o) o.location y +
        (lHarm q o.a.ρ (Rt o) (relMark r o.a (Θo o r.W) (Ao o r.W) t)
            (fwdMap (Do o r) (Uo o r.W t) y) -
          chi q * (QuantumZipper.logDerivFwd (Do o r) (Uo o r.W t) y).im) +
        poleInt (Do o r) o.z (o.a.strength q) b (Uo o r.W t) y := key
  have hF' : greenPot (Do o r) (QuantumZipper.H.indicator
        (QuantumZipper.K3.greenDensity (Fo g q b).f)) (Uo o r.W t) y =
      (Fo g q b).f y + poleInt (Do o r) o.z (o.a.strength q) b (Uo o r.W t) y := hF
  have hchi : QuantumZipper.chiC q = chi q := rfl
  unfold meanF
  rw [couplingMean, hb, key', hF', cH, hmu, hchi]
  ring

end Reg

end IGBlueprint.Lib.N24_1Fin
