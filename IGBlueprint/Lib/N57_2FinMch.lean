import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N49_1FinRml
import IGBlueprint.Lib.N23_1FinEvent
import IGBlueprint.Lib.N4_6RandomMap

/-!
# Node 57.2: the lifted inverse chart depends measurably on the path and the time

`ph_read`: the lift is the sum of the logarithmic increments along the segment from zero, so it is a measurable function of the path and the time.
`map_meas`: the image of a random curve under the chart at a random time is a random curve.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cts dW dW_eq meas_enc_W)
open IGBlueprint.Lib.N23_1Fin (AllGen logIncr logIncr_eq)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverLog radialCoverLog_spec)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval diskInvRead measurable_diskInvRead)
open InteractingSLE.Sec2.Assembly (enc)
open IGBlueprint.Lib.N59_2Fin (wc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

section
attribute [-instance] IGBlueprint.curveTopology
theorem meas_ofRaw : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable
end

theorem meas_logIncr {X : Type} [MeasurableSpace X] {f : X → ℝ≥0 → ℂ} (h : ∀ r, Measurable fun x => f x r) (t : ℝ≥0) :
    Measurable fun x => logIncr (f x) t := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ => Measurable.stronglyMeasurable ?_).measurable
  exact Finset.measurable_sum _ fun i _ => Complex.measurable_log.comp ((h _).div (h _))

/-- The driver at a time. -/
def Wr (p : Radial × ℝ≥0) : ℝ := dW p.1 p.2

theorem meas_Wr : Measurable Wr := measurable_decodeAngle_eval.comp ((meas_enc_W.comp measurable_fst).prodMk measurable_snd)

/-- The point of the disk. -/
def Zr (w : ℂ) (p : Radial × ℝ≥0) : ℂ := Complex.exp (Complex.I * (w + Wr p))

theorem meas_Zr (w : ℂ) : Measurable (Zr w) :=
  Complex.measurable_exp.comp (measurable_const.mul (measurable_const.add (Complex.measurable_ofReal.comp meas_Wr)))

/-- The radial ratio along the segment. -/
def Qr (w : ℂ) (p : Radial × ℝ≥0) (r : ℝ≥0) : ℂ :=
  if r = 0 then Complex.exp (-(p.2 : ℝ) : ℂ) else diskInvRead (enc p.1.W, (p.2, ((min (r:ℝ) 1 : ℝ) : ℂ) * Zr w p)) / (((min (r:ℝ) 1 : ℝ) : ℂ) * Zr w p)

theorem meas_Qr (w : ℂ) (r : ℝ≥0) : Measurable fun p => Qr w p r := by
  unfold Qr
  by_cases h : r = 0
  · simp only [h, if_true]
    exact Complex.measurable_exp.comp (Complex.measurable_ofReal.comp measurable_snd.coe_nnreal_real).neg
  · simp only [h, if_false]
    have h1 : Measurable fun p => ((min (r:ℝ) 1 : ℝ) : ℂ) * Zr w p := measurable_const.mul (meas_Zr w)
    exact (measurable_diskInvRead.comp ((meas_enc_W.comp measurable_fst).prodMk (measurable_snd.prodMk h1))).div h1

/-- The lift of the chart, read from the path and the time. -/
def Pr (w : ℂ) (p : Radial × ℝ≥0) : ℂ := (w + Wr p) - Complex.I * (logIncr (Qr w p) 1 - (p.2 : ℝ)) - dW p.1 0

theorem meas_Pr (w : ℂ) : Measurable (Pr w) := by
  have h0 : Measurable fun p : Radial × ℝ≥0 => dW p.1 0 := meas_Wr.comp (measurable_fst.prodMk measurable_const)
  exact ((measurable_const.add (Complex.measurable_ofReal.comp meas_Wr)).sub (measurable_const.mul
    ((meas_logIncr (meas_Qr w) 1).sub (Complex.measurable_ofReal.comp measurable_snd.coe_nnreal_real)))).sub (Complex.measurable_ofReal.comp h0)

theorem ph_read {r : Radial} (h : Cts r) (hA : AllGen r.W) {T : ℝ≥0} {w : ℂ} (hw : 0 < w.im) : ph r.W T w = Pr w (r, T) := by
  have eW : Wr (r, T) = r.W T := by unfold Wr; rw [dW_eq h]
  set ζ := Zr w (r, T) with hζ
  have eζ : ζ = Complex.exp (Complex.I * (w + r.W T)) := by rw [hζ]; unfold Zr; rw [eW]
  have hζ0 : ζ ≠ 0 := by rw [eζ]; exact Complex.exp_ne_zero _
  have hζ1 : ‖ζ‖ < 1 := by
    rw [eζ, N23_1Fin.norm_exp_I_mul, Real.exp_lt_one_iff]
    simpa using hw
  obtain ⟨c1, c2, c3⟩ := radialCoverLog_spec hA.cont (hA.gen0 T)
  let m : ℝ≥0 → ℝ := fun r => min (r:ℝ) 1
  have hm0 : ∀ r, 0 ≤ m r := fun r => le_min r.2 zero_le_one
  have hm1 : ∀ r, m r ≤ 1 := fun r => min_le_right _ _
  have hD : ∀ r, ((m r : ℝ) : ℂ) * ζ ∈ D := fun r => by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm0 r)]
    nlinarith [hm0 r, hm1 r, norm_nonneg ζ]
  let L : ℝ≥0 → ℂ := fun y => radialCoverLog r.W T (((m y : ℝ) : ℂ) * ζ)
  have hL : Continuous L := by
    refine c1.comp_continuous (f := fun y : ℝ≥0 => ((m y : ℝ) : ℂ) * ζ) ?_ fun y => subset_closure (hD y)
    exact (Complex.continuous_ofReal.comp (NNReal.continuous_coe.min continuous_const)).mul continuous_const
  have he : ∀ r', Complex.exp (L r') = Qr w (r, T) r' := fun r' => by
    show Complex.exp (radialCoverLog r.W T (((m r' : ℝ) : ℂ) * ζ)) = _
    unfold Qr
    by_cases h0 : r' = 0
    · rw [ite_eq_left h0]
      have : m r' = 0 := by show min ((r' : ℝ≥0) : ℝ) 1 = 0; rw [h0]; simp
      rw [this, Complex.ofReal_zero, zero_mul, c2]
    · rw [ite_eq_right h0]
      have hmp : 0 < m r' := lt_min (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)) one_pos
      have hne : ((m r' : ℝ) : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hmp.ne') hζ0
      rw [c3 _ (subset_closure (hD r')), ite_eq_right hne]
      unfold diskInvRead
      rw [ite_eq_left (show ((min ((r' : ℝ≥0) : ℝ) 1 : ℝ) : ℂ) * Zr w (r, T) ∈ D from hD r')]
      show _ = radialInv (decodeAngle (enc r.W)) T _ / _
      rw [decodeAngle_enc h.1]
  have key := logIncr_eq hL he 1
  have e1 : L 1 = radialCoverLog r.W T ζ := by
    show radialCoverLog r.W T (((m 1 : ℝ) : ℂ) * ζ) = _
    have : m 1 = 1 := by show min ((1 : ℝ≥0) : ℝ) 1 = 1; simp
    rw [this, Complex.ofReal_one, one_mul]
  have e0 : L 0 = (-(T : ℝ) : ℂ) := by
    show radialCoverLog r.W T (((m 0 : ℝ) : ℂ) * ζ) = _
    have : m 0 = 0 := by show min ((0 : ℝ≥0) : ℝ) 1 = 0; simp
    rw [this, Complex.ofReal_zero, zero_mul, c2]
  unfold Pr ph radialCoverInv
  rw [key, e1, e0, eW, dW_eq h, ← eζ]
  ring

/-- **The image of a random curve under the chart at a random time.** -/
theorem map_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} (hR : Measurable R) {T : Ω → ℝ≥0} (hT : AEMeasurable T P)
    (hg : ∀ᵐ ω ∂P, Cts (R ω) ∧ AllGen (R ω).W) {Y : Ω → Curve} (hY : AEMeasurable Y P) (hs : ∀ᵐ ω ∂P, (Y ω).trace ⊆ closure half) :
    AEMeasurable (fun ω => (Y ω).map (Ph (R ω).W (T ω))) P := by
  set T1 := hT.mk T
  set Y1 := hY.mk Y
  have hT1 : Measurable T1 := hT.measurable_mk
  have hY1 : Measurable Y1 := hY.measurable_mk
  have hall : ∀ᵐ ω ∂P, (Cts (R ω) ∧ AllGen (R ω).W) ∧ T ω = T1 ω ∧ Y ω = Y1 ω ∧ (Y ω).trace ⊆ closure half := by
    filter_upwards [hg, hT.ae_eq_mk, hY.ae_eq_mk, hs] with ω a b c d using ⟨a, b, c, d⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hin : ∀ ω, ω ∉ N → (Cts (R ω) ∧ AllGen (R ω).W) ∧ T ω = T1 ω ∧ Y ω = Y1 ω ∧ (Y ω).trace ⊆ closure half := fun ω h => by
    by_contra hn; exact h (hN hn)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  let Φ : Ω → C(closure half, Sph) := fun ω => if h : ω ∉ N then ⟨fun x => Ph (R ω).W (T1 ω) x, continuousOn_iff_continuous_domRestrict.1 (Ph_cont (hin ω h).1.2)⟩
    else ContinuousMap.const _ pole
  have hΦ1 : ∀ ω, ω ∉ N → ∀ x, Φ ω x = Ph (R ω).W (T1 ω) x := fun ω h x => by
    have : Φ ω = ⟨fun x => Ph (R ω).W (T1 ω) x, continuousOn_iff_continuous_domRestrict.1 (Ph_cont (hin ω h).1.2)⟩ := dite_eq_left h
    rw [this]; rfl
  have hΦ2 : ∀ ω, ω ∈ N → ∀ x, Φ ω x = pole := fun ω h x => by
    have : Φ ω = ContinuousMap.const _ pole := dite_eq_right (not_not.2 h)
    rw [this]; rfl
  have hint : ∀ x : closure half, x.1 ∈ half → Measurable fun ω => Φ ω x := fun x hx => by
    have hw := half_wc hx
    have e : (fun ω => Φ ω x) = fun ω => if ω ∈ N then pole else wp (Pr (wc x.1) (R ω, T1 ω)) := by
      funext ω
      by_cases h : ω ∈ N
      · rw [hΦ2 ω h, ite_eq_left h]
      · rw [hΦ1 ω h, ite_eq_right h, ← ph_read (hin ω h).1.1 (hin ω h).1.2 hw]
        unfold Ph; rw [ite_eq_right (half_ne hx)]
    rw [e]
    exact Measurable.ite hNm measurable_const (wp_cont.measurable.comp ((meas_Pr _).comp (hR.prodMk hT1)))
  have hΦm : Measurable Φ := by
    let _ : CompactSpace (closure half) := isCompact_iff_compactSpace.1 hK
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    obtain ⟨q, hq, hql⟩ := mem_closure_iff_seq_limit.1 x.2
    let q' : ℕ → closure half := fun k => ⟨q k, subset_closure (hq k)⟩
    have hq' : Tendsto q' atTop (𝓝 x) := tendsto_subtype_rng.2 hql
    exact measurable_of_tendsto_metrizable (fun k => hint (q' k) (hq k)) (tendsto_pi_nhds.2 fun ω => ((Φ ω).continuous.tendsto x).comp hq')
  have hfin : Measurable fun ω => Curve.ofRaw (N4_6RandomMap.rawImage (Φ ω) (Y1 ω)) :=
    meas_ofRaw.comp ((N4_6RandomMap.measurable_rawImage hK ⟨pole, N17_2Chart.pole_mem⟩).comp (hΦm.prodMk hY1))
  refine ⟨_, hfin, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω
  obtain ⟨a, b, c, d⟩ := hin ω hω
  rw [N4_6RandomMap.rawImage_eq (F := Ph (R ω).W (T1 ω)) hK (Ph_cont a.2) (fun z => hΦ1 ω hω z) (c ▸ d), b, c]

end IGBlueprint.Lib.N57_2Fin
