import IGBlueprint.Lib.N1_1StageMap
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N1_2Restart

/-!
# Node 1.1, step 2: the path of the stage of a curve is the curve

For a good chord `c` whose path `cf c` is a driven curve with infinite capacity lifetime, the
trace of the stage `stageE E x c` is the capacity reparametrization `capTrace (cf c)`
(`eta_stageE`), and the path of the stage is `c` (`path_stageE`). The two clocks differ by the
order isomorphism `clk` of `[0, 1]`: stage time `u` is capacity time `u/(1-u)`, which is time
`capInv (u/(1-u))` of `cf c`, which is time `v/(1+v)` of `c` for `v = capInv (u/(1-u))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-! ### The clock change -/

/-- Stage time `u` read as time of `c`. -/
def clk (γ : ℝ → ℂ) (u : ℝ) : ℝ :=
  if u < 1 then capInv γ (u / (1 - u)) / (1 + capInv γ (u / (1 - u))) else 1

theorem str_nonneg {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ u / (1 - u) :=
  div_nonneg hu.1 (by linarith [hu.2])

theorem str_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) : a / (1 - a) < b / (1 - b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sq_lt {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w) : v / (1 + v) < w / (1 + w) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

section Clock

variable {γ : ℝ → ℂ} (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤)
include hγ hL

theorem capInv_lt {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s') : capInv γ s < capInv γ s' :=
  hγ.capInv_lt_capInv hs hss' (by rw [hL]; exact ENNReal.ofReal_lt_top)

theorem clk_lt_one {u : ℝ} (hu : u < 1) : clk γ u < 1 := by
  rw [clk, if_pos hu]
  exact (stretch_mem (capInv_nonneg γ _)).2

theorem clk_mem {u : ℝ} (hu : u ∈ unitInterval) : clk γ u ∈ unitInterval := by
  rcases hu.2.lt_or_eq with h | h
  · rw [clk, if_pos h]
    exact ⟨(stretch_mem (capInv_nonneg γ _)).1, (stretch_mem (capInv_nonneg γ _)).2.le⟩
  · rw [clk, if_neg (not_lt.2 h.ge)]
    exact ⟨zero_le_one, le_rfl⟩

theorem clk_strictMonoOn : StrictMonoOn (clk γ) unitInterval := by
  intro a ha b hb hab
  rcases hb.2.lt_or_eq with hb1 | hb1
  · have ha1 : a < 1 := hab.trans hb1
    rw [clk, if_pos ha1, clk, if_pos hb1]
    exact sq_lt (capInv_nonneg γ _)
      (capInv_lt hγ hL (str_nonneg ⟨ha.1, ha1⟩) (str_lt ha.1 hab hb1))
  · rw [hb1] at hab ⊢
    have e1 : clk γ 1 = 1 := by rw [clk, if_neg (lt_irrefl 1)]
    rw [e1]
    exact clk_lt_one hγ hL hab

theorem clk_surj {v : ℝ} (hv : v ∈ unitInterval) : ∃ u ∈ unitInterval, clk γ u = v := by
  rcases hv.2.lt_or_eq with h | h
  · set w := v / (1 - v) with hw
    have hw0 : 0 ≤ w := str_nonneg ⟨hv.1, h⟩
    set s := capClock γ w with hs
    have hs0 : 0 ≤ s := hγ.capClock_nonneg hw0
    have hu := stretch_mem hs0
    refine ⟨s / (1 + s), ⟨hu.1, hu.2.le⟩, ?_⟩
    rw [clk, if_pos hu.2]
    have e1 : s / (1 + s) / (1 - s / (1 + s)) = s := by
      field_simp
      ring
    rw [e1, hγ.capInv_eq hw0, hw]
    field_simp
    ring
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [clk, if_neg (lt_irrefl 1), h]

end Clock

/-! ### The trace and the path of the stage -/

theorem eta_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) (x : ℝ) : (stageE E x c).η = capTrace (cf c) := by
  have hη : IsGeneratingTrace (WE E c) ⊤ (capTrace (cf c)) := by
    rw [WE_eq hcE hd hL]
    exact Sec7.R7Aux131.isGeneratingTrace_top_of_capLife_eq_top hd hL
  have hdt := InteractingSLE.LP.drivingTrace_eq hη (continuous_WE E c).continuousOn
    (WE_zero hcE hd hL) (fun _ _ => rfl)
  have hc : Continuous (capTrace (cf c)) :=
    continuousOn_univ.1 (hη.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have e : (fun t : ℝ≥0 => capTrace (cf c) (min (t : ℝ≥0∞) ⊤).toNNReal) = capTrace (cf c) :=
    funext fun t => by rw [min_eq_left le_top, ENNReal.toNNReal_coe]
  show StageLaw.creg (InteractingSLE.LP.drivingTrace ((⊤ : ℝ≥0∞), WE E c)).2 = _
  rw [hdt]
  exact (congrArg StageLaw.creg e).trans (StageLaw.creg_eq hc)

theorem fromTime_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) (x : ℝ) {u : ℝ}
    (hu : u ∈ unitInterval) : (stageE E x c).fromTime u = c.run (clk (cf c) u) := by
  unfold Stage.fromTime
  split_ifs with h
  · rw [eta_stageE hcE hd hL x]
    have hs : 0 ≤ u / (1 - u) := str_nonneg ⟨hu.1, h⟩
    show pt (cf c (capInv (cf c) ((u / (1 - u)).toNNReal : ℝ))) = _
    rw [Real.coe_toNNReal _ hs, clk, if_pos h]
    exact pt_value_run hg.2.2 (stretch_mem (capInv_nonneg (cf c) _))
  · rw [clk, if_neg h]
    have hl : (stageE E x c).life = ⊤ := rfl
    simp only [Stage.endPoint, hl, ↓reduceIte]
    exact hg.1.2.1.symm

/-- **The path of the stage of a curve is the curve.** -/
theorem path_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) (x : ℝ) :
    (stageE E x c).path = c := by
  have hm : StrictMono fun u : unitInterval =>
      (⟨clk (cf c) u, clk_mem hd hL u.2⟩ : unitInterval) :=
    fun a b hab => clk_strictMonoOn hd hL a.2 b.2 hab
  have hs : Function.Surjective fun u : unitInterval =>
      (⟨clk (cf c) u, clk_mem hd hL u.2⟩ : unitInterval) := fun v => by
    obtain ⟨u, hu, huv⟩ := clk_surj hd hL v.2
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  set e := StrictMono.orderIsoOfSurjective _ hm hs
  have he : ∀ u, (e u : ℝ) = clk (cf c) u := fun u => rfl
  let q : RawCurve := c.rep.comp ⟨e, e.continuous⟩
  have hq : ∀ u : unitInterval, q u = (stageE E x c).fromTime u := fun u => by
    rw [fromTime_stageE hcE hg hd hL x u.2, ← he, N1_2.run_eq_rep]
    rfl
  show Curve.ofFun (stageE E x c).fromTime = c
  rw [N1_2.ofFun_eq_ofRaw hq]
  have h1 : Curve.ofRaw q = Curve.ofRaw c.rep :=
    Quot.sound (r := fun f g : RawCurve => matchCost f g = 0)
      (N1_2.matchCost_eq_zero_of e fun u => rfl)
  rw [h1]
  exact N1_2.ofRaw_rep (N4_3Rep.hasRep c)

/-- **The law of the path of the stage.** If almost every curve lies in `E`, is good and has
infinite capacity lifetime, the image law of the stage map has path law `μ`. -/
theorem hasLawOn_stageE {μ : Measure Curve} {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ)
    (h : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ capLife (cf c) = ⊤) :
    HasLawOn (μ.map (stageE E x)) Stage.path μ := by
  have hX := measurable_stageE hE hd x
  have hgen : ∀ᵐ c ∂μ, (stageE E x c).generated ∧ (stageE E x c).path = c := by
    filter_upwards [h] with c ⟨hcE, hg, hL⟩
    exact ⟨generated_stageE hcE (hd c hcE) hL (cf_props hg.1 hg.2.2).2.2.2 x,
      path_stageE hcE hg (hd c hcE) hL x⟩
  have hgood : ∀ᵐ a ∂(μ.map (stageE E x)), a ∈ PathMeasurable.good :=
    (ae_map_iff hX.aemeasurable PathMeasurable.measurableSet_good).2
      (hgen.mono fun c hc => PathMeasurable.good_of_generated hc.1)
  have hae : Stage.path =ᵐ[μ.map (stageE E x)] fun a => Curve.ofRaw (PathMeasurable.raw a) :=
    hgood.mono fun a ha => PathMeasurable.path_eq_raw ha
  refine ⟨PathMeasurable.measurable_path'.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae, Measure.map_map PathMeasurable.measurable_path' hX]
  conv_rhs => rw [← Measure.map_id (μ := μ)]
  refine Measure.map_congr ?_
  filter_upwards [hgen] with c hc
  show Curve.ofRaw (PathMeasurable.raw (stageE E x c)) = c
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hc.1)]
  exact hc.2

end IGBlueprint.Lib.N1_1
