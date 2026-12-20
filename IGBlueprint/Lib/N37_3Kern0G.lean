import IGBlueprint.Lib.N37_3Kern0

/-!
# Node 37.3, kernel assembly for `u₀`: the conditional law of the active field

For a measurable stage graph `G` of the IG I coupling whose driver and marks are continuous
for every field and whose driver starts at `0`, and every record stop `S` of the stage law, the
active field at the stop has, given the stopped stage on `{S < life}`, the law
`gffLaw hWin (meanK k w a)` (`given_u0`).

The proof moves to the space of the IG I experiment: `S` is replaced by a measurable version
(`recordStop_congr`), which is a stopping time of the driving filtration
(`isStoppingTime_of_recordStop`); `setIntegral_stopped_cexp` gives the conditional
characteristic functional against every event of the stopped stage; `given_of_setIntegral_exp`
converts it into `Given`. Measurability of the active field at the stop is `measurable_active`
(Leo's measurable Loewner charts at a random time).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3K0

open IGBlueprint
open InteractingSLE (Chart)

/-! ### `Given` up to null sets -/

theorem given_congrK0 {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} {Z Z' : Ω → X} {F F' : Ω → Y} {K : X → Measure Y} (hZ : Z =ᵐ[Q] Z')
    (hF : F =ᵐ[Q] F') (h : Given Q Z' F' K) : Given Q Z F K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : Q.map Z = Q.map Z' := Measure.map_congr hZ
  refine ⟨h1.congr hZ.symm, h2.congr hF.symm, hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have e1 : Q {ω | Z ω ∈ A ∧ F ω ∈ B} = Q {ω | Z' ω ∈ A ∧ F' ω ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hZ, hF] with ω h1 h2
    simp only [eq_iff_iff]
    show (Z ω ∈ A ∧ F ω ∈ B) ↔ (Z' ω ∈ A ∧ F' ω ∈ B)
    rw [h1, h2]
  have hs : (Z ⁻¹' A : Set Ω) =ᵐ[Q] (Z' ⁻¹' A : Set Ω) := by
    filter_upwards [hZ] with ω h1
    simp only [eq_iff_iff]
    show Z ω ∈ A ↔ Z' ω ∈ A
    rw [h1]
  rw [e1, h5 A B hA hB, setLIntegral_congr hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hZ] with ω h1
  rw [h1]

/-- A record stop stays one when changed on a null set. -/
theorem recordStop_congr {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace ι] [LE ι] {P : Measure Ω} {past : Ω → ι → H} {τ τ' : Ω → ι}
    (h : RecordStop P past τ) (hτ' : AEMeasurable τ' P) (he : τ =ᵐ[P] τ') :
    RecordStop P past τ' := by
  refine ⟨hτ', fun t => ?_⟩
  obtain ⟨B, hB, hAB⟩ := h.2 t
  refine ⟨B, hB, ?_⟩
  filter_upwards [hAB, he] with ω h1 h2
  have : (τ ω ≤ t) ↔ ω ∈ B := h1
  show τ' ω ≤ t ↔ ω ∈ B
  rw [← h2]
  exact this


/-! ### The active field at a measurable stop is measurable -/

theorem measurable_W_min {G : HField → Stage} (hGm : Measurable G) (hW : ∀ g, Continuous (G g).W)
    {s : HField → ℝ≥0} (hs : Measurable s) (t : ℝ≥0) :
    Measurable fun g => (G g).W (min t (s g)) := by
  have hu : Measurable (Function.uncurry fun (r : ℝ≥0) (g : HField) => (G g).W r) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => hW g)
      (fun r => (N37_3Stage.measurable_W_at r).comp hGm)
  exact hu.comp ((measurable_const.min hs).prodMk measurable_id)

/-- **The active field at a measurable stop of a stage graph with continuous drivers.** -/
theorem measurable_active {G : HField → Stage} (hGm : Measurable G)
    (hW : ∀ g, Continuous (G g).W) (hW0 : ∀ g, (G g).W 0 = 0) {s : HField → ℝ≥0}
    (hs : Measurable s) (q : ℝ) :
    Measurable fun g => (G g).active q g (s g) := by
  have hWr : ∀ g, Continuous (G g).toDrive.realDriver := fun g =>
    (hW g).comp continuous_real_toNNReal
  have hW0' : ∀ g, (G g).toDrive.realDriver 0 = 0 := fun g => by
    simp [Drive.realDriver, hW0]
  have hWs' : ∀ t, Measurable (Chart.stoppedDrv (fun t g => (G g).W t) s t) :=
    measurable_W_min hGm hW hs
  have hdom : ∀ z, MeasurableSet {g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom} :=
    Chart.measurableSet_mem_dom_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hfwd : ∀ z, Measurable ({g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom}.indicator
      fun g => (N37_3.lchart (G g).toDrive.realDriver (s g)).1 z) :=
    Chart.measurable_indicator_fwd_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hlift : ∀ z, Measurable ({g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom}.indicator
      fun g => (N37_3.lchart (G g).toDrive.realDriver (s g)).2.2 z) :=
    Chart.measurable_indicator_lift_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hc := fun g => N37_3.isConformal_lchart (hWr g) (hW0' g) (s g).2
  have hT := @Chart.measurable_chartTransport_random' HField _
    (fun g => N37_3.lchart (G g).toDrive.realDriver (s g)) hc hdom hfwd hlift
    (fun g => Chart.continuousOn_lift_loewner (hWr g) (hW0' g) (s g).2)
    (fun g => g) measurable_id 1 0 (chi q)
  have e : (fun g => (G g).active q g (s g)) =
      fun g => Chart.chartTransport (hc g) 1 0 (chi q) g :=
    funext fun g => N37_3.active_eq (G g) (hWr g) (hW0' g) q g (s g)
  rw [e]
  exact hT

/-! ### The stopped stage -/

theorem lifeT_stopped (a : Stage) (s : ℝ≥0) : lifeT (RootData.stopped a s) = s := by
  simp [lifeT, RootData.stopped]

theorem continuous_stopped_W {a : Stage} (h : Continuous a.W) (s : ℝ≥0) :
    Continuous (RootData.stopped a s).W :=
  h.comp (continuous_const.min continuous_id)

theorem continuous_stopped_V {a : Stage} (h : ∀ e i, Continuous (a.V e i)) (s : ℝ≥0) :
    ∀ e i, Continuous ((RootData.stopped a s).V e i) := fun e i =>
  (h e i).comp (continuous_const.min continuous_id)

/-- The mean of the stopped stage pairs with tests as any bounded harmonic extension of the
centred marks at the stop. -/
theorem integral_meanK_stopped {k : ℝ} {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ e i, Continuous (a.V e i)) (s : ℝ≥0) {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR
        (fun i => a.toDrive.left w i s - a.W s) (fun j => a.toDrive.right w j s - a.W s))
      (InteractingSLE.forceJumpSet (fun i => a.toDrive.left w i s - a.W s)
        (fun j => a.toDrive.right w j s - a.W s)) u) (φ : HTest) :
    ∫ z, meanK k w (RootData.stopped a s) z * φ z = ∫ z, u z * φ z := by
  refine integral_eq_of_eqOn (eqOn_meanK (continuous_stopped_W hW s)
    (continuous_stopped_V hV s) ?_) φ
  rw [lifeT_stopped]
  have e1 : ∀ i, (RootData.stopped a s).toDrive.left w i s = a.toDrive.left w i s := fun i => by
    simp [RootData.stopped, Drive.left]
  have e2 : ∀ j, (RootData.stopped a s).toDrive.right w j s = a.toDrive.right w j s := fun j => by
    simp [RootData.stopped, Drive.right]
  have e3 : (RootData.stopped a s).W s = a.W s := by
    simp [RootData.stopped, Drive.stopW]
  simp only [e1, e2, e3]
  exact hu


/-! ### The conditional law at a record stop -/

/-- **The conditional law of the active field at a record stop, for the mean `u₀` of the word.**
For a measurable stage graph `G` of IG I's coupling whose drivers and marks are continuous and
start at `0` for every field, the active field at a record stop `S` has, given the stopped stage
on `{S < life}`, the law `gffLaw hWin (meanK k w a)` of the stopped stage `a`. -/
theorem given_u0 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {d : RootData}
    {G : HField → Stage} (hGm : Measurable G) (hW : ∀ g, Continuous (G g).W)
    (hV : ∀ g e i, Continuous ((G g).V e i)) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled k w, G a.2 = a.1)
    (htr : ∀ᵐ g ∂gffLaw hWin (w.mean k), d.trace (G g))
    {S : Stage → ℝ≥0} (hS : RecordStop ((gffLaw hWin (w.mean k)).map G) RootData.history S) :
    Given ((gffLaw hWin (w.mean k)).restrict {g | (S (G g) : ℝ≥0∞) < (G g).life})
      (fun g => RootData.stopped (G g) (S (G g))) (fun g => (G g).active k g (S (G g)))
      (fun a => gffLaw hWin (meanK k w a)) := by
  haveI hPp : IsProbabilityMeasure (gffLaw hWin (w.mean k)) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3.locInt_mean k w)
  -- the experiment of IG I's coupling
  obtain ⟨e, X, h, ⟨hXm, ⟨F𝓕, B, hP'⟩, hfr⟩, -, hlaw⟩ := N37_3.coupled_spec hk hw.1
  haveI := hP'.1
  have hhm : Measurable h := hP'.2.1.2.1
  have hPh : e.law.map h = gffLaw hWin (w.mean k) := by
    have h1 := N37_3.coupled_snd hk hw.1
    rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)] at h1
    exact h1
  have hAX : ∀ᵐ ω ∂e.law, G (h ω) = X ω := by
    rw [← hlaw] at hGX
    exact ae_of_ae_map (hXm.prodMk hhm).aemeasurable hGX
  have hPe : ∀ {p : HField → Prop}, (∀ᵐ g ∂gffLaw hWin (w.mean k), p g) →
      ∀ᵐ ω ∂e.law, p (h ω) := fun {p} hp => by
    rw [← hPh] at hp
    exact ae_of_ae_map hhm.aemeasurable hp
  -- a measurable version of the stop
  obtain ⟨S', hS'm, hSS'⟩ := hS.1
  have hSS : ∀ᵐ g ∂gffLaw hWin (w.mean k), S (G g) = S' (G g) :=
    ae_of_ae_map hGm.aemeasurable hSS'
  have hPG : (gffLaw hWin (w.mean k)).map G = e.law.map X := by
    rw [← hPh, Measure.map_map hGm hhm]
    exact Measure.map_congr hAX
  have hS'rec : RecordStop (e.law.map X) RootData.history S' := by
    rw [← hPG]
    exact recordStop_congr hS hS'm.aemeasurable hSS'
  have hL'm : MeasurableSet {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hS'm.comp hGm))
      (PathMeasurable.measurable_life.comp hGm)
  have hLL : ({g | (S (G g) : ℝ≥0∞) < (G g).life} : Set HField) =ᵐ[gffLaw hWin (w.mean k)]
      {g | (S' (G g) : ℝ≥0∞) < (G g).life} := by
    filter_upwards [hSS] with g hg
    refine propext ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h1' : (S (G g) : ℝ≥0∞) < (G g).life := h1
      show (S' (G g) : ℝ≥0∞) < (G g).life
      rw [← hg]
      exact h1'
    · have h1' : (S' (G g) : ℝ≥0∞) < (G g).life := h1
      show (S (G g) : ℝ≥0∞) < (G g).life
      rw [hg]
      exact h1'
  rw [Measure.restrict_congr_set hLL]
  have hZZ : (fun g => RootData.stopped (G g) (S (G g))) =ᵐ[(gffLaw hWin (w.mean k)).restrict
      {g | (S' (G g) : ℝ≥0∞) < (G g).life}] fun g => RootData.stopped (G g) (S' (G g)) :=
    ae_restrict_of_ae (hSS.mono fun g hg => by simp only [hg])
  have hFF : (fun g => (G g).active k g (S (G g))) =ᵐ[(gffLaw hWin (w.mean k)).restrict
      {g | (S' (G g) : ℝ≥0∞) < (G g).life}] fun g => (G g).active k g (S' (G g)) :=
    ae_restrict_of_ae (hSS.mono fun g hg => by simp only [hg])
  refine given_congrK0 hZZ hFF ?_
  -- a measurable version of the stopped stage
  obtain ⟨hin, f, hf, hfe⟩ := N37_3Rec.recovers_stopped (P := gffLaw hWin (w.mean k)) hGm htr
    (S := S') hS'm.aemeasurable
  have hZ'ae : AEMeasurable (fun g => RootData.stopped (G g) (S' (G g)))
      ((gffLaw hWin (w.mean k)).restrict {g | (S' (G g) : ℝ≥0∞) < (G g).life}) :=
    (hf.comp_aemeasurable hin).congr hfe
  obtain ⟨Z, hZm, hZe⟩ := hZ'ae
  refine given_congrK0 hZe (Filter.EventuallyEq.refl _ _) ?_
  have hFm : Measurable fun g => (G g).active k g (S' (G g)) :=
    measurable_active hGm hW hW0 (hS'm.comp hGm) k
  refine N37_3.given_of_setIntegral_exp hZm hFm (measurable_kernel k w)
    (fun a => N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_meanK k w a)) ?_
  intro Φ E hE
  have hce : ∀ a, ∫ T, Complex.exp (Complex.I * (T Φ : ℂ)) ∂gffLaw hWin (meanK k w a) =
      Complex.exp (Complex.I * ((∫ z, meanK k w a z * Φ z : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) Φ Φ : ℝ) : ℂ)) :=
    fun a => N37_3.integral_exp_gffLaw (locInt_meanK k w a) Φ
  simp_rw [hce]
  have hT : MeasurableSet (Z ⁻¹' E ∩ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life}) :=
    (hZm hE).inter hL'm
  have hm1 : Measurable fun g : HField =>
      Complex.exp (Complex.I * (((G g).active k g (S' (G g))) Φ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      ((LQGMetric.measurable_distOn_apply Φ).comp hFm)))
  have hm2 : Measurable fun g : HField =>
      Complex.exp (Complex.I * ((∫ z, meanK k w (Z g) z * Φ z : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) Φ Φ : ℝ) : ℂ)) :=
    Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_integral_meanK k w Φ).comp hZm))).sub measurable_const)
  rw [Measure.restrict_restrict (hZm hE), ← hPh,
    setIntegral_map hT hm1.aestronglyMeasurable hhm.aemeasurable,
    setIntegral_map hT hm2.aestronglyMeasurable hhm.aemeasurable]
  -- the stop on the experiment
  have r := N2_2.recordedDrive_of_coupling hP'
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hk hw hP' r
  have hgood' : ∀ᵐ ω ∂e.law, Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧ (X ω).generated := by
    filter_upwards [hAX, hfr] with ω hω hf
    exact ⟨hω ▸ hW (h ω), hω ▸ hW0 (h ω), hf.2⟩
  have hgood : ∀ᵐ ω ∂e.law, (X ω).toDrive.frozen w ∧ (X ω).generated ∧ (X ω).W 0 = 0 := by
    filter_upwards [hAX, hfr] with ω hω hf
    exact ⟨hf.1, hf.2, hω ▸ hW0 (h ω)⟩
  have hτ := N37_3.isStoppingTime_of_recordStop hXm r hgood' hS'm hS'rec
  have hRζ : ∀ᵐ ω ∂e.law, (∀ n, (R n ω : ℝ≥0∞) < (X ω).life) ∧
      Tendsto (fun n => (R n ω : ℝ≥0∞)) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω h1
    exact ⟨fun n => (h1.2.1 n).1, h1.2.2⟩
  have hA : ∀ ω, Continuous (G (h ω)).toDrive.realDriver := fun ω =>
    (hW _).comp continuous_real_toNNReal
  have hAm : ∀ t, Measurable fun ω => (G (h ω)).W t := fun t =>
    (N37_3Stage.measurable_W_at t).comp (hGm.comp hhm)
  have hstop := N37_3.setIntegral_stopped_cexp hP'.2.1 r hRst hRζ hτ hgood hA (fun ω => hW0 _)
    hAm hAX Φ hE
  have hZe' : ∀ᵐ ω ∂e.law, h ω ∈ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life} →
      RootData.stopped (G (h ω)) (S' (G (h ω))) = Z (h ω) :=
    hPe ((ae_restrict_iff' hL'm).1 hZe)
  have hset : (h ⁻¹' (Z ⁻¹' E ∩ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life}) : Set e.space)
      =ᵐ[e.law] ({ω | RootData.stopped (G (h ω))
          ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ∈ E} ∩
        {ω | ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)) : ℝ≥0∞) < (X ω).life}) := by
    filter_upwards [hAX, hZe'] with ω hω hz
    refine propext ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 : Z (h ω) ∈ E := hx.1
      have h2 : (S' (G (h ω)) : ℝ≥0∞) < (G (h ω)).life := hx.2
      refine ⟨?_, ?_⟩
      · show RootData.stopped (G (h ω)) ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ∈ E
        rw [WithTop.untopD_coe, ← hω, hz h2]
        exact h1
      · show ((S' (X ω) : ℝ≥0) : ℝ≥0∞) < (X ω).life
        rw [← hω]
        exact h2
    · have h1 : RootData.stopped (G (h ω)) ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ∈ E :=
        hx.1
      have h2 : ((S' (X ω) : ℝ≥0) : ℝ≥0∞) < (X ω).life := hx.2
      have h2' : (S' (G (h ω)) : ℝ≥0∞) < (G (h ω)).life := by
        rw [hω]
        exact h2
      refine ⟨?_, h2'⟩
      show Z (h ω) ∈ E
      rw [← hz h2']
      rw [WithTop.untopD_coe, ← hω] at h1
      exact h1
  calc ∫ ω in h ⁻¹' (Z ⁻¹' E ∩ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life}),
        Complex.exp (Complex.I * (((G (h ω)).active k (h ω) (S' (G (h ω)))) Φ : ℂ)) ∂e.law
      = ∫ ω in h ⁻¹' (Z ⁻¹' E ∩ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life}),
          Complex.exp (Complex.I * (((G (h ω)).active k (h ω)
            ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)).untopD 0)) Φ : ℂ)) ∂e.law := by
        refine setIntegral_congr_ae (hhm hT) ?_
        filter_upwards [hAX] with ω hω _
        rw [WithTop.untopD_coe, hω]
    _ = _ := setIntegral_congr_set hset
    _ = _ := hstop
    _ = ∫ ω in h ⁻¹' (Z ⁻¹' E ∩ {g : HField | (S' (G g) : ℝ≥0∞) < (G g).life}),
          Complex.exp (Complex.I * ((∫ z, N37_3.markMean k w.ρL w.ρR (N37_3.dVL w X)
            (N37_3.dVR w X) (N37_3.dW X) ((((S' (X ω) : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω z *
              Φ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov QuantumZipper.H Φ Φ : ℝ) : ℂ)) ∂e.law :=
        (setIntegral_congr_set hset).symm
    _ = _ := by
        refine setIntegral_congr_ae (hhm hT) ?_
        filter_upwards [hAX, hZe'] with ω hω hz hx
        have h2 : (S' (G (h ω)) : ℝ≥0∞) < (G (h ω)).life := hx.2
        rw [← hz h2, WithTop.untopD_coe]
        have hW' : Continuous (X ω).W := hω ▸ hW (h ω)
        have hV' : ∀ e i, Continuous ((X ω).V e i) := hω ▸ hV (h ω)
        rw [hω, integral_meanK_stopped hW' hV' (S' (X ω))
          (N37_3.markMean_spec k w.ρL w.ρR (N37_3.dVL w X) (N37_3.dVR w X) (N37_3.dW X)
            (S' (X ω)) ω) Φ]
        rfl


/-! ### The kernel clause for `u₀` -/

/-- **The kernel clause of `RootData.graph` for the mean `u₀ = d.word.mean d.k`**, for a
measurable stage graph of IG I's coupling with continuous drivers and marks started at `0`,
given the trace almost surely and the energy clause of `carried` (`hAway`). The mean of the
kernel is `meanK`. -/
theorem kernel_u0 {d : RootData} (hk : 0 < d.k) (hw : d.word.ready)
    {G : HField → Stage} (hGm : Measurable G) (hW : ∀ g, Continuous (G g).W)
    (hV : ∀ g e i, Continuous ((G g).V e i)) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1)
    (htr : ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k), d.trace (G g))
    (hAway : ∀ S : Stage → ℝ≥0,
      RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) RootData.history S →
      ∀ᵐ a ∂((gffLaw hWin (d.word.mean d.k)).restrict
          {g | (S (G g) : ℝ≥0∞) < (G g).life}).map (fun g => RootData.stopped (G g) (S (G g))),
        awayEnergy (RootData.span a (lifeT a)) (meanK d.k d.word a -
          hvalue (a.active d.k (regular hWin (d.word.mean d.k)) (lifeT a)))) :
    d.kernel (d.word.mean d.k) G := by
  intro S hS
  have hrec := N37_3Rec.recovers_stopped hGm htr hS.1
  refine ⟨hrec, meanK d.k d.word, ?_, given_u0 hk hw hGm hW hV hW0 hGX htr hS⟩
  have hZ : AEMeasurable (fun g => RootData.stopped (G g) (S (G g)))
      ((gffLaw hWin (d.word.mean d.k)).restrict {g | (S (G g) : ℝ≥0∞) < (G g).life}) := by
    obtain ⟨hin, f, hf, hfe⟩ := hrec
    exact (hf.comp_aemeasurable hin).congr hfe
  have hc : ∀ᵐ a ∂((gffLaw hWin (d.word.mean d.k)).restrict
      {g | (S (G g) : ℝ≥0∞) < (G g).life}).map (fun g => RootData.stopped (G g) (S (G g))),
      N37_3Stage.DriveCont a := by
    refine (ae_map_iff hZ N37_3Stage.measurableSet_driveCont).2 (Eventually.of_forall fun g => ?_)
    exact ⟨continuous_stopped_W (hW g) _, continuous_stopped_V (hV g) _⟩
  filter_upwards [hAway S hS, hc] with a ha hca
  exact ⟨harmonic_meanK d.k d.word a, reflectsOn_meanK hca.1 hca.2 _, ha⟩

/-! ### A stage graph with continuous drivers for every field -/

/-- The zero stage. -/
def zStage : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

open scoped Classical in
/-- The graph with its driver started at `0` for every field. -/
def fix0 (G : HField → Stage) (g : HField) : Stage := if (G g).W 0 = 0 then G g else zStage

theorem measurable_fix0 {G : HField → Stage} (hG : Measurable G) : Measurable (fix0 G) := by
  classical
  have hs : MeasurableSet {g : HField | (G g).W 0 = 0} :=
    (N37_3Stage.measurable_W_at 0).comp hG (measurableSet_singleton 0)
  exact Measurable.ite hs hG measurable_const

theorem fix0_W0 (G : HField → Stage) (g : HField) : (fix0 G g).W 0 = 0 := by
  unfold fix0
  split_ifs with h
  · exact h
  · rfl

theorem fix0_cont {G : HField → Stage} (hc : ∀ g, N37_3Stage.DriveCont (G g)) (g : HField) :
    N37_3Stage.DriveCont (fix0 G g) := by
  unfold fix0
  split_ifs
  · exact hc g
  · exact ⟨continuous_const, fun _ _ => continuous_const⟩

theorem fix0_eq {G : HField → Stage} {g : HField} (h : (G g).W 0 = 0) : fix0 G g = G g := by
  unfold fix0
  rw [if_pos h]

/-- **The continuous stage graph.** IG I's coupled law has a measurable stage graph whose
drivers and marks are continuous for every field (Leo's field determination, read through
`N37_3Stage.stageOf`). -/
theorem exists_contGraph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, N37_3Stage.DriveCont (G g)) ∧
      ∀ᵐ a ∂coupled k w, G a.2 = a.1 := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := N37_3.coupled_spec hk hw
  have := hP
  obtain ⟨Φ, hΦm, hΦ⟩ :=
    InteractingSLE.Seal.Final.exists_measurable_lifetime_trace_eq_comp_field hk hw hC
  obtain ⟨Ψ, S, ηf, hΨm, hS, hΨ, hSg⟩ :=
    InteractingSLE.Exist.exists_fieldDetermination N37_3Stage.theorem12 N37_3Stage.theorem13
      hk hw hC
  have hpath := hC.1.2.2.2.2
  have hω : ∀ᵐ ω ∂e.law, N37_3Stage.stageOf w Ψ Φ (h ω) = X ω := by
    filter_upwards [hae, hΦ, hΨ, hpath] with ω hA hB hD hE
    exact N37_3Stage.stageOf_eq hA.1 hA.2 hE.1 hE.2.1 hE.2.2.1
      (fun t => hB.2 (X ω).η hA.2.1 t) ⟨hD.2.1, hD.2.2⟩
  have hG : Measurable (N37_3Stage.stageOf w Ψ Φ) := N37_3Stage.measurable_stageOf hΨm hΦm
  refine ⟨N37_3Stage.stageOf w Ψ Φ, hG, fun g => (N37_3Stage.stageOf_cont Ψ Φ g).1, ?_⟩
  rw [← hlaw]
  have hT : ∀ᵐ a ∂e.law.map fun ω => (X ω, h ω), a ∈ N37_3Stage.Agree (N37_3Stage.stageOf w Ψ Φ) := by
    refine (ae_map_iff hXh (N37_3Stage.measurableSet_agree hG)).2 ?_
    filter_upwards [hω] with ω hω
    rw [← hω]
    exact N37_3Stage.mem_agree_self (N37_3Stage.stageOf_cont Ψ Φ) (h ω)
  exact hT.mono fun a ha => N37_3Stage.eq_of_mem_agree (N37_3Stage.stageOf_cont Ψ Φ) ha

/-- **The continuous stage graph started at `0`**, when the driver of the coupled stage starts at
`0` almost surely. -/
theorem exists_contGraph0 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (h0 : ∀ᵐ a ∂coupled k w, a.1.W 0 = 0) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, N37_3Stage.DriveCont (G g)) ∧
      (∀ g, (G g).W 0 = 0) ∧ ∀ᵐ a ∂coupled k w, G a.2 = a.1 := by
  obtain ⟨G, hGm, hc, hGX⟩ := exists_contGraph hk hw
  refine ⟨fix0 G, measurable_fix0 hGm, fix0_cont hc, fix0_W0 G, ?_⟩
  filter_upwards [hGX, h0] with a h1 h2
  rw [fix0_eq (by rw [h1]; exact h2), h1]


/-- The driver of IG I's coupled stage starts at `0` almost surely. -/
theorem ae_W0 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂coupled k w, a.1.W 0 = 0 := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, hC, -⟩, -⟩, hXh, hlaw⟩ := N37_3.coupled_spec hk hw
  have hpath := hC.1.2.2.2.2
  rw [← hlaw]
  have hs : MeasurableSet {a : Stage × HField | a.1.W 0 = 0} :=
    ((N37_3Stage.measurable_W_at 0).comp measurable_fst) (measurableSet_singleton 0)
  refine (ae_map_iff hXh hs).2 ?_
  filter_upwards [hpath] with ω hω
  exact hω.1

/-- **The stage graph used for the kernel**: measurable, with continuous drivers and marks
started at `0` for every field, and equal to the stage under IG I's coupled law. -/
theorem exists_graph0 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, N37_3Stage.DriveCont (G g)) ∧
      (∀ g, (G g).W 0 = 0) ∧ ∀ᵐ a ∂coupled k w, G a.2 = a.1 :=
  exists_contGraph0 hk hw (ae_W0 hk hw)

end IGBlueprint.Lib.N37_3K0
