import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N17_1FinFrame

/-!
# Node 33.1, the real targets: the coupled law of a counterflow and its field

* `driver_pair`: the path of a flow-line driver of legal data together with its field has the coupled law `paired` of its word.
* `counterflow_pair`: the path of a centred counterflow of a field `h` together with the returned field of `h` has the
  coupled law of the returned word. This is `N16_1Fin.counterflow_path` with the field kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinBd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint.Lib.N16_1Fin (Nice driver_path)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The path of a complete stage is the completed trace of any curve generating its driver. -/
theorem path_of_trace {a : Stage} (h : Nice a) {γ : ℝ≥0 → ℂ} (hγ : IsGeneratingTrace a.W ⊤ γ) :
    completedTrace γ ⊤ = a.path := by
  have e : γ = a.η := by
    funext t
    exact tendsto_nhds_unique
      (hγ.tendsto_fwdMapInv_mul_I h.2.2.1.continuousOn h.2.2.2 ENNReal.coe_lt_top) (h.tip t)
  rw [e, N5_2.path_eq_completedTrace h.2.1]

/-- A boundary line from `0` of angle `0`, with its field. -/
theorem line_pair {κ : ℝ} (hκ : 0 < κ) {b : Steps} {h : Ω → HField} {A : Ω → Curve} (hl : (b.word κ 0 0).legal)
    (hA : BoundaryLine κ b 0 0 P h A) : HasLawOn P (fun ω => (A ω, h ω)) (paired κ (b.word κ 0 0)) := by
  obtain ⟨h', ht, hp⟩ := N5_2.pathOf_boundary' hκ hl hA
  have e : h' = h := by
    funext ω
    ext φ
    rw [ht ω φ φ fun z => by simp, zero_mul, zero_mul, add_zero]
  subst e
  have e2 : (fun ω => ((A ω).map (translate (-((0 : ℝ) : ℂ))), h' ω)) = fun ω => (A ω, h' ω) := by
    funext ω
    rw [N7_1L.map_translate_zero]
  unfold PathOf at hp
  rwa [e2] at hp

/-- **The path of a flow-line driver with its field.** -/
theorem driver_pair {κ : ℝ} (hκ : 0 < κ) {b : ℝ → ℝ} {J : Finset ℝ}
    {h : Ω → HField} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLineDriver κ b J 0 P h W ζ) (hl : (flowWord κ b J 0).legal) :
    HasLawOn P (fun ω => (drvPath (fun t => W t ω) (ζ ω), h ω)) (paired κ (flowWord κ b J 0)) := by
  have hwd : (Steps.mk b J).word κ 0 0 = flowWord κ b J 0 := N16_1Fin.word_flow κ b J 0
  have hl' : ((Steps.mk b J).word κ 0 0).legal := by rw [hwd]; exact hl
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hκ hF
  have hline : IsFlowLine κ b J 0 0 P h (Theorem14.GW2aSingle.chosenTrace W ζ) ζ := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, W, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  have hm := N7_1L.aemeasurable_ct hκ hl' hline
  simp only [N7_1L.map_translate_zero] at hm
  have hX : BoundaryLine κ (Steps.mk b J) 0 0 P h
      (fun ω => completedTrace (Theorem14.GW2aSingle.chosenTrace W ζ ω) (ζ ω)) :=
    ⟨hm, _, ζ, hline, Eventually.of_forall fun _ => rfl⟩
  have hp : HasLawOn P (fun ω => (completedTrace (Theorem14.GW2aSingle.chosenTrace W ζ ω) (ζ ω), h ω))
      (paired κ (flowWord κ b J 0)) := by
    have h1 := line_pair hκ hl' hX
    rwa [hwd] at h1
  have hae : (fun ω => (completedTrace (Theorem14.GW2aSingle.chosenTrace W ζ ω) (ζ ω), h ω)) =ᵐ[P]
      fun ω => (drvPath (fun t => W t ω) (ζ ω), h ω) := by
    filter_upwards [hγ, (driver_path hκ hF hl).2.2] with ω h1 h2
    obtain ⟨h3, a, ha, haW, hap⟩ := h2
    refine Prod.ext ?_ rfl
    show completedTrace _ _ = drvPath _ _
    rw [hap, h3]
    refine path_of_trace ha ?_
    rw [haW, ← h3]
    exact h1.1
  exact ⟨hp.1.congr hae, (Measure.map_congr hae).symm.trans hp.2⟩

/-- **The path of a centred counterflow with its returned field.** -/
theorem counterflow_pair {k K : ℝ} (hk : 0 < k) (hKk : 16 / k = K) {g : ℝ → ℝ} {J : Finset ℝ}
    (hg : IsPiecewiseConstantBoundaryData g J) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h g J) {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hW : IsCenteredCounterflowDriver k P h W ζ) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC k) (chiC k) g) (returnExcept J) 0 = w) :
    HasLawOn P (fun ω => (drvPath (fun t => W t ω) (ζ ω), returnField (Real.pi * chiC k) (chiC k) (h ω)))
      (paired K w) := by
  subst hKk
  obtain ⟨b', J', h', hb', htr, hF⟩ := hW
  have e : h' = fun ω => returnField (Real.pi * chiC k) (chiC k) (h ω) :=
    funext fun ω => Supp8.GB6.eq_returnField_of_isChartTransport_R hk (htr ω)
  subst e
  have h2 := isGFFWithBoundaryData_returnField (Real.pi * chiC k) (chiC k)
    ⟨_, (PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hg).choose_spec.1⟩ hh
  have hD := isPiecewiseConstant_returnData (Real.pi * chiC k) (chiC k) hg
  obtain ⟨c, hcJ, hc⟩ := Restart.BoundaryWord.exists_fn_eq hD
  have h1 : IsGFFWithBoundaryData P (fun ω => returnField (Real.pi * chiC k) (chiC k) (h ω)) c.fn c.jumps :=
    isGFFWithBoundaryData_of_subset (by rw [hcJ]) (fun x hx => (hc x hx).symm) h2
  have h3 := flowWord_eq_of_isGFF (κ := 16 / k) (θ := 0) c.isPiecewiseConstantBoundaryData hD h1 h2
  rw [h3] at hw
  subst hw
  exact driver_pair (by positivity) (Exist.StagedLaw.isFlowLineDriver_word (by positivity) h1 hb' hF) hl

end IGBlueprint.Lib.N33_1FinBd
