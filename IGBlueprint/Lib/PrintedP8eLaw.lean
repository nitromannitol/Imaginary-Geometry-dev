import IGBlueprint.Lib.PrintedP8eRecord
import IGBlueprint.Lib.PrintedP8ePathEq
import IGBlueprint.Lib.N8_3UniformRestart

/-!
# The mean of the field given the flow line stopped at a stopping time of its path

`stopped_master`: for the signed coupling of a flow line and a stopping time `τ` of its path, there
is a mean `M` which is known from the stopped path and its last time, with the Gaussian law of the
field given these, the Green function being that of the complement of the closed stopped line, and
`M` is harmonic there. The complement is read on the stage, that is, translated by the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Announced IGBlueprint.Lib.N42_1ClosedCurveLaw
open IGBlueprint.Lib.N42_1ClosedHarmonic IGBlueprint.Lib.N42_1ClosedNoise
open IGBlueprint.Lib.N42_1StopVersion IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N2_2Integrand
open InteractingSLE InteractingSLE.LocalSets

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Two conditional expectations agree if every event of the finer field is almost surely an event
of the coarser one. -/
theorem condExp_swap [IsFiniteMeasure P] {m₁ G : MeasurableSpace Ω} (h1 : m₁ ≤ G) (hG : G ≤ mΩ)
    (h : ∀ A, MeasurableSet[G] A → ∃ A', MeasurableSet[m₁] A' ∧ A =ᵐ[P] A') {f : Ω → ℂ}
    (hf : Integrable f P) : P[f | G] =ᵐ[P] P[f | m₁] := by
  have h1' : m₁ ≤ mΩ := h1.trans hG
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_condExp.mono h1).aestronglyMeasurable).symm
  obtain ⟨A', hA', he⟩ := h A hA
  rw [setIntegral_congr_set he, setIntegral_congr_set he, setIntegral_condExp h1' hf hA']

/-- The complement of the closed stopped line is the stopped domain of the stage, moved by the
root. -/
theorem rest_eq {a : Stage} (ha : a.generated) {σ : ℝ≥0∞} (hσ : σ ≤ a.life) {x : ℝ}
    {s : ℝ≥0 → ℂ} (hs : ∀ t : ℝ≥0, s t = a.η (min (t : ℝ≥0∞) σ).toNNReal + x) :
    H \ closure (range s) = (fun z => z - (x : ℂ)) ⁻¹' stoppedDomain a σ := by
  let g : ℝ≥0 → ℂ := fun t => a.η (min (t : ℝ≥0∞) σ).toNNReal
  have e1 : range s = (Homeomorph.addRight (x : ℂ)) '' range g := by
    rw [← range_comp]
    exact congrArg range (funext hs)
  have e2 : closure (range s) = (fun z => z - (x : ℂ)) ⁻¹' closure (range g) := by
    rw [e1, ← Homeomorph.image_closure]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨z - x, hz, by simp⟩
  have e3 : (fun z => z - (x : ℂ)) ⁻¹' H = H := by
    ext z
    show 0 < (z - (x : ℂ)).im ↔ 0 < z.im
    simp
  have e4 : stoppedDomain a σ = H \ closure (range g) := by
    unfold stoppedDomain
    by_cases htop : σ = ⊤
    · have hlife : a.life = ⊤ := top_unique (htop ▸ hσ)
      have hg : g = a.η := funext fun t => by
        show a.η (min (t : ℝ≥0∞) σ).toNNReal = a.η t
        rw [htop, min_eq_left le_top, ENNReal.toNNReal_coe]
      have hft : a.path.finiteTrace = range a.η := by
        refine Subset.antisymm (fun z hz => ?_) ?_
        · obtain ⟨t, -, ht⟩ := Lib.N8_3.finiteTrace_range ha hz
          exact ⟨t, ht⟩
        · have hgood := PathMeasurable.good_of_generated ha
          rintro _ ⟨t, rfl⟩
          change pt (a.η t) ∈ a.path.trace
          rw [PathMeasurable.path_eq_raw hgood, IGBlueprint.Lib.N4_7Dim.trace_ofRaw]
          have h0 : (0 : ℝ) < 1 + t := by positivity
          have h1 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h0).2 (by linarith)
          refine ⟨⟨(t : ℝ) / (1 + t), by positivity, h1.le⟩, ?_⟩
          have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
            have h2 : (1 : ℝ) + t ≠ 0 := h0.ne'
            have h3 : 1 - (t : ℝ) / (1 + t) = 1 / (1 + t) := by field_simp; ring
            rw [h3]; field_simp
          rw [PathMeasurable.raw_apply, ite_eq_left hgood]
          unfold Stage.fromTime
          simp only [h1, ↓reduceIte, e, Real.toNNReal_coe]
      rw [ite_eq_left htop, N4_5K.coe_offTr, hg, ← hft,
        (N4_5K.isClosed_finiteTrace _).closure_eq]
    · have hg : range g = a.η '' Icc 0 σ.toNNReal := by
        ext z
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
          exact ENNReal.toNNReal_mono htop (min_le_right _ _)
        · rintro ⟨t, ht, rfl⟩
          refine ⟨t, ?_⟩
          have h1 : (t : ℝ≥0∞) ≤ σ := by
            rw [← ENNReal.coe_toNNReal htop]; exact ENNReal.coe_le_coe.2 ht.2
          show a.η (min (t : ℝ≥0∞) σ).toNNReal = a.η t
          rw [min_eq_left h1, ENNReal.toNNReal_coe]
      have hc : IsCompact (a.η '' Icc 0 σ.toNNReal) :=
        isCompact_Icc.image_of_continuousOn (ha.1.2.1.mono fun t ht =>
          le_trans (by rw [← ENNReal.coe_toNNReal htop]; exact ENNReal.coe_le_coe.2 ht.2) hσ)
      rw [ite_eq_right htop, hg, hc.isClosed.closure_eq]
      unfold N4_5L.offAt Stage.track
      exact sdiff_self_inter
  rw [e4, e2, preimage_sdiff, e3]

/-- The path, stopped, with its last time. -/
def stoppedPath (η : Ω → ℝ≥0 → ℂ) (last : Ω → ℝ≥0∞) (ω : Ω) : (ℝ≥0 → ℂ) × ℝ≥0∞ :=
  (fun s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal, last ω)

/-- The σ-algebra of the path stopped at `min τ ζ`, with that time. -/
@[instance_reducible] def lineSigma (P : Measure Ω) (η : Ω → ℝ≥0 → ℂ) (τ ζ : Ω → ℝ≥0∞) : MeasurableSpace Ω :=
  readSigma P (stoppedPath η (fun ω => min (τ ω) (ζ ω)))

theorem lineSigma_le (P : Measure Ω) (η : Ω → ℝ≥0 → ℂ) (τ ζ : Ω → ℝ≥0∞) :
    lineSigma P η τ ζ ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ hA => hA.1

variable {k x : ℝ} {w : Word} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}
  {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}

/-- **The mean given the stopped line.** -/
theorem stopped_master (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    [IsProbabilityMeasure P] (hX : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (htr : ∀ᵐ ω ∂P, (X ω).life = ζ ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (X ω).η t = η ω t - x)
    (r : RecordedDrive w X) (hreg : ∀ᵐ ω ∂P, Lib.N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {τ : Ω → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t}) :
    ∃ (hσ : IsStoppingTime (driveInfo P w X r) (fun ω => min (τ ω) (X ω).life))
      (M : Ω → HField), Measurable M ∧
      (∀ C : Set HField, MeasurableSet C → Known P (lineSigma P η τ ζ) (M ⁻¹' C)) ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w k φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cis (h ω φ) | lineSigma P η τ ζ] =ᵐ[P] fun ω =>
        charGaussian (M ω φ) (greenCov (stoppedDomain (X ω) (min (τ ω) (X ω).life)) φ φ)) ∧
      (∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (X ω) (min (τ ω) (X ω).life))) ∧
      ∃ Z : Ω → Stage, Measurable Z ∧ observed Z ≤ lineSigma P η τ ζ ∧ (∀ ω, Continuous (Z ω).W) ∧
        ∀ᵐ ω ∂P, (Z ω).life = min (τ ω) (X ω).life ∧
          ∀ t : ℝ≥0, (Z ω).W t = (X ω).W (min (t : ℝ≥0∞) (min (τ ω) (X ω).life)).toNNReal := by
  have htr' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t = η ω t - x := by
    filter_upwards [htr] with ω h t ht
    exact h.2 t (h.1 ▸ ht)
  have hσ := path_stoppingTime r hX hreg htr' hτ
  obtain ⟨Z, hZm, hZc, hread, M, hM, hm, hχ, hh⟩ := stopped_record hk hw hC hX hfg r hσ
    (fun _ => min_le_right _ _) hreg
  have hobs : observed Z ≤ mΩ := hZm.comap_le
  have hMm : Measurable M := hM.mono hobs le_rfl
  -- the stopped path and the closed record determine each other
  let V : Ω → (ℝ≥0 → ℂ) × ℝ≥0∞ := stoppedPath η (fun ω => min (τ ω) (ζ ω))
  have hV : ∀ᵐ ω ∂P, V ω = (fun s => (Z ω).η s + (x : ℂ), (Z ω).life) ∧
      pathStage w x (V ω) = Z ω := by
    filter_upwards [hfg, htr, hread, hreg, hC.2.1.1.2.2.2.2] with ω hg ht hr hrg hp
    have hl : min (τ ω) (X ω).life = min (τ ω) (ζ ω) := by rw [ht.1]
    have hsx : ∀ s : ℝ≥0, (V ω).1 s - x = (Z ω).η s := by
      intro s
      have h1 : min (s : ℝ≥0∞) (min (τ ω) (ζ ω)) = min (s : ℝ≥0∞) (min (τ ω) (X ω).life) := by
        rw [hl]
      have h2 : ((min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal : ℝ≥0∞) ≤ ζ ω :=
        (ENNReal.coe_toNNReal_le_self).trans ((min_le_right _ _).trans (min_le_right _ _))
      show η ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal - x = (Z ω).η s
      rw [← ht.2 _ h2, h1, hr.2.2.2]
      rfl
    refine ⟨Prod.ext (funext fun s => ?_) (hr.1.trans hl).symm, ?_⟩
    · show (V ω).1 s = (Z ω).η s + x
      rw [← hsx]; ring
    · have h1 : pathStage w x ((V ω).1, min (τ ω) (X ω).life) = Z ω :=
        pathStage_eq hw hg.1 hg.2 hp (min_le_right _ _) (hZc ω).1 (hZc ω).2.1 (hZc ω).2.2
          hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hsx
      rw [hl] at h1
      exact h1
  -- the events of the record are events of the stopped path
  have h1 : observed Z ≤ lineSigma P η τ ζ := by
    rintro _ ⟨C, hC', rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨hZm hC', ?_⟩
    refine ⟨V ⁻¹' (pathStage w x ⁻¹' C), ⟨_, measurable_pathStage w x hC', rfl⟩, ?_⟩
    filter_upwards [hV] with ω hω
    show Z ω ∈ C ↔ pathStage w x (V ω) ∈ C
    rw [hω.2]
  have h2 : ∀ A, MeasurableSet[lineSigma P η τ ζ] A → ∃ A', MeasurableSet[observed Z] A' ∧ A =ᵐ[P] A' := by
    intro A hA
    obtain ⟨-, A', ⟨D, hD, rfl⟩, he⟩ := readSigma_spec hA
    let R : Stage → (ℝ≥0 → ℂ) × ℝ≥0∞ := fun z => (fun s => z.η s + (x : ℂ), z.life)
    have hRm : Measurable R := by
      have hη' : Measurable fun z : Stage => z.η :=
        measurable_fst.comp (measurable_snd.comp (comap_measurable _))
      exact Measurable.prodMk
        (measurable_pi_iff.2 fun s => ((measurable_pi_apply s).comp hη').add_const _)
        Lib.PathMeasurable.measurable_life
    have hR : Measurable[observed Z] (fun ω => R (Z ω)) := hRm.comp (comap_measurable Z)
    refine ⟨(fun ω => R (Z ω)) ⁻¹' D, hR hD, ?_⟩
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [he, hV] with ω h3 h4
    rw [h3]
    show V ω ∈ D ↔ R (Z ω) ∈ D
    rw [h4.1]
  refine ⟨hσ, M, hMm, fun C hC' => ⟨M ⁻¹' C, h1 _ (hM hC'), Eventually.of_forall fun _ => Iff.rfl⟩,
    hm, fun φ => ?_, hh, Z, hZm, h1, fun ω => (hZc ω).1, hread.mono fun ω hr => ⟨hr.1, hr.2.1⟩⟩
  have hint : Integrable (fun ω => cis (h ω φ)) P := by
    have hhm : Measurable h := hC.2.1.2.1
    have hcis : Continuous cis := by unfold cis; fun_prop
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hcis.measurable.comp
        ((LQGMetric.measurable_distOn_apply φ).comp hhm)).aestronglyMeasurable
    · simp [cis, Complex.norm_exp_ofReal_mul_I]
  exact (condExp_swap h1 (lineSigma_le P η τ ζ) h2 hint).trans (hχ φ)

end IGBlueprint.PrintedIV.Segment
