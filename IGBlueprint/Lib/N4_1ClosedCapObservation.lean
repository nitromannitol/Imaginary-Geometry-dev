import IGBlueprint.Lib.N4_1ClosedCapTerminal

/-! The genuine cap announcing sequence has a positive finite closed
horizon and a measurable full terminal segment in the union of the
stopped driver records. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint CurveBorel PathMeasurable N4_1Hit N4_1Cut
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
open N2_2Integrand

set_option maxHeartbeats 1000000 in
theorem closed_cap_observation_of_coupling {q : ℝ} {N : Nest} {A : Launch}
    (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField} (hCC : CompletedCoupling q A.word e.law X h)
    (r : RecordedDrive A.word X) :
    ∃ (τ : ℕ → e.space → ℝ≥0∞)
      (hτ : ∀ n, IsStoppingTime (driveInfo e.law A.word X r) (τ n))
      (σ : e.space → ℝ≥0∞),
      IsStoppingTime (driveInfo e.law A.word X r) σ ∧
      (∀ n, ∀ᵐ ω ∂e.law, τ n ω < (X ω).life) ∧ Monotone τ ∧ (∀ n, τ n ≤ σ) ∧
      (∀ᵐ ω ∂e.law, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) ∧
      ∃ Z : e.space → Curve, Measurable[⨆ n, (hτ n).measurableSpace] Z ∧
        (∀ᵐ ω ∂e.law, (X ω).generated ∧ 0 < σ ω ∧ σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life ∧
          Z ω = A.segment N (X ω).path ∧
          (∀ t < (σ ω).toNNReal, pt ((X ω).η t) ∉ capE N A) ∧
          (σ ω = (X ω).life ∨ pt ((X ω).η (σ ω).toNNReal) ∈ capE N A)) := by
  let P := e.law
  have hXm : Measurable X := hCC.1
  have hreg : Regular X P := regular_of_coupling hCC
  obtain ⟨F,B,hC⟩ := hCC.2.1
  obtain ⟨R,hRst,hRae⟩ := N2_2.announced_of_coupling hq hA.1 hC r
  let u (t : ℝ≥0) (ω : e.space) := pt (etaC X t ω)
  let Rm := runMax R
  let E := capE N A
  have hE : IsClosed E := isClosed_E hN hA
  let τ (n : ℕ) (ω : e.space) : ℝ≥0∞ :=
    min ((hittingBtwn u E 0 (n:ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (Rm n ω)
  have hτ (n : ℕ) : IsStoppingTime (driveInfo P A.word X r) (τ n) :=
    (isStoppingTime_hit r hXm hreg hE n).min (isStoppingTime_runMax hRst n)
  have hfin (n : ℕ) (ω : e.space) : τ n ω = (lev u E Rm n ω:ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).symm
  let σ (ω : e.space) := ⨆ n,τ n ω
  have hσ : IsStoppingTime (driveInfo P A.word X r) σ := by
    intro t
    have he : {ω | σ ω≤(t:ℝ≥0∞)} = ⋂ n,{ω | τ n ω≤(t:ℝ≥0∞)} := by
      ext ω
      simp [σ,iSup_le_iff]
    change MeasurableSet[driveInfo P A.word X r t] {ω | σ ω≤(t:ℝ≥0∞)}
    rw [he]
    exact MeasurableSet.iInter fun n => hτ n t
  have hmono : Monotone τ := fun m n hmn ω =>
    min_le_min (ENNReal.coe_le_coe.2 (hittingBtwn_mono_right u _ 0 (by exact_mod_cast hmn))) (runMax_mono R ω hmn)
  have hlt (n : ℕ) : ∀ᵐ ω ∂P, τ n ω < (X ω).life := by
    filter_upwards [hRae] with ω ⟨hm,hl,_⟩
    exact (min_le_right _ _).trans_lt (by rw [show Rm n ω=R n ω from runMax_eq hm n]; exact (hl n).1)
  have hle (n : ℕ) : τ n ≤ σ := fun ω => le_iSup (fun n => τ n ω) n
  have hlim (ω : e.space) : Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)) :=
    tendsto_atTop_iSup (fun n m hnm => hmono hnm ω)
  have hgeometry : ∀ᵐ ω ∂P, (X ω).generated ∧ 0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧
      (∀ t < (σ ω).toNNReal, pt ((X ω).η t)∉E) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈E) := by
    filter_upwards [hreg,hRae] with ω ⟨_, _, hg⟩ ⟨hm,hl,hRlim⟩
    have hpos : 0 < (X ω).life := bot_le.trans_lt (hl 0).1
    obtain ⟨T,hTpos,hT,hbefore,hterminal⟩ := exists_closed_cap_terminal hN hA hg hpos
    have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by
      simp only [u,etaC_eq (N4_3Start.eta_continuous hg)]
    have hconv := closed_lev_tendsto hg hu' hE hT hbefore hterminal
      (R := Rm) (fun n => by rw [show Rm n ω=R n ω from runMax_eq hm n]; exact (hl n).1)
      (fun n => by rw [show Rm n ω=R n ω from runMax_eq hm n]; exact (hl n).2)
      (by simpa only [Rm,runMax_eq hm] using hRlim)
    have hσeq : σ ω = (T:ℝ≥0∞) := tendsto_nhds_unique (hlim ω) (hconv.congr fun n => (hfin n ω).symm)
    rw [hσeq,ENNReal.toNNReal_coe]
    exact ⟨hg,ENNReal.coe_pos.2 hTpos,ENNReal.coe_ne_top,hT,hbefore,hterminal⟩
  let T' (n : ℕ) (ω : e.space) :=
    (stopSt (stopF (fun s => etaC X s ω) (lev u E Rm n ω)) (lev u E Rm n ω)).path
  have hT'm (n : ℕ) : Measurable[(hτ n).measurableSpace] (T' n) := by
    have hlevm : Measurable[(hτ n).measurableSpace] fun ω => lev u E Rm n ω := by
      have h := (hτ n).measurable.untopA
      convert h using 1
      funext ω
      rw [hfin n ω]
      rfl
    have hstage : Measurable[(hτ n).measurableSpace] fun ω =>
        stopSt (stopF (fun t => etaC X t ω) (lev u E Rm n ω)) (lev u E Rm n ω) := by
      refine measurable_stopSt (mΩ := (hτ n).measurableSpace) hlevm (fun s => ?_)
        (fun ω => continuous_etaC X ω)
      have h := measurable_stopped_etaC r hXm hreg (hτ n) s
      convert h using 1
      funext ω
      have key : ∀ x : WithTop ℝ≥0, x = ((lev u E Rm n ω : ℝ≥0) : WithTop ℝ≥0) →
          min (lev u E Rm n ω) s = (min x (s : WithTop ℝ≥0)).untopA := by
        rintro x rfl
        rw [← WithTop.coe_min]
        rfl
      exact congrArg (fun t => etaC X t ω) (key _ (hfin n ω))
    have he : T' n = (fun a => Curve.ofRaw (raw a)) ∘ fun ω =>
        stopSt (stopF (fun t => etaC X t ω) (lev u E Rm n ω)) (lev u E Rm n ω) := by
      funext ω
      exact path_stopSt (continuous_etaC X ω) _
    rw [he]
    exact measurable_path'.comp hstage
  let T₀ (ω : e.space) := limUnder atTop fun n => T' n ω
  have hTm : Measurable[⨆ n, (hτ n).measurableSpace] T₀ :=
    measurable_limUnder_curve (mΩ := ⨆ n, (hτ n).measurableSpace) fun n =>
      (hT'm n).mono (le_iSup (fun n => (hτ n).measurableSpace) n) le_rfl
  let T₁ (ω : e.space) := (T₀ ω).through E
  have hT₁m : Measurable[⨆ n, (hτ n).measurableSpace] T₁ := (N37_3.measurable_through hE).comp hTm
  have hGle : (⨆ n, (hτ n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hτ n).measurableSpace_le
  have hT₁ae : ∀ᵐ ω ∂P, T₁ ω = (X ω).path.through E := by
    filter_upwards [hreg,hRae] with ω ⟨_, _, hg⟩ ⟨hm,hl,hRlim⟩
    have hη := N4_3Start.eta_continuous hg
    have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by simp only [u,etaC_eq hη]
    obtain ⟨Q,hQ,hQE⟩ := stop_limit hg hu' hE (exit_of_life_top hN hA hg)
      (R := Rm) (fun n => by rw [show Rm n ω=R n ω from runMax_eq hm n]; exact (hl n).1)
      (fun n => by rw [show Rm n ω=R n ω from runMax_eq hm n]; exact (hl n).2)
      (by simpa only [Rm,runMax_eq hm] using hRlim)
    have he : (fun n => T' n ω) = fun n =>
        (stopSt (stopF (X ω).η (lev u E Rm n ω)) (lev u E Rm n ω)).path := by
      funext n
      unfold T'
      congr 2
      funext t
      exact etaC_eq hη _
    change (limUnder atTop fun n => T' n ω).through E = (X ω).path.through E
    rw [he,hQ.limUnder_eq,hQE]
  have hpath : AEMeasurable (fun ω => (X ω).path) P := by
    refine ⟨fun ω => Curve.ofRaw (raw (X ω)),measurable_path'.comp hXm,?_⟩
    filter_upwards [hreg] with ω ⟨_, _, hg⟩
    exact path_eq_raw (good_of_generated hg)
  have hpathE : AEMeasurable (fun ω => (X ω).path.through E) P :=
    (N37_3.measurable_through hE).comp_aemeasurable hpath
  have hlaw : P.map T₁ = P.map (fun ω => (X ω).path.through E) := Measure.map_congr hT₁ae
  have hΦ : AEMeasurable (fun c : Curve => c.map (InverseOn A.embed
      (closure (onSphere N.outer.inside)))) (P.map T₁) := by
    rw [hlaw]
    refine N17_2Chart.aemeasurable_map (isCompact_F hN hA) (continuousOn_inverseOn hN hA) ?_
    rw [ae_map_iff hpathE (N17_2Chart.isClosed_traceIn (isCompact_F hN hA).isClosed).measurableSet]
    filter_upwards [hreg] with ω ⟨_, _, hg⟩
    refine segment_trace_subset hN hA ?_ (trace_path_subset hg)
    rw [N4_3Start.path_start hg]
    simp [realPt]
  let Z (ω : e.space) := hΦ.mk _ (T₁ ω)
  have hZm : Measurable[⨆ n, (hτ n).measurableSpace] Z := hΦ.measurable_mk.comp hT₁m
  have hZae : ∀ᵐ ω ∂P, Z ω = A.segment N (X ω).path := by
    have h1 : ∀ᵐ ω ∂P, hΦ.mk _ (T₁ ω) = (T₁ ω).map
        (InverseOn A.embed (closure (onSphere N.outer.inside))) :=
      MeasureTheory.ae_of_ae_map (hT₁m.mono hGle le_rfl).aemeasurable hΦ.ae_eq_mk.symm
    filter_upwards [h1,hT₁ae] with ω h1 h2
    unfold Z
    rw [h1,h2]
    rfl
  refine ⟨τ,hτ,σ,hσ,hlt,hmono,hle,ae_of_all _ hlim,Z,hZm,?_⟩
  filter_upwards [hgeometry,hZae] with ω hg hZ
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hZ,hg.2.2.2.2.1,hg.2.2.2.2.2⟩

end IGBlueprint.Lib.N4_1
