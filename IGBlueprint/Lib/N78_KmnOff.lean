import IGBlueprint.Lib.N78_KmnDis
import IGBlueprint.Lib.N78_KmnStp
import IGBlueprint.Lib.N4_5T
import IGBlueprint.Lib.N2_9Base

/-!
# Node 78.1, sub-part E0: `off_mean`, `off_mean_stopped`

The conditional mean of the field given the curve stopped on a closed set `S` is harmonic off the stopped curve. The
curve is stopped at the smaller one of the first visit of `S` and an announcing time of the lifetime (`exists_stops`);
node 2.2 gives the conditional mean there, harmonic off the past. The stopped curve is known at the end of this sequence,
so `harmonic_distMean` applies. The whole curve is the case of the empty set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmn

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 CurveBorel PathMeasurable N4_1 N4_1Hit N4_1Cut
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N4_5L (offAt)

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Stops before the first visit of a closed set**, at the end of which the stopped curve is known. -/
theorem exists_stops (hq : 0 < q) (hw : w.ready) (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X) {S : Set Sph} (hS : IsClosed S) :
    ∃ (τ : ℕ → Ω → ℝ≥0∞) (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)),
      Monotone τ ∧ (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧
      (∀ n, ∀ᵐ ω ∂P, (offTr ((X ω).path.through S) : Set ℂ) ⊆ offAt (X ω) (τ n ω)) ∧
      ∃ Z : Ω → Curve, Measurable[⨆ n, (hτ n).measurableSpace] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path.through S := by
  have hreg : N4_1Hit.Regular X P := regular_of_coupling (q := q) (h := h) ⟨hXm, ⟨F, B, hC⟩, hfg⟩
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let u (t : ℝ≥0) (ω : Ω) := pt (etaC X t ω)
  let Rm := N4_1.runMax R
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := min ((hittingBtwn u S 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (Rm n ω)
  have hτ (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) :=
    (isStoppingTime_hit r hXm hreg hS n).min (isStoppingTime_runMax hRst n)
  have hfin (n : ℕ) (ω : Ω) : τ n ω = (lev u S Rm n ω : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).symm
  have hmono : Monotone τ := fun m n hmn ω =>
    min_le_min (ENNReal.coe_le_coe.2 (hittingBtwn_mono_right u _ 0 (by exact_mod_cast hmn))) (runMax_mono R ω hmn)
  have hlt (n : ℕ) : ∀ᵐ ω ∂P, τ n ω < (X ω).life := by
    filter_upwards [hRae] with ω ⟨hm, hl, _⟩
    exact (min_le_right _ _).trans_lt (by rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).1)
  have hoff (n : ℕ) : ∀ᵐ ω ∂P, (offTr ((X ω).path.through S) : Set ℂ) ⊆ offAt (X ω) (τ n ω) := by
    filter_upwards [hreg] with ω ⟨_, _, hg⟩
    have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by
      simp only [u, etaC_eq (N4_3Start.eta_continuous hg)]
    rintro z ⟨hz, hzT⟩
    refine ⟨hz, fun hc => hzT ?_⟩
    obtain ⟨t, ht, rfl⟩ := hc.2
    refine mem_through hg fun s hs => ?_
    rw [← hu']
    refine notMem_of_lt_hittingBtwn (m := (n : ℝ≥0)) (hs.trans_le (ht.2.trans ?_)) bot_le
    rw [hfin n ω, ENNReal.toNNReal_coe]
    exact lev_le_hit u S Rm n ω
  let T' (n : ℕ) (ω : Ω) :=
    (stopSt (stopF (fun s => etaC X s ω) (lev u S Rm n ω)) (lev u S Rm n ω)).path
  have hT'm (n : ℕ) : Measurable[(hτ n).measurableSpace] (T' n) := by
    have hlevm : Measurable[(hτ n).measurableSpace] fun ω => lev u S Rm n ω := by
      have h := (hτ n).measurable.untopA
      convert h using 1
      funext ω
      rw [hfin n ω]
      rfl
    have hstage : Measurable[(hτ n).measurableSpace] fun ω =>
        stopSt (stopF (fun t => etaC X t ω) (lev u S Rm n ω)) (lev u S Rm n ω) := by
      refine measurable_stopSt (mΩ := (hτ n).measurableSpace) hlevm (fun s => ?_)
        (fun ω => continuous_etaC X ω)
      have h := measurable_stopped_etaC r hXm hreg (hτ n) s
      convert h using 1
      funext ω
      have key : ∀ x : WithTop ℝ≥0, x = ((lev u S Rm n ω : ℝ≥0) : WithTop ℝ≥0) →
          min (lev u S Rm n ω) s = (min x (s : WithTop ℝ≥0)).untopA := by
        rintro x rfl
        rw [← WithTop.coe_min]
        rfl
      exact congrArg (fun t => etaC X t ω) (key _ (hfin n ω))
    have he : T' n = (fun a => Curve.ofRaw (raw a)) ∘ fun ω =>
        stopSt (stopF (fun t => etaC X t ω) (lev u S Rm n ω)) (lev u S Rm n ω) := by
      funext ω
      exact path_stopSt (continuous_etaC X ω) _
    rw [he]
    exact measurable_path'.comp hstage
  let T₀ (ω : Ω) := limUnder atTop fun n => T' n ω
  have hTm : Measurable[⨆ n, (hτ n).measurableSpace] T₀ :=
    measurable_limUnder_curve (mΩ := ⨆ n, (hτ n).measurableSpace) fun n =>
      (hT'm n).mono (le_iSup (fun n => (hτ n).measurableSpace) n) le_rfl
  refine ⟨τ, hτ, hmono, hlt, hoff, fun ω => (T₀ ω).through S, (N37_3.measurable_through hS).comp hTm, ?_⟩
  filter_upwards [hreg, hRae] with ω ⟨_, _, hg⟩ ⟨hm, hl, hRlim⟩
  have hη := N4_3Start.eta_continuous hg
  have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by simp only [u, etaC_eq hη]
  obtain ⟨Q, hQ, hQE⟩ := stop_limit_all hg hu' hS
    (R := Rm) (fun n => by rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).1)
    (fun n => by rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).2)
    (by simpa only [Rm, runMax_eq hm] using hRlim)
  have he : (fun n => T' n ω) = fun n =>
      (stopSt (stopF (X ω).η (lev u S Rm n ω)) (lev u S Rm n ω)).path := by
    funext n
    unfold T'
    congr 2
    funext t
    exact etaC_eq hη _
  change (limUnder atTop fun n => T' n ω).through S = _
  rw [he, hQ.limUnder_eq, hQE]

/-- The conditional mean at a stop before the lifetime, harmonic off the past. -/
theorem exists_stop_mean (hq : 0 < q) (hw : w.ordered) (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ M : Ω → HField, (∀ φ : HTest, P[fun ω => h ω φ | hτ.measurableSpace] =ᵐ[P] fun ω => M ω φ) ∧
      ∀ᵐ ω ∂P, IsOpen (offAt (X ω) (τ ω)) ∧ HarmonicDist (M ω) (offAt (X ω) (τ ω)) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨M, hM, hmean, hcf⟩ := N2_2Integrand.exists_master hC hq hw r hτ hτζ
  have hharm := N2_2Integrand.ae_isHarmonicDistOn_master hC hq hw r hτ hτζ hmean
  refine ⟨M, fun φ => N4_5T.condExp_master hC hτ hτζ hM (fun ψ => ?_) φ, ?_⟩
  · filter_upwards [hcf ψ, N2_2Integrand.vcov_eq_greenCov hC hτζ ψ ψ] with ω h1 h2
    rw [h1, h2]
    rfl
  · filter_upwards [hharm, N4_5T.offAt_good hC hτζ] with ω a b
    exact ⟨b.1, a⟩

theorem through_none (c : Curve) : c.through ∅ = c := by
  show c.part 0 (c.firstTime ∅) = c
  rw [N2_9.firstTime_eq_one (U := ∅) fun u hu => absurd hu (notMem_empty _), N1_1.part_zero_one]

end IGBlueprint.Lib.N78_Kmn

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N78_Kmn

/-- The conditional mean given the curve stopped on reaching a closed set is harmonic off the stopped trace. -/
theorem off_mean_stopped (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (S : Set Sph) (hS : IsClosed S)
    [IsFiniteMeasure ((paired k w).map fun x => (x.1.through S, x.2))] :
    ∃ M : Curve → ℂ → ℝ, OffMean ((paired k w).map fun x => (x.1.through S, x.2)) M := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  obtain ⟨τ, hτ, hmono, hlt, hoff, Z, hZm, hZe⟩ := exists_stops hk hr hC hXm hfg r hS
  choose M hM hMh using fun n => exists_stop_mean hk hw hC r (hτ n) (hlt n)
  have hle : ∀ n, (hτ n).measurableSpace ≤ e.sigma := fun n => (hτ n).measurableSpace_le
  have hZ : Measurable Z := hZm.mono (iSup_le hle) le_rfl
  have hthr : Measurable fun x : Curve × HField => (x.1.through S, x.2) :=
    ((N37_3.measurable_through hS).comp measurable_fst).prodMk measurable_snd
  have hpair : e.law.map (fun ω => (Z ω, h ω)) = (paired k w).map fun x => (x.1.through S, x.2) := by
    have h1 := N37_3.aemeasurable_pathPair hk hw
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
    rw [← hlaw] at h1
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hlaw ▸ h1), ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (hthr.comp_aemeasurable h1) hXh.aemeasurable]
    exact Measure.map_congr (hZe.mono fun ω hω => Prod.ext hω rfl)
  have hμ : IsProbabilityMeasure ((paired k w).map fun x => (x.1.through S, x.2)) := by
    rw [← hpair]
    exact (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hhm).aemeasurable).2 inferInstance
  have hsnd : ((paired k w).map fun x => (x.1.through S, x.2)).map Prod.snd = gffLaw hWin (w.mean k) := by
    rw [Measure.map_map measurable_snd hthr]
    exact N37_3.paired_snd hk hw
  have hm : Harmonic (points hWin) (w.mean k) := (N2_2Integrand.mean_ext w k).1
  refine offMean_of_harmonic hm hsnd ?_
  refine harmonic_distMean hm hsnd hZ hhm hpair
    ⟨fun n => (hτ n).measurableSpace, fun i j hij => (hτ i).measurableSpace_mono (hτ j) (hmono hij), hle⟩ hZm hM
    (A := fun n ω => IGBlueprint.Lib.N4_5L.offAt (X ω) (τ n ω)) fun n => ?_
  filter_upwards [hMh n, hoff n, hZe] with ω a b c
  exact ⟨a.1, c ▸ b, a.2⟩

/-- The conditional mean given the whole curve is harmonic off the trace. -/
theorem off_mean (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    [IsFiniteMeasure (paired k w)] :
    ∃ M : Curve → ℂ → ℝ, OffMean (paired k w) M := by
  have e : ((paired k w).map fun x => (x.1.through ∅, x.2)) = paired k w := by
    simp only [through_none]
    exact Measure.map_id
  have key : ∀ (ν : Measure (Curve × HField)) [IsFiniteMeasure ν],
      ((paired k w).map fun x => (x.1.through ∅, x.2)) = ν → ∃ M : Curve → ℂ → ℝ, OffMean ν M := by
    intro ν _ hν
    subst hν
    exact off_mean_stopped k hk hk4 w hw hr ∅ isClosed_empty
  exact key _ e

end IGBlueprint.E3

#print axioms IGBlueprint.E3.off_mean
#print axioms IGBlueprint.E3.off_mean_stopped
