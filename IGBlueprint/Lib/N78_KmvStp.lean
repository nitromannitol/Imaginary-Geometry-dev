import IGBlueprint.Lib.N78_KmnOff
import IGBlueprint.Lib.N4_5StageFacts
import IGBlueprint.Lib.N7_3FinEnd

/-!
# Node 78.1, the named mean: the stops

`stops_with` is `N78_Kmn.exists_stops` with the announcing times of the lifetime named: `τ n` is the first visit of `S`
stopped at `R n`; without a visit before the lifetime `τ n = R n`, and with a visit at `T` one has `τ n = T` from some `n` on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 CurveBorel PathMeasurable N4_1 N4_1Hit N4_1Cut N78_Kmn
open IGBlueprint.Lib.N4_5L (offAt)

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Stops before the first visit of a closed set**, with the announcing times of the lifetime. -/
theorem stops_with (hq : 0 < q) (hw : w.ready) (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X) {S : Set Sph} (hS : IsClosed S) :
    ∃ (R τ : ℕ → Ω → ℝ≥0∞) (_ : ∀ n, IsStoppingTime (driveInfo P w X r) (R n))
      (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)),
      Monotone R ∧ Monotone τ ∧ τ ≤ R ∧ (∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life)) ∧
      (∀ᵐ ω ∂P, (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → pt ((X ω).η t) ∉ S) → ∀ n, τ n ω = R n ω) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life → (∀ t < T, pt ((X ω).η t) ∉ S) → pt ((X ω).η T) ∈ S →
        ∀ᶠ n in atTop, τ n ω = T) ∧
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
  have hRm (n : ℕ) : ∀ᵐ ω ∂P, Rm n ω < (X ω).life := by
    filter_upwards [hRae] with ω ⟨hm, hl, _⟩
    rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).1
  have hRt : ∀ᵐ ω ∂P, Tendsto (fun n => Rm n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω ⟨hm, _, ht⟩
    simpa only [Rm, runMax_eq hm] using ht
  have hfree : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → pt ((X ω).η t) ∉ S) → ∀ n, τ n ω = Rm n ω := by
    filter_upwards [hreg, hRae] with ω ⟨_, _, hg⟩ ⟨hm, hl, _⟩ hno n
    have hR := hl n
    show min ((hittingBtwn u S 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (Rm n ω) = Rm n ω
    rw [show Rm n ω = R n ω from runMax_eq hm n]
    refine min_eq_right ?_
    by_cases hex : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ S
    · rw [hittingBtwn, ite_eq_left hex]
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ≥0∞) = R n ω := ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hR.1)⟩
      rw [← hρ]
      refine ENNReal.coe_le_coe.2 (le_csInf ?_ fun j hj => ?_)
      · obtain ⟨j, h1, h2⟩ := hex
        exact ⟨j, h1, h2⟩
      · by_contra h
        have h1 : u j ω ∈ S := hj.2
        refine hno j ((ENNReal.coe_lt_coe.2 (not_le.1 h)).trans (by rw [hρ]; exact hR.1)) ?_
        simpa only [u, etaC_eq (N4_3Start.eta_continuous hg)] using h1
    · rw [hittingBtwn, ite_eq_right hex]
      exact hR.2
  have hvis : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life → (∀ t < T, pt ((X ω).η t) ∉ S) → pt ((X ω).η T) ∈ S →
      ∀ᶠ n in atTop, τ n ω = T := by
    filter_upwards [hreg, hRt] with ω ⟨_, _, hg⟩ hlim T hT hb hTS
    have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by simp only [u, etaC_eq (N4_3Start.eta_continuous hg)]
    filter_upwards [hlim.eventually (Ioi_mem_nhds hT), eventually_ge_atTop ⌈T⌉₊] with n h1 h2
    have hTn : T ≤ (n : ℝ≥0) := (Nat.le_ceil T).trans (by exact_mod_cast h2)
    have e : hittingBtwn u S 0 (n : ℝ≥0) ω = T := by
      have hin : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ S := ⟨T, ⟨bot_le, hTn⟩, by rw [hu']; exact hTS⟩
      rw [hittingBtwn, ite_eq_left hin]
      have hm : T ∈ Icc (0 : ℝ≥0) n ∩ {i | u i ω ∈ S} := ⟨⟨bot_le, hTn⟩, by show u T ω ∈ S; rw [hu']; exact hTS⟩
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) hm) (le_csInf ⟨T, hm⟩ fun t ht => not_lt.1 fun hlt' => ?_)
      have h3 : u t ω ∈ S := ht.2
      exact hb _ hlt' (by rwa [hu'] at h3)
    show min ((hittingBtwn u S 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (Rm n ω) = T
    rw [e]
    exact min_eq_left (le_of_lt h1)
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
  refine ⟨Rm, τ, isStoppingTime_runMax hRst, hτ, fun m n hmn ω => runMax_mono R ω hmn, hmono, fun n ω => min_le_right _ _,
    hRm, hRt, hfree, hvis, fun ω => (T₀ ω).through S, (N37_3.measurable_through hS).comp hTm, ?_⟩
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

/-- Almost every stage of a coupling is regular; that of a legal word has no end. -/
theorem ae_facts (hk : ordinary q) (hw : w.ready) (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ ω ∂P, N7_3Fin.Facts w (X ω) ∧ (w.legal → (X ω).life = ⊤) := by
  have h1 := N4_5StageFacts.ae_stageFacts hk hw hC hXm hfg
  rw [← N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg] at h1
  filter_upwards [ae_of_ae_map hXm.aemeasurable h1] with ω h2
  exact ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩, h2.2.2.2.2.2⟩

end IGBlueprint.Lib.N78_Kmv
