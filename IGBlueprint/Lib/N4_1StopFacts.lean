import IGBlueprint.Lib.N4_1Stop
import IGBlueprint.Lib.N4_1Hit
import IGBlueprint.Lib.N4_1Cut
import IGBlueprint.Lib.N2_2
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N4_1L3

/-! # Node 4.1, the stop facts (IG.tex 1489-1494)

For a completed coupling of the IG I path with the field and a valid launch:
* the stops are `τ n = min (hit n) (R n)`. Here `hit n` is the hitting time of the image of the
  inner edge capped at `n`, and `R n` is the running maximum of node 2.2's announcing sequence of
  the lifetime;
* the track up to `τ n` stays in the image of the closed inner cap, so it misses every test
  supported off that image;
* the stopped paths converge to the path stopped at the exit, or at the lifetime if the path
  dies first ("continuity at death"). Their limit is measurable for `⨆ n, 𝓕_{τ n}` and gives the
  segment almost surely.

This proves the announcing-stop input `StopSeq` (`stopSeq_of_coupling`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_1Hit
  IGBlueprint.Lib.N4_1Cut

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

/-! ### Running maxima of stops -/

/-- The running maximum of a sequence. -/
def runMax {Ω : Type} (R : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => R 0
  | n + 1 => fun ω => max (runMax R n ω) (R (n + 1) ω)

theorem runMax_mono {Ω : Type} (R : ℕ → Ω → ℝ≥0∞) (ω : Ω) : Monotone fun n => runMax R n ω :=
  monotone_nat_of_le_succ fun n => le_max_left _ _

theorem runMax_eq {Ω : Type} {R : ℕ → Ω → ℝ≥0∞} {ω : Ω} (h : Monotone fun n => R n ω) (n : ℕ) :
    runMax R n ω = R n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show max (runMax R n ω) (R (n + 1) ω) = R (n + 1) ω
    rw [ih]
    exact max_eq_right (h (Nat.le_succ n))

theorem isStoppingTime_runMax {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {R : ℕ → Ω → ℝ≥0∞} (hR : ∀ n, IsStoppingTime F (R n)) (n : ℕ) :
    IsStoppingTime F (runMax R n) := by
  induction n with
  | zero => exact hR 0
  | succ n ih => exact ih.max (hR (n + 1))

/-! ### Hitting times of closed sets by continuous traces -/

theorem hit_mem {γ : ℝ≥0 → Sph} (hγ : Continuous γ) {K : Set Sph} (hK : IsClosed K) {T : ℝ≥0}
    (h : ∃ j ∈ Icc (0 : ℝ≥0) T, γ j ∈ K) :
    sInf (Icc (0 : ℝ≥0) T ∩ {i | γ i ∈ K}) ∈ Icc (0 : ℝ≥0) T ∩ {i | γ i ∈ K} := by
  obtain ⟨j, hj, hjK⟩ := h
  refine IsClosed.csInf_mem (isClosed_Icc.inter (hK.preimage hγ)) ⟨j, hj, hjK⟩ ⟨0, ?_⟩
  exact fun x _ => bot_le

/-- The level of the `n`-th stop for one sample. -/
def lev {Ω : Type} (u : ℝ≥0 → Ω → Sph) (E : Set Sph) (R : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min ((hittingBtwn u E 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (R n ω)).toNNReal

theorem lev_le_hit {Ω : Type} (u : ℝ≥0 → Ω → Sph) (E : Set Sph) (R : ℕ → Ω → ℝ≥0∞) (n : ℕ)
    (ω : Ω) : lev u E R n ω ≤ hittingBtwn u E 0 (n : ℝ≥0) ω := by
  unfold lev
  have h := min_le_left ((hittingBtwn u E 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (R n ω)
  exact (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
    ENNReal.coe_ne_top).2 h |>.trans (by simp)

/-- **The track up to a stop stays in the closed inner image.** -/
theorem track_mem {Ω : Type} {u : ℝ≥0 → Ω → Sph} {ω : Ω} {a : Stage} (ha : a.generated)
    (hu : ∀ t, u t ω = pt (a.η t)) {E F : Set Sph} (hFc : IsClosed F)
    (hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F)
    (h0 : pt (a.η 0) ∈ F) (R : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    ∀ t ≤ lev u E R n ω, pt (a.η t) ∈ F := by
  have hγ : Continuous fun t => pt (a.η t) :=
    OnePoint.continuous_coe.comp (N4_3Start.eta_continuous ha)
  intro t ht
  refine mem_of_local hFc hloc hγ h0 (fun t => pt_mem_closure_half (im_nonneg ha t))
    (s := hittingBtwn u E 0 (n : ℝ≥0) ω) (fun r hr => ?_) t (ht.trans (lev_le_hit u E R n ω))
  rw [← hu]
  exact notMem_of_lt_hittingBtwn hr bot_le

/-- **The stopped paths converge, and the limit has the stopped path of the stage.** -/
theorem stop_limit {Ω : Type} {u : ℝ≥0 → Ω → Sph} {ω : Ω} {a : Stage} (ha : a.generated)
    (hu : ∀ t, u t ω = pt (a.η t)) {E : Set Sph} (hE : IsClosed E)
    (hexit : a.life = ⊤ → ∃ t : ℝ≥0, pt (a.η t) ∈ E)
    {R : ℕ → Ω → ℝ≥0∞} (hRl : ∀ n, R n ω < a.life) (hRn : ∀ n, R n ω ≤ n)
    (hRt : Tendsto (fun n => R n ω) atTop (𝓝 a.life)) :
    ∃ Q : Curve, Tendsto (fun n => (stopSt (stopF a.η (lev u E R n ω)) (lev u E R n ω)).path)
      atTop (𝓝 Q) ∧ Q.through E = a.path.through E := by
  have hηc := N4_3Start.eta_continuous ha
  have hγ : Continuous fun t => pt (a.η t) := OnePoint.continuous_coe.comp hηc
  set Z := {t : ℝ≥0 | pt (a.η t) ∈ E} with hZ
  have hZc : IsClosed Z := hE.preimage hγ
  by_cases hA : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ E
  · -- the path meets `E` before its lifetime: the stops are eventually the first visit
    obtain ⟨t, htl, htE⟩ := hA
    set σ := sInf Z with hσ
    have hσZ : σ ∈ Z := hZc.csInf_mem ⟨t, htE⟩ ⟨0, fun x _ => bot_le⟩
    have hσmin : ∀ r ∈ Z, σ ≤ r := fun r hr => csInf_le ⟨0, fun x _ => bot_le⟩ hr
    have hσl : (σ : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hσmin t htE)) htl
    have hev1 : ∀ᶠ n in atTop, (σ : ℝ≥0∞) < R n ω := hRt.eventually (lt_mem_nhds hσl)
    have hev2 : ∀ᶠ n : ℕ in atTop, σ ≤ (n : ℝ≥0) := by
      filter_upwards [eventually_ge_atTop ⌈(σ : ℝ)⌉₊] with n hn
      have : (σ : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact_mod_cast this
    have hlev : ∀ᶠ n in atTop, lev u E R n ω = σ := by
      filter_upwards [hev1, hev2] with n h1 h2
      have hex : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ E := ⟨σ, ⟨bot_le, h2⟩, by rw [hu]; exact hσZ⟩
      have hhit : hittingBtwn u E 0 (n : ℝ≥0) ω = σ := by
        rw [hittingBtwn, if_pos hex]
        refine le_antisymm (csInf_le ⟨0, fun x _ => bot_le⟩ ⟨⟨bot_le, h2⟩, by rw [Set.mem_setOf_eq, hu]; exact hσZ⟩) ?_
        refine le_csInf ⟨σ, ⟨bot_le, h2⟩, by rw [Set.mem_setOf_eq, hu]; exact hσZ⟩ ?_
        rintro r ⟨-, hr⟩
        rw [Set.mem_setOf_eq, hu] at hr
        exact hσmin r hr
      unfold lev
      rw [hhit, min_eq_left h1.le, ENNReal.toNNReal_coe]
    refine ⟨(stopSt (stopF a.η σ) σ).path, tendsto_const_nhds.congr' ?_, ?_⟩
    · filter_upwards [hlev] with n hn
      rw [hn]
    · exact through_stopSt ha hσZ (fun r hr hrE => absurd (hσmin r hrE) (not_le.2 hr)) le_rfl
  · -- the path dies first: the stops are the announcing times
    push_neg at hA
    have hl : a.life ≠ ⊤ := by
      intro hl
      obtain ⟨t, htE⟩ := hexit hl
      exact hA t (by rw [hl]; exact ENNReal.coe_lt_top) htE
    have hlev : ∀ n, lev u E R n ω = (R n ω).toNNReal := by
      intro n
      unfold lev
      congr 1
      refine min_eq_right ?_
      by_cases hex : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ E
      · have hm := hit_mem (γ := fun t => u t ω) (by simp only [hu]; exact hγ) hE hex
        have hmem : pt (a.η (hittingBtwn u E 0 (n : ℝ≥0) ω)) ∈ E := by
          rw [← hu, hittingBtwn, if_pos hex]
          exact hm.2
        have : a.life ≤ ((hittingBtwn u E 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) := by
          by_contra hc
          exact hA _ (not_le.1 hc) hmem
        exact (hRl n).le.trans this
      · rw [hittingBtwn, if_neg hex]
        exact hRn n
    have hT : Tendsto (fun n => lev u E R n ω) atTop (𝓝 a.life.toNNReal) := by
      simp only [hlev]
      exact (ENNReal.tendsto_toNNReal hl).comp hRt
    refine ⟨(stopSt (stopF a.η a.life.toNNReal) a.life.toNNReal).path,
      tendsto_path_stopSt hηc hT, ?_⟩
    rw [path_stopSt_life ha hl]

section Generic

open scoped Classical

/-- Stopped stages depend measurably on the data. -/
theorem measurable_stopSt {Ω : Type} [mΩ : MeasurableSpace Ω] {f : Ω → ℝ≥0 → ℂ} {ℓ : Ω → ℝ≥0}
    (hℓ : Measurable ℓ) (hf : ∀ s, Measurable fun ω => f ω (min (ℓ ω) s))
    (hc : ∀ ω, Continuous (f ω)) :
    Measurable fun ω => stopSt (stopF (f ω) (ℓ ω)) (ℓ ω) := by
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · refine measurable_comap_iff.2 ?_
    change Measurable fun ω => ((fun _ => 0 : ℝ≥0 → ℝ), (fun _ _ _ => 0 : Side → ℕ → ℝ≥0 → ℝ),
      ((ℓ ω : ℝ≥0) : ℝ≥0∞),
      decide (Continuous (fun _ => 0 : ℝ≥0 → ℝ) ∧
        ∀ s i, Continuous ((fun _ _ _ => 0 : Side → ℕ → ℝ≥0 → ℝ) s i)))
    exact measurable_const.prodMk (measurable_const.prodMk
      ((measurable_coe_nnreal_ennreal.comp hℓ).prodMk measurable_const))
  · exact measurable_pi_iff.2 fun s => hf s
  · have hc' : ∀ ω, Continuous (stopF (f ω) (ℓ ω)) := fun ω => continuous_stopF (hc ω) _
    change Measurable fun ω => decide (Continuous (stopF (f ω) (ℓ ω)))
    simp only [hc', decide_true]
    exact measurable_const

/-- Pointwise limits of measurable curve-valued maps are measurable. -/
theorem measurable_limUnder_curve {Ω : Type} [mΩ : MeasurableSpace Ω] {f : ℕ → Ω → Curve}
    (hf : ∀ n, Measurable (f n)) : Measurable fun ω => limUnder atTop fun n => f n ω :=
  (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable

end Generic

/-! ### The assembly -/

section Assembly

variable {q : ℝ} {N : Nest} {A : Launch}

/-- The image of the closed inner cap. -/
abbrev capF (N : Nest) (A : Launch) : Set Sph := A.embed '' closure (onSphere N.inner.inside)

/-- The image of the inner edge. -/
abbrev capE (N : Nest) (A : Launch) : Set Sph := A.embed '' N.inner.edge.trace

theorem pt_zero_mem_capF (hN : N.valid) (hA : A.valid N) : pt 0 ∈ capF N A := by
  rw [← hA.2.1]
  exact ⟨pt 0, realPt_mem_closure hN.1 ⟨hN.1.1.le, hN.1.2.1.le⟩, rfl⟩

theorem eta_zero {a : Stage} (ha : a.generated) : a.η 0 = 0 := by
  obtain ⟨⟨h0, -, -⟩, -⟩ := ha
  exact h0

/-- **A path that lives forever leaves the closed inner cap through its edge.** -/
theorem exit_of_life_top (hN : N.valid) (hA : A.valid N) {a : Stage} (ha : a.generated)
    (hl : a.life = ⊤) : ∃ t : ℝ≥0, pt (a.η t) ∈ capE N A := by
  by_contra hno
  push_neg at hno
  have hγ : Continuous fun t => pt (a.η t) :=
    OnePoint.continuous_coe.comp (N4_3Start.eta_continuous ha)
  have hin : ∀ t, pt (a.η t) ∈ capF N A := fun t =>
    mem_of_local (isCompact_F hN hA).isClosed (hloc_launch hN hA) hγ
      (by rw [eta_zero ha]; exact pt_zero_mem_capF hN hA)
      (fun t => pt_mem_closure_half (im_nonneg ha t)) (s := t) (fun r _ => hno r) t le_rfl
  have hpole : pole ∈ capF N A :=
    (isCompact_F hN hA).isClosed.mem_of_tendsto (ha.2.2.2 hl) (Eventually.of_forall hin)
  obtain ⟨y, hy, hyp⟩ := hpole
  exact hA.2.2.2.2.2.1 ⟨y, closure_inner_subset hN hy, hyp⟩

theorem trace_path_subset {a : Stage} (ha : a.generated) : a.path.trace ⊆ closure half := by
  have h := (good2_of_generated ha (0 : HField)).2.2
  rwa [← path_eq_raw (good_of_generated ha)] at h

/-- The stop input along announcing stops, with the stopped tracks inside `K`. -/
def StopRec (q : ℝ) (N : Nest) (A : Launch) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Stage) (K : Set ℂ) : Prop :=
  ∀ r : RecordedDrive A.word X, ∃ (τ : ℕ → Ω → ℝ≥0∞)
    (hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n)),
    (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧ Monotone τ ∧
    (∃ S : Ω → Curve, Measurable[⨆ n, (hτ n).measurableSpace] S ∧
      S =ᵐ[P] fun ω => A.segment N (X ω).path) ∧
    (∀ n, ∀ᵐ ω ∂P, H ∩ (X ω).track (τ n ω).toNNReal ⊆ K) ∧
    ∀ n, ∀ᵐ ω ∂P, ∀ r : ℝ≥0, r < (τ n ω).toNNReal → pt ((X ω).η r) ∉ capE N A

/-- **The stop facts hold for every completed coupling.** -/
theorem stopRec_of_coupling (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField} (hCC : CompletedCoupling q A.word e.law X h) :
    StopRec q N A e.law X (pt ⁻¹' capF N A) := by
  intro r
  set P := e.law with hP
  have hXm : Measurable X := hCC.1
  have hreg : Regular X P := regular_of_coupling hCC
  obtain ⟨F, B, hC⟩ := hCC.2.1
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hq hA.1 hC r
  set u : ℝ≥0 → e.space → Sph := fun t ω => pt (etaC X t ω) with hu
  have hE : IsClosed (capE N A) := isClosed_E hN hA
  set Rm := runMax R with hRm
  set τ : ℕ → e.space → ℝ≥0∞ := fun n ω =>
    min (((hittingBtwn u (capE N A) 0 (n : ℝ≥0) ω : ℝ≥0)) : ℝ≥0∞) (Rm n ω) with hτdef
  have hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n) := fun n =>
    (isStoppingTime_hit r hXm hreg hE n).min (isStoppingTime_runMax hRst n)
  have hfin : ∀ n ω, τ n ω = ((lev u (capE N A) Rm n ω : ℝ≥0) : ℝ≥0∞) := fun n ω =>
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).symm
  refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_⟩
  · -- before the lifetime
    intro n
    filter_upwards [hRae] with ω ⟨hmono, hlt, _⟩
    exact (min_le_right _ _).trans_lt (by rw [hRm, runMax_eq hmono]; exact (hlt n).1)
  · -- increasing
    intro m n hmn ω
    exact min_le_min (ENNReal.coe_le_coe.2 (hittingBtwn_mono_right u _ 0 (by exact_mod_cast hmn)))
      (runMax_mono R ω hmn)
  · -- the segment is a limit of stopped records
    set T' : ℕ → e.space → Curve := fun n ω =>
      (stopSt (stopF (fun t => etaC X t ω) (lev u (capE N A) Rm n ω))
        (lev u (capE N A) Rm n ω)).path with hT'
    have hT'm : ∀ n, Measurable[(hτ n).measurableSpace] (T' n) := by
      intro n
      have hlevm : Measurable[(hτ n).measurableSpace] fun ω => lev u (capE N A) Rm n ω := by
        have h1 := (hτ n).measurable.untopA
        convert h1 using 1
        funext ω
        rw [hfin n ω]
        rfl
      have hstage : Measurable[(hτ n).measurableSpace] fun ω =>
          stopSt (stopF (fun t => etaC X t ω) (lev u (capE N A) Rm n ω))
            (lev u (capE N A) Rm n ω) := by
        refine measurable_stopSt (mΩ := (hτ n).measurableSpace) hlevm (fun s => ?_)
          (fun ω => continuous_etaC X ω)
        have h1 := measurable_stopped_etaC r hXm hreg (hτ n) s
        convert h1 using 1
        funext ω
        have key : ∀ x : WithTop ℝ≥0, x = ((lev u (capE N A) Rm n ω : ℝ≥0) : WithTop ℝ≥0) →
            min (lev u (capE N A) Rm n ω) s = (min x (s : WithTop ℝ≥0)).untopA := by
          rintro x rfl
          rw [← WithTop.coe_min]
          rfl
        exact congrArg (fun t => etaC X t ω) (key _ (hfin n ω))
      have e1 : T' n = (fun a => Curve.ofRaw (raw a)) ∘ fun ω =>
          stopSt (stopF (fun t => etaC X t ω) (lev u (capE N A) Rm n ω))
            (lev u (capE N A) Rm n ω) := by
        funext ω
        exact path_stopSt (continuous_etaC X ω) _
      rw [e1]
      exact measurable_path'.comp hstage
    set T : e.space → Curve := fun ω => limUnder atTop fun n => T' n ω with hT
    have hTm : Measurable[⨆ n, (hτ n).measurableSpace] T :=
      measurable_limUnder_curve (mΩ := ⨆ n, (hτ n).measurableSpace) fun n =>
        (hT'm n).mono (le_iSup (fun n => (hτ n).measurableSpace) n) le_rfl
    set T₁ : e.space → Curve := fun ω => (T ω).through (capE N A) with hT₁
    have hT₁m : Measurable[⨆ n, (hτ n).measurableSpace] T₁ :=
      (N37_3.measurable_through hE).comp hTm
    have hle : (⨆ n, (hτ n).measurableSpace) ≤ e.sigma :=
      iSup_le fun n => (hτ n).measurableSpace_le
    have hT₁ae : ∀ᵐ ω ∂P, T₁ ω = (X ω).path.through (capE N A) := by
      filter_upwards [hreg, hRae] with ω ⟨_, _, hg⟩ ⟨hmono, hlt, hconv⟩
      have hηc := N4_3Start.eta_continuous hg
      have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by
        simp only [hu, etaC_eq hηc]
      obtain ⟨Q, hQ, hQE⟩ := stop_limit hg hu' hE (exit_of_life_top hN hA hg) (R := Rm)
        (fun n => by rw [hRm, runMax_eq hmono]; exact (hlt n).1)
        (fun n => by rw [hRm, runMax_eq hmono]; exact (hlt n).2)
        (by simp_rw [hRm, runMax_eq hmono]; exact hconv)
      have hT'eq : (fun n => T' n ω) = fun n =>
          (stopSt (stopF (X ω).η (lev u (capE N A) Rm n ω)) (lev u (capE N A) Rm n ω)).path := by
        funext n
        simp only [hT']
        congr 2
        funext t
        exact etaC_eq hηc (min (lev u (capE N A) Rm n ω) t)
      show (limUnder atTop fun n => T' n ω).through (capE N A) = _
      rw [hT'eq, hQ.limUnder_eq, hQE]
    -- the inverse chart, measurable along the law of the stopped path
    have hpath : AEMeasurable (fun ω => (X ω).path) P := by
      refine ⟨fun ω => Curve.ofRaw (raw (X ω)), measurable_path'.comp hXm, ?_⟩
      filter_upwards [hreg] with ω ⟨_, _, hg⟩
      exact path_eq_raw (good_of_generated hg)
    have hpathE : AEMeasurable (fun ω => (X ω).path.through (capE N A)) P :=
      (N37_3.measurable_through hE).comp_aemeasurable hpath
    have hlawT : P.map T₁ = P.map (fun ω => (X ω).path.through (capE N A)) :=
      Measure.map_congr hT₁ae
    have hΦ : AEMeasurable (fun c : Curve => c.map (InverseOn A.embed
        (closure (onSphere N.outer.inside)))) (P.map T₁) := by
      rw [hlawT]
      refine N17_2Chart.aemeasurable_map (isCompact_F hN hA) (continuousOn_inverseOn hN hA) ?_
      rw [ae_map_iff hpathE (N17_2Chart.isClosed_traceIn (isCompact_F hN hA).isClosed).measurableSet]
      filter_upwards [hreg] with ω ⟨_, _, hg⟩
      refine segment_trace_subset hN hA ?_ (trace_path_subset hg)
      rw [N4_3Start.path_start hg]
      simp [realPt]
    refine ⟨fun ω => hΦ.mk _ (T₁ ω), hΦ.measurable_mk.comp hT₁m, ?_⟩
    have h1 : ∀ᵐ ω ∂P, hΦ.mk _ (T₁ ω) = (T₁ ω).map
        (InverseOn A.embed (closure (onSphere N.outer.inside))) :=
      MeasureTheory.ae_of_ae_map (hT₁m.mono hle le_rfl).aemeasurable hΦ.ae_eq_mk.symm
    filter_upwards [h1, hT₁ae] with ω h1 h2
    rw [h1, h2]
    rfl
  · -- the track stays in the closed inner cap
    intro n
    filter_upwards [hreg] with ω ⟨_, _, hg⟩
    intro z hzt
    obtain ⟨t, ht, htz⟩ := hzt.2
    have hηc := N4_3Start.eta_continuous hg
    have hu' : ∀ t, u t ω = pt ((X ω).η t) := fun t => by
      simp only [hu, etaC_eq hηc]
    have hF := track_mem hg hu' (isCompact_F hN hA).isClosed (hloc_launch hN hA)
      (by rw [eta_zero hg]; exact pt_zero_mem_capF hN hA) Rm n t ht.2
    rw [htz] at hF
    exact hF
  · -- the stops come before the first visit of the inner edge image
    intro n
    filter_upwards [hreg] with ω ⟨_, _, hg⟩
    intro r hr
    have hηc := N4_3Start.eta_continuous hg
    have hu' : u r ω = pt ((X ω).η r) := by simp only [hu, etaC_eq hηc]
    rw [← hu']
    have hr' : r < hittingBtwn u (capE N A) 0 (n : ℝ≥0) ω := by
      refine lt_of_lt_of_le hr ?_
      rw [hfin n ω, ENNReal.toNNReal_coe]
      exact lev_le_hit u (capE N A) Rm n ω
    exact notMem_of_lt_hittingBtwn hr' bot_le

theorem stopSeq_of_coupling (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField} (hCC : CompletedCoupling q A.word e.law X h)
    {v : ℕ → HTest} (hvF : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (pt ⁻¹' capF N A)) :
    StopSeq q N A e.law X v := by
  intro r
  obtain ⟨τ, hτ, h1, h2, h3, h4, -⟩ := stopRec_of_coupling hq hN hA hCC r
  refine ⟨τ, hτ, h1, h2, h3, fun n => ?_⟩
  filter_upwards [h4 n] with ω hω
  intro i z hz
  exact ⟨(v i).tsupport_subset hz, fun hzt => Set.disjoint_left.1 (hvF i) hz (hω hzt)⟩

end Assembly

end IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1

/-- **L3 clause 1 with the stop facts discharged**: the agreement graph from the cap record and
the exterior decomposition, for tests supported off the image of the closed inner cap. -/
theorem agreement_graph' {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y}
    (hρ : Measurable ρ) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) →
      ρ (A.localField N q h) = ρ (A.localField N q k))
    {v : ℕ → HTest} (hv : OrthonormalSeq v) (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hvF : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (pt ⁻¹' capF N A))
    {Ψ : Y × (ℕ → ℝ) → HField} (hΨ : Measurable Ψ)
    (hdec : ∀ᵐ x ∂paired q A.word,
      x.2 = Ψ (ρ (A.localField N q x.2), seqCoeff v (A.word.mean q) x.2)) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 :=
  agreement_graph_cap hq hN hA hρ (measurable_seqCoeff v _) hΨ hdec
    (indep_paired' hq hN hA (hρ.comp (measurable_localField hN hA q)) hloc hv hd
      fun _ _ _ hCC => stopSeq_of_coupling hq hN hA hCC hvF)

end IGBlueprint.Lib.N4_1
