import IGBlueprint.Lib.N4_5ZO
import IGBlueprint.Lib.N2_2Trace
import InteractingSLE.Spec.Dimension.TraceBridge
import QuantumZipper.Proofs.RS.GenerationBasic
import InteractingSLE.Spec.Coupling.MartMeansLife

/-!
# Node 4.5: freezing parts of the domain off the trace

For a generated stage with a continuous driver, the trace at a time `s` before the lifetime lies in
the closure of the complement of the hull at `s` (`eta_mem_closure`), hence outside the interior of
every earlier hull. So a component of the domain off the trace up to `t` that lies in the hull at
`t` is never met by the later trace (**`geo_comp`**): it is the part `C` asked by the freezing
lemmas.

The running maxima of Leo's localizing stops at a point `z₀` announce, strictly from below, a stop
that is the swallowing time of `z₀` before the lifetime (`exists_close_stop`); the avoidance of a
compact set by the trace is an event at a stop up to a null set (`exists_avoid_event`). Together
they give the mean at the end in a pocket closed before the lifetime for tests supported in a
connected compact part of the pocket (**`mean_end_early_conn`**), given that the pocket is
swallowed at its closing time, and with `mean_end_late` in every eligible pocket
(**`mean_end_pocket`**).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZP

open IGBlueprint IGBlueprint.Lib.N4_5L

local notation "QH" => QuantumZipper.H

theorem zero_mem_closure_H : (0 : ℂ) ∈ closure QH := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show (0 : ℝ) < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, mul_one]
    linarith
  · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith

/-- **The trace lies on the closure of the complement of its hull.** -/
theorem eta_mem_closure {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    a.η s ∈ closure (QH \ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) s) := by
  have hT := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip ha.1 hW.continuousOn hW0 hs
  have : (𝓝[QH] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_H
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal)
    (by simpa using hW0) s.coe_nonneg hz

theorem fwdHull_mono {W : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) :
    QuantumZipper.fwdHull W s ⊆ QuantumZipper.fwdHull W t := fun _ hz =>
  ⟨hz.1, hz.2.trans (ENNReal.ofReal_le_ofReal hst)⟩

theorem offAt_eq (a : Stage) (u : ℝ≥0∞) : offAt a u = QH \ a.track u.toNNReal := by
  unfold offAt
  ext z
  simp only [Set.mem_sdiff, mem_inter_iff, not_and]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- **A part swallowed at `t` is never met by the later trace.** Let `t < life`, let `Kc` be a
connected set off the trace up to `t` containing a point `z₀` of the hull at `t`. Then the component
`C` of the domain off the trace up to `t` containing `z₀` is open, relatively closed in that domain,
contains `Kc` and avoids the trace up to every time `u < life`. -/
theorem geo_comp {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t u : ℝ≥0∞} (ht : t < a.life) (hu : u < a.life) {Kc : Set ℂ} (hKc : IsPreconnected Kc)
    (hKs : Kc ⊆ offAt a t) {z₀ : ℂ} (hz₀ : z₀ ∈ Kc)
    (hzK : z₀ ∈ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (t.toNNReal : ℝ)) :
    ∃ C : Set ℂ, IsOpen C ∧ C ⊆ offAt a u ∧ closure C ∩ offAt a t ⊆ C ∧ Kc ⊆ C := by
  set U := offAt a t with hU
  have hUo := (IGBlueprint.Lib.N4_5M.offAt_open ha.1 ht).1
  set C := connectedComponentIn U z₀ with hC
  have hCo : IsOpen C := hUo.connectedComponentIn
  have hz₀U : z₀ ∈ U := hKs hz₀
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hne : t ≠ ⊤ := ne_top_of_lt ht
  have htl : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by rwa [ENNReal.coe_toNNReal hne]
  set K := QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (t.toNNReal : ℝ) with hK
  -- the component lies in the hull
  have hCK : C ⊆ K := by
    obtain ⟨⟨z₁, hz₁, hcomp⟩, -⟩ := ha.1.2.2 t.toNNReal htl
    have hUe : U = QH \ a.η '' Icc 0 t.toNNReal := offAt_eq a t
    intro z hz
    by_contra hzn
    have hzH : z ∈ QH := (hCU hz).1
    have hz1 : z ∈ connectedComponentIn (QH \ a.η '' Icc 0 t.toNNReal) z₁ := by
      rw [hcomp]; exact ⟨hzH, hzn⟩
    have e1 : connectedComponentIn U z = C := connectedComponentIn_eq hz |>.symm
    have e2 : connectedComponentIn (QH \ a.η '' Icc 0 t.toNNReal) z₁ =
        connectedComponentIn (QH \ a.η '' Icc 0 t.toNNReal) z := connectedComponentIn_eq hz1
    have hz₀' : z₀ ∈ connectedComponentIn U z := by
      rw [e1]; exact mem_connectedComponentIn hz₀U
    rw [hUe] at hz₀'
    rw [← e2, hcomp] at hz₀'
    exact hz₀'.2 hzK
  refine ⟨C, hCo, ?_, ?_, hKc.subset_connectedComponentIn hz₀ hKs⟩
  · intro z hz
    have hzU : z ∈ offAt a t := hCU hz
    rw [offAt_eq] at hzU ⊢
    refine ⟨hzU.1, ?_⟩
    rintro ⟨s, hs, rfl⟩
    by_cases hst : s ≤ t.toNNReal
    · exact hzU.2 ⟨s, ⟨hs.1, hst⟩, rfl⟩
    · push Not at hst
      have hsl : (s : ℝ≥0∞) < a.life := by
        refine lt_of_le_of_lt ?_ hu
        calc (s : ℝ≥0∞) ≤ ((u.toNNReal : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hs.2
          _ ≤ u := ENNReal.coe_toNNReal_le_self
      have h1 := eta_mem_closure ha hW hW0 hsl
      have h2 : closure (QH \ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) s) ⊆
          closure (QH \ K) := closure_mono (sdiff_subset_sdiff_right
            (fwdHull_mono (by exact_mod_cast hst.le)))
      obtain ⟨y, hyC, hy⟩ := closure_nonempty_iff.1 ⟨_, hCo.inter_closure ⟨hz, h2 h1⟩⟩
      exact hy.2 (hCK hyC)
  · rintro x ⟨hxc, hxU⟩
    have hxo : IsOpen (connectedComponentIn U x) := hUo.connectedComponentIn
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxc _ hxo (mem_connectedComponentIn hxU)
    have e1 := connectedComponentIn_eq hy1
    have e2 := connectedComponentIn_eq hy2
    rw [hC, e2, ← e1]
    exact mem_connectedComponentIn hxU

/-! ### A closing stop announced from below -/

section Close

open IGBlueprint.Lib.N2_2Integrand InteractingSLE.Coupling.MartMeans

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

omit mΩ in
theorem le_runMax (R : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ∀ n, R n ω ≤ runMax R n ω
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

theorem isStoppingTime_iSup {G : Filtration ℝ≥0 mΩ} {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime G (τ n)) : IsStoppingTime G fun ω => ⨆ n, τ n ω := by
  intro i
  convert MeasurableSet.iInter fun n => hτ n i using 1
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  exact iSup_le_iff

/-- **A stop announced strictly from below at the swallowing time of a point.** Along an
announcing sequence of the lifetime, the running maxima of Leo's localizing stops at `z₀` increase
to a stop `σ` that is almost surely the minimum of the lifetime and the swallowing time of `z₀`,
and stay strictly below it. -/
theorem exists_close_stop (hC : SignedCoupling q w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) {z₀ : ℂ} (hz₀ : z₀ ∈ QH) :
    ∃ τ : ℕ → Ω → ℝ≥0∞, ∃ _hτ : ∀ j, IsStoppingTime (driveInfo P w X r) (τ j),
      (∀ j, τ j ≤ τ (j + 1)) ∧ ∃ σ : Ω → ℝ≥0∞, ∃ _hσ : IsStoppingTime (driveInfo P w X r) σ,
      (∀ j, τ j ≤ σ) ∧ (∀ ω, Tendsto (fun j => τ j ω) atTop (𝓝 (σ ω))) ∧
      ∀ᵐ ω ∂P, σ ω = min (X ω).life
          (QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀) ∧
        ∀ j, τ j ω < σ ω := by
  have hz : 0 < z₀.im := hz₀
  have hRC : (driveInfo P w X r).IsRightContinuous := by
    unfold driveInfo InteractingSLE.drivingFiltration InteractingSLE.usualAugmentation
    infer_instance
  have hSm : ∀ ω, Monotone fun n => S n ω := fun ω => monotone_nat_of_le_succ fun n => hmono n ω
  set T : ℕ → Ω → ℝ≥0 := fun n ω => (min (S n ω) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal with hTdef
  have hTc : ∀ n ω, ((T n ω : ℝ≥0) : ℝ≥0∞) = min (S n ω) ((n : ℝ≥0) : ℝ≥0∞) := fun n ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hTst : ∀ n, IsStoppingTime (driveInfo P w X r) fun ω => (T n ω : WithTop ℝ≥0) :=
    fun n => by
      have e : (fun ω => (T n ω : WithTop ℝ≥0)) = fun ω => min (S n ω) ((n : ℝ≥0) : ℝ≥0∞) :=
        funext fun ω => hTc n ω
      rw [e]
      exact (hS n).min_const (n : ℝ≥0)
  have hTm : ∀ ω, Monotone fun n => T n ω := fun ω n m hnm => by
    rw [← ENNReal.coe_le_coe, hTc, hTc]
    exact min_le_min (hSm ω hnm) (by exact_mod_cast hnm)
  set G := goodSet P X with hGdef
  have hG : ∀ t, MeasurableSet[driveInfo P w X r t] G := fun t =>
    (driveInfo P w X r).mono bot_le _ (IGBlueprint.Lib.N2_2Integrand.goodSet_drive hC r)
  have hGs := goodSet_spec hC
  have hGc : ∀ ω ∈ G, ContinuousOn (fun t => drvW X t ω) {t | (t : ℝ≥0∞) < drvζ X ω} :=
    fun ω hω => (hGs.2.2 ω hω).2.1
  set ρ : ℕ → Ω → ℝ≥0∞ := fun j => locStopL z₀ j T (drvζ X) G (drvW X) with hρdef
  have hρ : ∀ j, IsStoppingTime (driveInfo P w X r) (ρ j) := fun j =>
    isStoppingTime_locStopL (IGBlueprint.Lib.N2_2Integrand.adaptedBefore_drive r) hGc hG
      (hTst j) hz
  set τ := runMax ρ with hτdef
  have hτ := runMax_stop hρ
  set σ : Ω → ℝ≥0∞ := fun ω => ⨆ j, τ j ω with hσdef
  have hσ : IsStoppingTime (driveInfo P w X r) σ := isStoppingTime_iSup hτ
  have hτm : ∀ ω, Monotone fun j => τ j ω := fun ω =>
    monotone_nat_of_le_succ fun j => runMax_le_succ ρ j ω
  refine ⟨τ, hτ, fun j => runMax_le_succ ρ j, σ, hσ, fun j ω => le_iSup (fun j => τ j ω) j,
    fun ω => tendsto_atTop_iSup (hτm ω), ?_⟩
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have := hGs.2.1
    simpa [compl_def] using this
  filter_upwards [hGae, hfg, hSt, ae_all_iff.2 hSl] with ω hωG hfg hSt hSl
  have hW := hfg.1.1
  have hW0 : drvW X 0 ω = 0 := (hGs.2.2 ω hωG).2.2
  have hTl : ∀ n, ((T n ω : ℝ≥0) : ℝ≥0∞) < drvζ X ω := fun n => by
    rw [hTc]; exact (min_le_left _ _).trans_lt (hSl n)
  set m₀ := min (X ω).life (QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀)
  -- each localizing stop is strictly below `m₀`
  have hρlt : ∀ j, ρ j ω < m₀ := fun j => by
    have hsafe := isSafeAt_locTimeL (hGc ω hωG) hW0 hz j (hTl j)
    show locStopL z₀ j T (drvζ X) G (drvW X) ω < m₀
    rw [locStopL_of_mem hωG]
    refine lt_min hsafe.1 ?_
    obtain ⟨v, hv⟩ := (hsafe.2.2.2 z₀ (Metric.mem_closedBall_self (locRad_pos hz j).le)).1
    have hn := InteractingSLE.Ito.notMem_fwdHull_of_isForwardSol
      (hW.comp continuous_real_toNNReal) hz (NNReal.coe_nonneg _) hv
    have h1 : ENNReal.ofReal ((locTimeL z₀ j (T j ω) (drvζ X ω) fun t => drvW X t ω : ℝ≥0) : ℝ)
        < QuantumZipper.swallowTime (InteractingSLE.Ito.rpath fun t => drvW X t ω) z₀ :=
      lt_of_not_ge fun hle => hn ⟨hz₀, hle⟩
    rwa [ENNReal.ofReal_coe_nnreal] at h1
  have hτlt : ∀ j, τ j ω < m₀ := runMax_lt hρlt
  -- the supremum is `m₀`
  have hTex : ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∃ n, t ≤ T n ω := fun t ht => by
    have h1 := (hSt.eventually (lt_mem_nhds ht))
    have h2 : ∀ᶠ n : ℕ in atTop, (t : ℝ≥0∞) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ≥0)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ENNReal.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    refine ⟨n, ?_⟩
    rw [← ENNReal.coe_le_coe, hTc]
    exact le_min hn1.le hn2
  have hσe : σ ω = m₀ := by
    refine le_antisymm (iSup_le fun j => (hτlt j).le) ?_
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hts : (t : ℝ≥0∞) <
        QuantumZipper.swallowTime (InteractingSLE.Ito.rpath fun t => drvW X t ω) z₀ :=
      ht.trans_le (min_le_right _ _)
    have htz : (t : ℝ≥0∞) < drvζ X ω := ht.trans_le (min_le_left _ _)
    obtain ⟨n, hn⟩ := (eventually_lt_locTimeL (hGc ω hωG) hz (hTm ω) hTex hts htz).exists
    calc (t : ℝ≥0∞) ≤ ρ n ω := by
          show (t : ℝ≥0∞) ≤ locStopL z₀ n T (drvζ X) G (drvW X) ω
          rw [locStopL_of_mem hωG]
          exact ENNReal.coe_le_coe.2 hn.le
      _ ≤ τ n ω := le_runMax ρ ω n
      _ ≤ σ ω := le_iSup (fun j => τ j ω) n
  exact ⟨hσe, fun j => hσe ▸ hτlt j⟩

/-- **An event at a stop on which a compact part of `ℍ` avoids the trace**, up to a null set. -/
theorem exists_avoid_event (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) {Kc : Set ℂ} (hK : IsCompact Kc) (hKH : Kc ⊆ QH) :
    ∃ A : Set Ω, MeasurableSet[hτ.measurableSpace] A ∧
      ∀ᵐ ω ∂P, (ω ∈ A ↔ Disjoint Kc (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) := by
  obtain ⟨Av, hAm, hAe, -⟩ := exists_trace_version hC r hτ hτζ
  set U : ℚ → Set ℂ := fun ε => QH ∩ Metric.thickening (ε : ℝ) Kc with hU
  have hUo : ∀ ε, IsOpen (U ε) := fun ε =>
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_thickening
  refine ⟨⋃ (ε : ℚ) (_ : 0 < ε), {ω | ¬ (Av ω ∩ U ε).Nonempty}, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun ε => MeasurableSet.iUnion fun _ => ?_
    have h1 : MeasurableSet[InteractingSLE.hittingSigma] {T : Set ℂ | (T ∩ U ε).Nonempty} :=
      MeasurableSpace.measurableSet_generateFrom ⟨U ε, hUo ε, inter_subset_left, rfl⟩
    exact (hAm h1).compl
  · filter_upwards [hAe, hC.2.2, hτζ] with ω hω hg hlt
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, hω, not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨ε, hε, he⟩
      rw [Set.disjoint_left]
      intro z hz hz'
      have : z ∈ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal) ∩ U ε :=
        ⟨hz', hKH hz, Metric.self_subset_thickening (by exact_mod_cast hε) Kc hz⟩
      rw [he] at this
      exact this
    · intro hd
      have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
      have hcpt : IsCompact ((X ω).track (τ ω).toNNReal) := by
        refine isCompact_Icc.image_of_continuousOn (hg.2.1.mono fun u hu => ?_)
        exact le_trans (ENNReal.coe_le_coe.2 hu.2) (by rw [ENNReal.coe_toNNReal hne]; exact hlt.le)
      have hd' : Disjoint Kc ((X ω).track (τ ω).toNNReal) := by
        rw [Set.disjoint_left]
        intro z hz hz'
        exact Set.disjoint_left.1 hd hz ⟨hKH hz, hz'⟩
      obtain ⟨δ, hδ, hdδ⟩ := hd'.exists_thickenings hK hcpt.isClosed
      obtain ⟨ε, hε0, hεδ⟩ := exists_rat_btwn hδ
      refine ⟨ε, by exact_mod_cast hε0, ?_⟩
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨-, hz⟩, -, hzK⟩
      exact Set.disjoint_left.1 hdδ (Metric.thickening_mono hεδ.le Kc hzK)
        (Metric.self_subset_thickening hδ _ hz)

/-- Almost surely every eligible pocket of the stage of an ordinary coupling has a frozen closing,
and the driver is continuous and starts at `0`. -/
theorem ae_frozen_coupling {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ ω ∂P, (X ω).W 0 = 0 ∧ ∀ p : Pocket, p.eligible w (X ω).path →
      IGBlueprint.Lib.N4_5ZL.Frozen k w (X ω) p := by
  have hlaw := IGBlueprint.Lib.N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg
  have hfr : ∀ᵐ ω ∂P, (X ω).generated → (X ω).toDrive.frozen w → SimpleStage (X ω) →
      (X ω).W 0 = 0 → (X ω).toDrive.transports w → ∀ p : Pocket, p.eligible w (X ω).path →
      IGBlueprint.Lib.N4_5ZL.Frozen k w (X ω) p := by
    have h1 := IGBlueprint.Lib.N4_5ZL.ae_frozen k w hk.1
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hsimple : ∀ᵐ ω ∂P, SimpleStage (X ω) := by
    have h1 := IGBlueprint.Lib.N2_8Four.n2_8_of_transfer k w hk hw
      (IGBlueprint.Lib.N2_8Transfer.simpleTransfer hk hw)
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hW0 : ∀ᵐ ω ∂P, (X ω).W 0 = 0 := by
    filter_upwards [hC.2.1.1.2.2.2.2] with ω hω using hω.1
  have htr := IGBlueprint.Lib.N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X)
    (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  filter_upwards [hfr, hsimple, hW0, htr, hfg] with ω hF hs hW0 htr hfg
  exact ⟨hW0, hF hfg.2 hfg.1 hs hW0 htr.2⟩

open IGBlueprint.Lib.N2_8 in
/-- **The mean at the end in a pocket closed before the lifetime, for a test supported in a
connected compact part `Kc` of the pocket**, given that the pocket is swallowed at its closing time:
the closing stop is the swallowing time of a point `z₀ ∈ Kc`. -/
theorem mean_end_early_conn {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) (Φ : HTest)
    {Kc : Set ℂ} (hKc : IsCompact Kc) (hKp : IsPreconnected Kc) (hKH : Kc ⊆ QH)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Kc) (hΦK : tsupport Φ ⊆ Kc)
    (hswal : ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → Kc ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life →
      z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p).toNNReal : ℝ)) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → Kc ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨τ, hτ, hτm, σ, hσ, hle, hlim, hσae⟩ :=
    exists_close_stop hC hfg r hS hmono hSl hSt (hKH hz₀)
  have hσml : ∀ m, ∀ᵐ ω ∂P, min (σ ω) (S m ω) < (X ω).life := fun m => by
    filter_upwards [hSl m] with ω hω using (min_le_right _ _).trans_lt hω
  choose A hAm hAe using fun m =>
    exists_avoid_event hC r (hσ.min (hS m)) (hσml m) hKc hKH
  set E : ℕ → Set Ω := fun m => {ω | σ ω < S m ω} ∩ A m with hEdef
  have hE : ∀ m, MeasurableSet[(hσ.min (hS m)).measurableSpace] (E m) := fun m => by
    refine MeasurableSet.inter ?_ (hAm m)
    have h0 : MeasurableSet[hσ.measurableSpace ⊓ (hS m).measurableSpace] {ω | S m ω ≤ σ ω} :=
      MeasurableSpace.measurableSet_inf.2
        ⟨(hS m).measurableSet_stopping_time_le hσ, (hS m).measurableSet_le_stopping_time hσ⟩
    have h1 : MeasurableSet[(hσ.min (hS m)).measurableSpace] {ω | S m ω ≤ σ ω} := by
      rw [IsStoppingTime.measurableSpace_min hσ (hS m)]; exact h0
    have e : {ω | σ ω < S m ω} = {ω | S m ω ≤ σ ω}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    rw [e]
    exact h1.compl
  have hfz := ae_frozen_coupling hk hw hC hXm hfg
  -- the swallowing time of `z₀` is the stop where `σ < S m`
  have hgeo : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E m → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (S n ω) ∧ closure C ∩ offAt (X ω) (min (σ ω) (S m ω)) ⊆ C ∧
      tsupport Φ ⊆ C := fun m n _ => by
    filter_upwards [hAe m, hσae, hfg, hfz, hSl m, hSl n] with ω hA hσω hfg hfz hlm hln hω
    obtain ⟨hσS, hωA⟩ := hω
    have emin : min (σ ω) (S m ω) = σ ω := min_eq_left hσS.le
    have hσl : σ ω < (X ω).life := hσS.trans hlm
    have hdis : Disjoint Kc (IGBlueprint.H ∩ (X ω).track (σ ω).toNNReal) := by
      have h0 : Disjoint Kc (IGBlueprint.H ∩ (X ω).track (min (σ ω) (S m ω)).toNNReal) :=
        hA.1 hωA
      rw [emin] at h0
      exact h0
    have hKs : Kc ⊆ offAt (X ω) (σ ω) := fun z hz =>
      ⟨hKH hz, fun h' => Set.disjoint_left.1 hdis hz h'⟩
    have hsw : σ ω = QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ := by
      rcases min_choice (X ω).life
        (QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀) with e | e
      · rw [hσω.1, e] at hσl; exact absurd hσl (lt_irrefl _)
      · rw [hσω.1, e]
    have hzK : z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((σ ω).toNNReal : ℝ) := by
      refine ⟨hKH hz₀, ?_⟩
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt hσl), ← hsw]
    obtain ⟨C, hCo, hCs, hCc, hKC⟩ := geo_comp hfg.2 hfg.1.1 hfz.1 hσl hln hKp hKs hz₀ hzK
    exact ⟨C, hCo, hCs, by rw [emin]; exact hCc, hΦK.trans hKC⟩
  have hcov : ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      Kc ⊆ points p.dom → IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p = σ ω ∧ (∀ j, τ j ω < σ ω) ∧
        ∃ m, ω ∈ E m ∧ σ ω < S m ω := by
    filter_upwards [ae_all_iff.2 hAe, hσae, hfg, hfz, hSt, hswal] with ω hA hσω hfg hfz hSt hsw
    intro p hp _ hKp' hcl
    set c := IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p
    have hFr := hfz.2 p hp
    have hz₀p : z₀ ∈ points p.dom := hKp' hz₀
    have h1 : QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ ≤ c := by
      have h := (hsw p hp hKp' hcl).2
      rwa [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt hcl)] at h
    have h2 : c ≤ QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ := by
      refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
      have hd := IGBlueprint.Lib.N4_5ZM.disjoint_hull hp.1 hFr ht
      have hn : z₀ ∉ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) (t : ℝ) :=
        fun h' => Set.disjoint_left.1 hd hz₀p h'
      have : ENNReal.ofReal (t : ℝ) <
          QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ :=
        lt_of_not_ge fun hle => hn ⟨hKH hz₀, hle⟩
      rw [ENNReal.ofReal_coe_nnreal] at this
      exact this.le
    have hcσ : c = σ ω := by
      rw [hσω.1, le_antisymm h1 h2, min_eq_right hcl.le]
    have hσl : σ ω < (X ω).life := hcσ ▸ hcl
    obtain ⟨m, hm⟩ := (hSt.eventually (lt_mem_nhds hσl)).exists
    refine ⟨hcσ, hσω.2, m, ⟨hm, ?_⟩, hm⟩
    refine (hA m).2 ?_
    rw [Set.disjoint_left]
    rintro z hz ⟨-, hz'⟩
    exact (IGBlueprint.Lib.N4_5ZO.pocket_sub_offAt hfg.2 hp.1 (min (σ ω) (S m ω)) (hKp' hz)).2
      ⟨hKH hz, hz'⟩
  have hmain := IGBlueprint.Lib.N4_5ZO.mean_end_early_of hk hw hC hXm hfg r hS hmono hSl Φ hτ hτm
    hσ hle (Eventually.of_forall hlim) hE hgeo (fun ω p => Kc ⊆ points p.dom) hcov
  filter_upwards [hmain] with ω hω p hp hKp' hcl m hm
  exact hω p hp (hΦK.trans hKp') hKp' hcl m hm

/-- **The mean at the end in every eligible pocket containing a connected compact part `Kc`**
(closed at or before the lifetime), given that the pockets closed before the lifetime are swallowed
at their closing time. -/
theorem mean_end_pocket {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) (Φ : HTest)
    {Kc : Set ℂ} (hKc : IsCompact Kc) (hKp : IsPreconnected Kc) (hKH : Kc ⊆ QH)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Kc) (hΦK : tsupport Φ ⊆ Kc)
    (hswal : ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → Kc ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life →
      z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p).toNNReal : ℝ)) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → Kc ⊆ points p.dom → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  filter_upwards [IGBlueprint.Lib.N4_5ZN.mean_end_late hk hw hC hXm hfg r hS hmono hSl hSt Φ,
    mean_end_early_conn hk hw hC hXm hfg r hS hmono hSl hSt Φ hKc hKp hKH hz₀ hΦK hswal, hfg]
    with ω h1 h2 hfg p hp hKp' m hm
  rcases (IGBlueprint.Lib.N4_5ZE.closeTime_le hp.1 hfg.2).eq_or_lt with e | e
  · exact h1 p hp (hΦK.trans hKp') e m hm
  · exact h2 p hp hKp' e m hm

end Close

end IGBlueprint.Lib.N4_5ZP
