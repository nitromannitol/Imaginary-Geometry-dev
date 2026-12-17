import IGBlueprint.Lib.N15_1RetD
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N17_2Ends
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 15.1 (A): the restarted trace at a finite lifetime

The restarted stage reads its trace through the regularization `creg`, which may collapse a
component to `0`. Instead of continuity of the restarted trace up to its lifetime, this file
uses one more almost sure event in the Markov step: the restarted path meets the open
half-plane (`EvQ`, `ae_rpath_evQ`). This excludes the non-good restart and the collapse of the
imaginary part; the remaining cases already give the imaginary part of the shifted tip before
the lifetime (`im_rStage`), through Leo's `isGeneratingTrace_shiftTip` (before every horizon
inside the lifetime) and `traceAt_eq_of_isGeneratingTrace`.

* `hval_stSh_lt`, `psiW_lt`: the restarted driver before its lifetime, for every lifetime.
* `traceAt_psi`, `im_rStage`: the trace of the restarted driver is the shifted tip before the
  lifetime; the imaginary part of the restarted trace is either `0` or that of the shifted tip.
* `EvQ`, `ae_evQ`, `ae_rpath_evQ`: chords meet the half-plane, also after a restart.
* `retD_of'`, `runRetD`, `ae_noSimplePiece`: part (A) of node 15.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint IGBlueprint.Lib.StageMarkov
open InteractingSLE.LawUnique (upperDyadic dyadicTime)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The restarted driver before its lifetime -/

theorem hval_stSh_lt {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life - t) :
    N2_1.hval (StageMarkov.stSh w t a) s =
      (a.W (t + s) - a.W t, fun i => a.toDrive.left w i (t + s) - a.W t,
        fun j => a.toDrive.right w j (t + s) - a.W t) := by
  have h1 : Continuous fun s : ℝ≥0 => t + s := continuous_const.add continuous_id
  have hc : Continuous fun s : ℝ≥0 => (a.W (t + s) - a.W t,
      fun i : Fin w.left.length => a.toDrive.left w i (t + s) - a.W t,
      fun j : Fin w.right.length => a.toDrive.right w j (t + s) - a.W t) :=
    ((hW.comp h1).sub continuous_const).prodMk
      ((continuous_pi fun i : Fin w.left.length =>
        ((hV .left i.val).comp h1).sub continuous_const).prodMk
        (continuous_pi fun j : Fin w.right.length =>
          ((hV .right j.val).comp h1).sub continuous_const))
  have hd := InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic s
  have hev : ∀ᶠ n in atTop, ((dyadicTime (upperDyadic s n) : ℝ≥0) : ℝ≥0∞) < a.life - t :=
    ((ENNReal.continuous_coe.tendsto s).comp hd).eventually (eventually_lt_nhds hs)
  unfold N2_1.hval
  refine Tendsto.limUnder_eq (((hc.tendsto s).comp hd).congr' ?_)
  filter_upwards [hev] with n hn
  show _ = (if (dyadicTime (upperDyadic s n) : ℝ≥0∞) < a.life - t then _ else 0)
  rw [if_pos hn]
  rfl

theorem psiW_lt {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life - t) :
    (N2_1.Ψ w (StageMarkov.stSh w t a)).W s = a.W (t + s) - a.W t := by
  set f : ℝ≥0 → ℝ := fun s => (N2_1.hval (StageMarkov.stSh w t a) s).1 with hf
  set g : ℝ≥0 → ℝ := fun s => a.W (t + s) - a.W t with hg
  have hgc : Continuous g := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hfg : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life - t → f r = g r := fun r hr => by
    simp only [hf, hg]
    rw [hval_stSh_lt hW hV hr]
  have hspec := StageLaw.frzVal_spec (x₀ := 0) (T := a.life - t) (f := f)
    (hgc.continuousOn.congr fun r hr => hfg r hr)
    (fun hL => by rw [hfg 0 hL]; simp [hg])
    (fun x _ hxL => ⟨g x, ((hgc.tendsto x).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun r hr =>
        (hfg r (by rw [← hxL]; exact ENNReal.coe_lt_coe.2 hr)).symm)⟩)
  show (if (s : ℝ≥0∞) < a.life - t then StageLaw.frzPath 0 (a.life - t) f s else 0) = _
  rw [if_pos hs, StageLaw.frzPath_eq hspec.1, hspec.2.2.1 s hs, hfg s hs]

/-- **The trace of the restarted driver is the shifted tip before the lifetime.** -/
theorem traceAt_psi {w : Word} {t : ℝ≥0} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) {v : ℝ≥0}
    (hv : (v : ℝ≥0∞) < a.life - t) :
    InteractingSLE.LP.traceAt v (N2_1.Ψ w (StageMarkov.stSh w t a)).W =
        InteractingSLE.Zhan.shiftTip a.W t v ∧
      ContinuousWithinAt (InteractingSLE.Zhan.shiftTip a.W t) (Iic v) v := by
  have htv : ((t + v : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [ENNReal.coe_add]
    exact lt_tsub_iff_left.1 hv
  obtain ⟨ρ, hρ1, hρ2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htv
  have hρ1' : t + v < ρ := ENNReal.coe_lt_coe.1 hρ1
  set u : ℝ≥0 := ρ - t with hu
  have hvu : v < u := lt_tsub_iff_left.2 hρ1'
  have htu : ((t + u : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [hu, add_tsub_cancel_of_le (le_self_add.trans hρ1'.le)]
    exact hρ2
  have hgen := InteractingSLE.Zhan.isGeneratingTrace_shiftTip hg.1 hW.continuousOn hW0 htu
  have hsc : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have h1 : InteractingSLE.LP.traceAt v (N2_1.Ψ w (StageMarkov.stSh w t a)).W =
      InteractingSLE.LP.traceAt v (InteractingSLE.Sec7.shiftNN a.W t) :=
    InteractingSLE.LP.traceAt_congr fun r hr => by
      rw [psiW_lt hW hV (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hv)]
      rfl
  refine ⟨?_, ?_⟩
  · rw [h1, InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen hsc.continuousOn
      (InteractingSLE.Sec7.shiftNN_zero _ _) (ENNReal.coe_lt_coe.2 hvu)]
  · exact (hgen.2.1 v (show (v : ℝ≥0∞) ≤ u from ENNReal.coe_le_coe.2 hvu.le)).mono
      fun s hs => show (s : ℝ≥0∞) ≤ u from ENNReal.coe_le_coe.2 ((show s ≤ v from hs).trans hvu.le)

/-- **The imaginary part of the restarted trace** is `0` throughout, or that of the shifted tip
before the lifetime. -/
theorem im_rStage {w : Word} {t : ℝ≥0} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) :
    (∀ s, ((rStage w t a).η s).im = 0) ∨
      ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life - t →
        ((rStage w t a).η v).im = (InteractingSLE.Zhan.shiftTip a.W t v).im := by
  set D := (InteractingSLE.LP.drivingTrace ((N2_1.Ψ w (stSh w t a)).life,
    (N2_1.Ψ w (stSh w t a)).W)).2 with hD
  have him : ∀ s, ((rStage w t a).η s).im = StageLaw.reg (fun u => (D u).im) s := by
    intro s
    show (StageLaw.creg D s).im = _
    simp [StageLaw.creg]
  by_cases hUC : ∀ N : ℕ, InteractingSLE.Sec2.Assembly.UC
      (InteractingSLE.Sec2.Assembly.enc fun u => (D u).im) N
  · right
    intro v hv
    have hDv : ∀ s ≤ v, D s = InteractingSLE.Zhan.shiftTip a.W t s := fun s hs => by
      have hsL : (s : ℝ≥0∞) < a.life - t := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hv
      show (if (s : ℝ≥0∞) < a.life - t then
        InteractingSLE.LP.traceAt s (N2_1.Ψ w (stSh w t a)).W else _) = _
      rw [if_pos hsL]
      exact (traceAt_psi hg hW hV hW0 hsL).1
    have hc : ContinuousWithinAt (fun u => (D u).im) (Iic v) v := by
      have := Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (traceAt_psi (w := w) hg hW hV hW0 hv).2
      exact this.congr (fun s hs => by simp [hDv s hs]) (by simp [hDv v le_rfl])
    rw [him, StageLaw.reg, if_pos hUC, InteractingSLE.Sec2.Assembly.dec_enc hc, hDv v le_rfl]
  · left
    intro s
    rw [him, StageLaw.reg, if_neg hUC]

/-! ### Meeting the half-plane -/

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem pt_notMem_half {z : ℂ} (h : z.im = 0) : pt z ∉ half := by
  rw [N17_2Chart.mem_half, h]
  exact lt_irrefl 0

/-- A stage with a real trace has no point of its raw path in the half-plane. -/
theorem raw_notMem_half {b : Stage} (h : ∀ s, (b.η s).im = 0) (u : unitInterval) :
    PathMeasurable.raw b u ∉ half := by
  rw [PathMeasurable.raw_apply]
  split_ifs
  · unfold Stage.fromTime Stage.endPoint
    split_ifs
    · exact pt_notMem_half (h _)
    · exact pole_notMem_half
    · exact pt_notMem_half (h _)
  · exact pole_notMem_half

/-- The curve meets the half-plane at a rational time. -/
def EvQ (c : Curve) : Prop := ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ c.run q ∈ half

theorem measurableSet_evQ : MeasurableSet {c : Curve | EvQ c} :=
  measurableSet_setOf.2 (Measurable.exists fun q : ℚ => measurable_const.and
    (measurable_const.and (measurableSet_setOf.1
      (N1_1.measurable_run (q : ℝ) N17_2Far.isOpen_half.measurableSet))))

theorem evQ_trace {c : Curve} (h : EvQ c) : ¬ c.trace ⊆ halfᶜ := by
  obtain ⟨q, hq0, hq1, hq⟩ := h
  exact fun hs => hs ⟨q, ⟨hq0, hq1⟩, rfl⟩ hq

theorem mem_of_rat_above₁ {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {F : Set X} (hF : IsClosed F) {s b : ℝ} (hsb : s < b)
    (h : ∀ r : ℚ, s < r → (r : ℝ) < b → f r ∈ F) : f s ∈ F := by
  set S : Set ℝ := Ioo s b ∩ range ((↑) : ℚ → ℝ) with hS
  have hcl : s ∈ closure S := by
    have h1 : Ioo s b ⊆ closure S := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h2 : s ∈ closure (Ioo s b) := by
      rw [closure_Ioo hsb.ne]
      exact ⟨le_rfl, hsb.le⟩
    exact closure_minimal h1 isClosed_closure h2
  have hmem := hf.continuousAt.continuousWithinAt.mem_closure_image hcl
  refine closure_minimal ?_ hF hmem
  rintro _ ⟨x, ⟨hx, r, rfl⟩, rfl⟩
  exact h r hx.1 hx.2

theorem evQ_of_trace {c : Curve} (h : ¬ c.trace ⊆ halfᶜ) : EvQ c := by
  by_contra hn
  refine h ?_
  rintro _ ⟨s, hs, rfl⟩
  have hF : IsClosed halfᶜ := N17_2Far.isOpen_half.isClosed_compl
  have hq : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → c.run q ∈ halfᶜ := fun q h0 h1 hq =>
    hn ⟨q, h0, h1, hq⟩
  rcases hs.2.lt_or_eq with hs1 | hs1
  · exact mem_of_rat_above₁ (N17_2Window.continuous_run c) hF hs1 fun r hr1 hr2 =>
      hq r (hs.1.trans hr1.le) hr2.le
  · have := hq 1 (by norm_num) (by norm_num)
    rw [hs1]
    simpa using this

theorem im_nonneg_gen {a : Stage} (hg : a.generated) (s : ℝ≥0) : 0 ≤ (a.η s).im := by
  by_cases hs : (s : ℝ≥0∞) ≤ a.life
  · exact hg.2.1 s hs
  · have htop : a.life ≠ ⊤ := fun h => hs (by rw [h]; exact le_top)
    rw [hg.2.2.1 s (not_le.1 hs).le]
    exact hg.2.1 _ (by rw [ENNReal.coe_toNNReal htop])

/-- **The path of a generated stage with positive lifetime meets the half-plane.** -/
theorem trace_half {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : 0 < a.life) : ¬ a.path.trace ⊆ halfᶜ := by
  intro hsub
  have hγ0 : 0 < ell a / 2 := half_pos (ell_pos hl)
  obtain ⟨hγ1, hγl⟩ := live_of_lt_ell hγ0.le (half_lt_self (ell_pos hl))
  refine fromTime_grows hg hW hW0 le_rfl hγ0 hγ1 hγl ?_
  rintro _ ⟨u, hu, rfl⟩
  right
  have hu1 : u < 1 := hu.2.trans_lt hγ1
  have hgood := PathMeasurable.good_of_generated hg
  have hmem : a.fromTime u ∈ a.path.trace := by
    rw [PathMeasurable.path_eq_raw hgood]
    refine N17_2Ends.range_subset_trace_ofRaw _ ⟨⟨u, hu.1, hu1.le⟩, ?_⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]
  have hnh := hsub hmem
  unfold Stage.fromTime at hnh ⊢
  rw [if_pos hu1] at hnh ⊢
  set z := a.η (u / (1 - u)).toNNReal
  have him : z.im = 0 := by
    rcases (im_nonneg_gen hg (u / (1 - u)).toNNReal).lt_or_eq with h | h
    · exact absurd ((N17_2Chart.mem_half).2 h) hnh
    · exact h.symm
  have hz : pt z = realPt z.re := by
    show ((z : ℂ) : OnePoint ℂ) = ((z.re : ℂ) : OnePoint ℂ)
    congr 1
    exact Complex.ext rfl (by simp [him])
  rw [hz]
  exact subset_closure ⟨z.re, rfl⟩

theorem ae_evQ {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready) : ∀ᵐ c ∂chordal K w, EvQ c :=
  ae_chordal_of_runs hK hw.1 measurableSet_evQ fun e X hR => by
    obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
    filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
    exact evQ_of_trace (trace_half hfg.2 hfg.1.1 hp.1 (N6_2Runs.life_pos hp hw.2))

/-- **After a restart at a rational time, the path meets the half-plane**, a.s. -/
theorem ae_rpath_evQ {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw K w, ∀ r : ℚ, 0 < r → ((((r : ℝ).toNNReal : ℝ≥0)) : ℝ≥0∞) < a.life →
      EvQ (rpath w (r : ℝ).toNNReal a) := by
  rw [ae_all_iff]
  intro r
  by_cases hr : 0 < r
  swap
  · exact Eventually.of_forall fun a h => absurd h hr
  set t : ℝ≥0 := (r : ℝ).toNNReal with htdef
  have ht : 0 < t := Real.toNNReal_pos.2 (by exact_mod_cast hr)
  have hB : PastMeasurable w t univ := MeasurableSet.univ
  have h := stage_markov_restart hK hw.1 ht hB measurableSet_evQ.compl
  have hS : MeasurableSet {a : Stage | a ∈ univ ∧ (t : ℝ≥0∞) < a.life} :=
    MeasurableSet.univ.inter (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  have hae : (fun a : Stage => chordal K (a.reword w t) {c | EvQ c}ᶜ) =ᵐ[(stageLaw K w).restrict
      {a : Stage | a ∈ univ ∧ (t : ℝ≥0∞) < a.life}] 0 := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [N15_1M.ae_ready_reword hK hw.1 t] with a ha hmem
    exact ae_iff.1 (ae_evQ hK (ha hmem.2))
  have hzero : ∫⁻ a in {a : Stage | a ∈ univ ∧ (t : ℝ≥0∞) < a.life},
      chordal K (a.reword w t) {c | EvQ c}ᶜ ∂stageLaw K w = 0 :=
    (lintegral_congr_ae hae).trans lintegral_zero
  rw [hzero] at h
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_setOf_eq, not_imp] at ha
  exact ⟨mem_univ _, ha.2.1, ha.2.2⟩

/-- **The restart, read through the half-plane event**: the restarted stage is good, and the
imaginary part of its trace is that of the shifted tip before the lifetime. -/
theorem restart_of_evQ {w : Word} {t : ℝ≥0} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) (hev : EvQ (rpath w t a)) :
    rStage w t a ∈ PathMeasurable.good ∧
      ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life - t →
        ((rStage w t a).η v).im = (InteractingSLE.Zhan.shiftTip a.W t v).im := by
  have hF : IsClosed halfᶜ := N17_2Far.isOpen_half.isClosed_compl
  have htr := evQ_trace hev
  refine ⟨?_, ?_⟩
  · by_contra hng
    refine htr (N17_2Comp.trace_ofRaw_subset hF fun u => ?_)
    show PathMeasurable.raw (rStage w t a) u ∈ halfᶜ
    rw [PathMeasurable.raw_apply, if_neg hng]
    exact pole_notMem_half
  · rcases im_rStage (w := w) (t := t) hg hW hV hW0 with h0 | h
    · exact absurd (N17_2Comp.trace_ofRaw_subset hF fun u => raw_notMem_half h0 u) htr
    · exact h

/-! ### Stage returns -/

/-- **Stage returns after a dense set of rational times**, from the pathwise inputs. -/
theorem retD_of' {w : Word} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0)
    (hcL : ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.left w i s.toNNReal} = 0)
    (hcR : ∀ j, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.right w j s.toNNReal} = 0)
    (hearly : ∀ r : ℚ, 0 < r → a ∈ gapEvent w (r : ℝ).toNNReal →
      EarlyIn E1 (rpath w (r : ℝ).toNNReal a))
    (hfr : a.toDrive.frozen w)
    (hev : ∀ r : ℚ, 0 < r → ((((r : ℝ).toNNReal : ℝ≥0)) : ℝ≥0∞) < a.life →
      EvQ (rpath w (r : ℝ).toNNReal a)) :
    RetD realClosure a := by
  intro α β hα hαβ hβ
  obtain ⟨hβ1, hβl⟩ := live_of_lt_ell (hα.trans hαβ.le) hβ
  have hα1 : α < 1 := hαβ.trans hβ1
  set s₁ : ℝ := α / (1 - α) with hs₁
  set s₂ : ℝ := β / (1 - β) with hs₂
  have hs₁0 : 0 ≤ s₁ := div_nonneg hα (by linarith)
  have hs12 : s₁ < s₂ := by
    rw [hs₁, hs₂, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨r, hr1, hr2, hgap⟩ := exists_rat_gap (w := w) hW hV hcL hcR hs₁0 hs12 hβl
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt hs₁0 hr1
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
  set t : ℝ≥0 := (r : ℝ).toNNReal with htdef
  have htr : (t : ℝ) = r := Real.coe_toNNReal _ hr0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hr0
  have htl : (t : ℝ≥0∞) < a.life := hgap.1
  refine ⟨r / (1 + r), ?_, ?_, fun ε hε => ?_⟩
  · have h := phi_lt hs₁0 hr1
    rw [phi_tau hα1] at h
    push_cast
    exact h
  · have h := phi_lt hr0.le hr2
    rw [phi_tau hβ1] at h
    push_cast
    exact h
  obtain ⟨hgood, him⟩ := restart_of_evQ hg hW hV hW0 (hev r hrq htl)
  have hE : EarlyIn E1 (rStage w t a).path := by
    rw [← rpath_eq hgood]
    exact hearly r hrq hgap
  obtain ⟨ρ, htρ, hρl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
  have hρ : (0 : ℝ) < (ρ : ℝ) - t := sub_pos.2 (by exact_mod_cast htρ)
  obtain ⟨v, hv0, hvδ, hvE⟩ := early_of_good hgood isClosed_E1 hE (min ε ((ρ : ℝ) - t))
    (lt_min hε hρ)
  have hvε : (v : ℝ) < ε := hvδ.trans_le (min_le_left _ _)
  have hvρ : (t : ℝ) + v < ρ := by linarith [min_le_right ε ((ρ : ℝ) - t)]
  have htvρ : t + v < ρ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    exact hvρ
  have htvl : ((t + v : ℝ≥0) : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htvρ).trans hρl
  have hvl : (v : ℝ≥0∞) < a.life - t := by
    rw [lt_tsub_iff_left, ← ENNReal.coe_add]
    exact htvl
  have hret := stage_return hg hW hW0 htvl (by rw [← him v hvl]; exact im_of_mem_E1 hvE)
  have hq : ((t : ℝ) / (1 + t)) = (((r / (1 + r) : ℚ)) : ℝ) := by rw [htr]; push_cast; rfl
  refine ⟨((t + v : ℝ≥0) : ℝ) / (1 + (t + v : ℝ≥0)), ⟨?_, ?_⟩, ?_⟩
  · rw [← hq]
    exact phi_lt t.coe_nonneg (by rw [NNReal.coe_add]; linarith [NNReal.coe_pos.2 hv0])
  · rw [← hq, NNReal.coe_add]
    linarith [phi_add_sub t.coe_nonneg v.coe_nonneg]
  · rw [fromTime_phi]
    rcases hret with ⟨s, hs, hse⟩ | hR
    · left
      refine ⟨(s : ℝ) / (1 + s), ⟨div_nonneg s.coe_nonneg (by positivity), ?_⟩, ?_⟩
      · rw [← hq]
        exact phi_le s.coe_nonneg (NNReal.coe_le_coe.2 hs.2)
      · rw [fromTime_phi]
        exact hse
    · right
      exact hR


/-- **`RetD` on every run with the stage law.** -/
theorem runRetD {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) : RunRetD K w := by
  intro e X hR hlaw
  have h1 := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_rpath_early hK hw)
  have h2 := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_rpath_evQ (by linarith) hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, h1, h2] with ω hp hfg h1ω h2ω
  obtain ⟨hpW0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
  exact retD_of' hfg.2 hfg.1.1 hfg.1.2.1 hpW0 hcL hcR h1ω hfg.1 h2ω

/-- **(A) of node 15.1**: no positive interval of a chord lies on a simple arc. -/
theorem ae_noSimplePiece (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready) :
    ∀ᵐ c ∂chordal K w, NoSimplePiece c :=
  ae_noSimplePiece_of_runRetD K (by linarith) w hw (runRetD hK hw)

end IGBlueprint.Lib.N15_1
