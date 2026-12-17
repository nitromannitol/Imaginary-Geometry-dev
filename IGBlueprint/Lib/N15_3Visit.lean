import IGBlueprint.Lib.N15_3Chart
import IGBlueprint.Lib.N4_7Dim
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import InteractingSLE.Spec.RealContact.TermEntryChart
import QuantumZipper.Proofs.Thm14.FromThm13
import InteractingSLE.Spec.Supplement.BW1InEndDetBase
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 15.3: the visit statement of the restart chart

`RestartVisit` (N15_3Chart) is proved here. On an infinite lifetime, take a right mark `x`
exposed at `t` and visited at `u ≥ t`.

* The restarted drive `Ψ w (stSh w t a)` has driver `W(t + ·) − W(t)` and lifetime `⊤`
  (`hval_stSh`, `psi_W`, `psi_life`).
* The shifted Loewner tip `loewnerTip (shiftDrive W t)` generates it ([Yua22] Corollary 1.3,
  `IsLoewnerTrace.isLoewnerTrace_shift`), and it tends to infinity, since the chart at `t` is
  bounded on bounded sets (`gen_shift`). So the restarted path runs through the shifted tip
  (`mem_rpath_trace`).
* The chart at `t` carries the shifted tip at `u − t` to `η u = x`
  (`IsLoewnerTrace.extendFrom_shift_tip`). The forward map is continuous at the exposed point
  `x` and inverts the chart on `ℍ`, so the shifted tip is `g_t(x) − W_t = V_t − W_t`
  (`tip_eq_of_hit`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

local notation "HH" => QuantumZipper.H
open QuantumZipper.RS (shiftDrive)
open InteractingSLE.LawUnique (HistorySpace DrivingValue killedHistory upperDyadic dyadicTime)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The shifted tip at a real hit -/

/-- **The shifted tip at a hit of an exposed real point** is the forward image of the point. -/
theorem tip_eq_of_hit {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x : ℝ}
    {v : ℝ → ℂ} (hv : QuantumZipper.IsForwardSol W (x : ℂ) t v) (hhit : η (t + u) = x) :
    InteractingSLE.loewnerTip (shiftDrive W t) u = v t := by
  obtain ⟨hz, hF, -⟩ := hη.extendFrom_shift_tip hW hW0 ht hu
  set z := InteractingSLE.loewnerTip (shiftDrive W t) u with hzdef
  obtain ⟨y, hy⟩ := hη.hasBdryLimits hW hW0 ht z hz
  have hzc : z ∈ closure HH := by rw [InteractingSLE.closure_H]; exact hz
  have hyx : y = (x : ℂ) := by
    rw [← hhit, ← hF]
    exact (extendFrom_eq hzc hy).symm
  rw [hyx] at hy
  have hc := (InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hW ht hv).tendsto
  have h1 : Tendsto (fun p => fwdMap W t (fwdMapInv W t p)) (𝓝[HH] z) (𝓝 (fwdMap W t x)) :=
    hc.comp hy
  have h2 : Tendsto id (𝓝[HH] z) (𝓝 (fwdMap W t x)) := by
    refine h1.congr' (eventually_nhdsWithin_of_forall fun p hp => ?_)
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hp
  have h3 : Tendsto id (𝓝[HH] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  haveI : (𝓝[HH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
  rw [tendsto_nhds_unique h3 h2]
  exact InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht, le_rfl⟩

/-! ### The restarted drive -/

theorem hval_stSh {w : Word} {t : ℝ≥0} {a : Stage} (hl : a.life = ⊤) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (s : ℝ≥0) :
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
  unfold N2_1.hval
  refine Tendsto.limUnder_eq (((hc.tendsto s).comp hd).congr fun n => ?_)
  show _ = (if (dyadicTime (upperDyadic s n) : ℝ≥0∞) < a.life - t then _ else 0)
  rw [if_pos (by rw [hl, ENNReal.top_sub_coe]; exact ENNReal.coe_lt_top)]
  rfl

theorem psi_life (w : Word) (t : ℝ≥0) {a : Stage} (hl : a.life = ⊤) :
    (N2_1.Ψ w (StageMarkov.stSh w t a)).life = ⊤ := by
  show a.life - t = ⊤
  rw [hl]
  exact ENNReal.top_sub_coe

theorem psi_W {w : Word} {t : ℝ≥0} {a : Stage} (hl : a.life = ⊤) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) :
    (N2_1.Ψ w (StageMarkov.stSh w t a)).W = fun s => a.W (t + s) - a.W t := by
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life - t := fun s => by
    rw [hl, ENNReal.top_sub_coe]
    exact ENNReal.coe_lt_top
  have hf : (fun s => (N2_1.hval (StageMarkov.stSh w t a) s).1) =
      fun s => a.W (t + s) - a.W t := funext fun s => by rw [hval_stSh hl hW hV s]
  have hfc : Continuous fun s : ℝ≥0 => a.W (t + s) - a.W t :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hv : StageLaw.frzVal 0 (a.life - t) (fun s => (N2_1.hval (StageMarkov.stSh w t a) s).1) =
      fun s => a.W (t + s) - a.W t := by
    funext s
    unfold StageLaw.frzVal
    rw [if_neg (by rw [hl, ENNReal.top_sub_coe]; exact ENNReal.top_ne_zero), if_pos (hlt s), hf]
  funext s
  show (if (s : ℝ≥0∞) < a.life - t then StageLaw.frzPath 0 (a.life - t)
    (fun s => (N2_1.hval (StageMarkov.stSh w t a) s).1) s else 0) = _
  rw [if_pos (hlt s), StageLaw.frzPath_eq (by rw [hv]; exact hfc), hv]

/-! ### The restarted path runs through the shifted tip -/

theorem norm_of_pole {f : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ f) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖f t‖) atTop atTop := by
  have h1 : Tendsto f atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  exact tendsto_norm_cocompact_atTop.comp h1

/-- The shifted tip generates the restarted drive, and tends to infinity. -/
theorem gen_shift {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) (t : ℝ≥0) :
    InteractingSLE.IsGeneratingTrace (fun s => a.W (t + s) - a.W t) ⊤
      (fun s : ℝ≥0 => InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s) ∧
    Tendsto (fun s : ℝ≥0 =>
      ‖InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s‖) atTop atTop := by
  set Wr := a.toDrive.realDriver with hWr
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  set S := shiftDrive Wr t with hSdef
  have hS : InteractingSLE.IsLoewnerTrace S (InteractingSLE.loewnerTip S) :=
    hLT.isLoewnerTrace_shift hcW hW0 t.2
  have hSc : Continuous S := QuantumZipper.RS.continuous_shiftDrive hcW t
  set U : ℝ → ℝ := fun x => S x.toNNReal with hUdef
  have hU : Continuous U := hSc.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hUL : InteractingSLE.IsLoewnerTrace U (InteractingSLE.loewnerTip S) := by
    refine ⟨hS.1, hS.2.1, fun s hs => ?_⟩
    rw [← hS.2.2 s hs]
    exact QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hU hSc hs fun x hx => by
      show S ((x.toNNReal : ℝ≥0) : ℝ) = S x
      rw [Real.coe_toNNReal _ hx.1]
  have hgen := InteractingSLE.Theorem14.BW1In.isGeneratingTrace_of_isLoewnerTrace (U := U)
    (fun x => by simp only [hUdef, Real.toNNReal_coe]) hUL
  have hUe : (fun s : ℝ≥0 => U s) = fun s => a.W (t + s) - a.W t := by
    funext s
    show a.W (((t : ℝ) + (((s : ℝ).toNNReal : ℝ≥0) : ℝ))).toNNReal - a.W (t : ℝ).toNNReal =
      a.W (t + s) - a.W t
    rw [Real.toNNReal_coe, ← NNReal.coe_add, Real.toNNReal_coe, Real.toNNReal_coe]
  refine ⟨hUe ▸ hgen, ?_⟩
  -- the tip tends to infinity
  set F := extendFrom HH (fwdMapInv Wr t) with hFdef
  have hFc : ContinuousOn F Hbar :=
    continuousOn_extendFrom (by rw [InteractingSLE.closure_H])
      (hLT.hasBdryLimits hcW hW0 t.2)
  have hη := norm_of_pole (hg.2.2.2 hl)
  have hη' : Tendsto (fun s : ℝ≥0 => ‖a.η (t + s)‖) atTop atTop :=
    hη.comp (tendsto_atTop_mono (fun s : ℝ≥0 => (le_add_self : s ≤ t + s)) tendsto_id)
  refine tendsto_atTop.2 fun R => ?_
  have hK : IsCompact (Hbar ∩ Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).inter_left
      (by rw [← InteractingSLE.closure_H]; exact isClosed_closure)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hFc.mono inter_subset_left)
  filter_upwards [(tendsto_atTop.1 hη') (M + 1)] with s hs
  obtain ⟨hz, hFz, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t.2 s.2
  by_contra hlt
  push Not at hlt
  have hmem : InteractingSLE.loewnerTip S s ∈ Hbar ∩ Metric.closedBall (0 : ℂ) R :=
    ⟨hz, by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le⟩
  have h1 := hM _ hmem
  have e : F (InteractingSLE.loewnerTip S s) = a.η (t + s) := by
    rw [hFdef, hSdef]
    refine hFz.trans ?_
    show a.η (((t : ℝ) + (s : ℝ))).toNNReal = a.η (t + s)
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  rw [e] at h1
  linarith

/-- **The restarted path runs through the shifted tip.** -/
theorem mem_rpath_trace {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (s : ℝ≥0) :
    pt (InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s) ∈
      (StageMarkov.rpath w t a).trace := by
  set b := N2_1.Ψ w (StageMarkov.stSh w t a) with hbdef
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s
    with hη₀
  have hbW := psi_W (w := w) (t := t) hl hW hV
  have hbl := psi_life w t hl
  obtain ⟨hgen, hinf⟩ := gen_shift hW hw0 hg hl t
  have hgen' : InteractingSLE.IsGeneratingTrace b.W b.life η₀ := by
    rw [hbW, hbl]
    exact hgen
  have hbWc : Continuous b.W := by
    rw [hbW]
    exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : b.W 0 = 0 := by
    rw [hbW]
    simp
  have hG : Stage.generated (N61_1.mkStage b) :=
    StageLaw.generated_ctrace hgen' hbWc hb0 fun _ => hinf
  have hη₀c : Continuous η₀ :=
    continuousOn_univ.1 (hgen.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have hct : StageLaw.ctrace b = η₀ := by
    unfold StageLaw.ctrace
    rw [InteractingSLE.LP.drivingTrace_eq hgen' hbWc.continuousOn hb0 fun _ _ => rfl]
    have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) b.life).toNNReal) = η₀ := by
      funext u
      rw [hbl, min_eq_left le_top, ENNReal.toNNReal_coe]
    rw [e]
    exact StageLaw.creg_eq hη₀c
  unfold StageMarkov.rpath N61_1.pathOf
  rw [N4_7Dim.trace_ofRaw]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hu : (s : ℝ) / (1 + s) ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  refine ⟨⟨_, hu⟩, ?_⟩
  rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hG)]
  have hu1 : (s : ℝ) / (1 + s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
    field_simp
    ring
  show (if (s : ℝ) / (1 + s) < 1 then pt ((N61_1.mkStage b).η
      ((s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s))).toNNReal) else _) = _
  rw [if_pos hu1, hq, Real.toNNReal_coe]
  show pt (StageLaw.ctrace b s) = _
  rw [hct]

/-! ### The visit statement -/

/-- The force point of an exposed mark, minus the driver, solves the centred flow. -/
theorem fsol_of_exposed {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) (hVc : ∀ j : Fin w.right.length, Continuous fun t => a.V .right j t)
    (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {j0 : Fin w.right.length}
    (hexp : a.exposed (w.xR j0) t) :
    QuantumZipper.IsForwardSol a.realDriver (w.xR j0 : ℂ) t
      (fun r => ((a.V .right j0 r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)) := by
  have hw0 : a.W 0 = 0 := hp.1
  obtain ⟨-, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -, -, -, -⟩ := hp
  have hlts : ∀ s : ℝ≥0, s ≤ t → (s : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (by exact_mod_cast hs) ht
  have hx0 : 0 < w.xR j0 := by
    rcases (hw.2.2.2 j0).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu⟩ := hexp
      obtain ⟨hne, heq⟩ := hu.2 0 ⟨le_rfl, t.2⟩
      apply hne
      rw [heq, intervalIntegral.integral_same, add_zero, ← h]
      show ((0 : ℝ) : ℂ) - (a.W (0 : ℝ).toNNReal : ℂ) = 0
      rw [Real.toNNReal_zero, hw0]
      simp
  have hint : ∀ v : ℝ≥0, v ≤ t → IntervalIntegrable
      (fun s => 2 / N2_6.gapF (fun t => a.V .right (j0 : ℕ) t) a.W s) MeasureTheory.volume 0 v := by
    intro v hv
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlts v hv) j0).const_mul (-2))
    show -2 * (a.W s.toNNReal - a.V .right (j0 : ℕ) s.toNNReal)⁻¹ =
      2 / (a.V .right (j0 : ℕ) s.toNNReal - a.W s.toNNReal)
    rw [show a.V .right (j0 : ℕ) s.toNNReal - a.W s.toNNReal =
      -(a.W s.toNNReal - a.V .right (j0 : ℕ) s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hpos0 : ∀ s : ℝ≥0, s ≤ t → a.W s < a.V .right j0 s := by
    intro s hs
    have hne : a.V .right j0 s ≠ a.W s := fun he =>
      not_exposed_of_contact_local a hW hw0 (hVc j0) hx0 (hvR0 j0)
        (fun v hv => hvReq v (hlts v (hv.trans hs)) j0) (hint s hs) he
        (exposed_mono a hexp hs)
    exact lt_of_le_of_ne (hwle s (hlts s hs) j0) (Ne.symm hne)
  exact fsol_of_V a (hVc j0) hW (fun s hs => hvReq s (hlts s hs) j0) hpos0

/-- **The visit statement of the restart chart.** -/
theorem restartVisit (K : ℝ) : RestartVisit K := by
  intro w hw j0 e X hR
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg hl t ht hexp hvis
  obtain ⟨u, htu, hu⟩ := hvis
  obtain ⟨hfr, hg⟩ := hfg
  have hW : Continuous (X ω).W := hfr.1
  have hV : ∀ s i, Continuous ((X ω).V s i) := hfr.2.1
  have hw0 : (X ω).W 0 = 0 := hp.1
  have htl : (t : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  have hv := fsol_of_exposed hp hW (fun j => hV .right j) hw htl hexp
  have hγ : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous (X ω).toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace (X ω).toDrive.realDriver
      (fun s : ℝ => (X ω).η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hut : (0 : ℝ) ≤ (u : ℝ) - t := sub_nonneg.2 (by exact_mod_cast htu)
  have htip := tip_eq_of_hit hLT hcW hW0 t.2 hut hv (by
    show (X ω).η (((t : ℝ) + ((u : ℝ) - t))).toNNReal = _
    rw [add_sub_cancel, Real.toNNReal_coe, hu])
  have hmem := mem_rpath_trace (w := w) (t := t) hW hV hw0 hg hl (u - t)
  rw [NNReal.coe_sub htu] at hmem
  erw [htip] at hmem
  show realPt ((X ω).toDrive.right w j0 t - (X ω).W t) ∈ (StageMarkov.rpath w t (X ω)).trace
  convert hmem using 2
  have e : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  show pt (((X ω).V .right j0 t - (X ω).W t : ℝ) : ℂ) =
    pt (((X ω).V .right j0 ((t : ℝ)).toNNReal - (X ω).W ((t : ℝ)).toNNReal : ℝ) : ℂ)
  rw [e]

/-- **The upper bound of node 15.3 on the right**, with no hypothesis on the restart. -/
theorem upper_right_of_pole {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ Side.right.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I) :
    w.cum .right |x| ≤ crit K :=
  upper_right' hK hw hc hIo hs hIm hf (restartVisit K) hx

end IGBlueprint.Lib.N15_3
