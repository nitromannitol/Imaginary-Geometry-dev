import IGBlueprint.Lib.StageMarkovM2
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import InteractingSLE.Spec.RealContact.TermEntryChart
import QuantumZipper.Proofs.Thm14.FromThm13
import InteractingSLE.Spec.Supplement.BW1InEndDetBase
import InteractingSLE.Spec.Supplement.LPTrace

/-! Common restart facts for visits and strict records. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N15_3
open IGBlueprint
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
local notation "HH" => QuantumZipper.H
open QuantumZipper.RS (shiftDrive)
open InteractingSLE.LawUnique (HistorySpace DrivingValue killedHistory upperDyadic dyadicTime)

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

theorem rpath_stage {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    : ∃ b : Stage, b ∈ PathMeasurable.good ∧ b.life = ⊤ ∧ b.η 0 = 0 ∧
      StageMarkov.rpath w t a = Curve.ofRaw (PathMeasurable.raw b) ∧
      b.η = fun u : ℝ≥0 => InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive a.toDrive.realDriver t) u := by
  set b := N2_1.Ψ w (StageMarkov.stSh w t a) with hbdef
  set η₀ : ℝ≥0 → ℂ := fun u =>
    InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive a.toDrive.realDriver t) u with hη₀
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
  have hgood := PathMeasurable.good_of_generated hG
  have hl' : (N61_1.mkStage b).life = ⊤ := hbl
  have h0 : (N61_1.mkStage b).η 0 = 0 := by
    show StageLaw.ctrace b 0 = 0
    rw [hct]
    exact hgen.1
  exact ⟨N61_1.mkStage b,hgood,hl',h0,rfl,hct⟩

end IGBlueprint.Lib.N15_3
