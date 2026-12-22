import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N27_4_ChartPrefix

/-!
# Node 27.4: stopped data of the reference stage and the value of a return (cards 81-85)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.PathMeasurable

/-! ### Card 82: the branch is simple -/

theorem path_simple_of_branch {p : Pocket} {c d : Curve} {Q : Stage} (hp : p.ofChord c)
    (hd : d.Simple) (hf : p.follows d) (hpath : p.branch d = Q.path) : Q.path.Simple :=
  hpath ▸ (N6_6Branch.branch_geometry hp hd hf).1

/-! ### Card 83: determinism of the stopped stage -/

/-- Two generated stages with infinite lifetime and the same driver up to `sq` have the same
trace and the same segment up to `sq`. -/
theorem eta_eq_of_driver_eq {Q Q' : Stage} (hQ : Q.generated) (hQ' : Q'.generated)
    (hWc : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) (hl' : Q'.life = ⊤) {sq : ℝ≥0}
    (hW : ∀ r ≤ sq, Q.W r = Q'.W r) :
    (∀ r ≤ sq, Q.η r = Q'.η r) ∧ Q.segment sq = Q'.segment sq := by
  have mono : ∀ (R : Stage), R.generated → R.life = ⊤ →
      InteractingSLE.IsGeneratingTrace R.W (sq : ℝ≥0∞) R.η := fun R hR hRl => by
    have h := hR.1
    rw [hRl] at h
    exact ⟨h.1, h.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top, fun t _ => h.2.2 t ENNReal.coe_lt_top⟩
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < sq → s ≤ sq := fun s hs => (ENNReal.coe_lt_coe.1 hs).le
  have h1 := InteractingSLE.LP.drivingTrace_eq (mono Q hQ hl) hWc.continuousOn h0 (w' := Q.W)
    fun _ _ => rfl
  have h2 := InteractingSLE.LP.drivingTrace_eq (mono Q' hQ' hl')
    (hWc.continuousOn.congr fun s hs => (hW s (hlt s hs)).symm)
    ((hW 0 zero_le).symm.trans h0) (w' := Q.W) fun s hs => hW s (hlt s hs)
  have h := congrArg Prod.snd (h1.symm.trans h2)
  have hη : ∀ r ≤ sq, Q.η r = Q'.η r := fun r hr => by
    have e := congrFun h r
    simp only at e
    rwa [min_eq_left (ENNReal.coe_le_coe.2 hr), ENNReal.toNNReal_coe] at e
  refine ⟨hη, N1_2.ofFun_congr fun u hu => ?_⟩
  have hle : ((sq : ℝ) * u).toNNReal ≤ sq := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right sq.coe_nonneg hu.2
  rw [hη _ hle]

/-- The stopped observation: the killed driver up to `sq` at countably many dense times. -/
def drivingData {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (sq : ℝ≥0) (ω : Ω) : ℕ → ℝ :=
  fun n => N4_1Rec.killAt sq (ζ ω) (fun u => W u ω) (TopologicalSpace.denseSeq ℝ≥0 n)

theorem driver_eq_of_drivingData_eq {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {sq : ℝ≥0}
    {ω ω' : Ω} (hζ : ζ ω = ⊤) (hζ' : ζ ω' = ⊤) (hc : Continuous fun u => W u ω)
    (hc' : Continuous fun u => W u ω') (h : drivingData W ζ sq ω = drivingData W ζ sq ω') :
    ∀ r ≤ sq, W r ω = W r ω' := by
  have e : (fun u => W (min u sq) ω) = fun u => W (min u sq) ω' := by
    refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0)
      (hc.comp (continuous_id.min continuous_const))
      (hc'.comp (continuous_id.min continuous_const)) ?_
    rintro _ ⟨n, rfl⟩
    have hn := congrFun h n
    simp only [drivingData, N4_1Rec.killAt, hζ, hζ', ENNReal.coe_lt_top, if_true] at hn
    exact hn
  intro r hr
  have := congrFun e r
  simpa only [min_eq_left hr] using this

section Coupled

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

theorem measurable_drivingData (hX : IsMeasurableKilledDriving W VL VR ζ) (sq : ℝ≥0)
    (hstop : IsStoppingTime (drivingFiltration P hX) fun _ : Ω => (sq : WithTop ℝ≥0)) :
    Measurable[hstop.measurableSpace] (drivingData W ζ sq) := by
  rw [show hstop.measurableSpace = drivingFiltration P hX sq from
    IsStoppingTime.measurableSpace_const (drivingFiltration P hX) sq]
  have hle : InteractingSLE.killedDrivingSigma W VL VR ζ sq ≤ drivingFiltration P hX sq :=
    InteractingSLE.Ito.le_usualAugmentation (InteractingSLE.killedDrivingFiltration hX) P sq
  have h1 : Measurable[drivingFiltration P hX sq]
      fun ω => N4_1Rec.killAt sq (ζ ω) (fun u => W u ω) :=
    (N4_1Rec.measurable_killAt (W := W) (VL := VL) (VR := VR) (ζ := ζ) sq).mono hle le_rfl
  have h2 : Measurable fun f : ℝ≥0 → ℝ => fun n => f (TopologicalSpace.denseSeq ℝ≥0 n) :=
    measurable_pi_iff.2 fun n => measurable_pi_apply _
  exact h2.comp h1

/-- What holds of the reference stage at a good sample. -/
def GoodSample (w : Word) (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Prop :=
  (stageOfC w W VL VR ζ ω).generated ∧ Continuous (stageOfC w W VL VR ζ ω).W ∧
    (stageOfC w W VL VR ζ ω).W 0 = 0 ∧ (stageOfC w W VL VR ζ ω).life = ⊤ ∧ ζ ω = ⊤ ∧
    ∀ s, (stageOfC w W VL VR ζ ω).W s = W s ω

/-- Card 81: almost every sample of a legal word is good. -/
theorem ae_goodSample (hk : 0 < κ) (hw : w.legal)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, GoodSample w W VL VR ζ ω := by
  filter_upwards [N4_6RestartGen.ae_good_stageOfC hk hC,
    N4_6LandingStop.ae_stageOfC_gen hk hw.1 hC] with ω hgood hgen
  have hp := hgood.2.1
  have hcont : Continuous (StageLaw.driveOf w W VL VR ζ ω).W ∧
      ∀ s i, Continuous ((StageLaw.driveOf w W VL VR ζ ω).V s i) :=
    StageLaw.continuous_driveOf ω
  have hζ : ζ ω = ⊤ := N61_1.life_eq_top_of_path hw
    (a := StageLaw.driveOf w W VL VR ζ ω) hp hcont.1 hcont.2
  refine ⟨N4_6Gen.generated_of_mem hgen, hgen.1.1.1, hgen.1.2.1, hζ, hζ, fun s => ?_⟩
  exact (hgood.2.2 s (by rw [hζ]; exact ENNReal.coe_lt_top)).1

/-- Card 83: a conull measurable set of good samples on which the stopped observation determines
the stage up to `sq`. -/
theorem exists_good_set (hk : 0 < κ) (hw : w.legal)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) (sq : ℝ≥0) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧ (∀ ω ∈ E, GoodSample w W VL VR ζ ω) ∧
      ∀ ω ∈ E, ∀ ω' ∈ E, drivingData W ζ sq ω = drivingData W ζ sq ω' →
        (∀ r ≤ sq, (stageOfC w W VL VR ζ ω).η r = (stageOfC w W VL VR ζ ω').η r ∧
          (stageOfC w W VL VR ζ ω).W r = (stageOfC w W VL VR ζ ω').W r) ∧
        (stageOfC w W VL VR ζ ω).segment sq = (stageOfC w W VL VR ζ ω').segment sq := by
  set N := toMeasurable P {ω | ¬ GoodSample w W VL VR ζ ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (ae_goodSample hk hw hC)
  have hgood : ∀ ω ∈ Nᶜ, GoodSample w W VL VR ζ ω := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨Nᶜ, (measurableSet_toMeasurable _ _).compl, compl_mem_ae_iff.2 hN0, hgood, ?_⟩
  intro ω hω ω' hω' hD
  obtain ⟨hg, hc, h0, hl, hζ, hW⟩ := hgood ω hω
  obtain ⟨hg', hc', -, hl', hζ', hW'⟩ := hgood ω' hω'
  have hdrv := driver_eq_of_drivingData_eq hζ hζ' (hc.congr hW) (hc'.congr hW') hD
  have hQW : ∀ r ≤ sq, (stageOfC w W VL VR ζ ω).W r = (stageOfC w W VL VR ζ ω').W r :=
    fun r hr => by rw [hW, hW', hdrv r hr]
  obtain ⟨hη, hseg⟩ := eta_eq_of_driver_eq hg hg' hc h0 hl hl' hQW
  exact ⟨fun r hr => ⟨hη r hr, hQW r hr⟩, hseg⟩

end Coupled

/-! ### Card 84: the value of a return is on the real line -/

theorem exists_real_value_at_return {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (h0 : p.first = 0) (h1 : p.last = 1) (hc : halfChord c) (hcs : c.Simple) {Q : Stage}
    (hQ : Q.generated) (hl : Q.life = ⊤) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {tv : ℝ≥0}
    (heq : chartRead p.chart Q tv = value (c.run u)) :
    ∃ z : ℝ, z ≠ 0 ∧ z ∈ p.side.opp.ray ∧ Q.η tv = (z : ℂ) ∧ p.chart (realPt z) = c.run u := by
  have hg := isReadChart_of_pocket hp h0 h1 hc
  have hne : c.run u ≠ pole := fun h => hu.2.ne
    (hcs ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.1.symm))
  have hval : p.chart (pt (Q.η tv)) = c.run u := by
    rw [← pt_chartRead hg hQ hl tv, heq]
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    rw [← hz]
    rfl
  have hbank : bank p.chart p.side.opp = c.openTrace := by
    have hb := hp.2.2.2.2.2.2.2.1
    rwa [Pocket.arc, h0, h1, N1_1.part_zero_one] at hb
  have hmem : c.run u ∈ bank p.chart p.side.opp := hbank.symm ▸ ⟨u, hu, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hze⟩ := hmem
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < p.side.opp.sign * z := hz
    rw [h, mul_zero] at this
    exact lt_irrefl 0 this
  have hcl : pt (Q.η tv) ∈ closure half := N1_1.pt_mem_cl (hQ.2.1 tv (hl ▸ le_top))
  have hη : pt (Q.η tv) = realPt z :=
    hg.inj hcl (N1_1.pt_mem_cl (by simp)) (hval.trans hze.symm)
  exact ⟨z, hz0, hz, Option.some_injective _ hη, hze⟩

/-! ### Card 85: transport of the return through the zipping chart -/

/-- A later real value of `Q` is the zipped image of a nonzero real point on the future of the
restarted stage. -/
theorem exists_real_hit_of_return {Q b : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) (hinj : Function.Injective Q.η)
    (hb : b.generated) (hbW : Continuous b.W) (hb0 : b.W 0 = 0) {sq : ℝ≥0} (hsq : 0 < sq)
    (hbl : b.life = Q.life - sq)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = Q.W (sq + s) - Q.W sq)
    {tv : ℝ≥0} (htv : sq < tv) {z : ℝ} (hz : Q.η tv = (z : ℂ)) :
    ∃ x : ℝ, x ≠ 0 ∧ Q.zipChart sq (pt (x : ℂ)) = pt (z : ℂ) ∧
      realPt x ∈ (Q.liftedFuture sq).trace := by
  have hbtop : b.life = ⊤ := by rw [hbl, hl]; exact ENNReal.top_sub_coe
  have hsqlt : (sq : ℝ≥0∞) < Q.life := hl ▸ ENNReal.coe_lt_top
  set sv : ℝ≥0 := tv - sq with hsv
  have hsum : sq + sv = tv := add_tsub_cancel_of_le htv.le
  have htip : Q.zipChart sq (pt (b.η sv)) = pt (z : ℂ) := by
    have h := N4_6PathTip.tip_eq_before hQ hb hQW hbW hQ0 hb0 hsq hbl hshift (s := sv)
      (hbtop ▸ ENNReal.coe_lt_top)
    rwa [hsum, hz] at h
  have htip0 : Q.zipChart sq (pt (0 : ℂ)) = pt (Q.η sq) := by
    have h := N4_6PathTip.tip_eq_before hQ hb hQW hbW hQ0 hb0 hsq hbl hshift (s := 0)
      (hbtop ▸ ENNReal.coe_lt_top)
    have h00 : b.η 0 = 0 := hb.1.1
    rwa [h00, add_zero] at h
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := N4_6Zip.exists_global_prefix hQ hQW hQ0 hsqlt
  have hZ := N4_6Zip.zipChart_of_global hsq hγ hV hV0 hr hVE
  have him : (b.η sv).im = 0 := by
    have hge : 0 ≤ (b.η sv).im := hb.2.1 sv (hbtop ▸ le_top)
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hge
    have hH : b.η sv ∈ IGBlueprint.H := hpos
    have h := htip
    rw [hZ.2 (N1_1.pt_mem_cl hge), N6_3Inv.uzChart_pt hV hV0 sq.coe_nonneg hH] at h
    have h' : QuantumZipper.fwdMapInv V sq (b.η sv) = (z : ℂ) := Option.some_injective _ h
    have hmem := QuantumZipper.RS.fwdMapInv_mem_H hV hV0 sq.coe_nonneg hH
    rw [h'] at hmem
    have : (0 : ℝ) < (z : ℂ).im := hmem
    simp at this
  have hreal : b.η sv = (((b.η sv).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  refine ⟨(b.η sv).re, fun h0 => ?_, ?_, ?_⟩
  · have e : pt (Q.η sq) = pt (z : ℂ) := by
      rw [← htip0, ← htip, hreal, h0, Complex.ofReal_zero]
    exact htv.ne (hinj ((Option.some_injective _ e).trans hz.symm))
  · rw [← hreal]
    exact htip
  · rw [N4_6Lifted.liftedFuture_eq hQ hb hQW hbW hQ0 hb0 hsq hsqlt hbl hshift,
      path_eq_raw (good_of_generated hb), N19_2.trace_ofRaw]
    refine ⟨N4_5ZF.par sv, ?_⟩
    rw [N4_5ZF.raw_par hb]
    exact congrArg pt hreal

/-- Card 85 along the coupling: almost surely every later real value after `sq` is a zipped real
point on the future. -/
theorem ae_real_hit_of_return {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hk : 0 < κ) (hw : w.legal)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {sq : ℝ≥0} (hsq : 0 < sq) :
    ∀ᵐ ω ∂P, Function.Injective (stageOfC w W VL VR ζ ω).η → ∀ tv, sq < tv → ∀ z : ℝ,
      (stageOfC w W VL VR ζ ω).η tv = (z : ℂ) → ∃ x : ℝ, x ≠ 0 ∧
        (stageOfC w W VL VR ζ ω).zipChart sq (pt (x : ℂ)) = pt (z : ℂ) ∧
        realPt x ∈ ((stageOfC w W VL VR ζ ω).liftedFuture sq).trace := by
  obtain ⟨_, _, _, hR⟩ := N4_6RestartActual.restart_identified_with_history hk hw.1 hC hX
    (fun _ => sq) (isStoppingTime_const (drivingFiltration P hX) sq)
  filter_upwards [ae_goodSample hk hw hC, hR] with ω hgood hRω hinj tv htv z hz
  obtain ⟨hg, hc, h0, hl, hζ, -⟩ := hgood
  have hlt : (sq : ℝ≥0∞) < ζ ω := by rw [hζ]; exact ENNReal.coe_lt_top
  obtain ⟨-, hbg, hbW, hb0, hbl, hbs, -⟩ := hRω hsq hlt
  exact exists_real_hit_of_return hg hc h0 hl hinj hbg hbW hb0 hsq hbl hbs htv hz

end IGBlueprint.Lib.N27_4
