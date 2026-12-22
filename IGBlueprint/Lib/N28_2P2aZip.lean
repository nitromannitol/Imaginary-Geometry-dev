import IGBlueprint.Lib.N28_2P2aStop
import IGBlueprint.Lib.N27_4FinRead
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.ExtBeffaraIndep
import InteractingSLE.Spec.Ito.Loewner

/-!
# Node 28.2, piece P2a: what the stage stopped at the first return says

`stop_next`: the capped first return is the first return. `lands_stopped`, `lands_of_stopped`: a landing is read from
the stopped stage. `zipMap_stopped`, `zipArg_stopped`: so is the zipper. `readG`: its measurable version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2a

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6LandingStop
open QuantumZipper (fwdMapInv logDerivFwd)

/-! ### The first return -/

theorem lands_real {y : ℝ≥0 → ℂ} (hy : Continuous y) {s : Side} {q : ℝ≥0} (h : Lands s q y) :
    (y (nextReal y q)).im = 0 := by
  refine (nextReal_mem hy ?_).2
  by_contra h4
  have h5 : {u | q ≤ u ∧ (y u).im = 0} = ∅ := eq_empty_of_forall_notMem fun u hu => h4 ⟨u, hu.1, hu.2⟩
  have h6 : nextReal y q = 0 := by unfold nextReal; rw [h5, NNReal.sInf_empty]
  have h1 := h.1
  rw [h6] at h1
  exact not_lt_bot h1

/-- A landing only depends on the path through its time. -/
theorem lands_congr {y y' : ℝ≥0 → ℂ} (hy : Continuous y) {s : Side} {q : ℝ≥0} (h : Lands s q y)
    (he : ∀ u ≤ nextReal y q, y' u = y u) : nextReal y' q = nextReal y q ∧ Lands s q y' := by
  have h1 : nextReal y' q = nextReal y q := by
    refine nextReal_eq h.1.le ?_ fun u hu1 hu2 => ?_
    · rw [he _ le_rfl]; exact lands_real hy h
    · rw [he _ hu2.le]; exact nextReal_lt hu1 hu2
  refine ⟨h1, ?_⟩
  unfold Lands
  rw [h1, he _ le_rfl]
  exact ⟨h.1, h.2.1, fun u hu => by rw [he _ (hu.2.trans h.1.le)]; exact h.2.2 u hu⟩

/-- The stopped stage lands. -/
theorem lands_stopped {a : Stage} (ha : Continuous a.η) {s : Side} {q : ℝ≥0} (h : Lands s q a.η) :
    Lands s q (RootData.stopped a (nextReal a.η q)).η :=
  (lands_congr ha h fun u hu => by
    show a.η (min _ u) = a.η u
    rw [min_eq_right hu]).2

/-- If the stopped stage lands, then the stage has the same landing. -/
theorem lands_of_stopped {a : Stage} (ha : Continuous a.η) {s : Side} {q T : ℝ≥0}
    (h : Lands s q (RootData.stopped a T).η) : Lands s q a.η ∧ nextReal a.η q ≤ T := by
  set y := (RootData.stopped a T).η with hy
  have hyu : ∀ u, y u = a.η (min T u) := fun u => rfl
  have hyc : Continuous y := ha.comp (continuous_const.min continuous_id)
  have h1 : nextReal y q ≤ T := by
    by_contra h2
    have h3 := not_le.1 h2
    refine nextReal_lt (y := y) (le_max_left q T) (max_lt h.1 h3) ?_
    have h4 := lands_real hyc h
    rw [hyu, min_eq_left h3.le] at h4
    rw [hyu, min_eq_left (le_max_right q T)]
    exact h4
  obtain ⟨h2, h3⟩ := lands_congr (y' := a.η) hyc h fun u hu => by rw [hyu, min_eq_right (hu.trans h1)]
  exact ⟨h3, h2.trans_le h1⟩

/-- The capped first return is the first return. -/
theorem stop_next {a : Stage} (hg : a.generated) {s : Side} {q N : ℝ≥0} (h : Lands s q a.η)
    (hN : nextReal a.η q ≤ N) (hl : (nextReal a.η q : ℝ≥0∞) < a.life) :
    landingStopN a q N = nextReal a.η q := by
  have hc := N2_5.continuous_eta_of_generated hg
  have h0 : 0 < q := by
    refine pos_iff_ne_zero.2 fun h1 => ?_
    subst h1
    have h2 : nextReal a.η 0 = 0 := nextReal_eq le_rfl (by rw [N4_1.eta_zero hg]; rfl)
      fun u _ hu => absurd hu not_lt_bot
    have h3 := h.1
    rw [h2] at h3
    exact lt_irrefl _ h3
  have h1 : {r : ℝ≥0 | (a.η r).im ≠ 0} ∈ 𝓝 q :=
    (isOpen_ne_fun (Complex.continuous_im.comp hc) continuous_const).mem_nhds (nextReal_lt le_rfl h.1)
  obtain ⟨u, hu, hs⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, h0⟩
  refine landingStopN_eq hg hu h.1 hl (lands_real hc h) (fun r hr => ?_) hN
  rcases le_or_gt r q with h2 | h2
  · exact hs ⟨hr.1, h2⟩
  · exact nextReal_lt h2.le hr.2

/-- The cut at a landing whose stopped stage lies in `S`. -/
theorem cut_iff {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {s : Side} {q N : ℝ≥0} {S : Set Stage} :
    Cut q N ({b | Lands s q b.η} ∩ S) a ↔
      Lands s q a.η ∧ nextReal a.η q ≤ N ∧ RootData.stopped a (nextReal a.η q) ∈ S := by
  have hc := N2_5.continuous_eta_of_generated hg
  have ht : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  constructor
  · rintro ⟨-, -, h3, h4⟩
    obtain ⟨h5, h6⟩ := lands_of_stopped hc h3
    have h7 : landingStopN a q N ≤ N := by
      rw [← ENNReal.coe_le_coe, coe_landingStopN]; exact min_le_right _ _
    have h8 := h6.trans h7
    rw [stop_next hg h5 h8 (ht _)] at h4
    exact ⟨h5, h8, h4⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := stop_next hg h1 h2 (ht _)
    unfold Cut
    rw [h4]
    exact ⟨bot_le.trans_lt h1.1, ht _, lands_stopped hc h1, h3⟩

/-- A cut at a landing is a new record. -/
theorem cut_record {a : Stage} (hg : a.generated) {s : Side} {q N : ℝ≥0} {S : Set Stage}
    (h : Cut q N ({b | Lands s q b.η} ∩ S) a) :
    ((landingStopN a q N : ℝ≥0∞) < a.life) ∧ NewRecord a s (landingStopN a q N) := by
  have hc := N2_5.continuous_eta_of_generated hg
  obtain ⟨-, h2, h3, -⟩ := h
  obtain ⟨h5, h6⟩ := lands_of_stopped hc h3
  have h7 : landingStopN a q N ≤ N := by
    rw [← ENNReal.coe_le_coe, coe_landingStopN]; exact min_le_right _ _
  have h8 := stop_next hg h5 (h6.trans h7) ((ENNReal.coe_le_coe.2 h6).trans_lt h2)
  exact ⟨h2, h8 ▸ (lands_record hc h5).1⟩

/-! ### The zipper -/

theorem driver_stopped (a : Stage) (T : ℝ≥0) :
    EqOn (RootData.stopped a T).toDrive.realDriver a.toDrive.realDriver (Icc 0 T) := by
  intro r hr
  show a.W (min T r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem unzip_congr {a b : Stage} (ha : Continuous a.W) (ha0 : a.W 0 = 0) (hb : Continuous b.W) (hb0 : b.W 0 = 0)
    {T : ℝ≥0} (h : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 T)) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    a.unzip T z = b.unzip T z :=
  IGBlueprint.Lib.ExtBeffara.fwdMapInv_congr (ha.comp continuous_real_toNNReal)
    (by simpa [Drive.realDriver] using ha0) (hb.comp continuous_real_toNNReal)
    (by simpa [Drive.realDriver] using hb0) T.2 h hz

variable {w : Word} {a : Stage}

theorem stopped_W (h : Reg w a) (T : ℝ≥0) :
    Continuous (RootData.stopped a T).W ∧ (RootData.stopped a T).W 0 = 0 := by
  refine ⟨h.fr.1.comp (continuous_const.min continuous_id), ?_⟩
  show a.W (min T 0) = 0
  rw [min_eq_right (zero_le (a := T))]; exact h.zero

theorem unzip_stopped (h : Reg w a) (T : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    (RootData.stopped a T).unzip T z = a.unzip T z :=
  unzip_congr (stopped_W h T).1 (stopped_W h T).2 h.fr.1 h.zero (driver_stopped a T) hz

theorem zipMap_stopped (h : Reg w a) (T : ℝ≥0) : zipMap (RootData.stopped a T) T = zipMap a T := by
  have e : (RootData.stopped a T).zipChart T = a.zipChart T := by
    unfold Stage.zipChart
    congr 1
    funext f
    refine propext (and_congr_right fun _ => forall₂_congr fun z hz => ?_)
    rw [unzip_stopped h T hz]
  funext z
  unfold zipMap
  rw [e]

theorem zipArg_stopped (h : Reg w a) (T : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    zipArg (RootData.stopped a T) T z = zipArg a T z := by
  unfold zipArg
  rw [unzip_stopped h T hz, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn (t := (T : ℝ)) (driver_stopped a T)
    T.coe_nonneg le_rfl]

theorem fixS_W {b : Stage} (hb : Continuous b.W) (h0 : b.W 0 = 0) : (fixS b).W = b.W := by
  have h1 : (normS b).W = b.W := N2_3.regC_enc hb
  unfold fixS
  rw [ite_eq_left (by rw [h1]; exact h0), h1]

open Classical in
/-- The zipper read from the record. -/
def readG (r : Stage × Bool) (z : ℂ) : ℂ :=
  if z ∈ QuantumZipper.H then (fixS r.1).unzip r.1.life.toNNReal z else zipMap r.1 r.1.life.toNNReal z

theorem measurable_readG {z : ℂ} (hz : z ∈ QuantumZipper.H) : Measurable fun r => readG r z := by
  have e : (fun r => readG r z) = fun r : Stage × Bool => (fixS r.1).unzip r.1.life.toNNReal z :=
    funext fun r => ite_eq_left hz
  rw [e]
  exact N37_3Gm.measurable_unzip (measurable_fixS.comp measurable_fst) (fun r => fixS_cont r.1)
    (fun r => fixS_zero r.1)
    (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_fst)) hz

theorem readG_stopped (h : Reg w a) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) (z : ℂ) :
    readG (RootData.stopped a T, false) z = zipMap a T z := by
  have hl : (RootData.stopped a T).life.toNNReal = T := ENNReal.toNNReal_coe T
  unfold readG
  split_ifs with hz
  · obtain ⟨h1, h2⟩ := stopped_W h T
    show (fixS (RootData.stopped a T)).unzip (RootData.stopped a T).life.toNNReal z = _
    rw [hl, zip_eq h hT hz, ← unzip_stopped h T hz]
    unfold Stage.unzip Drive.realDriver
    rw [fixS_W h1 h2]
  · show zipMap (RootData.stopped a T) (RootData.stopped a T).life.toNNReal z = _
    rw [hl, zipMap_stopped h T]

theorem readA_stopped (h : Reg w a) (T : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    zipArg (RootData.stopped a T) (RootData.stopped a T).life.toNNReal z = zipArg a T z := by
  have hl : (RootData.stopped a T).life.toNNReal = T := ENNReal.toNNReal_coe T
  rw [hl, zipArg_stopped h T hz]

end IGBlueprint.Lib.N28_2P2a
