import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N4_6TipClass

/-! The countable restart families for the interior cuts and the real landing
ends of 4.6, with each record identified on the canonical coupling. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6RestartFamily

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6TipClass
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual IGBlueprint.Lib.N4_6Gen
open Sec2.Assembly Exist.Param12

/-- A countable family of actual stops covering all prescribed alive events
constructs the entire restart hypothesis, by the stopped conditional field law. -/
theorem restartHyp_of_family {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {Ev : Stage → ℝ≥0 → Prop} {Cl : Word → Prop} {ι : Type} [Countable ι] (T : ι → Stage → ℝ≥0)
    (hstop : ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
      {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
      {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField},
      IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h →
      ∀ (hX : IsMeasurableKilledDriving W VL VR ζ) i,
        IsStoppingTime (drivingFiltration P hX) fun ω => (T i (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0))
    (hcover : ∀ {a : Stage} {B : ℝ≥0 → ℝ}, a.generated → Continuous a.W →
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
        (fun j => a.toDrive.right w j) B a.life →
      ∀ t, Ev a t → 0 < t ∧ (t : ℝ≥0∞) < a.life ∧ ∃ i, T i a = t ∧ Cl (a.reword w t)) :
    RestartHyp k w Ev Cl := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T' (i : ι) (ω : Ω) := T i (A ω)
  have hs (i : ι) : IsStoppingTime (drivingFiltration P hX) fun ω => (T' i ω : WithTop ℝ≥0) := hstop hC hX i
  have hR (i : ι) := restart_identified_at hk hw hC hX (T' i) (hs i)
  choose R hR using hR
  refine ⟨π,inferInstance,hπ,inferInstance,inferInstance,ι,inferInstance,
    (fun i => (hs i).measurableSpace),R,?_⟩
  have hA (ω : Ω) : A ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold A canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  filter_upwards [ae_all_iff.2 hR,hGen,hGood] with ω hRω hg hgood t hev
  rw [← hA ω] at hev ⊢
  obtain ⟨ht0,ht,i,hi,hCl⟩ := hcover (generated_of_mem hg) hg.1.1.1 hgood.2.1 t hev
  have he : T' i ω = t := hi
  obtain ⟨hF,hu,hY⟩ := hRω i (he.symm ▸ ht0) (he.symm ▸ ht)
  rw [he] at hu hY
  exact ⟨i,hF,hu,hY,hCl⟩

/-- The interior restart family for an arbitrary valid prefix stop and ready word. -/
theorem int_restartHyp {k : ℝ} (hk : 0 < k) {N : Nest} {w : Word} (hw : w.ready)
    {S : PrefixStop} (hS : S.Valid) : RestartHyp k w (IntEv N w S) (IntCl N) := by
  refine restartHyp_of_family hk hw.1 (fun n : ℕ => aliveHitN S n) ?_ ?_
  · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX n
    exact isStoppingTime_aliveHitN hk hC hX hS n
  · intro a B hg hW hp t ht
    obtain ⟨hpath,htL,hcut,hH,hu⟩ := ht
    have ht0 : 0 < t := by
      by_contra hn
      have ht' : t = 0 := le_antisymm (not_lt.1 hn) bot_le
      rw [ht',hg.1.1] at hH
      simp [H,QuantumZipper.H] at hH
    let n := ⌈(t : ℝ)⌉₊
    have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    exact ⟨ht0,htL,n,aliveHitN_eq_of_cut hS hg hW hp.1 htL hpath hcut htn,intCl_of_tip hg hp htL hH hu⟩

/-- The boundary restart family selects each landing end using a rational
threshold strictly inside its real-avoiding preceding interval. -/
theorem bd_restartHyp {k : ℝ} (hk : 0 < k) {N : Nest} {w : Word} (hw : w.ready)
    {s : Side} {v : ℝ} : RestartHyp k w (BdEv N w s v) (BdCl N s v) := by
  refine restartHyp_of_family hk hw.1 (fun i : ℚ × ℕ => fun a => landingStopN a (i.1 : ℝ).toNNReal i.2) ?_ ?_
  · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX i
    exact isStoppingTime_landingStopN hk hw.1 hC hX _ _
  · intro a B hg hW hp t ht
    obtain ⟨he,hu⟩ := ht
    obtain ⟨htL,hrec,hmark,hcum,u,huT,havoid⟩ := he
    obtain ⟨q,huq,hqt⟩ := exists_rat_btwn (show (u : ℝ) < t from huT)
    have hq0 : 0 ≤ (q : ℝ) := u.coe_nonneg.trans huq.le
    have huq' : u < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hq0]; exact huq
    have hqt' : (q : ℝ).toNNReal < t := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hq0]; exact hqt
    let n := ⌈(t : ℝ)⌉₊
    have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    refine ⟨zero_le.trans_lt huT,htL,⟨q,n⟩,landingStopN_eq hg huq' hqt' htL hrec.1 havoid htn,
      bdCl_of_landingEnd hw.1 hg hp ⟨htL,hrec,hmark,hcum,u,huT,havoid⟩ hu⟩

/-- Both graph conclusions of 4.6 follow from the first clause of 4.1 and the
now constructed interior and boundary stopped families. -/
theorem clause_one {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) (s : Side) {v : ℝ} (hv : -2 < v) :
    ∀ N, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s :=
  clause_one_of_restart hk h41 s hv (fun _ _ _ _ hw hS => int_restartHyp hk hw hS)
    (fun _ _ _ hw => bd_restartHyp hk hw)

end IGBlueprint.Lib.N4_6RestartFamily
