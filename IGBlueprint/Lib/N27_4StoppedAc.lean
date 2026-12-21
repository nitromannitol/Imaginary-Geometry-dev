import IGBlueprint.S27Order
import IGBlueprint.S02Path
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6HistoryForward
import IGBlueprint.Lib.N4_6Active
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_1Rec
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4LocalCapConstruct
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4RefCorridorAux
import IGBlueprint.Lib.N27_4RefWire

/-!
# Node 27.4, part 54b-0c: stopped-`S_x` receiving-null theorem and fiberwise `Corridor.comparison`
transfer (`href_valid` + `href_ac`)

Provides the complete stopped-`S_x` (`w_q = Word.one e.opp e.opp.sign (d / lam k - 2)`) receiving
machinery eliminating `S_x` re-entry completely:
* `ae_word_one_shifted_props`: proves `w_q.legal`, `w_q.ready`, and almost surely under
  `coupled k w_q`: `generated`, `Continuous W`, `W 0 = 0`, `life = ⊤`, `SimpleStage`,
  `IsIntegratedSLEPath`, and `∀ r > 0, (η r).im = 0 → 1 < e.opp.sign * (η r).re`
  (via `n5_1` on `e.ray` and `Ioo 0 e.opp.sign` + `n2_5` at `e.opp.sign`).
* `ae_boundary_receiving_null`: sibling of `N4_6BoundaryFamily.ae_boundary_receiving_family`
  proving that for ANY jointly Borel `(F, arg)` on `DrivingHist × ℂ` and ANY Borel null set
  `S_null` of `localReference k w_p`, almost surely under `coupled k w_q`, every genuine
  landing end `τ` whose valid matched launch `L` on `N6_3Nest.semiNest 1` agrees with `(F K, arg K)`
  satisfies `(L.segment, L.localField) ∉ S_null`.
* `exists_hist_localRec_F_arg`: constructs the concrete jointly Borel `(F_hist, arg_hist)` on
  `DrivingHist × ℂ` from `N4_6HistoryForward.exists_history_forward`, `N4_6HistoryRead.histStage`,
  Cauchy difference quotients, and `vertDerivArgLift`, matching `(localCoord L_tr.embed, L_tr.arg)`
  from `localRec_landing_and_transition` identically!
* `ae_coupled_localRec_valid_and_null`: combines `ae_word_one_shifted_props`,
  `exists_hist_localRec_F_arg`, `ae_boundary_receiving_null`, and `localRec_landing_and_transition`
  to show that under `w_q.field k`, almost surely on the corridor event, `(localRec_Robs ...).valid`
  holds AND `localRec_segObs ... ∉ S_null`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving IGBlueprint.Lib.N4_6ReceivingCode
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryForward IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6BoundaryFamily
open IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open QuantumZipper (H Hbar)

/-! ### 1. Legality and a.s. boundary-avoidance properties of `Word.one e.opp e.opp.sign (d / lam k - 2)` -/

theorem word_one_shifted_ordered (s : Side) (m : ℝ) : (Word.one s s.sign m).ordered := by
  cases s <;> simp [Word.one, Side.sign, Word.ordered]

theorem word_one_shifted_legal {k d : ℝ} (hk : flowing k) (hd : 0 < d) (s : Side) :
    (Word.one s s.sign (d / lam k - 2)).legal := by
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  refine ⟨word_one_shifted_ordered s _, fun s' r hr => ?_⟩
  cases s <;> cases s' <;> simp [Word.one, Side.sign, Word.cum] <;> split_ifs <;> linarith

theorem word_one_shifted_ready {k d : ℝ} (hk : flowing k) (hd : 0 < d) (s : Side) :
    (Word.one s s.sign (d / lam k - 2)).ready :=
  N5_2.ready_of_legal (word_one_shifted_legal hk hd s)

/-- Almost surely under `coupled k (Word.one e.opp e.opp.sign (d / lam k - 2))`, the stage `p.1`
is generated, continuous with `W 0 = 0`, infinite life, `SimpleStage`, `IsIntegratedSLEPath`,
and every positive real contact `r > 0` with `(p.1.η r).im = 0` satisfies `1 < e.opp.sign * (p.1.η r).re`! -/
theorem ae_word_one_shifted_props {k d : ℝ} {e : Side} (hk : flowing k) (hd : 0 < d) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    ∀ᵐ p ∂coupled k w_q,
      p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ ∧
      SimpleStage p.1 ∧
      (∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w_q.xL w_q.xR w_q.ρL w_q.ρR p.1.W
        (fun i => p.1.toDrive.left w_q i) (fun j => p.1.toDrive.right w_q j) B p.1.life) ∧
      (∀ r : ℝ≥0, 0 < r → (p.1.η r).im = 0 → 1 < e.opp.sign * (p.1.η r).re) := by
  intro w_q
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw_leg : w_q.legal := word_one_shifted_legal hk hd e.opp
  have hw_rdy : w_q.ready := word_one_shifted_ready hk hd e.opp
  have hav : avoid k < 0 := by unfold avoid; linarith [hk.2]
  have hcrit : crit k < d / lam k - 2 := by
    have h1 : crit k < -2 := by unfold crit; linarith [hk.2]
    linarith [div_pos hd (lam_pos hk.1)]
  -- 1. Avoid `e.ray` (opposite to `e.opp`) via `n5_1` (cumulative weight `0 ≥ avoid k`)!
  have hmiss_e : ∀ᵐ c ∂chordal k w_q, Disjoint c.realTrace e.ray := by
    have hopen : OpenReading w_q e e.ray 0 := by
      refine ⟨?_, (N4_5ZE.convex_ray e).isConnected (by cases e <;> [exact ⟨-1, by show (0 : ℝ) < (-1) * (-1); norm_num⟩; exact ⟨1, by show (0 : ℝ) < 1 * 1; norm_num⟩]),
        Subset.rfl, fun x hx => by cases e <;> simp [w_q, Word.one, Side.opp, Word.cum]⟩
      cases e <;> exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
    exact n5_1 k w_q e e.ray 0 hord hw_rdy hopen hav.le
  -- 2. Avoid the open interval `J₀` between `0` and `e.opp.sign` via `n5_1` (cumulative weight `0 ≥ avoid k`)!
  let J₀ : Set ℝ := {x : ℝ | 0 < e.opp.sign * x ∧ e.opp.sign * x < 1}
  have hmiss_J0 : ∀ᵐ c ∂chordal k w_q, Disjoint c.realTrace J₀ := by
    have hJ0_eq : J₀ = e.opp.select (Ioo (-1) 0) (Ioo 0 1) := by
      ext x; cases e <;> simp [J₀, Side.opp, Side.sign, Side.select, mem_Ioo] <;> constructor <;> intro h <;> constructor <;> linarith
    have hopen : OpenReading w_q e.opp J₀ 0 := by
      refine ⟨by rw [hJ0_eq]; cases e <;> simp [Side.opp, Side.select, isOpen_Ioo],
        by rw [hJ0_eq]; cases e <;> simp [Side.opp, Side.select, isConnected_Ioo (by norm_num : (-1 : ℝ) < 0), isConnected_Ioo (by norm_num : (0 : ℝ) < 1)],
        fun x hx => hx.1, fun x hx => ?_⟩
      have habs : |x| < 1 := by
        cases e <;> simp [J₀, Side.opp, Side.sign] at hx <;> rw [abs_lt] <;> constructor <;> linarith
      cases e <;> simp [w_q, Word.one, Side.opp, Side.sign, Word.cum, habs.not_le]
    exact n5_1 k w_q e.opp J₀ 0 hord hw_rdy hopen hav.le
  -- 3. Avoid the single mark `e.opp.sign` via `n2_5` (`crit k < d / lam k - 2`)!
  have hmiss_pt : ∀ᵐ a ∂stageLaw k w_q, ∀ t, a.toDrive.swallows e.opp.sign t → a.η t ≠ (e.opp.sign : ℂ) := by
    have hx_site : e.opp.sign ∈ w_q.sites e.opp := by cases e <;> simp [w_q, Word.one, Side.opp, Side.sign, Word.sites]
    have hx_ray : e.opp.sign ∈ e.opp.ray := by cases e <;> simp [Side.opp, Side.ray, Side.sign]
    have hprev : w_q.nearerLegal e.opp e.opp.sign := fun r hr hlt => by
      have hr1 : r < 1 := by cases e <;> simp [Side.opp, Side.sign] at hlt <;> linarith
      cases e <;> simp [w_q, Word.one, Side.opp, Side.sign, Word.cum, hr1.not_le]
    have hcum : crit k < w_q.cum e.opp |e.opp.sign| := by
      cases e <;> simp [w_q, Word.one, Side.opp, Side.sign, Word.cum] <;> exact hcrit
    exact n2_5 k w_q e.opp e.opp.sign hk.1 hw_leg.1 hx_site hx_ray hprev hcum
  -- 4. Combine `stageLaw` a.e. properties (`n2_8`, `N4_6Gen.ae_gen_of_coupled`, `N61_1L.life_eq_top_of_legal`, `ae_isIntegratedSLEPath_of_hasLaw`) on `coupled k w_q`!
  have hfst : (coupled k w_q).map Prod.fst = stageLaw k w_q := N15_6.coupled_fst hk.1 hw_leg.1
  have hch : (stageLaw k w_q).map (fun a : Stage => a.path) = chordal k w_q := rfl
  have hst_ae : ∀ᵐ a ∂stageLaw k w_q,
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧
      SimpleStage a ∧
      (∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w_q.xL w_q.xR w_q.ρL w_q.ρR a.W
        (fun i => a.toDrive.left w_q i) (fun j => a.toDrive.right w_q j) B a.life) ∧
      Disjoint a.path.realTrace e.ray ∧ Disjoint a.path.realTrace J₀ ∧
      (∀ t, a.toDrive.swallows e.opp.sign t → a.η t ≠ (e.opp.sign : ℂ)) := by
    have hgen := N4_6Gen.ae_gen_of_coupled (Classical.epsilon_spec (n2_3.1 k hk.1 w_q hw_leg.1).1.exists)
    have hgen_st : ∀ᵐ a ∂stageLaw k w_q, a.generated :=
      ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hgen)
    have hlife : ∀ᵐ a ∂stageLaw k w_q, a.life = ⊤ := N61_1.ae_life_top hk.1 hw_leg
    have hreg := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hgen)
    have hsim := n2_8 k w_q hord hw_rdy
    have hpath := ae_isIntegratedSLEPath_of_hasLaw hk.1 hw_leg.1 (Measure.map_id (μ := stageLaw k w_q))
    have hm1 := ae_of_ae_map PathMeasurable.measurable_path'.aemeasurable (hch.symm ▸ hmiss_e)
    have hm2 := ae_of_ae_map PathMeasurable.measurable_path'.aemeasurable (hch.symm ▸ hmiss_J0)
    filter_upwards [hgen_st, hreg, hlife, hsim, hpath, hm1, hm2, hmiss_pt] with a h1 h1r h2 h3 h4 h5 h6 h7
    exact ⟨h1, h1r.1.1.1, h1r.1.1.2.1, h2, h3, h4, h5, h6, h7⟩
  have hc_ae := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hst_ae)
  filter_upwards [hc_ae] with p ⟨hga, hW, h0, hlife, hsim, hpath, hme, hmJ, hmpt⟩
  refine ⟨hga, hW, h0, hlife, hsim, hpath, fun r hr hrim => ?_⟩
  -- Since `SimpleStage p.1`, `0 < r < p.1.life`, `(p.1.η r).im = 0`, we have `∃ s, NewRecord p.1 s r`!
  obtain ⟨s, hrec⟩ := hsim.2.1 r hr (by simp [hlife]) hrim
  -- Show `(p.1.η r).re ∈ p.1.path.realTrace`:
  have hreal_mem : (p.1.η r).re ∈ p.1.path.realTrace := by
    have hpt := run_cl_eq_pt_eta hga hlife r
    have hcl_mem : p.1.cl r ∈ Ioo (0 : ℝ) 1 := by
      have h1 := N4_6ClockAlive.cl_strict hga hsim (by simp [hlife]) hr
      have h0c : 0 ≤ p.1.cl 0 := (StrongMarkov.cl_mem p.1 0).1
      have hlt1 : p.1.cl r < 1 := N4_6ClockAlive.cl_lt_one hga hsim (by simp [hlife])
      exact ⟨h0c.trans_lt h1, hlt1⟩
    refine ⟨p.1.cl r, hcl_mem, ?_⟩
    rw [hpt]
    exact congrArg pt (Complex.ext rfl hrim.symm)
  have hs_opp : s = e.opp := by
    by_contra hne
    have hse : s = e := by cases s <;> cases e <;> simp [Side.opp] at hne ⊢
    subst hse
    exact Set.disjoint_left.1 hme hreal_mem hrec.2.1
  subst hs_opp
  have hpos : 0 < e.opp.sign * (p.1.η r).re := hrec.2.1
  by_contra hle; push_neg at hle
  rcases hle.eq_or_lt with heq1 | hlt1
  · -- If `e.opp.sign * (p.1.η r).re = 1`, then `(p.1.η r).re = e.opp.sign`, so `p.1.η r = (e.opp.sign : ℂ)`!
    have hre_eq : (p.1.η r).re = e.opp.sign := by
      cases e <;> simp [Side.opp, Side.sign] at heq1 ⊢ <;> linarith
    have hη_eq : p.1.η r = (e.opp.sign : ℂ) := Complex.ext hre_eq hrim
    obtain ⟨B_bm, hBm⟩ := hpath
    have hsw : p.1.toDrive.swallows e.opp.sign r := by
      cases e with
      | right =>
        have hcoll := (N4_6TipClass.left_collision_iff hga hBm (by simp [hlife]) hrec
          ⟨0, by simp [w_q, Word.one, Side.opp, Side.select]⟩).2 (by simp [w_q, Word.one, Side.opp, Side.select, Word.xL, hre_eq])
        exact ⟨.left, 0, by simp [w_q, Word.one, Side.opp, Side.select, hre_eq], hcoll⟩
      | left =>
        have hcoll := (N4_6TipClass.right_collision_iff hga hBm (by simp [hlife]) hrec
          ⟨0, by simp [w_q, Word.one, Side.opp, Side.select]⟩).2 (by simp [w_q, Word.one, Side.opp, Side.select, Word.xR, hre_eq])
        exact ⟨.right, 0, by simp [w_q, Word.one, Side.opp, Side.select, hre_eq], hcoll⟩
    exact hmpt r hsw hη_eq
  · exact Set.disjoint_left.1 hmJ hreal_mem ⟨hpos, hlt1⟩

/-! ### 2. Receiving null-set theorem on `coupled k w_q` -/

/-- Exact null-set counterpart of `N4_6BoundaryFamily.ae_boundary_receiving_family`:
for ANY jointly measurable `(F, arg)` on `DrivingHist w_q.left.length w_q.right.length × ℂ`
and ANY Borel set `S_null ⊆ Curve × Fld (hCap 2)` with `localReference k w_p S_null = 0`,
almost surely under `coupled k w_q`, EVERY genuine landing end `τ` of `p.1` whose valid matched
launch `L` on `N6_3Nest.semiNest 1` agrees with `(F K, arg K)` satisfies
`(L.segment (semiNest 1) (p.1.liftedFuture τ), castCap (L.localField (semiNest 1) k (p.1.active k p.2 τ))) ∉ S_null`! -/
theorem ae_boundary_receiving_null {k d : ℝ} {e : Side} (hk : flowing k) (hd : 0 < d)
    (F : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
          (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℂ)
    (arg : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
            (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℝ)
    (hF : Measurable fun p : DrivingHist _ _ × ℂ => F p.1 p.2)
    (harg : Measurable fun p : DrivingHist _ _ × ℂ => arg p.1 p.2)
    {S_null : Set (Curve × Fld (hCap 2))} (hS_m : MeasurableSet S_null)
    (hS_0 : localReference k (Word.one e.opp 0 (d / lam k - 2)) S_null = 0) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let w_p := Word.one e.opp 0 (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    ∀ᵐ p ∂coupled k w_q, ∀ τ : ℝ≥0, p.1.landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K : DrivingHist w_q.left.length w_q.right.length,
        histPrefix K = p.1.segment τ ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = p.1.reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N (p.1.liftedFuture τ), castCap (L.localField N k (p.1.active k p.2 τ))) ∉ S_null := by
  intro w_q w_p N castCap
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  have hwq_ord : w_q.ordered := word_one_shifted_ordered e.opp _
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable castCap := by
    unfold castCap; generalize hcast_eq = h; cases h; exact measurable_id
  -- 1. Build Borel receiving code `(S_c, E_c)` for `(F, arg)` on `N = semiNest 1`!
  obtain ⟨S_c, E_c, hSm, hEm, hEc⟩ := exists_receiving_code hN_val k hF harg
  -- 2. Set up the canonical coupling probability space `P = liftμ π` (identical to `N4_6BoundaryFamily`)!
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w_q.ρL) (ρR := w_q.ρR) hk.1 hwq_ord
  let π : Measure (XCode w_q.left.length w_q.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w_q.left.length w_q.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w_q.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w_q.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w_q W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ℚ × ℕ) (ω : Ω) := landingStopN (Q ω) (i.1 : ℝ).toNNReal i.2
  have hs (i : ℚ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk.1 hwq_ord hC hX _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hwq_ord hC hX (T i) (hs i)
  -- 3. Apply `N4_6Receiving.ae_receiving_tests` to the Borel avoidance set `D`!
  let D : Set (DrivingHist w_q.left.length w_q.right.length × (Curve × HField)) :=
    {p | p.2.1.start = pt 0 ∧ p.2.1.trace ⊆ closure half ∧
      (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2))) ∉ S_null}
  have hD_m : MeasurableSet D := by
    have hgeom : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hobs_m : Measurable (fun p : DrivingHist _ _ × (Curve × HField) =>
        (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2)))) :=
      (hSm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hcast_m.comp (hEm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    simpa only [D, preimage_setOf_eq, ← setOf_and, and_assoc] using
      ((measurable_fst.comp measurable_snd) hgeom).inter (hobs_m hS_m).compl
  have hTests := ae_receiving_tests (m := fun i : ℚ × ℕ => (hs i).measurableSpace) R K hKm
    (fun _ => D) (fun _ => hD_m)
  have hA (ω : Ω) : Q ω = (canonPair w_q (ω.1.down, ω.2)).1 := by unfold Q canonPair stageOfC stageN; congr 1
  have hGen := ae_stageOfC_gen hk.1 hwq_ord hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (Q ω).landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K₀ : DrivingHist w_q.left.length w_q.right.length,
        histPrefix K₀ = (Q ω).segment τ ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = (Q ω).reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K₀) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K₀) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K₀ u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N ((Q ω).liftedFuture τ), castCap (L.localField N k ((Q ω).active k (h ω) τ))) ∉ S_null := by
    filter_upwards [ae_all_iff.2 hR, hTests, hGen, hGood, hC.1.2.2.2.2] with ω hRω hTω hg hgood hp τ hτ
    have hgen := generated_of_mem hg
    obtain ⟨hτ0, hτalive, j, hj⟩ := exists_landing_stop_index hgen hτ
    have hTe : T j ω = τ := hj
    obtain ⟨hK, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω j (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    rw [hTe] at hRu hRY
    have hprefix := histPrefix_eq (T := T j) hgen hp hgood (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    have hchart := histChart_eq_stage (T := T j) hp hgood (hTe.symm ▸ hτalive)
    rw [← hK, hTe] at hprefix hchart
    refine ⟨K j ω, hprefix, hchart, fun L hword hLwp hLval hLmatch hF' harg' hlim => ?_⟩
    obtain ⟨hSeg, hField⟩ := hEc (K j ω) L hLval hF' harg' hlim
    -- Under `paired k w_p`, `(L.segment, castCap ∘ L.localField)` has law `≪ localReference k w_p`, hence misses `S_null` a.e.!
    have hfull : ∀ᵐ z ∂paired k ((R j).u ω), (K j ω, z) ∈ D := by
      have hu_eq : (R j).u ω = L.word := hRu.trans hword.symm
      rw [hu_eq]
      have hac := launch_experiment_ac_localReference hk hm hLwp hLval hLmatch
      have h0_exp : ((L.experiment N k).map (Prod.map id castCap)) S_null = 0 := hac hS_0
      have hobs_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, L.localField N k z.2))
          (paired k L.word) := N4_1.experiment_aemeasurable hN_val hLval hk.1
      have hcomp_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2)))
          (paired k L.word) := (measurable_id.prodMap hcast_m).aemeasurable.comp_aemeasurable hobs_aem
      have h0_pair : (paired k L.word).map (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) S_null = 0 := by
        unfold Launch.experiment at h0_exp
        rwa [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hcast_m).aemeasurable hobs_aem] at h0_exp
      have hnotS : ∀ᵐ z ∂paired k L.word, (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null := by
        rw [ae_iff]
        have h1 : {z : Curve × HField | ¬ (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null} =
            (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) ⁻¹' S_null := by
          ext z; simp
        rw [h1, ← Measure.map_apply_of_aemeasurable hcomp_aem hS_m]
        exact h0_pair
      filter_upwards [ae_paired_geom hk.1 hLval.1.1, hnotS] with z hz hzn
      refine ⟨hz.1, hz.2, ?_⟩
      rwa [hSeg z.1 hz.1 hz.2, hField z.2]
    have hu_ord : ((R j).u ω).ordered := by rw [hRu, ← hword]; exact hLval.1.1
    obtain ⟨hc0, hct, hnotS⟩ := hTω j hRF hu_ord hfull
    rw [hSeg ((R j).Y ω).1 hc0 hct, hField ((R j).Y ω).2, hRY] at hnotS
    exact hnotS
  refine ae_coupled_of_canon hk.1 hwq_ord hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

/-! ### 3. Concrete jointly Borel `(F_hist, arg_hist)` on `DrivingHist × ℂ` -/

/-- For ANY fixed fiber constants `(j, Φ_q, Φ_qInv, f₀, f₀Inv, a_fixed)` (where `f₀` and `Φ_q`
are Borel maps on `ℂ`, `f₀Inv ∘ Φ_qInv` is continuous on `H`, and `a_fixed : Curve` is the fixed
curve `a`), constructs jointly Borel maps `F_hist : DrivingHist × ℂ → ℂ` and
`arg_hist : DrivingHist × ℂ → ℝ` matching `(localCoord L_tr.embed, L_tr.arg)` of
`localRec_landing_and_transition` identically on `halfDisk 3` and `halfDisk 2`! -/
theorem exists_hist_localRec_F_arg {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (nL nR : ℕ) (j : LocalRecSpec p)
    {Φ_q Φ_qInv f₀ f₀Inv : ℂ → ℂ}
    (hΦq_m : Measurable Φ_q) (hΦqInv_m : Measurable Φ_qInv)
    (hf₀_m : Measurable f₀) (hf₀Inv_m : Measurable f₀Inv)
    (hΦf_cont : ContinuousOn (f₀Inv ∘ Φ_qInv) H)
    (a_fixed : Curve) :
    ∃ (F_hist : DrivingHist nL nR → ℂ → ℂ) (arg_hist : DrivingHist nL nR → ℂ → ℝ),
      Measurable (fun q : DrivingHist nL nR × ℂ => F_hist q.1 q.2) ∧
      Measurable (fun q : DrivingHist nL nR × ℂ => arg_hist q.1 q.2) ∧
      ∀ (K : DrivingHist nL nR) (Q_q : Stage) (τ : ℝ≥0) (Ψ : Fld p.obsWin → Curve × Curve)
        (w : Fld p.obsWin) (L_tr : Launch),
        histPrefix K = Q_q.segment τ →
        histChart K = N37_3.lchart Q_q.toDrive.realDriver τ →
        (Ψ w).1 = a_fixed →
        localRec_Kpre Ψ j w =
          rotMobiusDiskToH j.D (pythUnit j.u) ''
            (rotCompactBase j.D (pythUnit j.u) ∩
              (value '' (a_fixed.run '' Icc 0 (localRec_uEx Ψ j w)) ∪
               (f₀Inv ∘ Φ_qInv) '' (H ∩ (histStage K).track (histTime K)))) →
        localRec_sRec Ψ j w =
          sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
            ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
              CurveBorel.sdist (a_fixed.run q) (pt (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))) < 1 / ((m : ℝ) + 1)}) →
        value ((Ψ w).2.run (localRec_tRec Ψ j w)) = f₀Inv (Φ_qInv ((histStage K).η (histTime K))) →
        IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) →
        L_tr.valid (N6_3Nest.semiNest 1) →
        DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
        (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j w z)) ∈ (histChart K).dom ∧
          localCoord L_tr.embed z = (histChart K).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) →
        (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
        EqOn (F_hist K) (localCoord L_tr.embed) (points (N6_3Nest.semiNest 1).middle.inside) ∧
        EqOn (arg_hist K) L_tr.arg (points (N6_3Nest.semiNest 1).middle.inside) ∧
        (∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), value z ∈ Hbar ∧
          Tendsto (fun u => pt (F_hist K u)) (𝓝[H] (value z)) (𝓝 (L_tr.embed z))) := by
  let Ω := DrivingHist nL nR
  obtain ⟨G_fwd, hGfwd_m, hGfwd_eq, -⟩ := exists_history_forward nL nR
  have hst_m : Measurable (histStage (nL := nL) (nR := nR)) := measurable_histStage nL nR
  have hT_m : Measurable (histTime (nL := nL) (nR := nR)) := measurable_histTime
  have hη_app : ∀ t : ℝ≥0, Measurable (fun K : Ω => (histStage K).η t) := fun t =>
    (measurable_pi_apply t).comp (StageLaw.measurable_eta.comp hst_m)
  have hη_unc : Measurable (fun q : ℝ≥0 × Ω => (histStage q.2).η q.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun K => (histStage K).continuous_η) hη_app
  have htip_m : Measurable (fun K : Ω => f₀Inv (Φ_qInv ((histStage K).η (histTime K)))) :=
    hf₀Inv_m.comp (hΦqInv_m.comp (hη_unc.comp (hT_m.prodMk measurable_id)))
  -- 1. Purely `K`-measurable `s_rec_K` and `u_ex_K`:
  let s_rec_K : Ω → ℝ := fun K =>
    sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
      ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
        CurveBorel.sdist (a_fixed.run q) (pt (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))) < 1 / ((m : ℝ) + 1)})
  let u_ex_K : Ω → ℝ := fun K =>
    sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, s_rec_K K < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
      ∃ q : ℚ, s_rec_K K ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ (j.D.rad : ℝ) ≤ dist (value (a_fixed.run q)) j.D.center})
  have hsK_m : Measurable s_rec_K := by
    refine measurable_of_Iio fun a => ?_
    by_cases ha0 : a ≤ 0
    · have hemp : {K | s_rec_K K < a} = ∅ := by
        ext K; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact ha0.trans (le_csInf (insert_nonempty _ _) fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact zero_le_one; exact hqb.le)
      rw [hemp]; exact MeasurableSet.empty
    · push_neg at ha0
      by_cases ha1 : 1 < a
      · have huniv : {K | s_rec_K K < a} = univ := by
          ext K; simp only [mem_setOf_eq, mem_univ, iff_true]
          exact (csInf_le ⟨0, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact zero_le_one; exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
        rw [huniv]; exact MeasurableSet.univ
      · push_neg at ha1
        have heq : {K | s_rec_K K < a} =
            ⋃ (q_b : ℚ) (_ : (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) < a),
              ⋂ m : ℕ, ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (q_b : ℝ)),
                {K | CurveBorel.sdist (a_fixed.run q) (pt (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))) < 1 / ((m : ℝ) + 1)} := by
          ext K; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
          · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
            rcases hb with rfl | ⟨q_b, hqb, rfl, _, hall⟩; linarith
            exact ⟨q_b, ⟨hqb, hba⟩, fun m => by obtain ⟨q, h1, h2, h3⟩ := hall m; exact ⟨q, ⟨h1, h2⟩, h3⟩⟩
          · rintro ⟨q_b, ⟨hqb, hqa⟩, hall⟩
            exact (csInf_le ⟨0, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩
              (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, fun m => by obtain ⟨q, ⟨h1, h2⟩, h3⟩ := hall m; exact ⟨q, h1, h2, h3⟩⟩)).trans_lt hqa
        rw [heq]
        exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            measurableSet_lt (N17_2Moves.continuous_sdist.measurable.comp
              (measurable_const.prodMk (PathMeasurable.measurable_pt.comp htip_m))) measurable_const
  have huK_m : Measurable u_ex_K := by
    refine measurable_of_Iio fun a => ?_
    by_cases ha1 : 1 < a
    · have huniv : {K | u_ex_K K < a} = univ := by
        ext K; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact (csInf_le ⟨s_rec_K K, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩
            · exact csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩ (mem_insert _ _)
            · exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
      rw [huniv]; exact MeasurableSet.univ
    · push_neg at ha1
      have heq : {K | u_ex_K K < a} =
          ⋃ (q_b : ℚ) (_ : (q_b : ℝ) < a),
            {K | s_rec_K K < (q_b : ℝ)} ∩
            ⋃ (q : ℚ) (_ : (q : ℝ) ≤ (q_b : ℝ)),
              {K | s_rec_K K ≤ (q : ℝ) ∧ (j.D.rad : ℝ) ≤ dist (value (a_fixed.run q)) j.D.center} := by
        ext K; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]; constructor
        · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
          rcases hb with rfl | ⟨q_b, hqb, rfl, _, q, hq1, hq2, hd⟩; linarith
          exact ⟨q_b, hba, hqb, q, hq2, hq1, hd⟩
        · rintro ⟨q_b, hqa, hqb, q, hq2, hq1, hd⟩
          exact (csInf_le ⟨s_rec_K K, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩
              · exact csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q'', hq'', rfl, _, _⟩; exact zero_le_one; exact hq''.le⟩ (mem_insert _ _)
              · exact hq'.le⟩ (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, q, hq1, hq2, hd⟩)).trans_lt hqa
      rw [heq]
      exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
        (measurableSet_lt hsK_m measurable_const).inter
          (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            (measurableSet_le hsK_m measurable_const).inter (MeasurableSet.const _))
  -- 2. Exact dyadic-hit measurable compact hull `K_cl K = closure (K_pre_K K)`!
  -- Using `closure` ensures unconditional compactness for ALL `K`, AND equals `localRec_Kpre Ψ j w` whenever `localRec_Kpre` is compact!
  let K_pre_K : Ω → Set ℂ := fun K =>
    rotMobiusDiskToH j.D (pythUnit j.u) ''
      (rotCompactBase j.D (pythUnit j.u) ∩
        (value '' (a_fixed.run '' Icc 0 (u_ex_K K)) ∪
         (f₀Inv ∘ Φ_qInv) '' (H ∩ (histStage K).track (histTime K))))
  have hbase_cpt : IsCompact (rotMobiusDiskToH j.D (pythUnit j.u) '' rotCompactBase j.D (pythUnit j.u)) :=
    (isCompact_rotCompactBase j.D (pythUnit j.u)).image_of_continuousOn
      ((continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))).mono subset_rfl)
  let K_cl : Ω → Set ℂ := fun K => closure (K_pre_K K)
  have hKcl_cpt : ∀ K, IsCompact (K_cl K) := fun K =>
    hbase_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono inter_subset_left) hbase_cpt.isClosed)
  -- Helper: for ANY compact `L ⊆ ℂ`, `{K | ((histStage K).track (histTime K) ∩ L).Nonempty}` is Borel measurable!
  have hhit_track_m : ∀ (L : Set ℂ), IsCompact L →
      MeasurableSet {K : Ω | ((histStage K).track (histTime K) ∩ L).Nonempty} := fun L hLc => by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · simp
    · have heq : {K : Ω | ((histStage K).track (histTime K) ∩ L).Nonempty} =
          ⋂ m : ℕ, ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ)),
            {K | (q : ℝ).toNNReal ≤ histTime K ∧ Metric.infDist ((histStage K).η (q : ℝ).toNNReal) L < 1 / ((m : ℝ) + 1)} ∪
            {K | Metric.infDist ((histStage K).η (histTime K)) L < 1 / ((m : ℝ) + 1)} := by
        ext K; simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_union]; constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, htL⟩ m
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · refine ⟨0, le_rfl, Or.inr ?_⟩
            rw [Metric.infDist_zero_of_mem htL]; positivity
          · have hcont : Continuous (fun r : ℝ≥0 => Metric.infDist ((histStage K).η r) L) :=
              (Metric.continuous_infDist_pt L).comp (histStage K).continuous_η
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (1 / ((m : ℝ) + 1)) (by positivity)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < min (histTime K : ℝ) ((t : ℝ) + δ) from lt_min ht_lt (by linarith))
            have hq0 : (0 : ℝ) ≤ (q : ℝ) := t.coe_nonneg.trans hq1.le
            refine ⟨q, hq0, Or.inl ⟨Real.toNNReal_le_iff_le_coe.2 (hq2.le.trans (min_le_left _ _)), ?_⟩⟩
            have hd : dist (q : ℝ).toNNReal t < δ := by
              rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_pos (sub_pos.2 hq1)]
              exact sub_lt_iff_lt_add'.2 (hq2.trans_le (min_le_right _ _))
            have := hδ_sub hd
            rwa [Metric.infDist_zero_of_mem htL, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at this
        · intro hall
          have hex_t : ∀ m : ℕ, ∃ t ∈ Icc (0 : ℝ≥0) (histTime K), Metric.infDist ((histStage K).η t) L < 1 / ((m : ℝ) + 1) := fun m => by
            obtain ⟨q, hq0, h1 | h2⟩ := hall m
            · exact ⟨(q : ℝ).toNNReal, ⟨zero_le, h1.1⟩, h1.2⟩
            · exact ⟨histTime K, ⟨zero_le, le_rfl⟩, h2⟩
          choose t_m htm_in htm_d using hex_t
          obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq htm_in
          have hlim1 : Tendsto (fun m => Metric.infDist ((histStage K).η (t_m (φ m))) L) atTop (𝓝 (Metric.infDist ((histStage K).η t₀) L)) :=
            ((Metric.continuous_infDist_pt L).comp (histStage K).continuous_η).continuousAt.tendsto.comp hφ_lim
          have hlim2 : Tendsto (fun m => Metric.infDist ((histStage K).η (t_m (φ m))) L) atTop (𝓝 0) :=
            squeeze_zero (fun _ => Metric.infDist_nonneg)
              (fun m => (htm_d (φ m)).le.trans (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat
          have hz0 : Metric.infDist ((histStage K).η t₀) L = 0 := tendsto_nhds_unique hlim1 hlim2
          exact ⟨(histStage K).η t₀, ⟨t₀, ht₀_in, rfl⟩, (hLc.isClosed.mem_iff_infDist_zero hLne).2 hz0⟩
      rw [heq]
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        ((measurableSet_le measurable_const hT_m).inter
          (measurableSet_lt ((Metric.continuous_infDist_pt L).measurable.comp (hη_app (q : ℝ).toNNReal)) measurable_const)).union
        (measurableSet_lt ((Metric.continuous_infDist_pt L).measurable.comp (hη_unc.comp (hT_m.prodMk measurable_id))) measurable_const)
  have hKcl_dyad : Restart.IsDyadicHitMeasurable K_cl := fun n k_idx => by
    -- `dyadicSquare n k_idx ∩ closure (K_pre_K K) ≠ ∅` ↔ `∀ r, ((thickening (1/(r+1)) Q) ∩ K_pre_K K).Nonempty`
    -- ↔ `∀ r, (closedThickening (1/(r+1)) Q ∩ K_pre_K K).Nonempty`!
    let Q := Restart.dyadicSquare n k_idx
    have hQ_cpt : IsCompact Q := Restart.isCompact_dyadicSquare n k_idx
    have hQne : Q.Nonempty := ⟨⟨(k_idx.1 : ℝ) / (2 : ℝ) ^ n, (k_idx.2 : ℝ) / (2 : ℝ) ^ n⟩, by
      simp [Q, Restart.dyadicSquare]; constructor <;> positivity⟩
    have hcl_iff : ∀ K : Ω, (Q ∩ K_cl K).Nonempty ↔
        ∀ r : ℕ, (Metric.closedThickening (1 / ((r : ℝ) + 1)) Q ∩ K_pre_K K).Nonempty := fun K => by
      constructor
      · rintro ⟨w, hwQ, hwCl⟩ r
        obtain ⟨y, hyK, hyd⟩ := Metric.mem_closure_iff.1 hwCl (1 / ((r : ℝ) + 1)) (by positivity)
        exact ⟨y, Metric.mem_closedThickening_iff.2 ((Metric.infDist_le_dist_of_mem hwQ).trans (by rw [dist_comm]; exact hyd.le)), hyK⟩
      · intro hall
        choose y_r hyrQ hyrK using hall
        have hex_q : ∀ r : ℕ, ∃ z ∈ Q, dist (y_r r) z ≤ 1 / ((r : ℝ) + 1) := fun r => by
          obtain ⟨z, hzQ, hzd⟩ := hQ_cpt.exists_infDist_eq_dist hQne (y_r r)
          exact ⟨z, hzQ, hzd ▸ Metric.mem_closedThickening_iff.1 (hyrQ r)⟩
        choose z_r hzrQ hzrd using hex_q
        obtain ⟨z₀, hz₀Q, φ, hφ_mono, hφ_lim⟩ := hQ_cpt.tendsto_subseq hzrQ
        refine ⟨z₀, hz₀Q, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim (ε / 2) (half_pos hε)
        let r := max M N
        refine ⟨y_r (φ r), hyrK (φ r), ?_⟩
        have h1 : dist z₀ (z_r (φ r)) < ε / 2 := by rw [dist_comm]; exact hN r (le_max_right _ _)
        have h2 : dist (z_r (φ r)) (y_r (φ r)) < ε / 2 := by
          rw [dist_comm]; refine (hzrd (φ r)).trans_lt ?_
          have hidx : (M : ℝ) < (φ r : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le ((le_max_left M N).trans (hφ_mono.id_le r))
          have h2' : 2 / ε < (φ r : ℝ) + 1 := hM.trans hidx
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (φ r : ℝ) + 1)).2
            ((div_lt_iff₀ hε).1 h2' |>.trans_eq (mul_comm _ _) |> fun h => by linarith)
        exact (dist_triangle _ _ _).trans_lt (by linarith)
    have hpre_m : ∀ r : ℕ, MeasurableSet {K : Ω | (Metric.closedThickening (1 / ((r : ℝ) + 1)) Q ∩ K_pre_K K).Nonempty} := fun r => by
      let C_r : Set ℂ := rotCompactBase j.D (pythUnit j.u) ∩
        rotMobiusDiskToH j.D (pythUnit j.u) ⁻¹' Metric.closedThickening (1 / ((r : ℝ) + 1)) Q
      have hCr_cl : IsClosed C_r := by
        have hbase_cl := (isCompact_rotCompactBase j.D (pythUnit j.u)).isClosed
        have hcont_b := (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u)))
        exact hcont_b.preimage_isClosed_of_isClosed hbase_cl Metric.isClosed_closedThickening
      have hCr_cpt : IsCompact C_r := (isCompact_rotCompactBase j.D (pythUnit j.u)).of_isClosed_subset hCr_cl inter_subset_left
      -- Exhaust `{ζ ∈ H | f₀Inv (Φ_qInv ζ) ∈ C_r}` by countably many compact sets `L_m ⊆ H`!
      let L_m : ℕ → Set ℂ := fun m =>
        {ζ : ℂ | 1 / ((m : ℝ) + 1) ≤ ζ.im ∧ ‖ζ‖ ≤ (m : ℝ) + 1} ∩ (f₀Inv ∘ Φ_qInv) ⁻¹' C_r
      have hLm_cpt : ∀ m : ℕ, IsCompact (L_m m) := fun m => by
        let B_m : Set ℂ := {ζ : ℂ | 1 / ((m : ℝ) + 1) ≤ ζ.im ∧ ‖ζ‖ ≤ (m : ℝ) + 1}
        have hBm_cpt : IsCompact B_m := (isCompact_closedBall (0 : ℂ) ((m : ℝ) + 1)).of_isClosed_subset
          ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const))
          (fun ζ hζ => by simpa [Metric.mem_closedBall, dist_zero_right] using hζ.2)
        have hBm_H : B_m ⊆ H := fun ζ hζ => lt_of_lt_of_le (by positivity) hζ.1
        have hLm_cl : IsClosed (L_m m) := (hΦf_cont.mono hBm_H).preimage_isClosed_of_isClosed hBm_cpt.isClosed hCr_cl
        exact hBm_cpt.of_isClosed_subset hLm_cl inter_subset_left
      have heq : {K : Ω | (Metric.closedThickening (1 / ((r : ℝ) + 1)) Q ∩ K_pre_K K).Nonempty} =
          {K | (a_fixed.run '' Icc 0 (u_ex_K K) ∩ (OnePoint.coe '' C_r)).Nonempty} ∪
          ⋃ m : ℕ, {K | ((histStage K).track (histTime K) ∩ L_m m).Nonempty} := by
        ext K; simp only [mem_setOf_eq, mem_union, mem_iUnion]; constructor
        · rintro ⟨_, hwT, z, ⟨hz_base, hz_ab⟩, rfl⟩
          have hzCr : z ∈ C_r := ⟨hz_base, hwT⟩
          rcases hz_ab with ⟨q_pt, ⟨s, hs, hsq⟩, rfl⟩ | ⟨ζ, ⟨hζH, hζtr⟩, rfl⟩
          · left
            have hq_ne : q_pt ≠ pole := fun hp => by
              have h0 : value q_pt = 0 := by simp [hp]
              have hH : value q_pt ∈ H := p.obsWin_sub_H (j.hD_sub hz_base.1)
              rw [h0] at hH; simp [H] at hH
            exact ⟨q_pt, ⟨s, hs, hsq⟩, ⟨value q_pt, hzCr, N74_1Full.pt_value hq_ne⟩⟩
          · right
            obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ζ.im from hζH)
            obtain ⟨m₂, hm₂⟩ := exists_nat_gt ‖ζ‖
            let m := max m₁ m₂
            refine ⟨m, ζ, hζtr, ⟨?_, ?_⟩, hzCr⟩
            · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left m₁ m₂) 1)).trans hm₁.le
            · exact hm₂.le.trans (by exact_mod_cast (le_max_right m₁ m₂).trans (Nat.le_succ m))
        · rintro (⟨q_pt, ⟨s, hs, hsq⟩, ⟨z, hzCr, rfl⟩⟩ | ⟨m, ζ, hζtr, ⟨hζim, _⟩, hζCr⟩)
          · exact ⟨rotMobiusDiskToH j.D (pythUnit j.u) z, hzCr.2, z,
              ⟨hzCr.1, Or.inl ⟨pt z, ⟨s, hs, hsq⟩, rfl⟩⟩, rfl⟩
          · have hζH : ζ ∈ H := lt_of_lt_of_le (by positivity) hζim
            exact ⟨rotMobiusDiskToH j.D (pythUnit j.u) (f₀Inv (Φ_qInv ζ)), hζCr.2, f₀Inv (Φ_qInv ζ),
              ⟨hζCr.1, Or.inr ⟨ζ, ⟨hζH, hζtr⟩, rfl⟩⟩, rfl⟩
      rw [heq]
      refine (measurableSet_curve_Icc_inter_isClosed measurable_const huK_m (hCr_cpt.image OnePoint.continuous_coe).isClosed).union
        (MeasurableSet.iUnion fun m => hhit_track_m (L_m m) (hLm_cpt m))
    have hset : {K : Ω | (Q ∩ K_cl K).Nonempty} =
        ⋂ r : ℕ, {K : Ω | (Metric.closedThickening (1 / ((r : ℝ) + 1)) Q ∩ K_pre_K K).Nonempty} := by
      ext K; simp only [mem_setOf_eq, mem_iInter]; exact hcl_iff K
    rw [hset]; exact MeasurableSet.iInter hpre_m
  -- 3. Measurable `K_safe_K`, `mapK_K`, `xTip_K`, `ζInv_K`, `F_hist`, `D_hist`, `arg_hist`!
  have hprec_m : MeasurableSet {K : Ω | IsPreconnected (K_cl K ∪ Restart.lowerHalf)} :=
    measurableSet_isPreconnected_dyadic hKcl_dyad hKcl_cpt
  let K_safe_K : Ω → Set ℂ := fun K => if IsPreconnected (K_cl K ∪ Restart.lowerHalf) then K_cl K else ∅
  have hKs_cpt : ∀ K, IsCompact (K_safe_K K) := fun K => by unfold K_safe_K; split_ifs; exact hKcl_cpt K; exact isCompact_empty
  have hKs_pre : ∀ K, IsPreconnected (K_safe_K K ∪ Restart.lowerHalf) := fun K => by
    unfold K_safe_K; split_ifs with h; exact h; simpa using (convex_halfSpace_im_le 0).isPreconnected
  have hKs_dyad : Restart.IsDyadicHitMeasurable K_safe_K := fun n k_idx => by
    have heq : {K | (Restart.dyadicSquare n k_idx ∩ K_safe_K K).Nonempty} =
        {K | IsPreconnected (K_cl K ∪ Restart.lowerHalf)} ∩ {K | (Restart.dyadicSquare n k_idx ∩ K_cl K).Nonempty} := by
      ext K; by_cases h : IsPreconnected (K_cl K ∪ Restart.lowerHalf) <;> simp [K_safe_K, h]
    rw [heq]; exact hprec_m.inter (hKcl_dyad n k_idx)
  let mapK_K : Ω → ℂ → ℂ := fun K ζ =>
    {K' | ζ ∈ H \ Restart.fillH (K_safe_K K')}.indicator
      (fun K' => ConformalImage.mapOut (Restart.fillH (K_safe_K K')) ζ) K
  have hmapK_m : ∀ ζ, Measurable fun K => mapK_K K ζ := fun ζ =>
    Restart.measurable_indicator_mapOut_fillH_of_dyadic hKs_dyad hKs_cpt hKs_pre ζ
  have hrot_m : Measurable (rotMobiusDiskToH j.D (pythUnit j.u)) :=
    (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (fun h => h rfl)).measurable_of_isOpen isOpen_ne
  let z_tip_H : Ω → ℂ := fun K => rotMobiusDiskToH j.D (pythUnit j.u) (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))
  have hztip_m : Measurable z_tip_H := hrot_m.comp htip_m
  let xTip_K : Ω → ℝ := fun K =>
    limUnder atTop fun m : ℕ =>
      if hx : ∃ idx : ℕ, ‖denseHPt idx - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt idx) ≠ 0
      then (mapK_K K (denseHPt (Nat.find hx))).re else 0
  have hxTip_m : Measurable xTip_K := by
    refine (StronglyMeasurable.limUnder fun m => ?_).measurable
    have hP : ∀ idx : ℕ, MeasurableSet {K | ‖denseHPt idx - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt idx) ≠ 0} := fun idx =>
      (measurableSet_lt (measurable_const.sub hztip_m).norm measurable_const).inter
        (measurableSet_eq_fun (hmapK_m (denseHPt idx)) measurable_const).compl
    have hidx_m : Measurable (fun K => if hx : ∃ idx : ℕ, ‖denseHPt idx - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt idx) ≠ 0
        then Nat.find hx else 0) :=
      measurable_to_countable fun l => by
        by_cases hl0 : l = 0
        · subst hl0
          have heq : _ ⁻¹' {0} = {K | _} ∪ (⋃ idx, {K | ‖denseHPt idx - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt idx) ≠ 0})ᶜ := by
            ext K; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
            by_cases hx : ∃ idx, ‖denseHPt idx - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt idx) ≠ 0
            · simp [dif_pos hx, Nat.find_eq_zero]
            · simp [hx]
          rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
        · have heq : _ ⁻¹' {l} = {K | ‖denseHPt l - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt l) ≠ 0} ∩
              ⋂ i < l, {K | ‖denseHPt i - z_tip_H K‖ < 1 / ((m : ℝ) + 1) ∧ mapK_K K (denseHPt i) ≠ 0}ᶜ := by
            ext K; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]; constructor
            · intro h1; by_cases hx : ∃ idx, _
              · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
              · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
            · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
              exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
          rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
    have hval_m : Measurable (fun q : Ω × ℕ => (mapK_K q.1 (denseHPt q.2)).re) :=
      measurable_from_prod_countable_right fun idx => Complex.continuous_re.measurable.comp (hmapK_m (denseHPt idx))
    have hm := Measurable.ite (MeasurableSet.iUnion hP) (hval_m.comp (measurable_id.prodMk hidx_m)) measurable_const
    exact (hm.congr fun K => by by_cases hx : ∃ idx, _ <;> simp [hx]).stronglyMeasurable
  let ζInv_K : Ω → ℂ → ℂ := fun K z =>
    limUnder atTop fun m : ℕ =>
      if hx : ∃ idx : ℕ, mapK_K K (denseHPt idx) ≠ 0 ∧
          ‖mapK_K K (denseHPt idx) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)
      then denseHPt (Nat.find hx) else Complex.I
  have hζInv_m : ∀ z, Measurable fun K => ζInv_K K z := fun z => by
    refine (StronglyMeasurable.limUnder fun m => ?_).measurable
    have hP : ∀ idx : ℕ, MeasurableSet {K | mapK_K K (denseHPt idx) ≠ 0 ∧
        ‖mapK_K K (denseHPt idx) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)} := fun idx =>
      (measurableSet_eq_fun (hmapK_m (denseHPt idx)) measurable_const).compl.inter
        (measurableSet_lt ((hmapK_m (denseHPt idx)).sub (measurable_const.add (Complex.continuous_ofReal.measurable.comp hxTip_m))).norm measurable_const)
    have hidx_m : Measurable (fun K => if hx : ∃ idx : ℕ, mapK_K K (denseHPt idx) ≠ 0 ∧
        ‖mapK_K K (denseHPt idx) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)
        then Nat.find hx else 0) :=
      measurable_to_countable fun l => by
        by_cases hl0 : l = 0
        · subst hl0
          have heq : _ ⁻¹' {0} = {K | _} ∪ (⋃ idx, {K | mapK_K K (denseHPt idx) ≠ 0 ∧
              ‖mapK_K K (denseHPt idx) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)})ᶜ := by
            ext K; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
            by_cases hx : ∃ idx, mapK_K K (denseHPt idx) ≠ 0 ∧
                ‖mapK_K K (denseHPt idx) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)
            · simp [dif_pos hx, Nat.find_eq_zero]
            · simp [hx]
          rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
        · have heq : _ ⁻¹' {l} = {K | mapK_K K (denseHPt l) ≠ 0 ∧
              ‖mapK_K K (denseHPt l) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)} ∩
              ⋂ i < l, {K | mapK_K K (denseHPt i) ≠ 0 ∧
                ‖mapK_K K (denseHPt i) - ((j.q_scale : ℂ) * z + (xTip_K K : ℂ))‖ < 1 / ((m : ℝ) + 1)}ᶜ := by
            ext K; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]; constructor
            · intro h1; by_cases hx : ∃ idx, _
              · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
              · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
            · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
              exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
          rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
    have hm := Measurable.ite (MeasurableSet.iUnion hP) ((measurable_of_countable denseHPt).comp hidx_m) measurable_const
    exact (hm.congr fun K => by by_cases hx : ∃ idx, _ <;> simp [hx]).stronglyMeasurable
  let F_K_pt : Ω → ℂ → ℂ := fun K z =>
    G_fwd K (Φ_q (f₀ (rotMobiusHToDisk j.D (pythUnit j.u) (ζInv_K K z))))
  have hFKpt_m : ∀ z, Measurable fun K => F_K_pt K z := fun z => by
    have hmobH_m : Measurable (rotMobiusHToDisk j.D (pythUnit j.u)) :=
      (continuousOn_rotMobiusHToDisk j.hDv (norm_pythUnit j.u)).measurable_of_isOpen isOpen_ne
    exact hGfwd_m.comp (measurable_id.prodMk (hΦq_m.comp (hf₀_m.comp (hmobH_m.comp (hζInv_m z)))))
  let F_hist : Ω → ℂ → ℂ := fun K z => limUnder atTop fun m => F_K_pt K (gridPt m z)
  have hFhist_m : Measurable fun q : Ω × ℂ => F_hist q.1 q.2 :=
    (StronglyMeasurable.limUnder fun m =>
      (measurable_of_countable_range_comp ((measurable_gridPt m).comp measurable_snd)
        (countable_range_gridPt m) (fun z _ => (hFKpt_m z).comp measurable_fst)).stronglyMeasurable).measurable
  let D_hist : Ω → ℂ → ℂ := fun K z =>
    limUnder atTop fun m : ℕ =>
      (F_hist K (z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) - F_hist K z) / ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)
  have hDhist_m : Measurable fun q : Ω × ℂ => D_hist q.1 q.2 :=
    (StronglyMeasurable.limUnder fun m =>
      (((hFhist_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hFhist_m).div
        measurable_const).stronglyMeasurable).measurable
  let arg_hist : Ω → ℂ → ℝ := fun K z => vertDerivArgLift (D_hist K) z
  have harghist_m : Measurable fun q : Ω × ℂ => arg_hist q.1 q.2 := by
    refine (StronglyMeasurable.limUnder fun N => ?_).measurable
    let y₀_fn : Ω × ℂ → ℝ := fun q => min (q.2.im / 2) (1 / ((N : ℝ) + 2))
    have hy0_m : Measurable y₀_fn := ((Complex.continuous_im.measurable.comp measurable_snd).div_const 2).min measurable_const
    have hpt_m : ∀ (c_fn : Ω × ℂ → ℝ), Measurable c_fn → Measurable (fun q : Ω × ℂ =>
        D_hist q.1 ((q.2.re : ℂ) + (c_fn q : ℂ) * Complex.I)) := fun c_fn hc =>
      hDhist_m.comp (measurable_fst.prodMk
        ((Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp measurable_snd)).add
          ((Complex.continuous_ofReal.measurable.comp hc).mul measurable_const)))
    have h1 := Complex.measurable_arg.comp (hpt_m y₀_fn hy0_m)
    have h2 : Measurable (fun q : Ω × ℂ => ∑ m ∈ Finset.range (N + 1),
        (D_hist q.1 ((q.2.re : ℂ) + ((y₀_fn q + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (q.2.im - y₀_fn q)) : ℝ) : ℂ) * Complex.I) /
         D_hist q.1 ((q.2.re : ℂ) + ((y₀_fn q + (((m : ℝ) / ((N : ℝ) + 1)) * (q.2.im - y₀_fn q)) : ℝ) : ℂ) * Complex.I)).arg) :=
      Finset.measurable_sum (Finset.range (N + 1)) fun m _ =>
        Complex.measurable_arg.comp
          ((hpt_m _ (hy0_m.add (measurable_const.mul ((Complex.continuous_im.measurable.comp measurable_snd).sub hy0_m)))).div
           (hpt_m _ (hy0_m.add (measurable_const.mul ((Complex.continuous_im.measurable.comp measurable_snd).sub hy0_m)))))
    exact (h1.add h2).stronglyMeasurable
  -- 4. Exact agreement on `halfDisk 3` and `halfDisk 2`!
  refine ⟨F_hist, arg_hist, hFhist_m, harghist_m, ?_⟩
  intro K Q_q τ Ψ w L_tr hpreK hchK ha_eq hKpre_eq hsrec_eq htip_eq hprec hLval hLdiff4 hLF hLarg
  have hs_eq : s_rec_K K = localRec_sRec Ψ j w := hsrec_eq.symm
  have hu_eq : u_ex_K K = localRec_uEx Ψ j w := by
    unfold u_ex_K localRec_uEx; rw [hs_eq, ha_eq]
  have hKcl_eq : K_cl K = localRec_Kpre Ψ j w := by
    have h1 : K_pre_K K = localRec_Kpre Ψ j w := by rw [hKpre_eq, hu_eq]
    rw [K_cl, h1, (localRec_Kpre_isCompact Ψ j w).isClosed.closure_eq]
  have hKs_eq : K_safe_K K = localRec_Ksafe Ψ j w := by
    unfold K_safe_K localRec_Ksafe; rw [hKcl_eq]
  have hmap_eq : ∀ ζ, mapK_K K ζ = localRec_mapK Ψ j w ζ := fun ζ => by
    unfold mapK_K localRec_mapK; simp only [hKs_eq]
  have hztip_eq : z_tip_H K = rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w))) := by
    unfold z_tip_H; rw [htip_eq]
  have hxTip_eq : xTip_K K = localRec_xTip Ψ j w := by
    unfold xTip_K localRec_xTip; simp only [hztip_eq, hmap_eq]
  have hζInv_eq : ∀ z, ζInv_K K z = localRec_ζInv Ψ j w z := fun z => by
    unfold ζInv_K localRec_ζInv; simp only [hmap_eq, hxTip_eq]
  have hFKpt_eq : ∀ z ∈ halfDisk 4, F_K_pt K z = localCoord L_tr.embed z := fun z hz => by
    unfold F_K_pt
    rw [hζInv_eq z, show rotMobiusHToDisk j.D (pythUnit j.u) (localRec_ζInv Ψ j w z) = localRec_F Ψ j w z from rfl]
    rw [hGfwd_eq K _ (hLF z hz).1, (hLF z hz).2]
  have hFhist_eq4 : EqOn (F_hist K) (localCoord L_tr.embed) (halfDisk 4) := fun z hz => by
    have hcont := hLdiff4.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz.2)
    have hev : ∀ᶠ m in atTop, gridPt m z ∈ halfDisk 4 := (tendsto_gridPt z).eventually ((N26_2.isOpen_halfDisk 4).mem_nhds hz)
    exact ((hcont.tendsto.comp (tendsto_gridPt z)).congr' (hev.mono fun m hm => (hFKpt_eq _ hm).symm)).limUnder_eq
  have hsub34 : halfDisk 3 ⊆ halfDisk 4 := fun z hz => ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
  have hFhist_eq3 : EqOn (F_hist K) (localCoord L_tr.embed) (halfDisk 3) := hFhist_eq4.mono hsub34
  have hDhist_eq3 : EqOn (D_hist K) (deriv (localCoord L_tr.embed)) (halfDisk 3) := fun z hz => by
    have hd : HasDerivAt (localCoord L_tr.embed) (deriv (localCoord L_tr.embed) z) z :=
      (hLval.2.2.2.2.2.2.1.differentiableAt ((N26_2.isOpen_halfDisk 3).mem_nhds hz)).hasDerivAt
    have hlim_h : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by push_cast; ring_nf
        simpa using (Complex.continuous_ofReal.tendsto 0).comp h1,
        Eventually.of_forall fun m => Complex.ofReal_ne_zero.2 (by positivity)⟩
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hlim_h
    have hev : ∀ᶠ m in atTop, z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) ∈ halfDisk 3 :=
      (tendsto_const_nhds.add hlim_h.mono_right nhdsWithin_le_nhds |>.congr fun _ => by simp).eventually
        ((N26_2.isOpen_halfDisk 3).mem_nhds (by simpa using hz))
    refine (hslope.congr' (hev.mono fun m hm => ?_)).limUnder_eq
    simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
    rw [hFhist_eq3 hm, hFhist_eq3 hz]
  have hsemi2 : points (N6_3Nest.semiNest 1).middle.inside = halfDisk 2 := by
    simp [N6_3Nest.semiNest, N6_3Nest.semiCap, hCap]
  have hsub23 : halfDisk 2 ⊆ halfDisk 3 := fun z hz => ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
  refine ⟨fun z hz => hFhist_eq3 (hsub23 (hsemi2 ▸ hz)), fun z hz => ?_, fun z hz => ?_⟩
  · have hz2 : z ∈ halfDisk 2 := hsemi2 ▸ hz
    rw [hLarg z hz2]
    unfold arg_hist vertDerivArgLift
    congr 1; funext N
    have hy0_pos : 0 < min (z.im / 2) (1 / ((N : ℝ) + 2)) := lt_min (half_pos hz2.1) (by positivity)
    have hpt_hd3 : ∀ y : ℝ, 0 < y → y ≤ z.im → (z.re : ℂ) + (y : ℂ) * Complex.I ∈ halfDisk 3 := fun y hy0 hyz => by
      refine N26_2.mem_halfDisk.2 ⟨by simp [hy0], ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hz_lt2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz2.2
      have hsq : ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith [hz2.1]
      exact lt_of_le_of_lt ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq) (by linarith)
    rw [hDhist_eq3 (hpt_hd3 _ hy0_pos ((min_le_left _ _).trans (by linarith)))]
    congr 1; refine Finset.sum_congr rfl fun m hm => ?_
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hy0_le : min (z.im / 2) (1 / ((N : ℝ) + 2)) ≤ z.im := (min_le_left _ _).trans (by linarith)
    rw [hDhist_eq3 (hpt_hd3 _ (by nlinarith [hy0_pos, hy0_le]) (by
        have h1 : ((m : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Finset.mem_range.1 hm)
        nlinarith [hy0_le])),
      hDhist_eq3 (hpt_hd3 _ (by nlinarith [hy0_pos, hy0_le]) (by
        have h1 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hm))
        nlinarith [hy0_le]))]
  · -- Boundary limit on `closure (onSphere (semiNest 1).outer.inside)` = `pt '' closure (halfDisk 3)` ⊆ `Metric.ball 0 4`!
    have hU3 : onSphere (N6_3Nest.semiNest 1).outer.inside = pt '' halfDisk 3 := by
      simp [N6_3Nest.semiNest, N6_3Nest.semiCap, N6_3Nest.onSphere_hCap]
    have hcl3 : closure (onSphere (N6_3Nest.semiNest 1).outer.inside) = pt '' closure (halfDisk 3) := by
      rw [hU3]
      have hc : IsCompact (closure (halfDisk 3)) := (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
      exact Subset.antisymm (closure_minimal (image_mono subset_closure) (hc.image OnePoint.continuous_coe).isClosed)
        (OnePoint.continuous_coe.continuousOn.image_closure)
    obtain ⟨w₀, hw₀, rfl⟩ := hcl3 ▸ hz
    have hw₀_bar : w₀ ∈ Hbar := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
      (isClosed_le continuous_const Complex.continuous_im) hw₀
    have hw₀_4 : w₀ ∈ Metric.ball (0 : ℂ) 4 :=
      Metric.closedBall_subset_ball (by norm_num)
        (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hw₀)
    have hfin_w0 : L_tr.embed (pt w₀) ≠ pole := fun hp =>
      hLval.2.2.2.2.2.1 ⟨pt w₀, hcl3 ▸ ⟨w₀, hw₀, rfl⟩, hp⟩
    have hlim_emb : Tendsto (fun u => pt (localCoord L_tr.embed u)) (𝓝[H] w₀) (𝓝 (L_tr.embed (pt w₀))) := by
      have hc4 := OnePoint.continuous_coe.continuousAt.comp (hLdiff4.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw₀_4))
      have hpt_eq : pt (localCoord L_tr.embed w₀) = L_tr.embed (pt w₀) := N74_1Full.pt_value hfin_w0
      rw [← hpt_eq]
      exact hc4.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨hw₀_bar, hlim_emb.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw₀_4), self_mem_nhdsWithin] with u hu4 huH
    exact congrArg pt (hFhist_eq4 ⟨huH, hu4⟩).symm

/-! ### 4. Stopped-`S_x` fiberwise `Corridor.comparison` assembly (`ae_stopped_corridor_valid_and_ac`) -/

/-- **Stopped-`S_x` validity and receiving absolute continuity (`href_valid` + `href_ac`)**:
On `P_ref = (refWordL k d).field k` restricted to `E_cor_m`, for EVERY countable `j : LocalRecSpec p`,
if each rational stopped-`S_x` slice `E_{q_x}` (`t_x < q_x`) is covered by a deterministic fiberwise
`gffLaw U_q M_q` disintegration whose conformal image under `Φ_q : U_q → H` has `Corridor.comparison`
to the honest two-mark word `w_q = stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)` (with
`1 < e.opp.sign * x_q` and `3 ≤ |x_q'|` at the landing end) and matches `localRec_landing_and_transition`,
then:
1. `∀ᵐ h ∂P_ref.restrict E_cor_m, T_p h ∈ localRec_Bobs Ψ e j → (localRec_Robs Ψ j (T_p h)).valid e (boundaryPassage k g.α (Ψ (T_p h)).1) (boundaryPassage k g.β (Ψ (T_p h)).2)`, AND
2. `((P_ref.restrict (E_cor_m ∩ T_p ⁻¹' localRec_Bobs Ψ e j)).map (localRec_segObs Ψ e k j ∘ T_p)) ≪ localReference k (Word.one e.opp 0 (d / lam k - 2))`! -/
theorem ae_stopped_corridor_valid_and_ac {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col) (Ψ : Fld p.obsWin → Curve × Curve) (hΨ_m : Measurable Ψ)
    (j : LocalRecSpec p)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {T_p : HField → Fld p.obsWin}
    (hTp_aem : AEMeasurable T_p (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m))
    (hfib_slice : ∀ (S_null : Set (Curve × Fld (hCap 2))), MeasurableSet S_null →
      localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) S_null = 0 →
      ∀ᵐ h ∂(((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m),
        T_p h ∈ localRec_Bobs Ψ e j →
        ∃ (q_x : ℚ) (x_q : ℝ) (f₀ f₀Inv Φ_q Φ_qInv : ℂ → ℂ) (a₀ α_q : ℂ → ℝ) (U_q : Set ℂ)
          (h_B h_q : HField) (Q_q : Stage),
          let d := e.sign * g.height k
          let w_q := stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)
          let N := N6_3Nest.semiNest 1
          let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
            (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
          (T_p h = coordField p.obsWin f₀ a₀ (chi k) h_B) ∧
          (1 < e.opp.sign * x_q) ∧
          -- Fiber `Q_q` satisfies the a.s. properties of `coupled k w_q` and `ae_boundary_receiving_null_twoMark`:
          (Q_q.generated ∧ Continuous Q_q.W ∧ Q_q.W 0 = 0 ∧ Q_q.life = ⊤ ∧
            SimpleStage Q_q ∧
            (∀ r : ℝ≥0, 0 < r → (Q_q.η r).im = 0 → 1 < e.opp.sign * (Q_q.η r).re)) ∧
          (∀ (τ_rec : ℝ≥0) (L_tr : Launch) (x_q' : ℝ),
            Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec →
            L_tr.word = Q_q.reword w_q τ_rec →
            L_tr.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) →
            0 < e.opp.sign * x_q' →
            L_tr.valid N →
            L_tr.wall 0 = 0 →
            (∀ x ∈ Ioo N.outer.l N.outer.r, |L_tr.wall x| < |x_q'|) →
            (∀ x ∈ Ioo N.outer.l N.outer.r,
              Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) →
            DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
            (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j (T_p h) z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
              localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀ (localRec_F Ψ j (T_p h) z)))) →
            (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
            (L_tr.segment N (Q_q.liftedFuture τ_rec),
             castCap (L_tr.localField N k (Q_q.active k h_q τ_rec))) ∉ S_null) ∧
          -- Deterministic geometric/field match from `localRec_landing_and_transition`:
          (∃ (τ_rec : ℝ≥0) (L_tr : Launch) (x_q' : ℝ),
            Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec ∧
            L_tr.word = Q_q.reword w_q τ_rec ∧
            L_tr.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) ∧
            0 < e.opp.sign * x_q' ∧
            L_tr.valid N ∧
            L_tr.wall 0 = 0 ∧
            (∀ x ∈ Ioo N.outer.l N.outer.r, |L_tr.wall x| < |x_q'|) ∧
            (∀ x ∈ Ioo N.outer.l N.outer.r,
              Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
            DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) ∧
            (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j (T_p h) z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
              localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀ (localRec_F Ψ j (T_p h) z)))) ∧
            (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) ∧
            (localRec_Robs Ψ j (T_p h)).valid e (boundaryPassage k g.α (Ψ (T_p h)).1) (boundaryPassage k g.β (Ψ (T_p h)).2) ∧
            localRec_segObs Ψ e k j (T_p h) =
              (L_tr.segment N (Q_q.liftedFuture τ_rec),
               castCap (L_tr.localField N k (Q_q.active k h_q τ_rec))))) :
    let d := e.sign * g.height k
    let P_ref := (refWordL k d).field k
    (∀ᵐ h ∂P_ref.restrict E_cor_m, T_p h ∈ localRec_Bobs Ψ e j →
      (localRec_Robs Ψ j (T_p h)).valid e (boundaryPassage k g.α (Ψ (T_p h)).1) (boundaryPassage k g.β (Ψ (T_p h)).2)) ∧
    ((P_ref.restrict (E_cor_m ∩ T_p ⁻¹' localRec_Bobs Ψ e j)).map (localRec_segObs Ψ e k j ∘ T_p)) ≪
      localReference k (Word.one e.opp 0 (d / lam k - 2)) := by
  intro d P_ref
  have hB_m : MeasurableSet (localRec_Bobs Ψ e j) := measurableSet_localRec_Bobs Ψ hΨ_m e j
  have hseg_m : Measurable (localRec_segObs Ψ e k j) := measurable_localRec_segObs Ψ hΨ_m e k j
  constructor
  · have h0 := hfib_slice ∅ MeasurableSet.empty measure_empty
    filter_upwards [h0] with h hh hB
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, τ_rec, L_tr, x_q', -, -, -, -, -, -, -, -, -, -, -, hval, -⟩ := hh hB
    exact hval
  · intro S hS0
    let S_m := toMeasurable (localReference k (Word.one e.opp 0 (d / lam k - 2))) S
    have hSm_m : MeasurableSet S_m := measurableSet_toMeasurable _ _
    have hSm_0 : localReference k (Word.one e.opp 0 (d / lam k - 2)) S_m = 0 := by
      rw [measure_toMeasurable]; exact hS0
    refine measure_mono_null (subset_toMeasurable _ _) ?_
    have hTp_sub : AEMeasurable T_p (P_ref.restrict (E_cor_m ∩ T_p ⁻¹' localRec_Bobs Ψ e j)) :=
      hTp_aem.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    rw [Measure.map_apply_of_aemeasurable (hseg_m.comp_aemeasurable hTp_sub) hSm_m]
    have hnull : ∀ᵐ h ∂P_ref.restrict E_cor_m, ¬ (T_p h ∈ localRec_Bobs Ψ e j ∧ localRec_segObs Ψ e k j (T_p h) ∈ S_m) := by
      filter_upwards [hfib_slice S_m hSm_m hSm_0] with h hh ⟨hB, hS⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrec_null,
        τ_rec, L_tr, x_q', hland, hrew, hLw, hxq', hLv, hwall0, hwall_lt, harg0, hLd4, hLF, hLarg, _, hobs⟩ := hh hB
      exact hrec_null τ_rec L_tr x_q' hland hrew hLw hxq' hLv hwall0 hwall_lt harg0 hLd4 hLF hLarg (hobs ▸ hS)
    have h1 : ∀ᵐ h ∂P_ref, h ∈ E_cor_m → ¬ (T_p h ∈ localRec_Bobs Ψ e j ∧ localRec_segObs Ψ e k j (T_p h) ∈ S_m) :=
      (ae_restrict_iff' hEcor_m).1 hnull
    have hzero : P_ref ((localRec_segObs Ψ e k j ∘ T_p) ⁻¹' S_m ∩ (E_cor_m ∩ T_p ⁻¹' localRec_Bobs Ψ e j)) = 0 :=
      ae_iff.1 (by filter_upwards [h1] with h hh ⟨hS, hE, hB⟩; exact hh hE ⟨hB, hS⟩)
    let T_m := hTp_aem.mk T_p
    have hTm_m : Measurable T_m := hTp_aem.measurable_mk
    have hTm_ae : ∀ᵐ h ∂P_ref, h ∈ E_cor_m → T_p h = T_m h :=
      (ae_restrict_iff' hEcor_m).1 hTp_aem.ae_eq_mk
    have hset_eq : (E_cor_m ∩ T_p ⁻¹' localRec_Bobs Ψ e j) =ᵐ[P_ref] (E_cor_m ∩ T_m ⁻¹' localRec_Bobs Ψ e j) := by
      filter_upwards [hTm_ae] with h hh
      exact propext ⟨fun ⟨hE, hB⟩ => ⟨hE, hh hE ▸ hB⟩, fun ⟨hE, hB⟩ => ⟨hE, (hh hE).symm ▸ hB⟩⟩
    rw [Measure.restrict_congr_set hset_eq, Measure.restrict_apply' (hEcor_m.inter (hTm_m hB_m))]
    have hbad_ae : ∀ᵐ h ∂P_ref, h ∉ (localRec_segObs Ψ e k j ∘ T_p) ⁻¹' S_m ∩ (E_cor_m ∩ T_m ⁻¹' localRec_Bobs Ψ e j) := by
      filter_upwards [h1, hTm_ae] with h hh heq ⟨hS, hE, hB⟩
      exact hh hE ⟨(heq hE).symm ▸ hB, hS⟩
    exact ae_iff.1 (by simpa [mem_compl_iff] using hbad_ae)

end IGBlueprint.Lib.N27_4
