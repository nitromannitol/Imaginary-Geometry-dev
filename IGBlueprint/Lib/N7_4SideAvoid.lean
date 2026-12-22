import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks

/-!
# Node 7.4: Marks avoided by the path, and the end of a stage of finite life
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Shared helpers (readers, mark/flank avoidance, finite-life swallowing, tower disintegration) -/

/-- Canonical Borel curve reader `h ↦ G_w h` for a ready word `w`: recovers `z.1` from `z.2`
`paired k w`-a.s. (directly from `N4_5.recovers_paired`). -/
theorem exists_chordal_reader {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∃ G : HField → Curve, Measurable G ∧
      (w.field k).map (fun h => (G h, h)) = paired k w ∧
      ∀ᵐ z ∂paired k w, G z.2 = z.1 := by
  obtain ⟨G, hGm, hGae⟩ := N4_1Stage.exists_fieldGraph hk.1 hw.1
  have hlaw : (w.field k).map (fun h => (G h, h)) = paired k w := by
    have hsnd : (paired k w).map Prod.snd = w.field k := N37_3.paired_snd hk.1 hw.1
    conv_lhs => rw [← hsnd]
    rw [Measure.map_map (hGm.prodMk measurable_id : Measurable fun h => (G h, h)) measurable_snd]
    have hcongr : (fun z : Curve × HField => (G z.2, z.2)) =ᵐ[paired k w] id :=
      hGae.mono fun z hz => Prod.ext hz rfl
    exact (Measure.map_congr hcongr).trans Measure.map_id
  exact ⟨G, hGm, hlaw, hGae⟩

/-- Every finite point `pt z` on the path of a generated stage `a` is visited at some `t ≤ a.life`. -/
theorem exists_eta_le_life_of_mem_trace {a : Stage} (hg : a.generated) {z : ℂ}
    (hz : pt z ∈ a.path.trace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = z := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw] at hz
  obtain ⟨u, hu⟩ := hz
  rw [PathMeasurable.raw_apply, if_pos hgood] at hu
  unfold Stage.fromTime at hu
  by_cases hu1 : (u : ℝ) < 1
  · rw [if_pos hu1] at hu
    have hz_eq : a.η ((u : ℝ) / (1 - u)).toNNReal = z := OnePoint.coe_injective hu
    set t := ((u : ℝ) / (1 - u)).toNNReal
    by_cases htl : (t : ℝ≥0∞) ≤ a.life
    · exact ⟨t, htl, hz_eq⟩
    · have hlt : a.life < (t : ℝ≥0∞) := not_le.1 htl
      have hfin : a.life ≠ ⊤ := ne_top_of_lt hlt
      exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal hfin).le,
        (hg.2.2.1 t hlt.le).symm.trans hz_eq⟩
  · rw [if_neg hu1] at hu
    unfold Stage.endPoint at hu
    by_cases htop : a.life = ⊤
    · rw [if_pos htop] at hu; exact (OnePoint.coe_ne_infty z hu.symm).elim
    · rw [if_neg htop] at hu
      exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal htop).le, OnePoint.coe_injective hu⟩

/-- On any ready word `w` (`ordinary k`), every mark `x ∈ w.marks ∩ sd.ray` with
`crit k < w.cum sd |x|` is a.s. missed by `chordal k w` (including at a finite-life endpoint!). -/
theorem ae_avoid_side_marks_chord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks, x ∈ sd.ray → crit k < w.cum sd |x| → x ∉ c.realTrace := by
  obtain ⟨e, X, hR, -, hlaw⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hfin : {x : ℝ | x ∈ w.marks ∧ x ∈ sd.ray}.Finite := (N4_1.marks_finite w).subset fun _ hx => hx.1
  haveI : Countable {x : ℝ | x ∈ w.marks ∧ x ∈ sd.ray} := hfin.countable.to_subtype
  have h1 : ∀ x : {x : ℝ | x ∈ w.marks ∧ x ∈ sd.ray}, ∀ᵐ c ∂chordal k w, crit k < w.cum sd |x.1| → x.1 ∉ c.realTrace := fun x => by
    by_cases hcr : crit k < w.cum sd |x.1|
    · have hxs : x.1 ∈ w.sites sd := N42_1ConnectorRead.mem_sites_of_mem_marks hw.1 x.2.2 x.2.1
      have hav_e := N42_1StrandGeometry.ae_avoid_vertex hk hw hxs x.2.2 hcr hR
      have hchord : chordal k w = e.law.map (fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))) := by
        unfold chordal stageLaw
        have hap := PathMeasurable.aemeasurable_path hk.1 hw.1
        unfold stageLaw at hap
        rw [← hlaw] at hap
        rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hap hR.1.aemeasurable]
        refine Measure.map_congr ?_
        filter_upwards [hR.2.2] with ω hfg
        exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfg.2)
      rw [hchord]
      refine ((ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
        (N15_3.measurableSet_mem_trace' (realPt x.1)).compl).2 ?_).mono fun c hc _ => hc
      filter_upwards [hav_e, hR.2.2] with ω hω hfg
      intro hmem
      have hpeq : Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path :=
        (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfg.2)).symm
      change _ ∈ (Curve.ofRaw (PathMeasurable.raw (X ω))).trace at hmem
      rw [hpeq] at hmem
      obtain ⟨t, htl, htη⟩ := exists_eta_le_life_of_mem_trace hfg.2 hmem
      exact hω t htl htη
    · exact Eventually.of_forall fun _ hc => absurd hc hcr
  filter_upwards [ae_all_iff.2 h1] with c hc x hxm hxr hcr
  exact hc ⟨x, hxm, hxr⟩ hcr

/-- On any ready word `w` (`ordinary k`) and any open set `O ⊆ sd.ray` on which
`∀ x ∈ O, avoid k ≤ w.cum sd |x|`, `chordal k w`-a.e. curve is COMPLETELY disjoint from `O`
(both unmarked points via `IGBlueprint.n5_1` AND marked points via `ae_avoid_side_marks_chord`!). -/
theorem ae_avoid_open_reading_ge {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side)
    {O : Set ℝ} (hOo : IsOpen O) (hOsub : O ⊆ sd.ray) (hOge : ∀ x ∈ O, avoid k ≤ w.cum sd |x|) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace O := by
  have hq : ∀ pq : ℚ × ℚ, ∀ᵐ c ∂chordal k w,
      (∃ r, OpenReading w sd (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r) →
        Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := fun pq => by
    by_cases h : ∃ r, OpenReading w sd (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r
    · obtain ⟨r, hr, hge⟩ := h
      filter_upwards [IGBlueprint.n5_1 k w sd _ r hk hw hr hge] with c hc _ using hc
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [ae_all_iff.2 hq, ae_avoid_side_marks_chord hk hw sd] with c hcq hmk
  rw [Set.disjoint_left]
  intro x hxc hxO
  by_cases hxm : x ∈ w.marks
  · have hcr : crit k < w.cum sd |x| := by
      have h1 := hOge x hxO
      unfold crit avoid at *; linarith [hk.1, hk.2]
    exact hmk x hxm (hOsub hxO) hcr hxc
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((N14_1.eventually_cum_abs hw.1 sd (hOsub hxO) hxm).and (hOo.mem_nhds hxO))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hsub : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hOR : OpenReading w sd (Ioo ((p, q).1 : ℝ) (p, q).2) (w.cum sd |x|) :=
      ⟨isOpen_Ioo, isConnected_Ioo (show (p : ℝ) < q by linarith),
        fun y hy => hOsub (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
    exact Set.disjoint_left.1 (hcq (p, q) ⟨_, hOR, hOge x hxO⟩) hxc ⟨hp2, hq1⟩

/-- Helper: `a.path.run t` for `t ∈ Ioo 0 1` corresponds to a strictly alive time `τ < a.life` with
`a.path.run t = pt (a.η τ)`. -/
theorem run_Ioo_eq_eta_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hpos : 0 < a.life) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ τ : ℝ≥0, 0 < τ ∧ (τ : ℝ≥0∞) < a.life ∧ a.path.run t = pt (a.η τ) ∧
      StrongMarkov.cl a τ = t := by
  obtain ⟨τ, hτL, hτc, hrun⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hpos ⟨ht.1.le, ht.2⟩
  have hτ0 : 0 < τ := by
    by_contra hle; push_neg at hle
    have h0' : τ = 0 := le_antisymm hle bot_le
    rw [h0', cl_zero hg hW h0 hpos] at hτc; linarith [ht.1]
  exact ⟨τ, hτ0, hτL, hrun, hτc⟩

/-- **Exact swallowing-visit equivalence at any positive time `τ ≤ a.life` on side `s`**:
for a generated stage `a` with `hW : Continuous a.W`, `hW0 : a.W 0 = 0`, `0 < τ ≤ a.life`,
a point `y ∈ s.ray` is NOT alive at `τ` iff `a.η '' Icc 0 τ` visits some point `x ∈ s.ray`
with `|y| ≤ |x|`. -/
theorem not_alive_iff_visit_beyond {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {s : Side} {τ : ℝ≥0} (hτ0 : 0 < τ) (hτL : (τ : ℝ≥0∞) ≤ a.life)
    {y : ℝ} (hy : y ∈ s.ray) :
    (¬ ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) τ u) ↔
      ∃ t : ℝ≥0, t ≤ τ ∧ ∃ x ∈ s.ray, |y| ≤ |x| ∧ a.η t = (x : ℂ) := by
  suffices hR : ∀ (b : Stage), b.generated → Continuous b.W → b.W 0 = 0 →
      (τ : ℝ≥0∞) ≤ b.life → ∀ z : ℝ, 0 < z →
      ((¬ ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (z : ℂ) τ u) ↔
        ∃ t : ℝ≥0, t ≤ τ ∧ ∃ r : ℝ, z ≤ r ∧ b.η t = (r : ℂ)) by
    cases s with
    | right =>
      have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
      rw [hR a hg hW hW0 hτL y hy0]
      constructor
      · rintro ⟨t, ht, r, hyr, he⟩
        exact ⟨t, ht, r, by simpa [Side.ray, Side.sign] using lt_of_lt_of_le hy0 hyr,
          by rwa [abs_of_pos hy0, abs_of_pos (lt_of_lt_of_le hy0 hyr)], he⟩
      · rintro ⟨t, ht, r, hr, hyr, he⟩
        have hr0 : 0 < r := by simpa [Side.ray, Side.sign] using hr
        exact ⟨t, ht, r, by rwa [abs_of_pos hy0, abs_of_pos hr0] at hyr, he⟩
    | left =>
      have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
      have hiff_neg : (∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) τ u) ↔
          (∃ u, QuantumZipper.IsForwardSol (N1_1.reflStage a).toDrive.realDriver ((-y : ℝ) : ℂ) τ u) := by
        have h1 : (N1_1.reflStage a).toDrive.realDriver = -a.toDrive.realDriver := rfl
        rw [h1]
        have hrc : InteractingSLE.LP.reflectC (y : ℂ) = ((-y : ℝ) : ℂ) := by simp [InteractingSLE.LP.reflectC]
        simpa [hrc] using (InteractingSLE.LP.exists_isForwardSol_neg_iff
          (W := a.toDrive.realDriver) (z := (y : ℂ)) (T := (τ : ℝ))).symm
      rw [not_congr hiff_neg, hR (N1_1.reflStage a) (N1_1.generated_refl hg) hW.neg (show -a.W 0 = 0 by rw [hW0, neg_zero]) hτL (-y) (by linarith)]
      constructor
      · rintro ⟨t, ht, r, hyr, he⟩
        have hr0 : 0 < r := by linarith
        refine ⟨t, ht, -r, by show 0 < (-1 : ℝ) * (-r); linarith,
          by rw [abs_of_neg hy0, abs_neg, abs_of_pos hr0]; exact hyr, ?_⟩
        have hrc := congrArg InteractingSLE.LP.reflectC he
        simpa [N1_1.reflStage, InteractingSLE.LP.reflectC] using hrc
      · rintro ⟨t, ht, x, hx, hyx, he⟩
        have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
        refine ⟨t, ht, -x, by rw [abs_of_neg hy0, abs_of_neg hx0] at hyx; linarith, ?_⟩
        show InteractingSLE.LP.reflectC (a.η t) = ((-x : ℝ) : ℂ)
        rw [he]; simp [InteractingSLE.LP.reflectC]
  intro b hgb hWb hb0 hτLb z hz
  have hWc : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have hW0' : b.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hb0
  have hgen_τ : InteractingSLE.IsGeneratingTrace b.W τ b.η := by
    refine ⟨hgb.1.1, hgb.1.2.1.mono fun t ht => ht.trans hτLb, fun t ht => hgb.1.2.2 t (ht.trans_le hτLb)⟩
  have hK : QuantumZipper.fwdHull b.toDrive.realDriver τ = InteractingSLE.fillH (b.η '' Icc 0 τ) :=
    N4_1.closed_generating_hull hτ0 hWb hb0 hgen_τ
  constructor
  · intro hna
    by_contra hno; push_neg at hno
    set A := b.η '' Icc 0 τ
    have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn (N2_5.continuous_eta_of_generated hgb).continuousOn
    obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
    set e_pt : ℝ := max R z + 1
    have hze : z ≤ e_pt := by dsimp [e_pt]; linarith [le_max_right R z]
    have heR : R < |e_pt| := by
      rw [abs_of_pos (by dsimp [e_pt]; linarith [le_max_right R z])]; dsimp [e_pt]; linarith [le_max_left R z]
    obtain ⟨ρ, hρ, hball⟩ := InteractingSLE.Sec5.Aux22Strip.exists_ball_notMem_fillH_aux hAc hR
      (a := z) (b := e_pt) (e := e_pt) (x := z)
      (fun r hr ⟨t, ht, hηt⟩ => hno t ht.2 r hr.1 hηt) ⟨le_rfl, hze⟩ ⟨hze, le_rfl⟩ heR
    exact hna (InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball hWc hW0' hz.ne' τ.coe_nonneg hρ
      (by rw [hK, Set.disjoint_left]; exact fun w hw => hball w hw))
  · rintro ⟨t, ht, r, hzr, hηt⟩ ⟨u, hu⟩
    have ht0 : 0 < t := by
      by_contra hle; push_neg at hle
      have h0 : t = 0 := le_antisymm hle bot_le
      rw [h0, hgb.1.1] at hηt; exact (lt_of_lt_of_le hz hzr).ne (by exact_mod_cast hηt)
    have hr_alive_τ : ∃ v, QuantumZipper.IsForwardSol b.toDrive.realDriver (r : ℂ) τ v := by
      rcases hzr.eq_or_lt with rfl | hlt
      · exact ⟨u, hu⟩
      · exact N2_7Run.exposed_of_le b.toDrive hWb hb0 hz hzr ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hr_alive_τ
    obtain ⟨δ, hδ, hnot⟩ := InteractingSLE.GB7a.exists_ball_notMem_fwdHull hWc τ.coe_nonneg hv
    obtain ⟨ε, hε, hε_b⟩ := Metric.eventually_nhds_iff.1
      ((N2_5.continuous_eta_of_generated hgb).continuousAt (x := t) (isOpen_ball.mem_nhds (by rw [hηt]; exact mem_ball_self hδ)))
    set t₁ : ℝ≥0 := ⟨max 0 ((t : ℝ) - ε / 2), le_max_left _ _⟩
    have ht₁_lt : t₁ < t := by
      rw [← NNReal.coe_lt_coe]; change max 0 ((t : ℝ) - ε / 2) < t
      exact max_lt (NNReal.coe_pos.2 ht0) (by linarith)
    obtain ⟨s, hs, hsH⟩ := not_real_on_Icc hgb hWb hb0 ht₁_lt ((ENNReal.coe_le_coe.2 ht).trans hτLb)
    have hsd : dist s t < ε := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hs.2))]
      have hge : (t : ℝ) - ε / 2 ≤ s := (le_max_right 0 _).trans (NNReal.coe_le_coe.2 hs.1)
      linarith
    have hsB : b.η s ∈ ball (r : ℂ) δ := hε_b hsd
    have hsK : b.η s ∈ QuantumZipper.fwdHull b.toDrive.realDriver τ := by
      rw [hK]; exact N6_4.mem_fillH_of_mem ⟨s, ⟨bot_le, hs.2.trans ht⟩, rfl⟩ hsH
    exact hnot _ (mem_ball_iff_norm.1 hsB) hsK

/-- **Exact `reword` cumulative weight at any `NewRecord` time `0 < τ ≤ a.life`** (INCLUDING `τ = a.life`!):
`(a.reword w τ).cum s 0 = w.cum s |(a.η τ).re|`! -/
theorem reword_cum_at_newRecord {k : ℝ} {w : Word} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hw : w.ordered) (hfr : a.toDrive.frozen w) (hgn : a.generated)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    {τ : ℝ≥0} (hτ0 : 0 < τ) (hτL : (τ : ℝ≥0∞) ≤ a.life) (hrec : N2_8.NewRecord a s τ) :
    (a.reword w τ).cum s 0 = w.cum s |(a.η τ).re| := by
  have hW : Continuous a.W := hfr.1
  have hW0 : a.W 0 = 0 := hp.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
    hτ0 hτL hW (fun _ _ => rfl)
  -- Right-side core lemma (works at ANY `0 < τ ≤ b.life`, including `τ = b.life`!):
  have hright_iff : ∀ (b : Stage), b.generated → Continuous b.W → b.W 0 = 0 →
      (τ : ℝ≥0∞) ≤ b.life → N2_8.NewRecord b .right τ →
      ∀ z : ℝ, InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver z τ = b.toDrive.realDriver τ ↔
        z ≤ (b.η τ).re := fun b hgb hWb hb0 hτLb hrecb z => by
    let U := b.toDrive.realDriver
    have hUc : Continuous U := hWb.comp continuous_real_toNNReal
    have hU0 : U 0 = 0 := by simpa [U, Drive.realDriver] using hb0
    have hητ := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgb.1 hτLb (U := U) fun _ _ _ => rfl
    have hc : ContinuousOn (fun r : ℝ => b.η r.toNNReal) (Icc 0 (τ : ℝ)) :=
      hgb.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hτLb
    have hτr : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ0
    have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hητ hUc hU0 hτr hc
    set p : ℝ := (b.η τ).re
    have hp0 : 0 < p := by simpa [Side.ray, Side.sign] using hrecb.2.1
    have hηp : b.η τ = (p : ℂ) := Complex.ext rfl (by simp [hrecb.1])
    have htip : extendFrom H (QuantumZipper.fwdMapInv U τ) 0 = (p : ℂ) := by
      exact (InteractingSLE.TraceClose.extendFrom_zero_eq hητ hUc hU0 hτr hc).trans (by rw [Real.toNNReal_coe, hηp])
    have hlim : Tendsto (QuantumZipper.fwdMapInv U τ) (𝓝[H] 0) (𝓝 (p : ℂ)) := by
      rw [← htip]; exact hB.tendsto (show (0 : ℂ) ∈ Hbar by simp [Hbar])
    set C : Set ℝ := {r | r ∈ Icc 0 (τ : ℝ) ∧ InteractingSLE.MartChar.RealFlow.rightImg U 0 r = U r}
    have hCc : IsClosed C := by
      have hf : ContinuousOn (fun r => InteractingSLE.MartChar.RealFlow.rightImg U 0 r - U r) (Icc 0 (τ : ℝ)) :=
        ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hUc 0).mono fun r hr => hr.1).sub hUc.continuousOn
      convert hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))) using 1
      ext r; simp [C, sub_eq_zero]
    have h0C : (0 : ℝ) ∈ C := ⟨⟨le_rfl, hτr.le⟩, by
      rw [InteractingSLE.MartChar.RealFlow.rightImg_zero hUc hU0 le_rfl, hU0]⟩
    have hCb : BddAbove C := ⟨(τ : ℝ), fun r hr => hr.1.2⟩
    set S := sSup C
    have hSC : S ∈ C := hCc.csSup_mem ⟨0, h0C⟩ hCb
    have hzero : InteractingSLE.MartChar.RealFlow.rightImg U 0 τ = U τ := by
      rcases eq_or_lt_of_le hSC.1.2 with hSt | hSt
      · rw [← hSt]; exact hSC.2
      · have hS0 : 0 ≤ S := hSC.1.1
        have hsep : ∀ r ∈ Ioo S (τ : ℝ), U r < InteractingSLE.MartChar.RealFlow.rightImg U 0 r := fun r hr =>
          lt_of_le_of_ne (InteractingSLE.MartChar.RealFlow.le_rightImg hUc 0 (hS0.trans hr.1.le)) fun h =>
            not_le.2 hr.1 (le_csSup hCb ⟨⟨hS0.trans hr.1.le, hr.2.le⟩, h.symm⟩)
        have halive : InteractingSLE.MartChar.RealFlow.Alive U p S := by
          rcases hS0.eq_or_lt with hS0' | hSpos
          · rw [← hS0']; exact InteractingSLE.MartChar.RealFlow.alive_zero_iff.2 (sub_pos.2 (by rwa [hU0]))
          · have hS_nn : 0 < S.toNNReal := Real.toNNReal_pos.2 hSpos
            have hS_lt : S.toNNReal < τ := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hS0]; exact hSt
            have hS_L : (S.toNNReal : ℝ≥0∞) ≤ b.life := (ENNReal.coe_le_coe.2 hS_lt.le).trans hτLb
            have hsol : ∃ u, QuantumZipper.IsForwardSol U (p : ℂ) S.toNNReal u := by
              by_contra hno
              obtain ⟨t, ht, x, hx, hpx, hηt⟩ :=
                (not_alive_iff_visit_beyond hgb hWb hb0 hS_nn hS_L (s := .right)
                  (by simpa [Side.ray, Side.sign] using hp0)).1 hno
              have ht_lt : t < τ := lt_of_le_of_lt ht hS_lt
              have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
              have hrec_lt := hrecb.2.2 t ht_lt (by rw [hηt, Complex.ofReal_im])
              rw [hηt, Complex.ofReal_re] at hrec_lt
              rw [abs_of_pos hp0, abs_of_pos hx0] at hpx
              simp only [Side.sign, one_mul] at hrec_lt
              linarith
            obtain ⟨u, hu⟩ := hsol
            rw [← Real.coe_toNNReal S hS0]
            exact InteractingSLE.Sec7.Lemma76E.alive_of_isForwardSol hUc S.toNNReal.coe_nonneg (by rwa [hU0]) hu
        exact InteractingSLE.Theorem14.SB.Vo.rightImg_zero_eq_at_later_real_tip hUc hU0 hS0 hSt hSC.2 hsep hlim hp0 le_rfl halive
    simpa [p] using InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hUc hU0 hτr.le hB htip hzero z
  cases s with
  | right =>
    rw [N4_6TipClass.cum_right_open]
    have hx : 0 < (a.η τ).re := by simpa [Side.ray, Side.sign] using hrec.2.1
    show (∑ j : Fin w.right.length, if a.toDrive.right w j τ = a.W τ then w.ρR j else 0) =
      ∑ j : Fin w.right.length, if |w.xR j| ≤ |(a.η τ).re| then w.ρR j else 0
    refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    have hpos := hR j ⟨bot_le, le_rfl⟩
    change a.toDrive.right w j τ = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) τ at hpos
    rw [hpos, show a.W τ = a.toDrive.realDriver τ by simp [Drive.realDriver],
      hright_iff a hgn hW hW0 hτL hrec (w.xR j), abs_of_nonneg (hw.2.2.2 j), abs_of_pos hx]
  | left =>
    rw [N4_6TipClass.cum_left_open]
    have hx : (a.η τ).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
    show (∑ i : Fin w.left.length, if a.toDrive.left w i τ = a.W τ then w.ρL i else 0) =
      ∑ i : Fin w.left.length, if |w.xL i| ≤ |(a.η τ).re| then w.ρL i else 0
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    have hpos := hL i ⟨bot_le, le_rfl⟩
    change a.toDrive.left w i τ =
      -InteractingSLE.MartChar.RealFlow.rightImg (N1_1.reflStage a).toDrive.realDriver (-w.xL i) τ at hpos
    have hrec_r : N2_8.NewRecord (N1_1.reflStage a) .right τ := by
      refine ⟨by simp [N1_1.reflStage, InteractingSLE.LP.reflectC, hrec.1],
        by show 0 < (1 : ℝ) * (-(a.η τ).re); linarith, fun u hu hu0 => ?_⟩
      have h1 := hrec.2.2 u hu (by simpa [N1_1.reflStage, InteractingSLE.LP.reflectC] using hu0)
      simpa [N1_1.reflStage, InteractingSLE.LP.reflectC, Side.sign] using h1
    have hiff := hright_iff (N1_1.reflStage a) (N1_1.generated_refl hgn) hW.neg (show -a.W 0 = 0 by rw [hW0, neg_zero]) hτL hrec_r (-w.xL i)
    have heq_neg : a.toDrive.left w i τ = a.W τ ↔
        InteractingSLE.MartChar.RealFlow.rightImg (N1_1.reflStage a).toDrive.realDriver (-w.xL i) τ =
          (N1_1.reflStage a).toDrive.realDriver τ := by
      have hd : (N1_1.reflStage a).toDrive.realDriver τ = -a.W τ := by
        change -(a.W (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe]
      rw [hpos, hd]; constructor <;> intro h <;> linarith
    rw [heq_neg, hiff, abs_of_nonpos (hw.2.1 i), abs_of_neg hx]
    simp [N1_1.reflStage, InteractingSLE.LP.reflectC]

/-- Every generated simple stage whose finite lifetime (if any) ends at a `NewRecord` has `a.η`
injective on `{t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}` and `a.path.Simple`. -/
theorem injOn_eta_le_life_of_rec {a : Stage} (hs : N2_8.SimpleStage a)
    (hfin_rec : a.life ≠ ⊤ → ∃ d : Side, N2_8.NewRecord a d a.life.toNNReal) :
    InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_cases h1 : (t₁ : ℝ≥0∞) < a.life
  · by_cases h2 : (t₂ : ℝ≥0∞) < a.life
    · exact hs.1 h1 h2 heq
    · exfalso
      have h2e : (t₂ : ℝ≥0∞) = a.life := le_antisymm ht₂ (not_lt.1 h2)
      have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h2e.symm.le
      have ht2_eq : t₂ = a.life.toNNReal := by exact_mod_cast h2e.trans (ENNReal.coe_toNNReal hfin).symm
      obtain ⟨d, hrec⟩ := hfin_rec hfin
      have ht1_lt : t₁ < a.life.toNNReal := by exact_mod_cast h1.trans_eq (ENNReal.coe_toNNReal hfin).symm
      have him1 : (a.η t₁).im = 0 := by rw [heq, ht2_eq]; exact hrec.1
      have hlt := hrec.2.2 t₁ ht1_lt him1
      rw [heq, ht2_eq] at hlt; exact lt_irrefl _ hlt
  · by_cases h2 : (t₂ : ℝ≥0∞) < a.life
    · exfalso
      have h1e : (t₁ : ℝ≥0∞) = a.life := le_antisymm ht₁ (not_lt.1 h1)
      have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1e.symm.le
      have ht1_eq : t₁ = a.life.toNNReal := by exact_mod_cast h1e.trans (ENNReal.coe_toNNReal hfin).symm
      obtain ⟨d, hrec⟩ := hfin_rec hfin
      have ht2_lt : t₂ < a.life.toNNReal := by exact_mod_cast h2.trans_eq (ENNReal.coe_toNNReal hfin).symm
      have him2 : (a.η t₂).im = 0 := by rw [← heq, ht1_eq]; exact hrec.1
      have hlt := hrec.2.2 t₂ ht2_lt him2
      rw [← heq, ht1_eq] at hlt; exact lt_irrefl _ hlt
    · exact_mod_cast (le_antisymm ht₁ (not_lt.1 h1)).trans (le_antisymm ht₂ (not_lt.1 h2)).symm

theorem stage_path_simple {a : Stage} (hgn : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hpos : 0 < a.life) (hs : N2_8.SimpleStage a)
    (hfin_rec : a.life ≠ ⊤ → ∃ d : Side, N2_8.NewRecord a d a.life.toNNReal) :
    a.path.Simple := by
  by_cases htop : a.life = ⊤
  · exact (N4_5I.path_good hgn hs htop).1
  · have hinj := injOn_eta_le_life_of_rec hs hfin_rec
    have hfin_a : a.path.run 1 = pt (a.η a.life.toNNReal) := by
      have hg := PathMeasurable.good_of_generated hgn
      change a.path.finish = pt (a.η a.life.toNNReal)
      rw [PathMeasurable.path_eq_raw hg, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hg]
      unfold Stage.fromTime Stage.endPoint
      rw [if_neg (show ¬ (((1 : unitInterval) : ℝ) < 1) by simp), if_neg htop]
    intro u hu v hv heq
    rcases hu.2.lt_or_eq with hu1 | rfl <;> rcases hv.2.lt_or_eq with hv1 | rfl
    · obtain ⟨τu, hτuL, hτuc, hru⟩ := N4_6LandingDensity.exists_alive_time_of_run hgn hW h0 hpos ⟨hu.1, hu1⟩
      obtain ⟨τv, hτvL, hτvc, hrv⟩ := N4_6LandingDensity.exists_alive_time_of_run hgn hW h0 hpos ⟨hv.1, hv1⟩
      have hτeq : τu = τv := hs.1 hτuL hτvL (OnePoint.coe_injective (hru.symm.trans (heq.trans hrv)))
      rw [← hτuc, ← hτvc, hτeq]
    · exfalso
      obtain ⟨τu, hτuL, -, hru⟩ := N4_6LandingDensity.exists_alive_time_of_run hgn hW h0 hpos ⟨hu.1, hu1⟩
      have hτeq : τu = a.life.toNNReal := hinj hτuL.le (ENNReal.coe_toNNReal htop).le
        (OnePoint.coe_injective (hru.symm.trans (heq.trans hfin_a)))
      exact hτuL.ne (by rw [hτeq, ENNReal.coe_toNNReal htop])
    · exfalso
      obtain ⟨τv, hτvL, -, hrv⟩ := N4_6LandingDensity.exists_alive_time_of_run hgn hW h0 hpos ⟨hv.1, hv1⟩
      have hτeq : τv = a.life.toNNReal := hinj hτvL.le (ENNReal.coe_toNNReal htop).le
        (OnePoint.coe_injective (hrv.symm.trans (heq.symm.trans hfin_a)))
      exact hτvL.ne (by rw [hτeq, ENNReal.coe_toNNReal htop])
    · rfl

theorem exists_newRecord_of_finite_life {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hw : w.ready) (hfr : a.toDrive.frozen w) (hgn : a.generated) (hs : N2_8.SimpleStage a)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    (hfin : a.life ≠ ⊤) :
    ∃ d : Side, N2_8.NewRecord a d a.life.toNNReal := by
  set T := a.life.toNNReal
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hTpos : 0 < T := ENNReal.toNNReal_pos (life_pos_of_path hw hp).ne' hfin
  have hnr := N42_1NaturalEnd.not_ready_terminal hfr hp hTpos hTl
  have hord := (N4_1.terminal_force_order hfr hp hTpos hTl.le).1
  have hbad : (a.reword w T).cum .left 0 ≤ -2 ∨ (a.reword w T).cum .right 0 ≤ -2 := by
    by_contra h; push_neg at h
    exact hnr (N61_1.ready_of hord fun d => by cases d <;> [exact h.1; exact h.2])
  have hW : Continuous a.W := hfr.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  have hL' : ∀ i, ∀ t ∈ Icc (0 : ℝ≥0) T, a.toDrive.left w i t =
      -InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) t := fun i t ht => hL i ht
  have hR' : ∀ j, ∀ t ∈ Icc (0 : ℝ≥0) T, a.toDrive.right w j t =
      InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) t := fun j t ht => hR j ht
  -- Some nonzero mark `x ∈ d.ray` is exposed for all `v < T` and not exposed at `T`, hence `a.toDrive.swallows x T`!
  rcases hbad with hLle | hRle
  · -- Side `.left`: some `i` with `w.xL i < 0` first collides at `T`!
    have hzero_eq_of_ge : ∀ {u : ℝ → ℝ} (hu : Continuous u) {x s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x),
        InteractingSLE.MartChar.RealFlow.rightImg u x s = u s →
        InteractingSLE.MartChar.RealFlow.rightImg u 0 s = u s := fun {u} hu {x s} hs hx h =>
      le_antisymm
        ((InteractingSLE.MartChar.RealFlow.rightImg_mono_index hu hs hx).trans_eq h)
        (InteractingSLE.MartChar.RealFlow.le_rightImg hu 0 hs)
    have hex : ∃ i : Fin w.left.length, w.xL i < 0 ∧ a.toDrive.left w i T = a.W T ∧
        ∀ v < T, a.toDrive.left w i v ≠ a.W v := by
      by_contra hno; push_neg at hno
      let S : Finset (Fin w.left.length) := Finset.univ.filter fun i => a.toDrive.left w i T = a.W T
      have hS_ne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hzero : (a.reword w T).cum .left 0 = 0 := by
          rw [N4_6TipClass.cum_left_open]
          exact Finset.sum_eq_zero fun i _ => if_neg fun h =>
            Finset.notMem_empty i (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        linarith
      let U : ℝ → ℝ := fun r => -a.toDrive.realDriver r
      have hLU : ∀ i, ∀ t ∈ Icc (0 : ℝ≥0) T, a.toDrive.left w i t =
          -InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) t := hL'
      let C : Fin w.left.length → Set ℝ := fun i =>
        {r | r ∈ Icc 0 (T : ℝ) ∧ InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) r = U r}
      have hC_closed : ∀ i, IsClosed (C i) := fun i => by
        have hf : ContinuousOn (fun r => InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) r - U r) (Icc 0 (T : ℝ)) :=
          ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hWc.neg (-w.xL i)).mono fun _ hr => hr.1).sub hWc.neg.continuousOn
        convert hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))) using 1
        ext r; simp [C, sub_eq_zero]
      have hC_ne : ∀ i ∈ S, (C i).Nonempty := fun i hi => by
        refine ⟨(T : ℝ), right_mem_Icc.2 T.coe_nonneg, ?_⟩
        have hTi := hLU i _ ⟨bot_le, le_rfl⟩
        have hWT : U T = -a.W T := by simp [U, Drive.realDriver]
        linarith [(Finset.mem_filter.1 hi).2]
      let τ : Fin w.left.length → ℝ := fun i => sInf (C i)
      have hτ_mem : ∀ i ∈ S, τ i ∈ C i := fun i hi =>
        (hC_closed i).csInf_mem (hC_ne i hi) ⟨0, fun _ hr => hr.1.1⟩
      have hτ_lt : ∀ i ∈ S, τ i < (T : ℝ) := fun i hi => by
        have hTi := (Finset.mem_filter.1 hi).2
        have ⟨v, hv_lt, hv_eq⟩ : ∃ v < T, a.toDrive.left w i v = a.W v := by
          rcases (hw.1.2.1 i).lt_or_eq with hlt | heq0
          · exact hno i hlt hTi
          · exact ⟨0, hTpos, by rw [show a.toDrive.left w i 0 = w.xL i from hp.2.1 i, heq0, hp.1]⟩
        have hv_mem : (v : ℝ) ∈ C i := ⟨⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv_lt.le⟩, by
          have hvi := hLU i _ ⟨bot_le, hv_lt.le⟩
          have hWv : U v = -a.W v := by simp [U, Drive.realDriver]
          linarith⟩
        exact (csInf_le ⟨0, fun _ hr => hr.1.1⟩ hv_mem).trans_lt (NNReal.coe_lt_coe.2 hv_lt)
      obtain ⟨i₀, hi₀S, hi₀_max⟩ := S.exists_max_image τ hS_ne
      set v₀ : ℝ≥0 := (τ i₀).toNNReal
      have hv₀_coe : (v₀ : ℝ) = τ i₀ := Real.coe_toNNReal _ (hτ_mem i₀ hi₀S).1.1
      have hv₀_lt : v₀ < T := by rw [← NNReal.coe_lt_coe, hv₀_coe]; exact hτ_lt i₀ hi₀S
      have h0_v0 : InteractingSLE.MartChar.RealFlow.rightImg U 0 v₀ = U v₀ := by
        rw [hv₀_coe]
        exact hzero_eq_of_ge hWc.neg (hτ_mem i₀ hi₀S).1.1 (neg_nonneg.2 (hw.1.2.1 i₀)) (hτ_mem i₀ hi₀S).2
      have h0_T : InteractingSLE.MartChar.RealFlow.rightImg U 0 T = U T := by
        have hTi := hLU i₀ _ ⟨bot_le, le_rfl⟩
        have hWT : U T = -a.W T := by simp [U, Drive.realDriver]
        exact hzero_eq_of_ge hWc.neg T.coe_nonneg (neg_nonneg.2 (hw.1.2.1 i₀))
          (by
            have h2 := (Finset.mem_filter.1 hi₀S).2
            change a.left w i₀ T = a.W T at h2
            rw [hTi] at h2
            change -(InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i₀) T) = a.W T at h2
            change InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i₀) T = U T
            rw [hWT]; linarith)
      have hcum_v0 : (a.reword w v₀).cum .left 0 = (a.reword w T).cum .left 0 := by
        rw [N4_6TipClass.cum_left_open, N4_6TipClass.cum_left_open]
        refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hv => ?_, fun hT' => ?_⟩ rfl rfl
        · have hvi := hLU i _ ⟨bot_le, hv₀_lt.le⟩
          have hTi := hLU i _ ⟨bot_le, le_rfl⟩
          have hWv : U v₀ = -a.W v₀ := by simp [U, Drive.realDriver]
          have hWT : U T = -a.W T := by simp [U, Drive.realDriver]
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc.neg v₀.coe_nonneg
            (NNReal.coe_le_coe.2 hv₀_lt.le)
            (show InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) v₀ =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 v₀ by rw [h0_v0]; linarith)
          change InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) _ = InteractingSLE.MartChar.RealFlow.rightImg U 0 _ at hmerge
          linarith [hmerge, h0_T]
        · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hT'⟩
          have hτi := hτ_mem i hiS
          have hτle : τ i ≤ v₀ := by rw [hv₀_coe]; exact hi₀_max i hiS
          have h0_τi := hzero_eq_of_ge hWc.neg hτi.1.1 (neg_nonneg.2 (hw.1.2.1 i)) hτi.2
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc.neg hτi.1.1 hτle
            (show InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) (τ i) =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 (τ i) from
              hτi.2.trans (show InteractingSLE.MartChar.RealFlow.rightImg U 0 (τ i) = U (τ i) from h0_τi).symm)
          have hv0i := hLU i _ ⟨bot_le, hv₀_lt.le⟩
          have hWv : U v₀ = -a.W v₀ := by simp [U, Drive.realDriver]
          change InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) _ = InteractingSLE.MartChar.RealFlow.rightImg U 0 _ at hmerge
          linarith [hmerge, h0_v0]
      have hv0_rdy : (a.reword w v₀).ready := N15_1M.ready_reword_of_path hp (lt_of_lt_of_eq (ENNReal.coe_lt_coe.2 hv₀_lt) hTl)
      have hv0_gt : -2 < (a.reword w v₀).cum .left 0 := by
        by_contra hle; push_neg at hle; exact hv0_rdy.2 ((N15_1.threshold_iff_cum _).2 (Or.inl hle))
      linarith
    obtain ⟨i, hxi_lt, hxi_T, hxi_ltT⟩ := hex
    have hsw : a.toDrive.swallows (w.xL i) T := by
      refine ⟨hTpos.ne', hTl.le, ?_, fun v hv => ?_⟩
      · intro hexp
        obtain ⟨u, hu⟩ := hexp
        have hpos_i : (fun r => -a.toDrive.realDriver r) 0 < -w.xL i := by
          change -a.W (0 : ℝ).toNNReal < -w.xL i; rw [Real.toNNReal_zero, hp.1]; linarith
        have halive := (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hpos_i).1
          ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u, hu⟩)
        have hg := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg halive
        have hcpos : 0 < InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) (-w.xL i) T :=
          halive.cflow_pos hWc.neg ⟨T.coe_nonneg, le_rfl⟩
        have hTi := hL' i _ ⟨bot_le, le_rfl⟩
        unfold InteractingSLE.MartChar.RealFlow.gImg at hg
        have hWT : -a.toDrive.realDriver (T : ℝ) = -a.W T := by simp [Drive.realDriver]
        simp only [Pi.neg_def] at hg hcpos hTi
        linarith
      · have hpos_i : (fun r => -a.toDrive.realDriver r) 0 < -w.xL i := by
          change -a.W (0 : ℝ).toNNReal < -w.xL i; rw [Real.toNNReal_zero, hp.1]; linarith
        refine (InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).2
          ((InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hpos_i).2
            (alive_of_forall_driver_lt_rightImg hWc.neg v.coe_nonneg hpos_i fun u hu => ?_))
        have hu_nn : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 hu.2
        have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
        have hv_ne := hxi_ltT u.toNNReal (hu_nn.trans_lt hv)
        have hvi := hL' i _ ⟨bot_le, (hu_nn.trans_lt hv).le⟩
        have hge := InteractingSLE.MartChar.RealFlow.le_rightImg hWc.neg (-w.xL i) hu.1
        have hWu' : a.toDrive.realDriver (u.toNNReal : ℝ) = a.W u.toNNReal := by simp [Drive.realDriver, max_eq_left hu.1]
        rw [← hu_coe] at hge ⊢
        simp only [Pi.neg_def] at hge hvi ⊢
        exact lt_of_le_of_ne (by linarith) (fun h => hv_ne (by linarith))
    exact ⟨.left, (hs.2.2 .left (w.xL i) (by show 0 < (-1 : ℝ) * w.xL i; linarith) T hsw).1⟩
  · -- Side `.right`: symmetric!
    have hzero_eq_of_ge : ∀ {u : ℝ → ℝ} (hu : Continuous u) {x s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x),
        InteractingSLE.MartChar.RealFlow.rightImg u x s = u s →
        InteractingSLE.MartChar.RealFlow.rightImg u 0 s = u s := fun {u} hu {x s} hs hx h =>
      le_antisymm
        ((InteractingSLE.MartChar.RealFlow.rightImg_mono_index hu hs hx).trans_eq h)
        (InteractingSLE.MartChar.RealFlow.le_rightImg hu 0 hs)
    have hex : ∃ j : Fin w.right.length, 0 < w.xR j ∧ a.toDrive.right w j T = a.W T ∧
        ∀ v < T, a.toDrive.right w j v ≠ a.W v := by
      by_contra hno; push_neg at hno
      let S : Finset (Fin w.right.length) := Finset.univ.filter fun j => a.toDrive.right w j T = a.W T
      have hS_ne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hzero : (a.reword w T).cum .right 0 = 0 := by
          rw [N4_6TipClass.cum_right_open]
          exact Finset.sum_eq_zero fun j _ => if_neg fun h =>
            Finset.notMem_empty j (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
        linarith
      let U : ℝ → ℝ := a.toDrive.realDriver
      let C : Fin w.right.length → Set ℝ := fun j =>
        {r | r ∈ Icc 0 (T : ℝ) ∧ InteractingSLE.MartChar.RealFlow.rightImg U (w.xR j) r = U r}
      have hC_closed : ∀ j, IsClosed (C j) := fun j => by
        have hf : ContinuousOn (fun r => InteractingSLE.MartChar.RealFlow.rightImg U (w.xR j) r - U r) (Icc 0 (T : ℝ)) :=
          ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hWc (w.xR j)).mono fun _ hr => hr.1).sub hWc.continuousOn
        convert hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))) using 1
        ext r; simp [C, sub_eq_zero]
      have hC_ne : ∀ j ∈ S, (C j).Nonempty := fun j hj => by
        refine ⟨(T : ℝ), right_mem_Icc.2 T.coe_nonneg, ?_⟩
        have hTj := hR' j _ ⟨bot_le, le_rfl⟩
        have hWT : U T = a.W T := by simp [U, Drive.realDriver]
        linarith [(Finset.mem_filter.1 hj).2]
      let τ : Fin w.right.length → ℝ := fun j => sInf (C j)
      have hτ_mem : ∀ j ∈ S, τ j ∈ C j := fun j hj =>
        (hC_closed j).csInf_mem (hC_ne j hj) ⟨0, fun _ hr => hr.1.1⟩
      have hτ_lt : ∀ j ∈ S, τ j < (T : ℝ) := fun j hj => by
        have hTj := (Finset.mem_filter.1 hj).2
        have ⟨v, hv_lt, hv_eq⟩ : ∃ v < T, a.toDrive.right w j v = a.W v := by
          rcases (hw.1.2.2.2 j).lt_or_eq with hlt | heq0
          · exact hno j hlt hTj
          · exact ⟨0, hTpos, by rw [show a.toDrive.right w j 0 = w.xR j from hp.2.2.1 j, ← heq0, hp.1]⟩
        have hv_mem : (v : ℝ) ∈ C j := ⟨⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv_lt.le⟩, by
          have hvj := hR' j _ ⟨bot_le, hv_lt.le⟩
          have hWv : U v = a.W v := by simp [U, Drive.realDriver]
          linarith⟩
        exact (csInf_le ⟨0, fun _ hr => hr.1.1⟩ hv_mem).trans_lt (NNReal.coe_lt_coe.2 hv_lt)
      obtain ⟨j₀, hj₀S, hj₀_max⟩ := S.exists_max_image τ hS_ne
      set v₀ : ℝ≥0 := (τ j₀).toNNReal
      have hv₀_coe : (v₀ : ℝ) = τ j₀ := Real.coe_toNNReal _ (hτ_mem j₀ hj₀S).1.1
      have hv₀_lt : v₀ < T := by rw [← NNReal.coe_lt_coe, hv₀_coe]; exact hτ_lt j₀ hj₀S
      have h0_v0 : InteractingSLE.MartChar.RealFlow.rightImg U 0 v₀ = U v₀ := by
        rw [hv₀_coe]
        exact hzero_eq_of_ge hWc (hτ_mem j₀ hj₀S).1.1 (hw.1.2.2.2 j₀) (hτ_mem j₀ hj₀S).2
      have h0_T : InteractingSLE.MartChar.RealFlow.rightImg U 0 T = U T := by
        have hTj := hR' j₀ _ ⟨bot_le, le_rfl⟩
        have hWT : U T = a.W T := by simp [U, Drive.realDriver]
        exact hzero_eq_of_ge hWc T.coe_nonneg (hw.1.2.2.2 j₀)
          (by linarith [(Finset.mem_filter.1 hj₀S).2])
      have hcum_v0 : (a.reword w v₀).cum .right 0 = (a.reword w T).cum .right 0 := by
        rw [N4_6TipClass.cum_right_open, N4_6TipClass.cum_right_open]
        refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun hv => ?_, fun hT' => ?_⟩ rfl rfl
        · have hvj := hR' j _ ⟨bot_le, hv₀_lt.le⟩
          have hTj := hR' j _ ⟨bot_le, le_rfl⟩
          have hWv : U v₀ = a.W v₀ := by simp [U, Drive.realDriver]
          have hWT : U T = a.W T := by simp [U, Drive.realDriver]
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc v₀.coe_nonneg
            (NNReal.coe_le_coe.2 hv₀_lt.le)
            (show InteractingSLE.MartChar.RealFlow.rightImg U (w.xR j) v₀ =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 v₀ by rw [h0_v0]; linarith)
          linarith [hmerge, h0_T]
        · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hT'⟩
          have hτj := hτ_mem j hjS
          have hτle : τ j ≤ v₀ := by rw [hv₀_coe]; exact hj₀_max j hjS
          have h0_τj := hzero_eq_of_ge hWc hτj.1.1 (hw.1.2.2.2 j) hτj.2
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc hτj.1.1 hτle
            (show InteractingSLE.MartChar.RealFlow.rightImg U (w.xR j) (τ j) =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 (τ j) by rw [h0_τj, hτj.2])
          have hv0j := hR' j _ ⟨bot_le, hv₀_lt.le⟩
          have hWv : U v₀ = a.W v₀ := by simp [U, Drive.realDriver]
          linarith [hmerge, h0_v0]
      have hv0_rdy : (a.reword w v₀).ready := N15_1M.ready_reword_of_path hp (lt_of_lt_of_eq (ENNReal.coe_lt_coe.2 hv₀_lt) hTl)
      have hv0_gt : -2 < (a.reword w v₀).cum .right 0 := by
        by_contra hle; push_neg at hle; exact hv0_rdy.2 ((N15_1.threshold_iff_cum _).2 (Or.inr hle))
      linarith
    obtain ⟨j, hxj_pos, hxj_T, hxj_ltT⟩ := hex
    have hsw : a.toDrive.swallows (w.xR j) T := by
      refine ⟨hTpos.ne', hTl.le, ?_, fun v hv => ?_⟩
      · intro hexp
        obtain ⟨u, hu⟩ := hexp
        have hpos_j : a.toDrive.realDriver 0 < w.xR j := by
          change a.W (0 : ℝ).toNNReal < w.xR j; rw [Real.toNNReal_zero, hp.1]; exact hxj_pos
        have halive := (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc hpos_j).1 ⟨u, hu⟩
        have hg := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg halive
        have hcpos : 0 < InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver (w.xR j) T :=
          halive.cflow_pos hWc ⟨T.coe_nonneg, le_rfl⟩
        have hTj := hR' j _ ⟨bot_le, le_rfl⟩
        unfold InteractingSLE.MartChar.RealFlow.gImg at hg
        have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
        linarith
      · have hpos_j : a.toDrive.realDriver 0 < w.xR j := by
          change a.W (0 : ℝ).toNNReal < w.xR j; rw [Real.toNNReal_zero, hp.1]; exact hxj_pos
        refine (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc hpos_j).2
          (alive_of_forall_driver_lt_rightImg hWc v.coe_nonneg hpos_j fun u hu => ?_)
        have hu_nn : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 hu.2
        have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
        have hv_ne := hxj_ltT u.toNNReal (hu_nn.trans_lt hv)
        have hvj := hR' j _ ⟨bot_le, (hu_nn.trans_lt hv).le⟩
        have hge := InteractingSLE.MartChar.RealFlow.le_rightImg hWc (w.xR j) hu.1
        have hWu' : a.toDrive.realDriver (u.toNNReal : ℝ) = a.W u.toNNReal := by simp [Drive.realDriver, max_eq_left hu.1]
        rw [← hu_coe] at hge ⊢
        exact lt_of_le_of_ne (by linarith) (fun h => hv_ne (by linarith))
    exact ⟨.right, (hs.2.2 .right (w.xR j) (by show 0 < (1 : ℝ) * w.xR j; linarith) T hsw).1⟩

theorem injOn_eta_le_life {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hw : w.ready) (hfr : a.toDrive.frozen w) (hgn : a.generated) (hs : N2_8.SimpleStage a)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life) :
    InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} :=
  injOn_eta_le_life_of_rec hs (exists_newRecord_of_finite_life hw hfr hgn hs hp)

theorem stage_path_simple_of_sle {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hw : w.ready) (hfr : a.toDrive.frozen w) (hgn : a.generated) (hpos : 0 < a.life)
    (hs : N2_8.SimpleStage a)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life) :
    a.path.Simple :=
  stage_path_simple hgn hfr.1 hp.1 hpos hs (exists_newRecord_of_finite_life hw hfr hgn hs hp)

/-- **Finite-life endpoint theorem on side `s`**: for any ready word `w` with
`∀ r ≥ 0, -2 < w.cum s.opp r`, every good simple stage `a` with `a.life ≠ ⊤` ends at a real point
`x₀ ∈ s.ray` (`a.path.finish = realPt x₀`, `NewRecord a s T`, and `w.cum s |x₀| ≤ -2`). -/
theorem finite_life_endpoint_on_side {k : ℝ} {w : Word} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hk : 0 < k) (hw : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r)
    (hfr : a.toDrive.frozen w) (hgn : a.generated)
    (hs : N2_8.SimpleStage a)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    (hfin : a.life ≠ ⊤) :
    let T := a.life.toNNReal
    ∃ x₀ ∈ s.ray, a.path.finish = realPt x₀ ∧ a.η T = (x₀ : ℂ) ∧
      N2_8.NewRecord a s T ∧ w.cum s |x₀| ≤ -2 := by
  have hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := injOn_eta_le_life hw hfr hgn hs hp
  intro T
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hTpos : 0 < T := ENNReal.toNNReal_pos (life_pos_of_path hw hp).ne' hfin
  have hord := (N4_1.terminal_force_order hfr hp hTpos hTl.le).1
  have hW : Continuous a.W := hfr.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  -- Step 1: `(a.reword w T).cum s.opp 0 > -2` (by `right_edge_off`/`left_edge_off` + `surviving_cum` + right-continuity!).
  have hcum_unmarked : ∀ x ∈ s.opp.ray, x ∉ (a.reword w T).marks → -2 < (a.reword w T).cum s.opp |x| := by
    intro x hx hxm
    by_cases hbank : extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T
    · have hzero_cum : (a.reword w T).cum s.opp |x| = 0 := by
        cases hs : s.opp with
        | left =>
          have hx' : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
          have hle : -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T - a.W T ≤ x :=
            le_of_not_gt fun he => N42_1NewBank.left_edge_off hgn hW hp.1 hTpos hTl.le he hbank
          change (∑ j : Fin (a.reword w T).left.length,
            if |(a.reword w T).xL j| ≤ |x| then (a.reword w T).ρL j else 0) = 0
          refine Finset.sum_eq_zero fun j _ => if_neg ?_
          rw [abs_of_nonpos (hord.2.1 j), abs_of_neg hx']
          have hposj := hL (Fin.cast N15_1M.length_left_rw j) ⟨bot_le, le_rfl⟩
          change a.toDrive.left w (Fin.cast N15_1M.length_left_rw j) T =
            -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r)
              (-w.xL (Fin.cast N15_1M.length_left_rw j)) T at hposj
          rw [N15_1M.xL_rw, hposj]
          have hmono : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T ≤
              InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r)
                (-w.xL (Fin.cast N15_1M.length_left_rw j)) T :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
              (neg_nonneg.2 (hw.1.2.1 (Fin.cast N15_1M.length_left_rw j)))
          have hne : (a.reword w T).xL j ≠ x := fun heq => hxm (Or.inr (Or.inl ⟨j, heq⟩))
          rw [N15_1M.xL_rw, hposj] at hne
          intro hc
          exact hne (le_antisymm (by linarith) (by linarith))
        | right =>
          have hx' : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
          have hle : x ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T :=
            le_of_not_gt fun he => N42_1NewBank.right_edge_off hgn hW hp.1 hTpos hTl.le he hbank
          change (∑ j : Fin (a.reword w T).right.length,
            if |(a.reword w T).xR j| ≤ |x| then (a.reword w T).ρR j else 0) = 0
          refine Finset.sum_eq_zero fun j _ => if_neg ?_
          rw [abs_of_nonneg (hord.2.2.2 j), abs_of_pos hx']
          have hposj := hR (Fin.cast N15_1M.length_right_rw j) ⟨bot_le, le_rfl⟩
          change a.toDrive.right w (Fin.cast N15_1M.length_right_rw j) T =
            InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver
              (w.xR (Fin.cast N15_1M.length_right_rw j)) T at hposj
          rw [N15_1M.xR_rw, hposj]
          have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg
            (hw.1.2.2.2 (Fin.cast N15_1M.length_right_rw j))
          have hne : (a.reword w T).xR j ≠ x := fun heq => hxm (Or.inr (Or.inr ⟨j, heq⟩))
          rw [N15_1M.xR_rw, hposj] at hne
          intro hc
          exact hne (le_antisymm (by linarith) (by linarith))
      rw [hzero_cum]; norm_num
    · obtain ⟨y, hy, -, u, hu, hux⟩ := N42_1InverseOrder.inverse_live hgn hW hp.1 hTpos hTl.le hx hbank
      have hym : y ∉ w.marks := fun hm =>
        hxm (by simpa [hux] using N42_1SurvivingMarks.marked_image hw.1 hfr hp hTpos hTl.le hm hu)
      have hsurv := N42_1SurvivingRead.surviving_cum hk hw.1 hfr hp hTpos hTl.le hym hy hu
      rw [hux, Complex.ofReal_re] at hsurv
      rw [hsurv.2.2]; exact hopp |y| (abs_nonneg y)
  have hopp0 : -2 < (a.reword w T).cum s.opp 0 := by
    let S_m : Set ℝ := (a.reword w T).marks
    have hfin_m : S_m.Finite := N4_1.marks_finite _
    let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (0 < ·)
    obtain ⟨r', hr'0, hr'_lt⟩ : ∃ r' : ℝ, 0 < r' ∧ ∀ m ∈ S_m, 0 < |m| → r' < |m| := by
      by_cases hne : S_gt.Nonempty
      · set b := S_gt.min' hne
        have hb : 0 < b := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
        refine ⟨b / 2, half_pos hb, fun m hm hrm => ?_⟩
        have hle : b ≤ |m| := Finset.min'_le S_gt |m|
          (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, one_pos, fun m hm hrm => ?_⟩
        have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
        rw [hne] at this; exact (Finset.notMem_empty _ this).elim
    have hx_ray : s.opp.sign * r' ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'0
    have hx_nm : s.opp.sign * r' ∉ S_m := fun hm => by
      have habs : |s.opp.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]
      have h1 := hr'_lt _ hm (by rw [habs]; exact hr'0)
      rw [habs] at h1
      exact lt_irrefl r' h1
    have hcum_eq : (a.reword w T).cum s.opp r' = (a.reword w T).cum s.opp 0 := by
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_all : ∀ (sd : Side) (j : Fin ((a.reword w T).atSide sd).length),
          (((a.reword w T).atSide sd).get j).1 ∈ S_m := fun sd => by
        cases sd with
        | left => exact fun j => N6_4.mem_marks_left j
        | right => exact fun j => N6_4.mem_marks_right j
      have hmem_m := hmem_all s.opp i
      refine if_congr ⟨fun hle => ?_, fun hle => hle.trans hr'0.le⟩ rfl rfl
      by_contra hgt; push_neg at hgt
      linarith [hr'_lt _ hmem_m hgt]
    rw [← hcum_eq, ← show |s.opp.sign * r'| = r' by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]]
    exact hcum_unmarked _ hx_ray hx_nm
  -- Step 2: By `N42_1NaturalEnd.not_ready_terminal`, `(a.reword w T).cum s 0 ≤ -2`, so some force point on side `s` collides!
  have hs0_le : (a.reword w T).cum s 0 ≤ -2 := by
    have hnr := N42_1NaturalEnd.not_ready_terminal hfr hp hTpos hTl
    by_contra hgt; push_neg at hgt
    apply hnr
    refine N61_1.ready_of hord fun d => ?_
    by_cases hds : d = s
    · rw [hds]; exact hgt
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hopp0
  have hD : Continuous (InteractingSLE.Ito.rpath a.W) := hW.comp continuous_real_toNNReal
  have hD0 : InteractingSLE.Ito.rpath a.W 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hp.1
  have hDw : ∀ u : ℝ≥0, u < T → InteractingSLE.Ito.rpath a.W u = a.W u := fun u _ => InteractingSLE.Ito.rpath_coe _ u
  have htip_cone : (a.η T).im = 0 ∧ 0 ≤ s.sign * (a.η T).re := by
    cases s with
    | right =>
      have hex : ∃ j : Fin w.right.length, a.toDrive.right w j T = a.W T := by
        by_contra hno; push_neg at hno
        rw [N4_6TipClass.cum_right_open, Finset.sum_eq_zero fun j _ => if_neg (hno j)] at hs0_le
        norm_num at hs0_le
      obtain ⟨j, hj⟩ := hex
      have hcoll : InteractingSLE.MartChar.RealFlow.rightImg (InteractingSLE.Ito.rpath a.W) (w.xR j) T =
          InteractingSLE.Ito.rpath a.W T := by
        have hv := hR j ⟨bot_le, le_rfl⟩
        rw [InteractingSLE.Ito.rpath_coe, ← hj]; exact hv.symm
      obtain ⟨hB, htip⟩ := InteractingSLE.Restart.FlowStopIdentLL.terminal_boundary_data hgn.1 hTpos hTl.le hD hD0 hDw
      have hr := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hD hD0 T.coe_nonneg hB htip hcoll
      exact ⟨hr.1, by simp only [Side.sign, one_mul]; linarith [hw.1.2.2.2 j, hr.2]⟩
    | left =>
      have hex : ∃ i : Fin w.left.length, a.toDrive.left w i T = a.W T := by
        by_contra hno; push_neg at hno
        rw [N4_6TipClass.cum_left_open, Finset.sum_eq_zero fun i _ => if_neg (hno i)] at hs0_le
        norm_num at hs0_le
      obtain ⟨i, hi⟩ := hex
      have hDn : Continuous (fun u => -InteractingSLE.Ito.rpath a.W u) := hD.neg
      have hDn0 : (fun u => -InteractingSLE.Ito.rpath a.W u) 0 = 0 := by show -InteractingSLE.Ito.rpath a.W 0 = 0; rw [hD0, neg_zero]
      have hcoll : InteractingSLE.MartChar.RealFlow.rightImg (fun u => -InteractingSLE.Ito.rpath a.W u) (-w.xL i) T =
          -InteractingSLE.Ito.rpath a.W T := by
        have hv := hL i ⟨bot_le, le_rfl⟩
        rw [InteractingSLE.Ito.rpath_coe]; linarith
      obtain ⟨hB, htip⟩ := InteractingSLE.Restart.FlowStopIdentLL.terminal_boundary_data
        (InteractingSLE.LP.isGeneratingTrace_reflect hgn.1) hTpos hTl.le hDn hDn0
        (fun u hu => congrArg Neg.neg (hDw u hu))
      have hr := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hDn hDn0 T.coe_nonneg hB htip hcoll
      have him : (a.η T).im = 0 := by simpa [InteractingSLE.LP.reflectC] using hr.1
      have hre : -w.xL i ≤ -(a.η T).re := by simpa [InteractingSLE.LP.reflectC] using hr.2
      exact ⟨him, by simp only [Side.sign]; linarith [hw.1.2.1 i]⟩
  have hne0 : (a.η T).re ≠ 0 := fun h0 => by
    have hη0 : a.η T = a.η 0 := by rw [hgn.1.1]; exact Complex.ext h0 htip_cone.1
    exact hTpos.ne' (hinj hTl.le (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by simp) hη0)
  have hx_ray : (a.η T).re ∈ s.ray :=
    lt_of_le_of_ne htip_cone.2 fun h0 => hne0 (by cases s <;> simp [Side.sign] at h0 <;> linarith)
  have hη_eq : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by simp [htip_cone.1])
  have hrec : N2_8.NewRecord a s T := by
    cases s with
    | right =>
      exact N2_8.record_right hgn.1 hW hp.1 hinj hTpos hTl.le (by simpa [Side.ray, Side.sign] using hx_ray) hη_eq
    | left =>
      exact N2_8.record_left hgn.1 hW hp.1 hinj hTpos hTl.le
        (X := -(a.η T).re) (by have : 0 < (-1 : ℝ) * (a.η T).re := hx_ray; linarith) (by simpa using hη_eq)
  have hfin_eq : a.path.finish = realPt (a.η T).re := by
    have hgood := PathMeasurable.good_of_generated hgn
    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
    unfold Stage.fromTime Stage.endPoint
    simp only [Set.Icc.coe_one, lt_irrefl, if_false, if_neg hfin]
    try exact congrArg pt hη_eq
  refine ⟨(a.η T).re, hx_ray, hfin_eq, hη_eq, hrec, ?_⟩
  rw [← reword_cum_at_newRecord hw.1 hfr hgn hp hTpos hTl.le hrec]
  exact hs0_le

/-- **Universal `Ioo 0 1` real-visit regularity**: on ANY ready word `w` (`ordinary k`) and EITHER
side `sd`, for `coupled k w`-a.e. `(a, h)` and EVERY `t ∈ Ioo 0 1` with `a.path.run t = realPt z`
(`z ∈ sd.ray`), BOTH `-2 < w.cum sd |z|` (deterministically by `trace_ne_of_bad`!) AND
`z ∉ w.marks` (by `ae_avoid_side_marks_chord` since `crit k ≤ -2 < w.cum sd |z|`)! -/
theorem ae_trace_ne_bad_and_marks {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side) :
    ∀ᵐ p : Stage × HField ∂coupled k w,
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, p.1.path.run t = realPt z →
        -2 < w.cum sd |z| ∧ z ∉ w.marks := by
  have hcpl : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk.1 hw.1).exists
  obtain ⟨e, X, hg, F, B, hP', hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
  have hmk_chord := ae_avoid_side_marks_chord hk hw sd
  have hfst_cpl : (coupled k w).map (fun p : Stage × HField => p.1.path) = chordal k w := by
    have h1 : (paired k w).map Prod.fst = chordal k w := N4_5ZT.paired_fst hk.1 hw.1
    rw [← h1]; unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (N4_5K.aem_pair hk.1 hw.1)]
    rfl
  have hmk_cpl : ∀ᵐ p : Stage × HField ∂coupled k w,
      ∀ x ∈ w.marks, x ∈ sd.ray → crit k < w.cum sd |x| → x ∉ p.1.path.realTrace :=
    ae_of_ae_map (measurable_fst.comp_aemeasurable (N4_5K.aem_pair hk.1 hw.1)) (hfst_cpl.symm ▸ hmk_chord)
  -- Transfer `IsIntegratedSLEPath` + `generated` from `e.law` via Borel `N2_8` / `hreg`:
  have hbad_e : ∀ᵐ ω ∂e.law, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, (X ω).path.run t = realPt z →
      -2 < w.cum sd |z| := by
    filter_upwards [hreg, hC.1.2.2.2.2] with ω hr hp t ht z hz hrun
    obtain ⟨τ, hτ0, hτL, hτr, -⟩ := run_Ioo_eq_eta_alive hr.2.1 hr.1.1 hp.1 (life_pos_of_path hw hp) ht
    have hηz : (X ω).η τ = (z : ℂ) := OnePoint.coe_injective (hτr.symm.trans hrun)
    by_contra hle; push_neg at hle
    have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
    have hbad : InteractingSLE.Theorem14.SB.Vq.IsBadPoint w.xL w.xR w.ρL w.ρR (z : ℂ) := by
      refine ⟨Complex.ofReal_im z, ?_⟩
      cases sd with
      | right =>
        have hz_pos : 0 < z := by simpa [Side.ray, Side.sign] using hz
        rw [Complex.ofReal_re]
        refine Or.inl ⟨hz_pos.le, ?_⟩
        unfold InteractingSLE.Theorem14.SB.Vq.wR
        rw [Finset.sum_filter]
        have h : ∀ j : Fin w.right.length, |w.right[(j:ℕ)].1| = w.right[(j:ℕ)].1 := fun j =>
          abs_of_nonneg (hw.1.2.2.2 j)
        simp [Word.cum, Word.atSide, Side.select, Word.xR, Word.ρR, abs_of_pos hz_pos, h] at hle ⊢
        exact hle
      | left =>
        have hz_neg : z < 0 := by simpa [Side.ray, Side.sign] using hz
        rw [Complex.ofReal_re]
        refine Or.inr ⟨hz_neg.le, ?_⟩
        unfold InteractingSLE.Theorem14.SB.Vq.wL
        rw [Finset.sum_filter]
        have h : ∀ i : Fin w.left.length, |w.left[(i:ℕ)].1| = -w.left[(i:ℕ)].1 := fun i =>
          abs_of_nonpos (hw.1.2.1 i)
        simp [Word.cum, Word.atSide, Side.select, Word.xL, Word.ρL, abs_of_neg hz_neg, h] at hle ⊢
        exact hle
    exact InteractingSLE.Theorem14.SB.Vr.trace_ne_of_bad hp hr.2.1.1 hτL hbad hz0 hηz
  -- Push the Borel set `{c : Curve | ∀ z ∈ sd.ray, w.cum sd |z| ≤ -2 → realPt z ∉ c.openTrace}`!
  -- Even simpler: `{z ∈ sd.ray | w.cum sd |z| ≤ -2}` is a finite union of intervals `(a, b]` / `[a, b]`!
  -- Wait: for any `z` with `realPt z = c.run t` (`t ∈ Ioo 0 1`), just note `z` lies in the countable union
  -- of closed bad intervals `I_j` (between consecutive marks of `w` where `w.cum sd ≤ -2`)!
  have hbad_cpl : ∀ᵐ p : Stage × HField ∂coupled k w,
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, p.1.path.run t = realPt z → -2 < w.cum sd |z| := by
    -- Build the exact closed bad set `BadSet := {z ∈ sd.ray | w.cum sd |z| ≤ -2}` as a countable union of compact subsets!
    -- For every rational `(a, b)` with `Icc a b ⊆ sd.ray` and `∀ z ∈ Icc a b, w.cum sd |z| ≤ -2`,
    -- `{c : Curve | ∀ n : ℕ, Disjoint (c.run '' Icc (1/(n+2)) (1 - 1/(n+2))) (realPt '' Icc a b)}` is Borel!
    have hK_m : ∀ (a b : ℝ), MeasurableSet {c : Curve | ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∉ realPt '' Icc a b} := fun a b => by
      have he : {c : Curve | ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∉ realPt '' Icc a b} =
          ⋂ n : ℕ, {c : Curve | Disjoint ((c.part (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))).trace) (realPt '' Icc a b)} := by
        ext c; simp only [mem_setOf_eq, mem_iInter, Set.disjoint_left]
        constructor
        · intro h n x hx1 hx2
          have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
          have h2 : 1 / ((n : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
            have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos this
            linarith
          have h3 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
          rw [N15_1.trace_part c h1 h2 h3] at hx1
          obtain ⟨t, ht, rfl⟩ := hx1
          exact h t ⟨lt_of_lt_of_le (by positivity) ht.1, lt_of_le_of_lt ht.2 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])⟩ hx2
        · intro h t ht hmem
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
          have hlt1 : 1 / ((n : ℝ) + 2) < t := lt_of_lt_of_le
            (one_div_lt_one_div_of_lt (by positivity) (by linarith)) (hn.le.trans (min_le_left _ _))
          have hlt2 : t < 1 - 1 / ((n : ℝ) + 2) := by
            have : 1 / ((n : ℝ) + 2) < 1 - t := lt_of_lt_of_le
              (one_div_lt_one_div_of_lt (by positivity) (by linarith)) (hn.le.trans (min_le_right _ _))
            linarith
          have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
          have h2 : 1 / ((n : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
          have h3 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
          exact h n (by rw [N15_1.trace_part c h1 h2 h3]; exact ⟨t, ⟨hlt1.le, hlt2.le⟩, rfl⟩) hmem
      rw [he]
      refine MeasurableSet.iInter fun n => ?_
      have hK_cl : IsClosed (realPt '' Icc a b) :=
        (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
      have hpart_m : Measurable (fun c : Curve => c.part (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))) := by
        have : (fun c : Curve => c.part (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))) =
            fun c => Curve.ofRaw (CurveMeas.partOf c.rep (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))) :=
          funext fun c => CurveMeas.part_eq_partOf _ _ _
        rw [this]
        exact CurveBorel.continuous_ofRaw.measurable.comp
          (CurveMeas.continuous_partOf.measurable.comp
            (CurveRepMeasurable.measurable_rep.prodMk
              (measurable_const (a := (1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2))))))
      have hdisj_op : IsOpen {d : Curve | Disjoint d.trace (realPt '' Icc a b)} := by
        have : {d : Curve | Disjoint d.trace (realPt '' Icc a b)} = {d : Curve | d.trace ⊆ (realPt '' Icc a b)ᶜ} := by
          ext d; exact Set.subset_compl_iff_disjoint_right.symm
        rw [this]; exact isOpen_traceIn hK_cl.isOpen_compl
      exact hpart_m hdisj_op.measurableSet
    -- Cover `{z ∈ sd.ray | w.cum sd |z| ≤ -2}` by countably many compact intervals `Icc a b` (rational intervals + finite marks)!
    have hq_bad : ∀ ab : ℚ × ℚ, ∀ᵐ p : Stage × HField ∂coupled k w,
        (Icc (ab.1 : ℝ) ab.2 ⊆ sd.ray ∧ ∀ z ∈ Icc (ab.1 : ℝ) ab.2, w.cum sd |z| ≤ -2) →
          ∀ t ∈ Ioo (0 : ℝ) 1, p.1.path.run t ∉ realPt '' Icc (ab.1 : ℝ) ab.2 := fun ab => by
      by_cases h : Icc (ab.1 : ℝ) ab.2 ⊆ sd.ray ∧ ∀ z ∈ Icc (ab.1 : ℝ) ab.2, w.cum sd |z| ≤ -2
      · rw [hlaw]
        have hS_m : MeasurableSet {p : Stage × HField | ∀ t ∈ Ioo (0 : ℝ) 1,
            (Curve.ofRaw (PathMeasurable.raw p.1)).run t ∉ realPt '' Icc (ab.1 : ℝ) ab.2} :=
          (PathMeasurable.measurable_path'.comp measurable_fst) (hK_m ab.1 ab.2)
        have hae1 : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)),
            ∀ t ∈ Ioo (0 : ℝ) 1, (Curve.ofRaw (PathMeasurable.raw p.1)).run t ∉ realPt '' Icc (ab.1 : ℝ) ab.2 := by
          refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable hS_m).2 ?_
          filter_upwards [hbad_e, hreg] with ω hω hr t ht ⟨z, hz, hz_eq⟩
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hr.2.1)] at hz_eq
          exact not_le.2 (hω t ht z (h.1 hz) hz_eq.symm) (h.2 z hz)
        have hgen_cpl : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)), p.1.generated := by
          have h0 := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
          rw [hlaw] at h0
          exact h0.mono fun _ h => N4_6Gen.generated_of_mem h
        filter_upwards [hae1, hgen_cpl] with p hp hgp _ t ht
        rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgp)]
        exact hp t ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hfin_m : (w.marks ∩ sd.ray).Finite := (N4_1.marks_finite w).inter_of_left _
    haveI : Countable ↥(w.marks ∩ sd.ray) := hfin_m.countable.to_subtype
    have hpt_bad : ∀ x : ↥(w.marks ∩ sd.ray), ∀ᵐ p : Stage × HField ∂coupled k w,
        w.cum sd |x.1| ≤ -2 → ∀ t ∈ Ioo (0 : ℝ) 1, p.1.path.run t ≠ realPt x.1 := fun x => by
      by_cases h : w.cum sd |x.1| ≤ -2
      · rw [hlaw]
        have hS_m : MeasurableSet {p : Stage × HField | ∀ t ∈ Ioo (0 : ℝ) 1,
            (Curve.ofRaw (PathMeasurable.raw p.1)).run t ∉ realPt '' Icc x.1 x.1} :=
          (PathMeasurable.measurable_path'.comp measurable_fst) (hK_m x.1 x.1)
        have hae1 : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)),
            ∀ t ∈ Ioo (0 : ℝ) 1, (Curve.ofRaw (PathMeasurable.raw p.1)).run t ∉ realPt '' Icc x.1 x.1 := by
          refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable hS_m).2 ?_
          filter_upwards [hbad_e, hreg] with ω hω hr t ht ⟨z, hz, hz_eq⟩
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hr.2.1)] at hz_eq
          have hzx : z = x.1 := le_antisymm hz.2 hz.1
          rw [hzx] at hz_eq
          exact not_le.2 (hω t ht x.1 x.2.2 hz_eq.symm) h
        have hgen_cpl : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)), p.1.generated := by
          have h0 := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
          rw [hlaw] at h0
          exact h0.mono fun _ h => N4_6Gen.generated_of_mem h
        filter_upwards [hae1, hgen_cpl] with p hp hgp _ t ht hrun
        exact hp t ht ⟨x.1, ⟨le_rfl, le_rfl⟩, (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgp) ▸ hrun).symm⟩
      · exact Eventually.of_forall fun _ h' => absurd h' h
    filter_upwards [ae_all_iff.2 hq_bad, ae_all_iff.2 hpt_bad] with p hq hp t ht z hz hrun
    by_contra hle; push_neg at hle
    by_cases hzm : z ∈ w.marks
    · exact hp ⟨z, hzm, hz⟩ hle t ht hrun
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((N14_1.eventually_cum_abs hw.1 sd hz hzm).and ((N14_1.isOpen_ray sd).mem_nhds hz))
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z - ε < z by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z < z + ε by linarith)
      have hsub : ∀ y ∈ Icc (a : ℝ) b, dist y z < ε := fun y hy => by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      exact hq (a, b) ⟨fun y hy => (hball (hsub y hy)).2, fun y hy => by rw [(hball (hsub y hy)).1]; exact hle⟩
        t ht ⟨z, ⟨ha2.le, hb1.le⟩, hrun.symm⟩
  filter_upwards [hbad_cpl, hmk_cpl] with p hb hm t ht z hz hrun
  have hgt := hb t ht z hz hrun
  refine ⟨hgt, fun hzm => ?_⟩
  have hcr : crit k < w.cum sd |z| := by unfold crit; linarith [hk.2]
  exact hm z hzm hz hcr ⟨t, Ioo_subset_Icc_self ht, hrun⟩

end IGBlueprint.Lib.N7_4
