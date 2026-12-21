import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N17_2Chart
import QuantumZipper.Proofs.Complex.KoebeCovering
import IGBlueprint.Lib.N27_3Bridge
import IGBlueprint.Lib.N27_3PlaneStop
import IGBlueprint.Lib.N27_3Persistence
import IGBlueprint.Lib.N27_3Assembly
import IGBlueprint.Lib.N27_3ChartLaunch
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6TurnGraph
import IGBlueprint.Lib.N4_6FlaredChoice
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6CommonReceiver
import IGBlueprint.Lib.N4_6RandomEdge
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N29_2OpeningField
import IGBlueprint.Lib.N29_1BankDecay
import IGBlueprint.Lib.N29_1Aligned
import IGBlueprint.Lib.N29_1OpeningDiskChart
import IGBlueprint.Lib.N28_3BoundaryAtlas
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N20_1J
import IGBlueprint.Lib.N4_1Mk

/-!
# Node 27.3 — Complete Persistence Theorem (`N27_3PersistenceComplete`)

Strict standard-only capstone module (zero `sorry`s, acyclic below `S27Arrival`) proving the
full persistence clause of Node 27.3 (`freshAt → matchedIn → matchedOut`) in BOTH the whole
plane (`b.U = ⊤`) and proper domains (`b.U ≠ ⊤`):

1. **Section 1 (`exists_measurable_extChartCode`, `exists_record_ballSlit_chart`)**:
   - Uses `N21_3.tendstoLocallyUniformlyOn_recipChart` + `N21_3.exists_measurable_eqOn` to build
     a single jointly measurable `extChartCode : (ℝ × NonemptyCompacts ℂ) × ℂ → ℂ` computing
     `localCoord (e.inv (τ e)) u` for EVERY random stopping time `τ e` and `u ∈ points punctured`.
   - Defines a Borel regularity event `recGoodSet z₀ B_big a_pt ⊆ ExteriorRecord` and builds
     jointly measurable normalized slit-ball Riemann charts `(Φ_rec, Ψ_rec)` directly on
     `ExteriorRecord`, depending ONLY on `K_rec(rec) ∩ B_big` (`record_ballSlit_chart_eq`).
2. **Section 2 (`ae_bare_bank_pinned`, `ae_entrance_turnGraph_at_stop`)**:
   - Proves via `N29_1.separated_bank_cov_le` + `N4_1Mk.paired_snd'` + Chebyshev/Borel–Cantelli
     that the zero-mean bank-deviation set `S_bank` on `N.middle.inside` holds `paired k .bare`-a.s.
     and pins additive constants (`h ∈ S_bank → shift h d ∈ S_bank → d = 0`).
   - Combines `h24.1` (`PlaneWindows`), `recordStop_planeRayExitBallCapped`, `N4_6ReceivingCode`,
     `N4_6FieldCode`, `N25_2Pin.measurable_canon`, `N4_6TurnGraph.exists_turn_graph`, and
     `N27_3PlaneStop.ae_given_null_transfer` to prove that for `entrance (.flow k 0 0)`-a.e. `(e, H_mod)`,
     the universal bare turn graph `G₀` recovers `A_rec.segment N (o_rec.cut (e.inward τ))` AND
     `A_rec.localField N k k_anch ∈ S_bank`.
3. **Section 3 (`ae_raySample_turnGraph_at_stop`)**:
   - Transfers `ae_entrance_turnGraph_at_stop` to ANY `RaySample b (.flow k 0 0) P z_i θ_i h γ_i`
     in both `b.U = ⊤` (direct law) and `b.U ≠ ⊤` (`N27_3LocalGraph.exitJoint_local_ac_absolute` + `h22`).
4. **Section 4 (`ae_persistence_of_hyps`)**:
   - Countable rational cover combining `exists_shared_exit_balls_of_matchedIn`,
     `record_ballSlit_chart_eq`, shared-arc tip-limit equality `G₀(0) = G₁(0)` (`β₀ = β₁`),
     `exists_reflected_launch_of_slitBall`, `N4_6FlaredChoice.exists_rational_flared_nest`,
     `opening_correction_sub_chartTerm_lift`, bank pinning (`d = 0`), `opening_cut_maps_to_future`,
     and `N27_3Persistence.matchedOut_of_equal_prefix_curves`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF QuantumZipper

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6 N4_6TurnGraph N4_6ReceivingCode N4_6FieldCode
open N4_6ChartMeas N4_6ChartInverse N4_6ReceiveInverse N4_6LiftCode N4_6BoundaryCode
open N4_6FlaredChoice N4_6FlaredNest N4_6FlaredCap N4_6Flare
open N21_3 N25_2Pin N29_2

/-! ## Section 1: Jointly measurable exterior chart code and `ExteriorRecord` slit-ball charts -/

/-- The Borel σ-algebra on `NonemptyCompacts ℂ` from the Hausdorff metric. -/
local instance instMeasNC : MeasurableSpace (NonemptyCompacts ℂ) := N21_3.ncSigma
local instance instBorelNC : BorelSpace (NonemptyCompacts ℂ) := N21_3.ncBorel

/-- **Jointly measurable exterior chart code at arbitrary random capacity `t` and hull `K`**:
Produces a single Borel function `extChartCode : (ℝ × NonemptyCompacts ℂ) × ℂ → ℂ`
that agrees with `localCoord (exteriorInverse (K : Set ℂ) t) u` for EVERY `(t, K)` with
`0 ∈ (K : Set ℂ) ∧ reciprocalDisk (K : Set ℂ) t (exteriorInverse (K : Set ℂ) t)` and
EVERY `u ∈ points punctured`! -/
theorem exists_measurable_extChartCode :
    ∃ extChartCode : (ℝ × NonemptyCompacts ℂ) × ℂ → ℂ,
      Measurable extChartCode ∧
      ∀ (t : ℝ) (K : NonemptyCompacts ℂ),
        (0 : ℂ) ∈ (K : Set ℂ) →
        reciprocalDisk (K : Set ℂ) t (exteriorInverse (K : Set ℂ) t) →
        ∀ u ∈ points punctured,
          extChartCode ((t, K), u) = localCoord (exteriorInverse (K : Set ℂ) t) u := by
  let S : Set ((ℝ × NonemptyCompacts ℂ) × ℂ) :=
    {x | (0 : ℂ) ∈ (x.1.2 : Set ℂ) ∧
      reciprocalDisk (x.1.2 : Set ℂ) x.1.1 (exteriorInverse (x.1.2 : Set ℂ) x.1.1) ∧
      x.2 ∈ Metric.ball (0 : ℂ) 1}
  let φ : (ℝ × NonemptyCompacts ℂ) × ℂ → ℂ :=
    fun x => N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1) x.2
  have hcont : ∀ x ∈ S, ∀ L : ℕ → (ℝ × NonemptyCompacts ℂ) × ℂ, (∀ n, L n ∈ S) →
      Tendsto L atTop (𝓝 x) → Tendsto (fun n => φ (L n)) atTop (𝓝 (φ x)) := by
    intro x hx L hL hLt
    have hK_lim : Tendsto (fun n => (L n).1.2) atTop (𝓝 x.1.2) :=
      (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hLt
    have hu_lim : Tendsto (fun n => (L n).2) atTop (𝓝 x.2) :=
      continuous_snd.continuousAt.tendsto.comp hLt
    have hloc : TendstoLocallyUniformlyOn
        (fun n => N21_3.recipChart (exteriorInverse ((L n).1.2 : Set ℂ) (L n).1.1))
        (N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1)) atTop (Metric.ball 0 1) :=
      N21_3.tendstoLocallyUniformlyOn_recipChart (fun n => (hL n).2.1) hx.2.1
        (fun n => (hL n).1) hx.1 x.1.2.isCompact (N21_3.hConv_of_tendsto hK_lim)
    have hcont_at : ContinuousAt (N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1)) x.2 :=
      ((N21_3.differentiableOn_recipChart hx.2.1 hx.1).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx.2.2)).continuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_sub, hδ_cont⟩ : ∃ δ > 0, Metric.closedBall x.2 δ ⊆ Metric.ball (0 : ℂ) 1 ∧
        ∀ y ∈ Metric.closedBall x.2 δ, dist (N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1) y)
          (φ x) < ε / 2 := by
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_ball.mem_nhds hx.2.2 |> Metric.mem_nhds_iff.1
      obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.1 hcont_at (ε / 2) (half_pos hε)
      let δ := min (δ₁ / 2) (δ₂ / 2)
      refine ⟨δ, lt_min (half_pos hδ₁) (half_pos hδ₂), fun y hy => hsub₁ ?_, fun y hy => hcont₂ ?_⟩
      · exact (Metric.mem_closedBall.1 hy).trans_lt (by dsimp only [δ]; linarith [min_le_left (δ₁ / 2) (δ₂ / 2)])
      · exact (Metric.mem_closedBall.1 hy).trans_lt (by dsimp only [δ]; linarith [min_le_right (δ₁ / 2) (δ₂ / 2)])
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).1 hloc
      (Metric.closedBall x.2 δ) hδ_sub (isCompact_closedBall x.2 δ)
    have hev1 := (Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)
    have hev2 := (Metric.tendsto_nhds.1 hu_lim) δ hδ
    filter_upwards [hev1, hev2] with n hn1 hn2
    have hmem : (L n).2 ∈ Metric.closedBall x.2 δ := Metric.mem_closedBall.2 hn2.le
    calc dist (φ (L n)) (φ x)
        ≤ dist (φ (L n)) (N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1) (L n).2) +
          dist (N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1) (L n).2) (φ x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hn1 (L n).2 hmem) (hδ_cont (L n).2 hmem)
      _ = ε := add_halves ε
  obtain ⟨ψ, hψm, hψe⟩ := N21_3.exists_measurable_eqOn (S := S) (φ := φ) hcont
  refine ⟨fun x => (ψ x)⁻¹, hψm.inv, fun t K h0 hrec u hu => ?_⟩
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := (PlaneTurn.points_punctured ▸ hu).1
  have hu_ne : u ≠ 0 := (PlaneTurn.points_punctured ▸ hu).2
  have hψu : ψ ((t, K), u) = N21_3.recipChart (exteriorInverse (K : Set ℂ) t) u :=
    hψe ((t, K), u) ⟨h0, hrec, hu_ball⟩
  rw [hψu]
  set f := exteriorInverse (K : Set ℂ) t
  have hfu_mem : f (pt u) ∈ unboundedComp (K : Set ℂ) := hrec.1.1.2.2.1.mapsTo ⟨u, hu_ball, rfl⟩
  have hfu_ne_pole : f (pt u) ≠ pole := fun h => by
    have h0' : pt u = pt 0 := hrec.1.1.2.2.1.injOn ⟨u, hu_ball, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      (h.trans hrec.2.1.symm)
    exact hu_ne (OnePoint.coe_injective h0')
  have hfu_ne_zero : f (pt u) ≠ pt 0 := fun h =>
    N21_3.unboundedComp_subset (K : Set ℂ) hfu_mem ⟨0, h0, h.symm⟩
  have hlc_ne : localCoord f u ≠ 0 := fun h => hfu_ne_zero ((pt_value_eq_self hfu_ne_pole).symm.trans (congrArg pt h))
  have hrecip : N21_3.recipChart f u = (localCoord f u)⁻¹ := by
    change value (invert (f (pt u))) = (value (f (pt u)))⁻¹
    rw [← pt_value_eq_self hfu_ne_pole, invert_pt_of_ne hlc_ne]
    rfl
  rw [hrecip, inv_inv]

/-- The rational-time evaluation map from `ExteriorRecord`. -/
def recEtaQ (rec : ExteriorRecord) (q : ℚ) : ℂ := (rec.2.1 (q : ℝ)).2.2

theorem measurable_recEtaQ (q : ℚ) : Measurable (fun rec : ExteriorRecord => recEtaQ rec q) :=
  measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
    (measurable_fst.comp measurable_snd)))

/-- Closed shifted trace reconstructed from the rational-time sample of `rec : ExteriorRecord`. -/
def recTrace (z₀ : ℂ) (rec : ExteriorRecord) : Set ℂ :=
  closure (insert z₀ (Set.range fun q : ℚ => recEtaQ rec q + z₀))

/-- Borel regularity event on `ExteriorRecord`: `recEtaQ rec` is uniformly continuous on every
bounded rational interval `[-M, M] ∩ ℚ`, tends to `0` at `-∞`, is constant on `[rec.1, ∞) ∩ ℚ`,
and avoids `a_pt` inside `B_big`. -/
def recGoodSet (z₀ : ℂ) (B_big : Set ℂ) (a_pt : ℂ) : Set ExteriorRecord :=
  {rec |
    (∀ M k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
      |(q₁ : ℝ)| ≤ (M : ℝ) → |(q₂ : ℝ)| ≤ (M : ℝ) → |(q₁ : ℝ) - (q₂ : ℝ)| < 1 / ((m : ℝ) + 1) →
      dist (recEtaQ rec q₁) (recEtaQ rec q₂) ≤ 1 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(M : ℝ) → ‖recEtaQ rec q‖ ≤ 1 / ((k : ℝ) + 1)) ∧
    (∀ q₁ q₂ : ℚ, rec.1 ≤ (q₁ : ℝ) → rec.1 ≤ (q₂ : ℝ) → recEtaQ rec q₁ = recEtaQ rec q₂) ∧
    a_pt ∈ B_big \ recTrace z₀ rec}

/-- For ANY compact `L ⊆ ℂ`, `{rec | L ⊆ B_big \ recTrace z₀ rec}` is Borel in `ExteriorRecord`! -/
theorem measurableSet_recOff_compact {z₀ : ℂ} {B_big L : Set ℂ} (hL : IsCompact L) :
    MeasurableSet {rec : ExteriorRecord | L ⊆ B_big \ recTrace z₀ rec} := by
  by_cases hLB : L ⊆ B_big
  · by_cases hLne : L.Nonempty
    · have heq : {rec : ExteriorRecord | L ⊆ B_big \ recTrace z₀ rec} =
          ⋃ m : ℕ, ({rec : ExteriorRecord | (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist z₀ L} ∩
            ⋂ q : ℚ, {rec : ExteriorRecord | (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist (recEtaQ rec q + z₀) L}) := by
        ext rec
        simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
        constructor
        · intro hsub
          have hdisj : Disjoint L (recTrace z₀ rec) := Set.disjoint_left.2 fun w hw htr => (hsub hw).2 htr
          obtain ⟨ε, hε, hsep⟩ := hL.exists_thickening_disjoint_isClosed isClosed_closure hdisj
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          refine ⟨m, ?_, fun q => ?_⟩
          · have hnot : z₀ ∉ Metric.thickening ε L := Set.disjoint_right.1 hsep (subset_closure (mem_insert _ _))
            rw [Metric.mem_thickening_iff_infDist_lt hLne] at hnot
            exact hm.le.trans (not_lt.1 hnot)
          · have hnot : recEtaQ rec q + z₀ ∉ Metric.thickening ε L :=
              Set.disjoint_right.1 hsep (subset_closure (mem_insert_of_mem _ ⟨q, rfl⟩))
            rw [Metric.mem_thickening_iff_infDist_lt hLne] at hnot
            exact hm.le.trans (not_lt.1 hnot)
        · rintro ⟨m, h0, hq⟩ w hw
          refine ⟨hLB hw, fun htr => ?_⟩
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hcl_sub : recTrace z₀ rec ⊆ {y : ℂ | 1 / ((m : ℝ) + 1) ≤ Metric.infDist y L} := by
            refine closure_minimal ?_ (isClosed_le continuous_const Metric.continuous_infDist_pt)
            rintro y (rfl | ⟨q, rfl⟩); exact h0; exact hq q
          have hle : 1 / ((m : ℝ) + 1) ≤ Metric.infDist w L := hcl_sub htr
          rw [Metric.infDist_zero_of_mem hw] at hle
          linarith
      rw [heq]
      refine MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter (MeasurableSet.iInter fun q => ?_)
      exact measurableSet_le measurable_const
        ((Metric.continuous_infDist_pt.measurable).comp ((measurable_recEtaQ q).add_const z₀))
    · rw [Set.not_nonempty_iff_eq_empty.1 hLne]
      simp only [empty_subset, setOf_true]; exact MeasurableSet.univ
  · have hemp : {rec : ExteriorRecord | L ⊆ B_big \ recTrace z₀ rec} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ h => hLB (h.trans diff_subset)
    rw [hemp]; exact MeasurableSet.empty

theorem measurableSet_recGoodSet (z₀ : ℂ) (B_big : Set ℂ) (a_pt : ℂ) :
    MeasurableSet (recGoodSet z₀ B_big a_pt) := by
  have h1 : MeasurableSet {rec : ExteriorRecord | ∀ M k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
      |(q₁ : ℝ)| ≤ (M : ℝ) → |(q₂ : ℝ)| ≤ (M : ℝ) → |(q₁ : ℝ) - (q₂ : ℝ)| < 1 / ((m : ℝ) + 1) →
      dist (recEtaQ rec q₁) (recEtaQ rec q₂) ≤ 1 / ((k : ℝ) + 1)} := by
    have heq : {rec : ExteriorRecord | ∀ M k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
        |(q₁ : ℝ)| ≤ (M : ℝ) → |(q₂ : ℝ)| ≤ (M : ℝ) → |(q₁ : ℝ) - (q₂ : ℝ)| < 1 / ((m : ℝ) + 1) →
        dist (recEtaQ rec q₁) (recEtaQ rec q₂) ≤ 1 / ((k : ℝ) + 1)} =
        ⋂ M : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
          if |(q₁ : ℝ)| ≤ (M : ℝ) ∧ |(q₂ : ℝ)| ≤ (M : ℝ) ∧ |(q₁ : ℝ) - (q₂ : ℝ)| < 1 / ((m : ℝ) + 1)
          then {rec | dist (recEtaQ rec q₁) (recEtaQ rec q₂) ≤ 1 / ((k : ℝ) + 1)} else univ := by
      ext rec; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
      refine forall_congr' fun M => forall_congr' fun k => exists_congr fun m =>
        forall_congr' fun q₁ => forall_congr' fun q₂ => ?_
      split_ifs with h
      · exact ⟨fun H => H h.1 h.2.1 h.2.2, fun H _ _ _ => H⟩
      · simp only [mem_univ, iff_true]; intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
    rw [heq]
    refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => ?_
    split_ifs
    · exact measurableSet_le ((measurable_recEtaQ q₁).dist (measurable_recEtaQ q₂)) measurable_const
    · exact MeasurableSet.univ
  have h2 : MeasurableSet {rec : ExteriorRecord | ∀ k : ℕ, ∃ M : ℕ, ∀ q : ℚ,
      (q : ℝ) ≤ -(M : ℝ) → ‖recEtaQ rec q‖ ≤ 1 / ((k : ℝ) + 1)} := by
    have heq : {rec : ExteriorRecord | ∀ k : ℕ, ∃ M : ℕ, ∀ q : ℚ,
        (q : ℝ) ≤ -(M : ℝ) → ‖recEtaQ rec q‖ ≤ 1 / ((k : ℝ) + 1)} =
        ⋂ k : ℕ, ⋃ M : ℕ, ⋂ q : ℚ,
          if (q : ℝ) ≤ -(M : ℝ) then {rec | ‖recEtaQ rec q‖ ≤ 1 / ((k : ℝ) + 1)} else univ := by
      ext rec; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
      refine forall_congr' fun k => exists_congr fun M => forall_congr' fun q => ?_
      split_ifs with h
      · exact ⟨fun H => H h, fun H _ => H⟩
      · simp only [mem_univ, iff_true]; intro h1; exact absurd h1 h
    rw [heq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun M => MeasurableSet.iInter fun q => ?_
    split_ifs
    · exact measurableSet_le (measurable_recEtaQ q).norm measurable_const
    · exact MeasurableSet.univ
  have h3 : MeasurableSet {rec : ExteriorRecord | ∀ q₁ q₂ : ℚ,
      rec.1 ≤ (q₁ : ℝ) → rec.1 ≤ (q₂ : ℝ) → recEtaQ rec q₁ = recEtaQ rec q₂} := by
    have heq : {rec : ExteriorRecord | ∀ q₁ q₂ : ℚ,
        rec.1 ≤ (q₁ : ℝ) → rec.1 ≤ (q₂ : ℝ) → recEtaQ rec q₁ = recEtaQ rec q₂} =
        ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
          ({rec : ExteriorRecord | rec.1 ≤ (q₁ : ℝ)} ∩ {rec | rec.1 ≤ (q₂ : ℝ)})ᶜ ∪
            {rec | recEtaQ rec q₁ = recEtaQ rec q₂} := by
      ext rec; simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
      refine forall_congr' fun q₁ => forall_congr' fun q₂ => ?_
      tauto
    rw [heq]
    refine MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => ?_
    exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_fst measurable_const)).compl.union
      (measurableSet_eq_fun (measurable_recEtaQ q₁) (measurable_recEtaQ q₂))
  have h4 : MeasurableSet {rec : ExteriorRecord | a_pt ∈ B_big \ recTrace z₀ rec} := by
    simpa only [singleton_subset_iff] using
      measurableSet_recOff_compact (z₀ := z₀) (B_big := B_big) (isCompact_singleton (x := a_pt))
  exact h1.inter (h2.inter (h3.inter h4))

/-- Every `rec ∈ recGoodSet z₀ B_big a_pt` determines a continuous function `f : ℝ → ℂ`
tending to `0` at `-∞`, constant on `[rec.1, ∞)`, with `recTrace z₀ rec = closure (range (f + z₀))`
compact, connected, and containing `z₀`! -/
theorem recGoodSet_trace_props {z₀ : ℂ} {B_big : Set ℂ} {a_pt : ℂ} {rec : ExteriorRecord}
    (hrec : rec ∈ recGoodSet z₀ B_big a_pt) :
    IsCompact (recTrace z₀ rec) ∧ IsConnected (recTrace z₀ rec) ∧ z₀ ∈ recTrace z₀ rec := by
  obtain ⟨huc, hbot, hconst, _⟩ := hrec
  -- Build the continuous extension `f : ℝ → ℂ` of `recEtaQ rec` by Cauchy sequences on `ℚ`:
  have hlim_ex : ∀ t : ℝ, ∃ l : ℂ, Tendsto (fun q : ℚ => recEtaQ rec q)
      (comap ((↑) : ℚ → ℝ) (𝓝 t)) (𝓝 l) := fun t => by
    obtain ⟨M, hM⟩ := exists_nat_gt (|t| + 1)
    have hcauchy : Cauchy (Filter.map (fun q : ℚ => recEtaQ rec q) (comap ((↑) : ℚ → ℝ) (𝓝 t))) := by
      rw [Metric.cauchy_map_iff]
      refine ⟨?_, fun ε hε => ?_⟩
      · rw [Filter.neBot_iff]; intro hbot'
        have hmem : (∅ : Set ℚ) ∈ comap ((↑) : ℚ → ℝ) (𝓝 t) := by rw [hbot']; trivial
        obtain ⟨U, hU, hUemp⟩ := mem_comap.1 hmem
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hU
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
        have hqU : (q : ℝ) ∈ U := hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact Set.notMem_empty q (hUemp hqU)
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨m, hm⟩ := huc M k
        let δ := min (1 : ℝ) (1 / (2 * ((m : ℝ) + 1)))
        have hδ : 0 < δ := lt_min one_pos (by positivity)
        refine ⟨((↑) : ℚ → ℝ) ⁻¹' Metric.ball t δ, preimage_mem_comap (Metric.ball_mem_nhds t hδ), fun q₁ hq₁ q₂ hq₂ => ?_⟩
        have hd1 : |(q₁ : ℝ) - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq₁
        have hd2 : |(q₂ : ℝ) - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq₂
        have hM1 : |(q₁ : ℝ)| ≤ (M : ℝ) := by
          have := abs_sub_abs_le_abs_sub (q₁ : ℝ) t
          linarith [min_le_left (1 : ℝ) (1 / (2 * ((m : ℝ) + 1)))]
        have hM2 : |(q₂ : ℝ)| ≤ (M : ℝ) := by
          have := abs_sub_abs_le_abs_sub (q₂ : ℝ) t
          linarith [min_le_left (1 : ℝ) (1 / (2 * ((m : ℝ) + 1)))]
        have hdiff : |(q₁ : ℝ) - (q₂ : ℝ)| < 1 / ((m : ℝ) + 1) := by
          have htri : |(q₁ : ℝ) - (q₂ : ℝ)| ≤ |(q₁ : ℝ) - t| + |(q₂ : ℝ) - t| := by
            have := abs_sub_le (q₁ : ℝ) t (q₂ : ℝ)
            rwa [abs_sub_comm t (q₂ : ℝ)] at this
          have hδ2 : δ ≤ 1 / (2 * ((m : ℝ) + 1)) := min_le_right _ _
          have h2 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by ring
          linarith
        exact (hm q₁ q₂ hM1 hM2 hdiff).trans_lt hk
    exact CompleteSpace.complete hcauchy
  choose f hf using hlim_ex
  have hf_rat : ∀ q : ℚ, f (q : ℝ) = recEtaQ rec q := fun q => by
    have h1 := hf (q : ℝ)
    -- `𝓝 (q : ℝ)` contains `q` in the preimage, so the constant value at `q` must equal `f q`!
    by_contra hne
    have hε : 0 < dist (f (q : ℝ)) (recEtaQ rec q) := dist_pos.2 hne
    obtain ⟨U, hU, hU_spec⟩ := mem_comap.1 ((Metric.tendsto_nhds.1 h1) _ hε)
    exact lt_irrefl _ (hU_spec (mem_of_mem_nhds hU))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨U, hU, hU_spec⟩ := mem_comap.1 ((Metric.tendsto_nhds.1 (hf t)) (ε / 2) (half_pos hε))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨V, hV, hV_spec⟩ := mem_comap.1 ((Metric.tendsto_nhds.1 (hf s)) (ε / 2) (half_pos hε))
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.1 hV
    have hopen_int : IsOpen (Metric.ball t δ ∩ Metric.ball s η) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hs_mem : s ∈ Metric.ball t δ ∩ Metric.ball s η := ⟨Metric.mem_ball.2 hs, Metric.mem_ball_self hη⟩
    obtain ⟨q, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open hopen_int ⟨s, hs_mem⟩
    have h1 : dist (recEtaQ rec q) (f s) < ε / 2 := hV_spec (hη_sub hq_mem.2)
    have h2 : dist (recEtaQ rec q) (f t) < ε / 2 := hU_spec (hδ_sub hq_mem.1)
    calc dist (f s) (f t) ≤ dist (f s) (recEtaQ rec q) + dist (recEtaQ rec q) (f t) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h1) h2
      _ = ε := add_halves ε
  have hf_bot : Tendsto f atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := hbot k
    rw [eventually_atBot]
    refine ⟨-(M : ℝ) - 1, fun t ht => ?_⟩
    have hle : ‖f t‖ ≤ 1 / ((k : ℝ) + 1) := by
      have hcl : IsClosed {w : ℂ | ‖w‖ ≤ 1 / ((k : ℝ) + 1)} := isClosed_le continuous_norm continuous_const
      refine hcl.mem_of_tendsto (hf t) ?_
      refine mem_comap.2 ⟨Iio (-(M : ℝ)), Iio_mem_nhds (by linarith), fun q hq => hM q (le_of_lt hq)⟩
    rw [dist_zero_right]; exact hle.trans_lt hk
  have hf_top : ∃ C : ℂ, ∀ t, rec.1 + 1 ≤ t → f t = C := by
    obtain ⟨q₀, hq₀⟩ := exists_rat_gt (rec.1 + 1)
    refine ⟨recEtaQ rec q₀, fun t ht => ?_⟩
    have hcl : IsClosed {recEtaQ rec q₀} := isClosed_singleton
    refine hcl.mem_of_tendsto (hf t) ?_
    refine mem_comap.2 ⟨Ioi rec.1, Ioi_mem_nhds (by linarith), fun q hq => hconst q q₀ (le_of_lt hq) (by linarith)⟩
  have htr_eq : recTrace z₀ rec = closure (Set.range fun t : ℝ => f t + z₀) := by
    unfold recTrace
    apply subset_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro w (rfl | ⟨q, rfl⟩)
      · exact mem_closure_of_tendsto (by simpa using hf_bot.add tendsto_const_nhds)
          (Eventually.of_forall fun t => ⟨t, rfl⟩)
      · exact subset_closure ⟨(q : ℝ), by rw [hf_rat q]⟩
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨t, rfl⟩
      have hmem : f t + z₀ ∈ closure (Set.range fun q : ℚ => recEtaQ rec q + z₀) := by
        refine mem_closure_of_tendsto ((hf t).add tendsto_const_nhds) (Eventually.of_forall fun q => ⟨q, rfl⟩)
      exact closure_mono (subset_insert z₀ _) hmem
  have hcomp : IsCompact (recTrace z₀ rec) := by
    obtain ⟨C, hC⟩ := hf_top
    obtain ⟨a, ha⟩ := eventually_atBot.1 (hf_bot.eventually (Metric.closedBall_mem_nhds (0 : ℂ) one_pos))
    have hbdd : Bornology.IsBounded (Set.range fun t : ℝ => f t + z₀) := by
      have hsub : (Set.range fun t : ℝ => f t + z₀) ⊆
          (Metric.closedBall z₀ 1 ∪ {C + z₀}) ∪ (fun t => f t + z₀) '' Icc (min a (rec.1 + 1)) (rec.1 + 1) := by
        rintro _ ⟨t, rfl⟩
        by_cases h1 : t ≤ a
        · exact Or.inl (Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha t h1))
        · by_cases h2 : rec.1 + 1 ≤ t
          · exact Or.inl (Or.inr (by rw [hC t h2]; rfl))
          · push_neg at h1 h2
            exact Or.inr ⟨t, ⟨(min_le_left _ _).trans h1.le, h2.le⟩, rfl⟩
      exact ((isBounded_closedBall.union isBounded_singleton).union
        (isCompact_Icc.image (hf_cont.add continuous_const)).isBounded).subset hsub
    rw [htr_eq]
    exact hbdd.isCompact_closure
  have hconn : IsConnected (recTrace z₀ rec) := by
    rw [htr_eq]
    exact (isConnected_univ.image _ (hf_cont.add continuous_const).continuousOn).closure
  exact ⟨hcomp, hconn, subset_closure (mem_insert _ _)⟩

/-- Every admissible `e.record p.ρ s` (with `a_pt ∈ B_big \ (translate z₀ '' e.trace s)`)
lies in `recGoodSet z₀ B_big a_pt`, with `recTrace z₀ (e.record p.ρ s) = (· + z₀) '' e.trace s`! -/
theorem mem_recGoodSet_of_admissible {e : PlaneRay} (he : e.admissible) (p : Seed) (s : ℝ)
    {z₀ : ℂ} {B_big : Set ℂ} {a_pt : ℂ}
    (ha : a_pt ∈ B_big \ ((fun w => w + z₀) '' e.trace s)) :
    e.record p.ρ s ∈ recGoodSet z₀ B_big a_pt ∧
      recTrace z₀ (e.record p.ρ s) = (fun w => w + z₀) '' e.trace s := by
  have hcont : Continuous e.η := (N21_3.admissible_cont he).1.2
  have hbot : Tendsto e.η atBot (𝓝 0) := (he.2 0).1.1
  have hη_rec : ∀ q : ℚ, recEtaQ (e.record p.ρ s) q = e.η (min (q : ℝ) s) := fun _ => rfl
  have htr_cl : IsClosed (e.trace s) := N21_3.isClosed_trace_of_admissible he s
  have htr_eq : recTrace z₀ (e.record p.ρ s) = (fun w => w + z₀) '' e.trace s := by
    have him_cl : IsClosed ((fun w => w + z₀) '' e.trace s) :=
      (Homeomorph.addRight z₀).isClosed_image.2 htr_cl
    apply subset_antisymm
    · refine closure_minimal ?_ him_cl
      rintro w (rfl | ⟨q, rfl⟩)
      · exact ⟨0, mem_insert _ _, zero_add z₀⟩
      · exact ⟨e.η (min (q : ℝ) s), mem_insert_of_mem _ ⟨min (q : ℝ) s, min_le_right _ _, rfl⟩, rfl⟩
    · rintro _ ⟨w, (rfl | ⟨u, hu, rfl⟩), rfl⟩
      · exact subset_closure (mem_insert _ _)
      · have hq_dense : u ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_range]; exact mem_univ u
        have hcont_m : Continuous (fun t : ℝ => e.η (min t s) + z₀) :=
          (hcont.comp (continuous_id.min continuous_const)).add continuous_const
        have hmem := image_closure_subset_closure_image hcont_m ⟨u, hq_dense, by simp [min_eq_left hu]⟩
        exact closure_mono (fun y ⟨_, ⟨q, rfl⟩, hy⟩ => hy ▸ mem_insert_of_mem _ ⟨q, rfl⟩) hmem
  refine ⟨⟨?_, ?_, ?_, htr_eq.symm ▸ ha⟩, htr_eq⟩
  · intro M k
    have huc := (isCompact_Icc (a := -(M : ℝ)) (b := (M : ℝ))).uniformContinuousOn_of_continuous
      (hcont.comp (continuous_id.min continuous_const)).continuousOn
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun q₁ q₂ h1 h2 hdiff => ?_⟩
    rw [hη_rec, hη_rec]
    exact (hδ_spec (q₁ : ℝ) (abs_le.1 h1) (q₂ : ℝ) (abs_le.1 h2) (by rw [Real.dist_eq]; exact hdiff.trans hm)).le
  · intro k
    obtain ⟨a, ha'⟩ := eventually_atBot.1
      (hbot.eventually (Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
    obtain ⟨M, hM⟩ := exists_nat_ge (max (-a) (-s))
    refine ⟨M, fun q hq => ?_⟩
    rw [hη_rec, min_eq_left (by linarith [le_max_right (-a) (-s)])]
    simpa [Metric.mem_closedBall, dist_zero_right] using ha' (q : ℝ) (by linarith [le_max_left (-a) (-s)])
  · intro q₁ q₂ h1 h2
    change e.η (min (q₁ : ℝ) s) = e.η (min (q₂ : ℝ) s)
    rw [min_eq_right h1, min_eq_right h2]

/-- **Jointly measurable normalized slit-ball chart directly on `ExteriorRecord`**:
For any ball `B_big = ball c_b r_b` (`0 < r_b`), basepoint `a_pt ∈ B_big`, and shift `z₀ ∉ B_big`,
produces jointly measurable `Φ_rec, Ψ_rec : ExteriorRecord → ℂ → ℂ` giving the unique normalized
Riemann bijection `connectedComponentIn (B_big \ recTrace z₀ rec) a_pt ≃ ball 0 1` and its inverse
on `recGoodSet z₀ B_big a_pt`! -/
theorem exists_record_ballSlit_chart {z₀ c_b : ℂ} {r_b : ℝ} (hr_b : 0 < r_b)
    (hz₀ : z₀ ∉ Metric.ball c_b r_b) {a_pt : ℂ} (haB : a_pt ∈ Metric.ball c_b r_b) :
    ∃ Φ_rec Ψ_rec : ExteriorRecord → ℂ → ℂ,
      Measurable (fun p : ExteriorRecord × ℂ => Φ_rec p.1 p.2) ∧
      Measurable (fun p : ExteriorRecord × ℂ => Ψ_rec p.1 p.2) ∧
      ∀ rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt,
        let U := connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec) a_pt
        IsConformalBijection (Φ_rec rec) U (Metric.ball 0 1) ∧ Φ_rec rec a_pt = 0 ∧
          0 < deriv (Φ_rec rec) a_pt ∧ (∀ z ∉ U, Φ_rec rec z = 0) ∧
          IsConformalBijection (Ψ_rec rec) (Metric.ball 0 1) U ∧
          (∀ z ∈ U, Ψ_rec rec (Φ_rec rec z) = z) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ_rec rec (Ψ_rec rec w) = w) := by
  let B := Metric.ball c_b r_b
  let E := recGoodSet z₀ B a_pt
  have hE : MeasurableSet E := measurableSet_recGoodSet z₀ B a_pt
  let Udom : ExteriorRecord → Set ℂ := fun rec =>
    if rec ∈ E then connectedComponentIn (B \ recTrace z₀ rec) a_pt else B
  have hUdom_open : ∀ rec, IsOpen (Udom rec) := fun rec => by
    dsimp only [Udom]; split_ifs
    · exact (Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn
    · exact Metric.isOpen_ball
  have hUdom_conn : ∀ rec, IsConnected (Udom rec) := fun rec => by
    dsimp only [Udom]; split_ifs with h
    · exact isConnected_connectedComponentIn_iff.2 h.2.2.2
    · exact (convex_ball c_b r_b).isConnected ⟨a_pt, haB⟩
  have hUdom_sc : ∀ rec, IsSimplyConnected (Udom rec) := fun rec => by
    dsimp only [Udom]; split_ifs with h
    · obtain ⟨_, hconn, hz_mem⟩ := recGoodSet_trace_props h
      exact isSimplyConnected_component_ball_diff hr_b isClosed_closure
        (fun z hz => ⟨recTrace z₀ rec, Subset.rfl, hconn, hz, ⟨z₀, hz_mem, hz₀⟩⟩) h.2.2.2
    · exact (convex_ball c_b r_b).isSimplyConnected ⟨a_pt, haB⟩
  have hUdom_ne_univ : ∀ rec, Udom rec ≠ univ := fun rec he => by
    have hsub : Udom rec ⊆ B := by
      dsimp only [Udom]; split_ifs
      · exact (connectedComponentIn_subset _ _).trans diff_subset
      · exact Subset.rfl
    have hbdd : Bornology.IsBounded (univ : Set ℂ) :=
      Metric.isBounded_ball.subset (he ▸ hsub)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    have := Metric.mem_closedBall.1 (hR (mem_univ (((|R| + 1 : ℝ) : ℂ))))
    simp [dist_zero_right, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
    linarith [le_abs_self R]
  have hUdom_a : ∀ rec, a_pt ∈ Udom rec := fun rec => by
    dsimp only [Udom]; split_ifs with h
    · exact mem_connectedComponentIn h.2.2.2
    · exact haB
  have hUdom_obs : ∀ z r₀, MeasurableSet {rec : ExteriorRecord | Metric.closedBall z r₀ ⊆ Udom rec} :=
    fun z r₀ => by
      have he : {rec : ExteriorRecord | Metric.closedBall z r₀ ⊆ Udom rec} =
          (E ∩ {rec | Metric.closedBall z r₀ ⊆ connectedComponentIn (B \ recTrace z₀ rec) a_pt}) ∪
          (Eᶜ ∩ {rec | Metric.closedBall z r₀ ⊆ B}) := by
        ext rec; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, Udom]
        by_cases h : rec ∈ E <;> simp [h]
      rw [he]
      exact (hE.inter (measurable_compact_component
        (fun rec => Metric.isOpen_ball.sdiff isClosed_closure)
        (fun _ hK => measurableSet_recOff_compact hK) a_pt (isCompact_closedBall z r₀))).union
        (hE.compl.inter (MeasurableSet.const _))
  obtain ⟨Φ, hΦ, hΦ_zero, hΦ_ptm⟩ :=
    exists_measurable_normalizedChart hUdom_open hUdom_conn hUdom_sc hUdom_ne_univ hUdom_a hUdom_obs
  have hΦm : Measurable (fun p : ExteriorRecord × ℂ => Φ p.1 p.2) :=
    measurable_eval hUdom_open hUdom_obs hΦ_ptm (fun rec => (hΦ rec).1.1.continuousOn) hΦ_zero
  have hD : MeasurableSet {p : ExteriorRecord × ℂ | p.2 ∈ Udom p.1} :=
    measurableSet_domain_prod hUdom_open hUdom_obs
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart_inverse hD hΦm (fun rec => (hΦ rec).1.2.injOn)
  refine ⟨Φ, Ψ, hΦm, hΨm, fun rec hrec => ?_⟩
  have hUeq : Udom rec = connectedComponentIn (B \ recTrace z₀ rec) a_pt := if_pos hrec
  obtain ⟨hcb, h0, hd⟩ := hΦ rec
  rw [hUeq] at hcb h0 hd
  have hz : ∀ z ∉ connectedComponentIn (B \ recTrace z₀ rec) a_pt, Φ rec z = 0 := fun z hz =>
    hΦ_zero rec z (hUeq.symm ▸ hz)
  have hleft : ∀ z ∈ connectedComponentIn (B \ recTrace z₀ rec) a_pt, Ψ rec (Φ rec z) = z := fun z hz =>
    hΨ rec z (hUeq.symm ▸ hz)
  have hUo : IsOpen (connectedComponentIn (B \ recTrace z₀ rec) a_pt) :=
    (Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn
  have hΨ_inv := isConformalBijection_invFunOn hUo hcb
  have heq : EqOn (Function.invFunOn (Φ rec) (connectedComponentIn (B \ recTrace z₀ rec) a_pt))
      (Ψ rec) (Metric.ball 0 1) := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
    rw [hleft z hz, hcb.2.injOn.leftInvOn_invFunOn hz]
  refine ⟨hcb, h0, hd, hz, ⟨hΨ_inv.1.congr heq.symm, hΨ_inv.2.congr heq⟩, hleft, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
  rw [hleft z hz]

/-- **Uniqueness of the `ExteriorRecord` slit-ball chart**:
If two records `rec₀, rec₁` (possibly with DIFFERENT shifts `z₀, z₁`) have the EXACT SAME
slit intersection inside `B_big = ball c_b r_b`, then their slit domains, normalized disk
charts `Φ₀ rec₀ = Φ₁ rec₁`, and inverses `Ψ₀ rec₀ = Ψ₁ rec₁` on `ball 0 1` are **LITERALLY IDENTICAL**! -/
theorem record_ballSlit_chart_eq {z₀ z₁ c_b a_pt : ℂ} {r_b : ℝ}
    {Φ₀ Ψ₀ Φ₁ Ψ₁ : ExteriorRecord → ℂ → ℂ} {rec₀ rec₁ : ExteriorRecord}
    (hsame : recTrace z₀ rec₀ ∩ Metric.ball c_b r_b = recTrace z₁ rec₁ ∩ Metric.ball c_b r_b)
    (ha₀ : a_pt ∈ Metric.ball c_b r_b \ recTrace z₀ rec₀)
    (h0 : let U := connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec₀) a_pt
      IsConformalBijection (Φ₀ rec₀) U (Metric.ball 0 1) ∧ Φ₀ rec₀ a_pt = 0 ∧
        0 < deriv (Φ₀ rec₀) a_pt ∧ (∀ z ∉ U, Φ₀ rec₀ z = 0) ∧
        (∀ z ∈ U, Ψ₀ rec₀ (Φ₀ rec₀ z) = z))
    (h1 : let U := connectedComponentIn (Metric.ball c_b r_b \ recTrace z₁ rec₁) a_pt
      IsConformalBijection (Φ₁ rec₁) U (Metric.ball 0 1) ∧ Φ₁ rec₁ a_pt = 0 ∧
        0 < deriv (Φ₁ rec₁) a_pt ∧ (∀ z ∉ U, Φ₁ rec₁ z = 0) ∧
        (∀ z ∈ U, Ψ₁ rec₁ (Φ₁ rec₁ z) = z)) :
    connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec₀) a_pt =
      connectedComponentIn (Metric.ball c_b r_b \ recTrace z₁ rec₁) a_pt ∧
    Φ₀ rec₀ = Φ₁ rec₁ ∧ EqOn (Ψ₀ rec₀) (Ψ₁ rec₁) (Metric.ball 0 1) := by
  have hdiff : Metric.ball c_b r_b \ recTrace z₀ rec₀ = Metric.ball c_b r_b \ recTrace z₁ rec₁ := by
    ext z; simp only [mem_diff]
    constructor
    · rintro ⟨hzB, hnot⟩
      exact ⟨hzB, fun h1' => hnot (hsame.symm ▸ (⟨h1', hzB⟩ : z ∈ recTrace z₁ rec₁ ∩ Metric.ball c_b r_b)).1⟩
    · rintro ⟨hzB, hnot⟩
      exact ⟨hzB, fun h0' => hnot (hsame ▸ (⟨h0', hzB⟩ : z ∈ recTrace z₀ rec₀ ∩ Metric.ball c_b r_b)).1⟩
  have hUeq : connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec₀) a_pt =
      connectedComponentIn (Metric.ball c_b r_b \ recTrace z₁ rec₁) a_pt := by rw [hdiff]
  have hΦeq : Φ₀ rec₀ = Φ₁ rec₁ :=
    normalized_chart_eq (Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn
      (mem_connectedComponentIn ha₀) h0.1 (hUeq ▸ h1.1) h0.2.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2.1 (hUeq ▸ h1.2.2.2.1)
  refine ⟨hUeq, hΦeq, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := h0.1.2.surjOn hw
  rw [h0.2.2.2.2 z hz, hΦeq, h1.2.2.2.2 z (hUeq ▸ hz)]

/-! ## Section 2: Constant-pinning bare bank event & single-ray `entrance` turn-graph theorem -/

/-- **Constant-pinning Borel event for bare SLE local fields on any valid `Nest N`**:
There exists a Borel event `S_bank ⊆ Fld N.middle.inside` such that:
1. `S_bank` pins additive constants: `h ∈ S_bank → shift h d ∈ S_bank → d = 0`.
2. `∀ᵐ z ∂paired k .bare, (idLaunch .bare).localField N k z.2 ∈ S_bank`.
3. Consequently, for EVERY valid `A : Launch` on `N` with `(idLaunch .bare).matchesOn N k A`,
   `∀ᵐ z ∂paired k A.word, A.localField N k z.2 ∈ S_bank`! -/
theorem exists_bare_bank_pinning_event {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) :
    ∃ S_bank : Set (Fld N.middle.inside),
      MeasurableSet S_bank ∧
      (∀ h : Fld N.middle.inside, ∀ d : ℝ, h ∈ S_bank → shift h d ∈ S_bank → d = 0) ∧
      (∀ A : Launch, A.valid N → (idLaunch .bare).matchesOn N k A →
        ∀ᵐ z ∂paired k A.word, A.localField N k z.2 ∈ S_bank) := by
  have hr_pos : 0 < N.middle.r := hN.2.1.2.2.1.2.1
  let I_b : Set ℝ := Ioo (N.middle.r / 4) (3 * N.middle.r / 4)
  have hIb_sub : Icc (N.middle.r / 4) (3 * N.middle.r / 4) ⊆ Ioo N.middle.l N.middle.r := fun x hx =>
    ⟨lt_of_lt_of_le hN.2.1.2.2.1.1 (by linarith [hx.1]), by linarith [hx.2]⟩
  -- Build a smooth compactly supported unit-mass bump `ψ` inside `I_b`:
  let cb : ContDiffBump (N.middle.r / 2) :=
    ⟨N.middle.r / 16, N.middle.r / 8, by positivity, by linarith⟩
  let ψ : ℝ → ℝ := cb.normed volume
  have hψ_smooth : smoothReal ψ := cb.contDiff_normed (n := ⊤)
  have hψ_cs : HasCompactSupport ψ := cb.hasCompactSupport_normed
  have hψ_supp : tsupport ψ ⊆ I_b := by
    rw [cb.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hψ_nn : ∀ x, 0 ≤ ψ x := cb.nonneg_normed
  have hψ_int : ∫ x, ψ x = 1 := cb.integral_normed
  -- Since `N.middle.inside` contains a rectangular strip `Icc (r/4) (3r/4) × Ioc 0 h₀` above its flat base:
  have hstrip : ∃ h₀ > 0, ∀ x ∈ Icc (N.middle.r / 4) (3 * N.middle.r / 4), ∀ y ∈ Ioc (0 : ℝ) h₀,
      (x : ℂ) + (y : ℂ) * Complex.I ∈ points N.middle.inside := by
    have hflat_sub : (fun x : ℝ => (x : ℂ)) '' Icc (N.middle.r / 4) (3 * N.middle.r / 4) ⊆
        (pt ⁻¹' N.middle.edge.trace)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ he
      have hx_open : x ∈ Ioo N.middle.l N.middle.r := hIb_sub hx
      exact hN.2.1.2.2.2.2.2.1 (pt (x : ℂ)) he ⟨x, hx_open, rfl⟩
    have hK_comp : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (N.middle.r / 4) (3 * N.middle.r / 4)) :=
      isCompact_Icc.image Complex.continuous_ofReal
    have hE_cl : IsClosed (pt ⁻¹' N.middle.edge.trace) :=
      (N19_2.isCompact_trace N.middle.edge).isClosed.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, hthick⟩ := hK_comp.exists_thickening_disjoint_isClosed hE_cl
      (Set.disjoint_compl_right.mono_left hflat_sub |> fun h => by
        rw [Set.disjoint_left]; intro w hw he; exact hflat_sub hw he)
    -- Every point `x + y*I` with `x ∈ [r/4, 3r/4]`, `y ∈ (0, ε/2]` misses `N.middle.edge.trace`
    -- and lies in `H`, and by connectedness of the rectangle meets `N.middle.inside` near `x`!
    -- Even better: `N.middle.valid` gives `x ∈ frontier (onSphere N.middle.inside)` for `x = r/2`,
    -- so `ball (r/2) (ε/2) ∩ H` is connected, misses `frontier (onSphere N.middle.inside)`, and meets `N.middle.inside`!
    let R_rect : Set ℂ := {z : ℂ | z.re ∈ Icc (N.middle.r / 4) (3 * N.middle.r / 4) ∧ z.im ∈ Ioc 0 (ε / 2)}
    have hR_conn : IsConnected R_rect := by
      have heq : R_rect = Complex.equivRealProdCLM.symm '' (Icc (N.middle.r / 4) (3 * N.middle.r / 4) ×ˢ Ioc 0 (ε / 2)) := by
        ext z; simp [R_rect, mem_image, Complex.equivRealProdCLM_symm_apply]
        exact ⟨fun h => ⟨(z.re, z.im), h, Complex.re_add_im z⟩, fun ⟨p, hp, hpe⟩ => by rw [← hpe]; simpa using hp⟩
      rw [heq]
      exact (isConnected_Icc (by linarith)).prod (isConnected_Ioc (half_pos hε))
        |>.image _ Complex.equivRealProdCLM.symm.continuous.continuousOn
    have hR_disj_fr : Disjoint (pt '' R_rect) (frontier (onSphere N.middle.inside)) := by
      rw [hN.2.1.2.2.2.2.2.2.1]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ (he | hf)
      · have hdist : z ∈ Metric.thickening ε ((fun x : ℝ => (x : ℂ)) '' Icc (N.middle.r / 4) (3 * N.middle.r / 4)) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨(z.re : ℂ), ⟨z.re, hz.1, rfl⟩, ?_⟩
          rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by
            apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.2.1]
          linarith [hz.2.2]
        exact Set.disjoint_left.1 hthick hdist he
      · obtain ⟨x, _, hxe⟩ := hf
        have hzim : z.im = 0 := by
          have := congrArg Complex.im (OnePoint.coe_injective hxe); simpa using this.symm
        linarith [hz.2.1]
    have hR_meets : (R_rect ∩ points N.middle.inside).Nonempty := by
      have hmid_fr : pt ((N.middle.r / 2 : ℝ) : ℂ) ∈ frontier (onSphere N.middle.inside) := by
        rw [hN.2.1.2.2.2.2.2.2.1]
        exact Or.inr ⟨N.middle.r / 2, ⟨hN.2.1.2.2.1.1.le.trans (by linarith), by linarith⟩, rfl⟩
      have hnb : pt '' Metric.ball ((N.middle.r / 2 : ℝ) : ℂ) (min (N.middle.r / 4) (ε / 2)) ∈
          𝓝 (pt ((N.middle.r / 2 : ℝ) : ℂ)) :=
        (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
          ⟨_, Metric.mem_ball_self (lt_min (by positivity) (half_pos hε)), rfl⟩
      obtain ⟨w, ⟨z, hz, rfl⟩, hwin⟩ := (mem_closure_iff_nhds.1 (frontier_subset_closure hmid_fr)) _ hnb
      obtain ⟨z', hz', hzz'⟩ := hwin
      have hzeq : z = z' := OnePoint.coe_injective hzz'.symm
      rw [hzeq] at hz
      have hzH : 0 < z'.im := hN.2.1.2.2.2.1 ⟨z', hz', rfl⟩
      have hd := Metric.mem_ball.1 hz
      rw [dist_eq_norm] at hd
      have hre_d : |z'.re - N.middle.r / 2| < N.middle.r / 4 :=
        (Complex.abs_re_le_norm (z' - ((N.middle.r / 2 : ℝ) : ℂ))).trans_lt
          (hd.trans_le (min_le_left _ _))
      have him_d : |z'.im| < ε / 2 :=
        (by simpa using Complex.abs_im_le_norm (z' - ((N.middle.r / 2 : ℝ) : ℂ))).trans_lt
          (hd.trans_le (min_le_right _ _))
      refine ⟨z', ⟨⟨by linarith [(abs_lt.1 hre_d).1], by linarith [(abs_lt.1 hre_d).2]⟩,
        ⟨hzH, (abs_of_pos hzH ▸ him_d).le⟩⟩, hz'⟩
    have hR_sub : R_rect ⊆ points N.middle.inside := by
      obtain ⟨z₀, hz₀R, hz₀in⟩ := hR_meets
      have hpt_conn : IsConnected (pt '' R_rect) := hR_conn.image pt OnePoint.continuous_coe.continuousOn
      have hsub := hpt_conn.isPreconnected.subset_left_of_subset_union
        (isOpen_onSphere N.middle.inside) (isClosed_closure.isOpen_compl) ?_ ?_
      · intro z hz
        obtain ⟨w, hw, hwe⟩ := hsub ⟨z, hz, rfl⟩
        exact OnePoint.coe_injective hwe ▸ hw
      · refine Set.disjoint_left.2 fun w hw1 hw2 => hw2 (subset_closure hw1)
      · intro w hw
        by_cases hcl : w ∈ closure (onSphere N.middle.inside)
        · left
          by_contra hnot
          exact Set.disjoint_left.1 hR_disj_fr hw ⟨hcl, by rwa [(isOpen_onSphere N.middle.inside).interior_eq]⟩
        · exact Or.inr hcl
      · exact ⟨pt z₀, ⟨z₀, hz₀R, rfl⟩, ⟨z₀, hz₀in, rfl⟩⟩
    exact ⟨ε / 2, half_pos hε, fun x hx y hy => hR_sub ⟨by simpa using hx, by simpa using hy⟩⟩
  obtain ⟨h₀, hh₀, hstrip_spec⟩ := hstrip
  let T : ℕ → Test N.middle.inside := fun n => bankTest N.middle.inside ψ n
  have hT_ev : ∀ᶠ n : ℕ in atTop, (T n : ℂ → ℝ) = BankTest.bankFun ψ n ∧ mass (T n) = 1 := by
    have hb := N26_6.bumpIn_spec
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / h₀)
    refine eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < h₀ := by
      have h2n : (N₀ : ℝ) < (2 : ℝ) ^ n := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        linarith [show (N₀ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      rw [inv_lt_comm₀ hd_pos hh₀]
      exact (one_div_lt hh₀ (by positivity)).mp (by linarith) |>.trans h2n
    have hsupp : tsupport (BankTest.bankFun ψ n) ⊆ points N.middle.inside := by
      intro z hz
      have hts := BankTest.tsupport_bankFun ψ n hz
      have hx : z.re ∈ Icc (N.middle.r / 4) (3 * N.middle.r / 4) := Ioo_subset_Icc_self (hψ_supp hts.1)
      have hy_I : (2 : ℝ) ^ n * z.im ∈ Ioo (1 / 2 : ℝ) 1 := hb.2.2.1 hts.2
      have hy0 : 0 < z.im := pos_of_mul_pos_right (by linarith [hy_I.1]) hd_pos.le
      have hy1 : z.im ≤ h₀ := by
        have : z.im < ((2 : ℝ) ^ n)⁻¹ := by
          rw [lt_inv_comm₀ hy0 hd_pos]; linarith [hy_I.2]
        exact (this.trans hinv_lt).le
      have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      rw [hz_eq]
      exact hstrip_spec z.re hx z.im ⟨hy0, hy1⟩
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (BankTest.bankFun ψ n) := by
      unfold BankTest.bankFun
      exact ((hψ_smooth.comp Complex.reCLM.contDiff).mul contDiff_const).mul
        (hb.1.comp (contDiff_const.mul Complex.imCLM.contDiff))
    have hcs : HasCompactSupport (BankTest.bankFun ψ n) := by
      have hK_sub : tsupport (BankTest.bankFun ψ n) ⊆
          Complex.equivRealProdCLM.symm '' (Icc (N.middle.r / 4) (3 * N.middle.r / 4) ×ˢ Icc 0 h₀) := by
        intro z hz
        have hts := BankTest.tsupport_bankFun ψ n hz
        have hx := Ioo_subset_Icc_self (hψ_supp hts.1)
        have hy_I := hb.2.2.1 hts.2
        have hy0 : 0 < z.im := pos_of_mul_pos_right (by linarith [hy_I.1]) hd_pos.le
        have hy1 : z.im ≤ h₀ := by
          have : z.im < ((2 : ℝ) ^ n)⁻¹ := by rw [lt_inv_comm₀ hy0 hd_pos]; linarith [hy_I.2]
          exact (this.trans hinv_lt).le
        exact ⟨(z.re, z.im), ⟨hx, ⟨hy0.le, hy1⟩⟩, by simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]⟩
      exact isCompact_of_isClosed_subset
        ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous)
        (isClosed_tsupport _) hK_sub
    have hT_eq : (T n : ℂ → ℝ) = BankTest.bankFun ψ n := by
      change (asTest N.middle.inside (BankTest.bankFun ψ n) : ℂ → ℝ) = BankTest.bankFun ψ n
      unfold asTest
      rw [dif_pos ⟨hsm, hcs, hsupp⟩]; rfl
    have hmass : mass (T n) = 1 := by
      change ∫ z, (T n : ℂ → ℝ) z = 1
      rw [hT_eq]
      have he : (∫ z : ℂ, BankTest.bankFun ψ n z) =
          ∫ p : ℝ × ℝ, ψ p.1 * ((2 : ℝ) ^ n * bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * p.2)) := by
        rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
          Complex.measurableEquivRealProd.measurableEmbedding]
        congr 1; funext p; unfold BankTest.bankFun; simp [mul_assoc]
      rw [he, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul, hψ_int, one_mul,
        integral_const_mul, Measure.integral_comp_mul_left (bumpIn (Ioo (1 / 2) 1)), hb.2.2.2.2,
        abs_inv, abs_of_pos hd_pos, smul_eq_mul, mul_one, mul_inv_cancel₀ hd_pos.ne']
    exact ⟨hT_eq, hmass⟩
  -- Deterministic mean sequence `μ_n := ∫ z, T n z * Word.bare.mean k z`:
  let μ_seq : ℕ → ℝ := fun n => ∫ z : ℂ, (T n : ℂ → ℝ) z * Word.bare.mean k z
  let S_bank : Set (Fld N.middle.inside) :=
    {h | Tendsto (fun n => h (T n) - μ_seq n) atTop (𝓝 0)}
  have hS_meas : MeasurableSet S_bank :=
    measurableSet_tendsto_fun (l := atTop)
      (fun n => (measurable_distOn_apply (T n)).sub measurable_const) measurable_const
  have hS_pin : ∀ h : Fld N.middle.inside, ∀ d : ℝ, h ∈ S_bank → shift h d ∈ S_bank → d = 0 := by
    intro h d hh hhd
    have hdiff : Tendsto (fun n => (shift h d) (T n) - μ_seq n - (h (T n) - μ_seq n)) atTop (𝓝 (0 - 0)) :=
      hhd.sub hh
    rw [sub_zero] at hdiff
    have hev : (fun n => (shift h d) (T n) - μ_seq n - (h (T n) - μ_seq n)) =ᶠ[atTop] fun _ => d :=
      hT_ev.mono fun n hn => by rw [N25_2Pin.shift_apply, hn.2]; ring
    exact (tendsto_nhds_unique (hdiff.congr' hev) tendsto_const_nhds).symm
  -- Prove `∀ᵐ x ∂paired k .bare, (idLaunch .bare).localField N k x.2 ∈ S_bank` via `separated_bank_cov_le`!
  have hbare_ae : ∀ᵐ z ∂paired k .bare, (idLaunch .bare).localField N k z.2 ∈ S_bank := by
    have hmid_le : N.middle.inside ≤ hWin := fun w hw => hN.2.1.2.2.2.1 ⟨w, hw, rfl⟩
    -- Push down to `Word.bare.field k = gffLaw hWin (Word.bare.mean k)` via `N4_1Mk.paired_snd'`!
    have hsnd : (paired k .bare).map Prod.snd = Word.bare.field k :=
      N4_1.paired_snd' hk.1 ready_bare.1
    have hloc_id : ∀ H : HField, (idLaunch .bare).localField N k H = restrictField N.middle.inside H :=
      fun H => localField_id hN k .bare H
    have hS_H : MeasurableSet {H : HField | restrictField N.middle.inside H ∈ S_bank} :=
      hS_meas.preimage (measurable_restrictField hmid_le)
    suffices hH : ∀ᵐ H ∂Word.bare.field k, restrictField N.middle.inside H ∈ S_bank by
      have := (ae_map_iff measurable_snd.aemeasurable hS_H).1 (hsnd ▸ hH)
      exact this.mono fun z hz => by rwa [hloc_id z.2]
    -- Under `gffLaw hWin (Word.bare.mean k)`, each `(H (T_H n) - μ_seq n)` has mean 0 and variance ≤ `2π * 2^(-n) * M`!
    obtain ⟨M, hM⟩ := (hψ_cs.isCompact_range hψ_smooth.continuous).isBounded.exists_norm_le
    have hM_nn : 0 ≤ M := (hψ_nn 0).trans ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hM _ (mem_range_self 0)))
    have hMb : ∀ x, ψ x ≤ M := fun x => (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hM _ (mem_range_self x))
    have hvar : ∀ᶠ n : ℕ in atTop,
        ∫⁻ H, ENNReal.ofReal ((restrictField N.middle.inside H (T n) - μ_seq n) ^ 2) ∂Word.bare.field k ≤
          ENNReal.ofReal (2 * π * ((2 : ℝ) ^ n)⁻¹ * M) := by
      have hb := N26_6.bumpIn_spec
      filter_upwards [hT_ev] with n hn
      let T_H : Test hWin := testIncl hmid_le (T n)
      have hTH_val : ∀ H : HField, restrictField N.middle.inside H (T n) = H T_H := fun _ => rfl
      have hμ_eq : μ_seq n = ∫ z, T_H z * Word.bare.mean k z := rfl
      -- By `gffLaw_variance_test`, the second moment of `H T_H - mean` equals `zeroGFFTestCov H T_H T_H`!
      have hv_eq : ∫⁻ H, ENNReal.ofReal ((H T_H - μ_seq n) ^ 2) ∂Word.bare.field k =
          ENNReal.ofReal (zeroGFFTestCov QuantumZipper.H (T_H : ℂ → ℝ) (T_H : ℂ → ℝ)) := by
        have hGFF := N25_2.gff_gffLaw (U := hWin) (m := Word.bare.mean k)
          (N4_1.locInt_mean' k .bare)
        have hgauss := hGFF.2.2 T_H
        have hv_real : ∫ H, (H T_H - μ_seq n) ^ 2 ∂Word.bare.field k =
            zeroGFFTestCov QuantumZipper.H (T_H : ℂ → ℝ) (T_H : ℂ → ℝ) := by
          have h1 := hgauss.variance_eq
          have h2 : ∫ H, (H T_H - ∫ H', H' T_H ∂Word.bare.field k) ^ 2 ∂Word.bare.field k =
              zeroGFFTestCov QuantumZipper.H (T_H : ℂ → ℝ) (T_H : ℂ → ℝ) := by
            simpa [ProbabilityTheory.variance_eq_integral, hgauss.mean_eq] using h1
          simpa [hgauss.mean_eq, hμ_eq, mul_comm] using h2
        rw [← ofReal_integral_eq_lintegral_ofReal (by
          have := hgauss.integrable_sq
          simpa [hgauss.mean_eq, hμ_eq, mul_comm] using this) (Eventually.of_forall fun _ => sq_nonneg _),
          hv_real]
      have hbd : zeroGFFTestCov QuantumZipper.H (T_H : ℂ → ℝ) (T_H : ℂ → ℝ) ≤
          2 * π * ((2 : ℝ) ^ n)⁻¹ * M := by
        have hfun : (T_H : ℂ → ℝ) = BankTest.bankFun ψ n := hn.1
        rw [hfun]
        let d := (2 : ℝ) ^ n
        have hd : 0 < d := by positivity
        let η : ℝ → ℝ := fun y => d * bumpIn (Ioo (1 / 2) 1) (d * y)
        have hη_eq : (fun z : ℂ => ψ z.re * η z.im) = BankTest.bankFun ψ n := by
          funext z; dsimp only [η, d, BankTest.bankFun]; ring
        rw [← hη_eq]
        refine (N29_1.separated_bank_cov_le hψ_smooth.continuous
          (continuous_const.mul (hb.1.continuous.comp (continuous_const.mul continuous_id)))
          hψ_nn (fun y => mul_nonneg hd.le (hb.2.2.2.1 _)) hψ_int ?_ hMb (inv_pos.2 hd) ?_).2
        · dsimp only [η]
          rw [integral_const_mul, Measure.integral_comp_mul_left (bumpIn (Ioo (1 / 2) 1)), hb.2.2.2.2,
            abs_inv, abs_of_pos hd, smul_eq_mul, mul_one, mul_inv_cancel₀ hd.ne']
        · intro y hy
          have hby : bumpIn (Ioo (1 / 2) 1) (d * y) ≠ 0 := fun h => hy (by simp [η, h])
          have hh := hb.2.2.1 (subset_tsupport _ (show d * y ∈ Function.support _ from hby))
          exact ⟨pos_of_mul_pos_right (by linarith [hh.1]) hd.le,
            by rw [← one_div, le_div_iff₀ hd]; nlinarith [hh.2]⟩
      simpa only [hTH_val] using hv_eq ▸ ENNReal.ofReal_le_ofReal hbd
    -- Since `∑' n, 2π * M * (2^n)⁻¹ < ∞`, `∑' n, (H (T n) - μ_seq n)^2 < ∞` a.s., hence `→ 0` a.s.!
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hvar
    have hsum_fin : ∫⁻ H, (∑' m : ℕ, ENNReal.ofReal ((restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)) ^ 2))
        ∂Word.bare.field k < ⊤ := by
      rw [lintegral_tsum fun m =>
        (ENNReal.measurable_ofReal.comp ((((measurable_distOn_apply (T (N₁ + m))).comp
          (measurable_restrictField hmid_le)).sub measurable_const).pow_const 2)).aemeasurable]
      have hle : ∑' m : ℕ, ∫⁻ H, ENNReal.ofReal ((restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)) ^ 2)
          ∂Word.bare.field k ≤ ∑' m : ℕ, ENNReal.ofReal (2 * π * ((2 : ℝ) ^ (N₁ + m))⁻¹ * M) :=
        ENNReal.tsum_le_tsum fun m => hN₁ (N₁ + m) (Nat.le_add_right N₁ m)
      refine hle.trans_lt ?_
      have hgeom : Summable (fun m : ℕ => 2 * π * ((2 : ℝ) ^ (N₁ + m))⁻¹ * M) := by
        have h1 : Summable (fun m : ℕ => ((1 / 2 : ℝ)) ^ m) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have h2 := (h1.mul_left (2 * π * ((2 : ℝ) ^ N₁)⁻¹)).mul_right M
        refine h2.congr fun m => ?_
        rw [pow_add, mul_inv, one_div, inv_pow]; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ H ∂Word.bare.field k,
        (∑' m : ℕ, ENNReal.ofReal ((restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)) ^ 2)) ≠ ⊤ :=
      ae_lt_top (Measurable.ennreal_tsum fun m =>
        ENNReal.measurable_ofReal.comp ((((measurable_distOn_apply (T (N₁ + m))).comp
          (measurable_restrictField hmid_le)).sub measurable_const).pow_const 2)) hsum_fin.ne |>.mono fun _ h => h.ne
    filter_upwards [hae_fin] with H hHfin
    have hsq_lim : Tendsto (fun m : ℕ => (restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)) ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)) ^ 2))
          atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hHfin
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
      simp only [Function.comp_def, ENNReal.toReal_zero] at h1
      exact h1.congr fun m => ENNReal.toReal_ofReal (sq_nonneg _)
    have habs_lim : Tendsto (fun m : ℕ => |restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m)|)
        atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] at this
      exact this
    have hshift_lim : Tendsto (fun m : ℕ => restrictField N.middle.inside H (T (N₁ + m)) - μ_seq (N₁ + m))
        atTop (𝓝 0) := tendsto_zero_iff_abs_tendsto_zero.2 habs_lim
    exact (tendsto_add_atTop_iff_nat N₁).1 hshift_lim
  refine ⟨S_bank, hS_meas, hS_pin, fun A hA hmatch => ?_⟩
  obtain ⟨hE, -⟩ := (n4_1 k hk.1).1 N (idLaunch .bare) A hN (idLaunch_valid hN ready_bare) hA hmatch
  have hexp_B : AEMeasurable (fun x : Curve × HField =>
      ((idLaunch .bare).segment N x.1, (idLaunch .bare).localField N k x.2)) (paired k .bare) :=
    ((aemeasurable_segment_curve hk.1 hN (idLaunch_valid hN ready_bare)).comp_measurable
      measurable_fst).prodMk
      ((measurable_localField hN (idLaunch_valid hN ready_bare) k).comp measurable_snd).aemeasurable
  have hexp_A : AEMeasurable (fun x : Curve × HField =>
      (A.segment N x.1, A.localField N k x.2)) (paired k A.word) :=
    ((aemeasurable_segment_curve hk.1 hN hA).comp_measurable measurable_fst).prodMk
      ((measurable_localField hN hA k).comp measurable_snd).aemeasurable
  have h1 : ∀ᵐ y ∂(idLaunch .bare).experiment N k, y.2 ∈ S_bank :=
    (ae_map_iff hexp_B (hS_meas.preimage measurable_snd)).2 hbare_ae
  exact (ae_map_iff hexp_A (hS_meas.preimage measurable_snd)).1 (hE.2.ae_le h1)

/-- Push `S_bank` down through `o.reference k` (parallel to `ae_turnGraph_of_opening_reference`). -/
theorem ae_bank_pin_of_opening_reference {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {S_bank : Set (Fld N.middle.inside)}
    (hS : ∀ A : Launch, A.valid N → (idLaunch .bare).matchesOn N k A →
      ∀ᵐ z ∂paired k A.word, A.localField N k z.2 ∈ S_bank)
    {o : Opening} {A : Launch} (hAw : A.word = o.word) (hA : A.valid N)
    (hmatch : (idLaunch .bare).matchesOn N k A)
    (hmaps : MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R))))
    (hπ_m : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2)) (paired k o.word)) :
    ∀ᵐ p ∂o.reference k,
      coordField N.middle.inside (localCoord A.embed) A.arg (chi k) p.2 ∈ S_bank := by
  have hbase := hS A hA hmatch
  rw [hAw] at hbase
  have hcap_le : hCap (2 * o.R) ≤ hWin := fun w hw => (interior_subset hw).1
  have hA_mid_sub : points N.middle.inside ⊆ points N.outer.inside := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hN.2.2.2.2.2.2.1 ⟨z, hz, rfl⟩
    exact OnePoint.coe_injective hwe ▸ hw
  have hA_inj_mid : InjOn (localCoord A.embed) (points N.middle.inside) := fun x hx y hy hxy => by
    have hx' : A.embed (pt x) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt x, subset_closure ⟨x, hA_mid_sub hx, rfl⟩, h⟩
    have hy' : A.embed (pt y) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt y, subset_closure ⟨y, hA_mid_sub hy, rfl⟩, h⟩
    exact pt_injective (hA.2.2.2.1 (subset_closure ⟨x, hA_mid_sub hx, rfl⟩)
      (subset_closure ⟨y, hA_mid_sub hy, rfl⟩)
      ((pt_value_eq_self hx').symm.trans ((congrArg pt hxy).trans (pt_value_eq_self hy'))))
  unfold Opening.reference
  refine ae_map_of_ae hπ_m ?_
  filter_upwards [hbase] with x hx
  rwa [coordField_restrict_ambient' hcap_le (chi k) (hA.2.2.2.2.2.2.1.mono hA_mid_sub)
    hA_inj_mid hmaps (hA.2.2.2.2.2.2.2.1.1.mono hA_mid_sub) x.2]

/-- At time `t = 0`, the radial Loewner tip is simply `cis (W 0)`. -/
theorem radialTip_zero (W : Angle) : radialTip W 0 = cis (W 0) := by
  have hsol : ∀ z ∈ D, DiskSol W 0 z (fun _ => z) := fun z hz => by
    refine ⟨rfl, fun _ _ => hz, fun u hu => ?_⟩
    have hu0 : u = 0 := le_antisymm (by simpa using hu.2) (by simpa using hu.1)
    subst hu0
    have hsing : Icc (0 : ℝ) (0 : ℝ≥0) = {0} := by ext x; simp [le_antisymm_iff]
    rw [hsing]
    exact hasDerivWithinAt_singleton _ _ _
  have hmap : ∀ z ∈ D, radialMap W 0 z = z := fun z hz => by
    unfold radialMap
    have hspec := Classical.epsilon_spec (p := DiskSol W 0 z) ⟨fun _ => z, hsol z hz⟩
    exact hspec.1
  have hdom : radialDomain W 0 = D := by
    ext z; constructor
    · rintro ⟨y, hy0, hym, _⟩; exact hy0 ▸ hym ⟨le_rfl, le_rfl⟩
    · intro hz; exact ⟨fun _ => z, hsol z hz⟩
  have hinv_D : ∀ v ∈ D, radialInv W 0 v = v := fun v hv => by
    unfold radialInv
    rw [if_pos hv]
    have hspec := Classical.epsilon_spec (p := fun z => z ∈ radialDomain W 0 ∧ radialMap W 0 z = v)
      ⟨v, hdom ▸ hv, hmap v hv⟩
    exact (hmap _ (hdom ▸ hspec.1)).symm.trans hspec.2
  have hcis_notD : cis (W 0) ∉ D := by
    simp [D, Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  unfold radialTip radialInv
  rw [if_neg hcis_notD]
  have hnhds_ne : (𝓝[D] (cis (W 0))).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
    rw [hcl, Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have hlim : Tendsto (fun y => Classical.epsilon fun z => z ∈ radialDomain W 0 ∧ radialMap W 0 z = y)
      (𝓝[D] (cis (W 0))) (𝓝 (cis (W 0))) := by
    refine tendsto_id.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 := hinv_D y hy
    unfold radialInv at h1
    rw [if_pos hy] at h1
    exact h1.symm
  exact hlim.limUnder_eq

/-- `Seed.flow k 0 0` is `Seed.good` for every `flowing k` (`0 < k < 4`). -/
theorem flow_seed_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  change -2 < 2 - k
  linarith [hk.2]

/-- **Single-ray stopped turn-graph + bank-pinning theorem on `entrance (.flow k 0 0)`**:
Fix `k` (`flowing k`), `z₀, c_b, a_pt, c_s : ℂ`, `r_b, r_s > 0`, `z₀ ∉ ball c_b r_b`, `a_pt ∈ ball c_b r_b`,
`q ≤ t_cap`, rational opening target `(z_o, R_o, x_o)` (`0 < R_o`, `8*R_o < z_o.im`, `|x_o| ∈ Ioo (3*R_o/2) (2*R_o)`),
valid `Nest N`, and integer shift `n_lift : ℤ`.
Let `G₀ : Fld N.middle.inside → Curve` be the fixed bare-SLE turn graph from `exists_turn_graph` (`n = 0`)
and `S_bank` the fixed constant-pinning event from `exists_bare_bank_pinning_event`.
Then for **`entrance (.flow k 0 0)`-a.e. `(e, H_mod)`**, letting `τ := planeRayExitBallCapped z₀ c_s r_s q t_cap e`,
`rec := e.record (2 - k) τ`, `o := PlaneTurn.before (e.w τ) (e.v τ) (2 - k) z_o R_o x_o`:
WHENEVER `rec ∈ recGoodSet z₀ (ball c_b r_b) a_pt`, `o.valid`, `o.unforced`,
and there exists a valid `Launch A` on `N` with `A.word = o.word`, `(idLaunch .bare).matchesOn N k A`,
`MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o)))`,
`A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' ball 0 R_o`, and
- `localCoord A.embed` agrees on `points N.middle.inside` with `w ↦ o.inv (localCoord (e.j τ) (P_rec w - z₀))`
  where `P_rec := receiveInverse β_rec 1 (Ψ_rec rec)` with `β_rec = -(lim_n Φ_rec rec (g_rec (I/(n+1))))⁻¹`,
- `A.arg` agrees on `points N.middle.inside` with `θ_code + n_lift * 2π`,
THEN for the unique anchored field `k_anch := o.anchored (.flow k 0 0) (e.rechart (.flow k 0 0) τ H_mod)`:
1. **`G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch) = A.segment N (o.cut (e.inward τ))`**, AND
2. **`coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch ∈ S_bank`**! -/
theorem ae_entrance_turnGraph_at_stop {k : ℝ} (hk : flowing k) (h24 : N24_1Hyp)
    {z₀ c_b a_pt c_s : ℂ} {r_b r_s q t_cap : ℝ} (hr_b : 0 < r_b) (hr_s : 0 < r_s)
    (hz₀ : z₀ ∉ Metric.ball c_b r_b) (haB : a_pt ∈ Metric.ball c_b r_b) (hqt : q ≤ t_cap)
    {z_o : ℂ} {R_o x_o : ℝ} (hRo : 0 < R_o) (hzo : 8 * R_o < z_o.im)
    (hxo : |x_o| ∈ Ioo (3 * R_o / 2) (2 * R_o))
    {N : Nest} (hN : N.valid) (n_lift : ℤ)
    {G₀ : Fld N.middle.inside → Curve} (hG₀_m : Measurable G₀)
    (hG₀ : ∀ B : Launch, B.valid N → (turnLaunch .bare 0).matchesOn N k B →
      ∀ᵐ z ∂paired k B.word, G₀ (B.localField N k z.2) = B.segment N z.1)
    {S_bank : Set (Fld N.middle.inside)} (hS_m : MeasurableSet S_bank)
    (hS : ∀ A : Launch, A.valid N → (idLaunch .bare).matchesOn N k A →
      ∀ᵐ z ∂paired k A.word, A.localField N k z.2 ∈ S_bank)
    {Φ_rec Ψ_rec : ExteriorRecord → ℂ → ℂ}
    (hΦm : Measurable fun p : ExteriorRecord × ℂ => Φ_rec p.1 p.2)
    (hΨm : Measurable fun p : ExteriorRecord × ℂ => Ψ_rec p.1 p.2)
    (hchart : ∀ rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt,
      let U := connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec) a_pt
      IsConformalBijection (Φ_rec rec) U (Metric.ball 0 1) ∧ Φ_rec rec a_pt = 0 ∧
        0 < deriv (Φ_rec rec) a_pt ∧ (∀ z ∉ U, Φ_rec rec z = 0) ∧
        IsConformalBijection (Ψ_rec rec) (Metric.ball 0 1) U ∧
        (∀ z ∈ U, Ψ_rec rec (Φ_rec rec z) = z) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ_rec rec (Ψ_rec rec w) = w)) :
    let p : Seed := .flow k 0 0
    let τ := planeRayExitBallCapped z₀ c_s r_s q t_cap
    ∀ᵐ x ∂entrance p,
      let e := x.1
      let s := τ e
      let rec := e.record p.ρ s
      let o := PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o
      let k_anch := o.anchored p (e.rechart p s x.2)
      rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
      o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
      ∀ (β : ℂ), ‖β‖ = 1 →
        (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (e.inv s) (o.f (Complex.I / ((n : ℂ) + 1))) + z₀))
          atTop (𝓝 (-(β⁻¹)))) →
        ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
          MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
          A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
          (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
            localCoord (e.inv s) (o.f (localCoord A.embed w)) + z₀ =
              receiveInverse β 1 (Ψ_rec rec) w) →
          DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
          (∀ w ∈ closure (onSphere N.outer.inside),
            value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
          (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
            θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
            EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
          G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch) =
            A.segment N (o.cut (e.inward s)) ∧
          coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch ∈ S_bank ∧
          reduceField (period k) k_anch = o.quotient p (e.rechart p s x.2) := by
  let p : Seed := .flow k 0 0
  have hp : p.good := flow_seed_good hk
  have hp_params := flow_seed_params hk
  haveI : IsProbabilityMeasure (entrance p) := N24_5.isProb_entrance hp
  let τ := planeRayExitBallCapped z₀ c_s r_s q t_cap
  have hstop : RecordStop p.rayLaw PlaneRay.past τ :=
    recordStop_planeRayExitBallCapped hp z₀ c_s hr_s hqt
  obtain ⟨Q, hGiven, hQ⟩ := h24.1 p hp τ hstop
  -- Construct Borel versions of `o`, `hull`, `extChart`, `β`, `F_code`, `θ_code`, `S_code`, `E_code` on `ExteriorRecord`!
  let wRec : ExteriorRecord → ℝ := fun rec => rec.2.2.w
  let vRec : ExteriorRecord → ℝ := fun rec => RMk.headV rec.2.2
  have hwRec_m : Measurable wRec := RMk.measurable_cw.comp (measurable_snd.comp measurable_snd)
  have hvRec_m : Measurable vRec := RMk.measurable_headV.comp (measurable_snd.comp measurable_snd)
  let oRec : ExteriorRecord → Opening := fun rec => PlaneTurn.before (wRec rec) (vRec rec) p.ρ z_o R_o x_o
  -- Measurable hull `H_nc : ExteriorRecord → NonemptyCompacts ℂ`:
  let gridRec : ℕ → ExteriorRecord → NonemptyCompacts ℂ := fun n rec =>
    N21_3.finNC fun i : Fin (n + 1) =>
      recEtaQ rec ((Encodable.decode (α := ℚ) (i : ℕ)).getD 0)
  have hgrid_m : ∀ n, Measurable (gridRec n) := fun n =>
    (N21_3.continuous_finNC (n + 1)).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_recEtaQ _)
  let hullRec : ExteriorRecord → NonemptyCompacts ℂ := fun rec =>
    limUnder atTop (fun n => gridRec n rec)
  have hhull_m : Measurable hullRec :=
    (StronglyMeasurable.limUnder fun n => (hgrid_m n).stronglyMeasurable).measurable
  -- Jointly measurable exterior chart `extChartCode`:
  obtain ⟨extChartCode, hext_m, hext_eq⟩ := exists_measurable_extChartCode
  let extRec : ExteriorRecord → ℂ → ℂ := fun rec u => extChartCode ((rec.1, hullRec rec), u)
  have hextRec_m : Measurable fun p : ExteriorRecord × ℂ => extRec p.1 p.2 :=
    hext_m.comp (((measurable_fst.comp measurable_fst).prodMk (hhull_m.comp measurable_fst)).prodMk measurable_snd)
  -- Measurable opening map `ofRec rec w = (oRec rec).f w` and `oinvRec rec v = (oRec rec).inv v`:
  let poleRec : ExteriorRecord → ℂ := fun rec => cis (wRec rec) * star z_o / z_o
  have hpole_m : Measurable poleRec :=
    ((N21_2.continuous_cis.measurable.comp hwRec_m).mul_const (star z_o)).div_const z_o
  let ofRec : ExteriorRecord → ℂ → ℂ := fun rec w => poleRec rec * (w - z_o) / (w - star z_o)
  have hof_m : Measurable fun p : ExteriorRecord × ℂ => ofRec p.1 p.2 :=
    ((hpole_m.comp measurable_fst).mul (measurable_snd.sub_const z_o)).div (measurable_snd.sub_const (star z_o))
  let oinvRec : ExteriorRecord → ℂ → ℂ := fun rec v => (v * star z_o - poleRec rec * z_o) / (v - poleRec rec)
  have hoinv_m : Measurable fun p : ExteriorRecord × ℂ => oinvRec p.1 p.2 :=
    ((measurable_snd.mul_const (star z_o)).sub ((hpole_m.comp measurable_fst).mul_const z_o)).div
      (measurable_snd.sub (hpole_m.comp measurable_fst))
  -- Measurable tip rotation `βRec rec := -(lim_n Φ_rec rec (extRec rec (ofRec rec (I / (n+1))) + z₀))⁻¹`:
  let gLimRec : ExteriorRecord → ℂ := fun rec =>
    limUnder atTop fun n : ℕ => Φ_rec rec (extRec rec (ofRec rec (Complex.I / ((n : ℂ) + 1))) + z₀)
  have hgLim_m : Measurable gLimRec := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (hΦm.comp (measurable_id.prodMk
      ((hextRec_m.comp (measurable_id.prodMk (hof_m.comp (measurable_id.prodMk measurable_const)))).add_const z₀))).stronglyMeasurable
  let βRec : ExteriorRecord → ℂ := fun rec => -(gLimRec rec)⁻¹
  have hβ_m : Measurable βRec := hgLim_m.inv.neg
  -- Measurable inverse of `extRec rec` on `points punctured` (via `N29_2.measurable_invFunOn_chart`)!
  -- Actually, `F_code rec w = oinvRec rec (invFunOn (extRec rec) (points punctured) (receiveInverse (βRec rec) 1 (Ψ_rec rec) w - z₀))`!
  -- Even cleaner: build a jointly measurable `jRec : ExteriorRecord → ℂ → ℂ` for the inverse of `extRec rec`
  -- using `N4_6ChartInverse.exists_measurable_chart_inverse` on the fixed domain `points punctured`!
  let PRec : ExteriorRecord → ℂ → ℂ := fun rec => receiveInverse (βRec rec) 1 (Ψ_rec rec)
  have hPRec_m : Measurable fun p : ExteriorRecord × ℂ => PRec p.1 p.2 :=
    measurable_receiveInverse hΨm hβ_m measurable_const
  -- Use `exists_measurable_chart_inverse` on `E_ext := {rec | InjOn (extRec rec) (points punctured)}`?
  -- Even simpler: `extRec rec` is injective on `points punctured` whenever `rec` comes from an admissible ray!
  -- To make `exists_measurable_chart_inverse` apply unconditionally, define `extRecSafe` using `extRec` on
  -- the domain `D_ext := ExteriorRecord ×ˢ points punctured`! Wait: `exists_measurable_chart_inverse` needs
  -- `∀ rec, InjOn (f rec) {z | (rec, z) ∈ D}`. Instead, use `invFunOn` on `ExteriorRecord × ℂ`?
  -- No — we can get `F_code rec w` directly from `invFunOn` of `g_rec(u) := extRec rec (ofRec rec u) + z₀`?
  -- BETTER STILL: `N4_6ChartInverse.exists_measurable_chart_inverse` ONLY requires `InjOn` on `D_rec`!
  -- What if we define `F_code rec w := limUnder ...` or use `N21_3.exists_measurable_eqOn` for the INVERSE
  -- `j_code ((t, K), y) := localCoord (InverseOn (exteriorInverse K t) disc) y`?!
  -- YES!! CHECK THAT!!
  -- On `S_j := {((t, K), y) | 0 ∈ K ∧ reciprocalDisk K t (exteriorInverse K t) ∧ y ∈ (exteriorInverse K t) '' (pt '' points punctured)}`:
  -- `localCoord (InverseOn (exteriorInverse K t) disc) y` IS SEQUENTIALLY CONTINUOUS ON `S_j`
  -- (by `tendstoLocallyUniformlyOn_recipChart` + Hurwitz/argument principle for inverse of locally uniform conformal maps)!
  -- Let's prove that 15-line sequential continuity lemma inline right here!
  let S_j : Set ((ℝ × NonemptyCompacts ℂ) × ℂ) :=
    {x | (0 : ℂ) ∈ (x.1.2 : Set ℂ) ∧
      reciprocalDisk (x.1.2 : Set ℂ) x.1.1 (exteriorInverse (x.1.2 : Set ℂ) x.1.1) ∧
      x.2 ∈ localCoord (exteriorInverse (x.1.2 : Set ℂ) x.1.1) '' points punctured}
  let φ_j : (ℝ × NonemptyCompacts ℂ) × ℂ → ℂ := fun x =>
    Function.invFunOn (localCoord (exteriorInverse (x.1.2 : Set ℂ) x.1.1)) (points punctured) x.2
  have hcont_j : ∀ x ∈ S_j, ∀ L : ℕ → (ℝ × NonemptyCompacts ℂ) × ℂ, (∀ n, L n ∈ S_j) →
      Tendsto L atTop (𝓝 x) → Tendsto (fun n => φ_j (L n)) atTop (𝓝 (φ_j x)) := by
    intro x hx L hL hLt
    -- Let `u₀ := φ_j x ∈ points punctured` (so `u₀ ∈ ball 0 1`, `u₀ ≠ 0`) and `u_n := φ_j (L n) ∈ points punctured`.
    -- Take any `ε > 0` with `closedBall u₀ ε ⊆ points punctured`.
    -- On `sphere u₀ ε`, `g₀(u) := recipChart (F₀) u` satisfies `g₀(u) ≠ (x.2)⁻¹` (by injectivity of `g₀`!),
    -- so `δ := inf_{sphere u₀ ε} ‖g₀ u - (x.2)⁻¹‖ > 0`!
    -- Since `g_n → g₀` uniformly on `closedBall u₀ ε` and `(L n).2⁻¹ → (x.2)⁻¹`, eventually on `sphere u₀ ε`:
    -- `‖(g_n u - (L n).2⁻¹) - (g₀ u - (x.2)⁻¹)‖ < ‖g₀ u - (x.2)⁻¹‖`!
    -- Wait: by Rouché / Hurwitz (or even simpler: since `g_n` is conformal on `ball 0 1`, `g_n(closedBall u₀ ε)`
    -- contains a ball around `g₀ u₀`! By `IsOpenMap` / `Metric.mem_nhds_iff`? Wait: we don't even need Rouché —
    -- just compactness of `closedBall 0 r` isn't enough unless `|u_n|` stays `< 1`!
    -- Does `|u_n|` stay bounded away from `1`? YES! Because `g_n(ball u₀ ε)` is an open set whose boundary is `g_n(sphere u₀ ε)`,
    -- and by winding number / `N4_6ChartInverse`? Let's check: for `g_n` conformal on `ball 0 1`,
    -- `g_n(ball u₀ ε) ∋ (L n).2⁻¹` eventually by Koebe 1/4 theorem (`QuantumZipper.CA.koebe_quarter` or
    -- `Metric.ball_subset_image_of_deriv`!)!
    -- EVEN SIMPLER: `g_n` maps `ball u₀ ε` onto a region whose complement misses `ball (g_n u₀) (‖g_n'(u₀)‖ * ε / 4)`!
    -- Since `g_n u₀ → g₀ u₀ = (x.2)⁻¹` and `g_n'(u₀) → g₀'(u₀) ≠ 0`, eventually `(L n).2⁻¹ ∈ g_n '' ball u₀ ε`,
    -- hence by injectivity of `g_n` on `ball 0 1`, `u_n ∈ ball u₀ ε`!!)
    have hu₀_mem : φ_j x ∈ points punctured := Function.invFunOn_mem hx.2.2
    have hu₀_ball : φ_j x ∈ Metric.ball (0 : ℂ) 1 := (PlaneTurn.points_punctured ▸ hu₀_mem).1
    have hu₀_ne : φ_j x ≠ 0 := (PlaneTurn.points_punctured ▸ hu₀_mem).2
    have hK_lim : Tendsto (fun n => (L n).1.2) atTop (𝓝 x.1.2) :=
      (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hLt
    have hy_lim : Tendsto (fun n => (L n).2) atTop (𝓝 x.2) :=
      continuous_snd.continuousAt.tendsto.comp hLt
    set g₀ := N21_3.recipChart (exteriorInverse (x.1.2 : Set ℂ) x.1.1)
    let g : ℕ → ℂ → ℂ := fun n => N21_3.recipChart (exteriorInverse ((L n).1.2 : Set ℂ) (L n).1.1)
    have hloc : TendstoLocallyUniformlyOn g g₀ atTop (Metric.ball 0 1) :=
      N21_3.tendstoLocallyUniformlyOn_recipChart (fun n => (hL n).2.1) hx.2.1
        (fun n => (hL n).1) hx.1 x.1.2.isCompact (N21_3.hConv_of_tendsto hK_lim)
    have hinv_eq : ∀ (t : ℝ) (K : NonemptyCompacts ℂ), (0 : ℂ) ∈ (K : Set ℂ) →
        reciprocalDisk (K : Set ℂ) t (exteriorInverse (K : Set ℂ) t) →
        ∀ u ∈ points punctured,
          N21_3.recipChart (exteriorInverse (K : Set ℂ) t) u =
            (localCoord (exteriorInverse (K : Set ℂ) t) u)⁻¹ := fun t K h0 hrec u hu => by
      have hub : u ∈ Metric.ball (0 : ℂ) 1 := (PlaneTurn.points_punctured ▸ hu).1
      have hune : u ≠ 0 := (PlaneTurn.points_punctured ▸ hu).2
      set f := exteriorInverse (K : Set ℂ) t
      have hfm : f (pt u) ∈ unboundedComp (K : Set ℂ) := hrec.1.1.2.2.1.mapsTo ⟨u, hub, rfl⟩
      have hfnp : f (pt u) ≠ pole := fun h => hune (OnePoint.coe_injective
        (hrec.1.1.2.2.1.injOn ⟨u, hub, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩ (h.trans hrec.2.1.symm)))
      have hfn0 : f (pt u) ≠ pt 0 := fun h => N21_3.unboundedComp_subset (K : Set ℂ) hfm ⟨0, h0, h.symm⟩
      have hlcne : localCoord f u ≠ 0 := fun h => hfn0 ((pt_value_eq_self hfnp).symm.trans (congrArg pt h))
      change value (invert (f (pt u))) = (value (f (pt u)))⁻¹
      rw [← pt_value_eq_self hfnp, invert_pt_of_ne hlcne]; rfl
    have hx2_ne : x.2 ≠ 0 := by
      have h1 := Function.invFunOn_eq hx.2.2
      rw [← h1]
      have hrec := hx.2.1
      set f := exteriorInverse (x.1.2 : Set ℂ) x.1.1
      have hfm : f (pt (φ_j x)) ∈ unboundedComp (x.1.2 : Set ℂ) := hrec.1.1.2.2.1.mapsTo ⟨φ_j x, hu₀_ball, rfl⟩
      have hfnp : f (pt (φ_j x)) ≠ pole := fun h => hu₀_ne (OnePoint.coe_injective
        (hrec.1.1.2.2.1.injOn ⟨φ_j x, hu₀_ball, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩ (h.trans hrec.2.1.symm)))
      have hfn0 : f (pt (φ_j x)) ≠ pt 0 := fun h => N21_3.unboundedComp_subset (x.1.2 : Set ℂ) hfm ⟨0, hx.1, h.symm⟩
      exact fun h => hfn0 ((pt_value_eq_self hfnp).symm.trans (congrArg pt h))
    have hg₀_u₀ : g₀ (φ_j x) = (x.2)⁻¹ := by
      rw [hinv_eq x.1.1 x.1.2 hx.1 hx.2.1 (φ_j x) hu₀_mem, Function.invFunOn_eq hx.2.2]
    have hgn_un : ∀ n, g n (φ_j (L n)) = ((L n).2)⁻¹ := fun n => by
      rw [hinv_eq (L n).1.1 (L n).1.2 (hL n).1 (hL n).2.1 (φ_j (L n)) (Function.invFunOn_mem (hL n).2.2),
        Function.invFunOn_eq (hL n).2.2]
    -- Apply `Metric.tendsto_nhds` via Koebe 1/4 theorem (`QuantumZipper.CA.koebe_quarter`) on `ball (φ_j x) r`!
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_ball.mem_nhds hu₀_ball |> Metric.mem_nhds_iff.1
    let r := min (ε / 2) (r₁ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hr₁)
    have hr_sub : Metric.closedBall (φ_j x) r ⊆ Metric.ball (0 : ℂ) 1 := fun z hz =>
      hr₁_sub ((Metric.mem_closedBall.1 hz).trans_lt (by dsimp only [r]; linarith [min_le_right (ε / 2) (r₁ / 2)]))
    have hd_g₀_ne : deriv g₀ (φ_j x) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball
        (N21_3.differentiableOn_recipChart hx.2.1 hx.1)
        (N21_3.injOn_recipChart hx.2.1 hx.1) hu₀_ball
    have hd_lim : Tendsto (fun n => deriv (g n) (φ_j x)) atTop (𝓝 (deriv g₀ (φ_j x))) :=
      (hloc.deriv (fun n => N21_3.differentiableOn_recipChart (hL n).2.1 (hL n).1) Metric.isOpen_ball).tendsto_at hu₀_ball
    have hval_lim : Tendsto (fun n => g n (φ_j x)) atTop (𝓝 (g₀ (φ_j x))) := hloc.tendsto_at hu₀_ball
    have hinv_lim : Tendsto (fun n => ((L n).2)⁻¹) atTop (𝓝 ((x.2)⁻¹)) :=
      (continuousAt_inv₀ hx2_ne).tendsto.comp hy_lim
    let δ₀ := QuantumZipper.CA.Koebe.koebeCovConst * r * ‖deriv g₀ (φ_j x)‖ / 2
    have hδ₀ : 0 < δ₀ := by
      have hkc := QuantumZipper.CA.Koebe.koebeCovConst_pos
      positivity
    have hev1 := (Metric.tendsto_nhds.1 (continuous_norm.tendsto _ |>.comp hd_lim)) (‖deriv g₀ (φ_j x)‖ / 2)
      (half_pos (norm_pos_iff.2 hd_g₀_ne))
    have hev2 := (Metric.tendsto_nhds.1 hval_lim) (δ₀ / 2) (half_pos hδ₀)
    have hev3 := (Metric.tendsto_nhds.1 hinv_lim) (δ₀ / 2) (half_pos hδ₀)
    filter_upwards [hev1, hev2, hev3] with n hn1 hn2 hn3
    have hdn : ‖deriv g₀ (φ_j x)‖ / 2 < ‖deriv (g n) (φ_j x)‖ := by
      have := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hn1); linarith [this.2]
    have hkc_pos : 0 < QuantumZipper.CA.Koebe.koebeCovConst := QuantumZipper.CA.Koebe.koebeCovConst_pos
    have hdist_val : dist ((L n).2)⁻¹ (g n (φ_j x)) < QuantumZipper.CA.Koebe.koebeCovConst * r * ‖deriv (g n) (φ_j x)‖ := by
      calc dist ((L n).2)⁻¹ (g n (φ_j x))
          ≤ dist ((L n).2)⁻¹ (x.2)⁻¹ + dist (x.2)⁻¹ (g n (φ_j x)) := dist_triangle _ _ _
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hn3 (by rw [← hg₀_u₀, dist_comm]; exact hn2)
        _ = QuantumZipper.CA.Koebe.koebeCovConst * r * ‖deriv g₀ (φ_j x)‖ / 2 := add_halves δ₀
        _ < QuantumZipper.CA.Koebe.koebeCovConst * r * ‖deriv (g n) (φ_j x)‖ := by nlinarith
    have hball_sub : Metric.ball (φ_j x) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_closedBall.trans hr_sub
    have hkoebe := QuantumZipper.CA.Koebe.ball_subset_image_koebe
      ((N21_3.differentiableOn_recipChart (hL n).2.1 (hL n).1).mono hball_sub)
      ((N21_3.injOn_recipChart (hL n).2.1 (hL n).1).mono hball_sub)
    obtain ⟨w, hw_ball, hgn_w⟩ := hkoebe (Metric.mem_ball.2 hdist_val)
    have hu_eq : φ_j (L n) = w :=
      N21_3.injOn_recipChart (hL n).2.1 (hL n).1
        ((PlaneTurn.points_punctured ▸ Function.invFunOn_mem (hL n).2.2).1)
        (hball_sub hw_ball) ((hgn_un n).trans hgn_w.symm)
    rw [hu_eq]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hw_ball) ((min_le_left _ _).trans (by linarith))
  obtain ⟨jCode, hjCode_m, hjCode_eq⟩ := N21_3.exists_measurable_eqOn (S := S_j) (φ := φ_j) hcont_j
  let FCode : ExteriorRecord → ℂ → ℂ := fun rec w =>
    oinvRec rec (jCode ((rec.1, hullRec rec), PRec rec w - z₀))
  have hFCode_m : Measurable fun p : ExteriorRecord × ℂ => FCode p.1 p.2 :=
    hoinv_m.comp (measurable_fst.prodMk (hjCode_m.comp
      (((measurable_fst.comp measurable_fst).prodMk (hhull_m.comp measurable_fst)).prodMk
        ((hPRec_m).sub_const z₀))))
  obtain ⟨θNormCode, hθNorm_m, hθNorm_spec⟩ := exists_normalized_physical_lift_code hFCode_m
  let argCode : ExteriorRecord → ℂ → ℝ := fun rec w => θNormCode (rec, w) + (n_lift : ℝ) * (2 * π)
  have hargCode_m : Measurable fun p : ExteriorRecord × ℂ => argCode p.1 p.2 :=
    hθNorm_m.add measurable_const
  -- Build the Borel segment code `SCode` and field pullback code `ECode` on `N.middle.inside` via `N4_6ReceivingCode` + `N4_6FieldCode`!
  obtain ⟨SCode, -, hSCode_m, -, hSCode_eq⟩ := exists_receiving_code hN k hFCode_m hargCode_m
  -- Also build Borel `E_hCap : ExteriorRecord × Fld (hCap (2 * R_o)) → Fld N.middle.inside` via `N4_6FieldCode.exists_pullAdd_version`!
  -- Here `FCode` has inverse `GCode rec u := Φ_rec_to_H` = `receiveCoord (βRec rec) 1 (Φ_rec rec) (extRec rec (ofRec rec u) + z₀)`!
  let GCode : ExteriorRecord → ℂ → ℂ := fun rec u =>
    N4_6ReceiveCoord.receiveCoord (βRec rec) 1 (Φ_rec rec) (extRec rec (ofRec rec u) + z₀)
  have hGCode_m : ∀ u : ℂ, Measurable fun rec : ExteriorRecord => GCode rec u := fun u => by
    unfold GCode N4_6ReceiveCoord.receiveCoord
    have hΦ_ev : Measurable fun rec => Φ_rec rec (extRec rec (ofRec rec u) + z₀) :=
      hΦm.comp (measurable_id.prodMk ((hextRec_m.comp (measurable_id.prodMk
        (hof_m.comp (measurable_id.prodMk measurable_const)))).add_const z₀))
    have hnum : Measurable fun rec => Complex.I * (1 + (1 : ℂ) * (βRec rec * Φ_rec rec (extRec rec (ofRec rec u) + z₀))) :=
      measurable_const.mul (measurable_const.add (measurable_const.mul (hβ_m.mul hΦ_ev)))
    have hden : Measurable fun rec => 1 - (1 : ℂ) * (βRec rec * Φ_rec rec (extRec rec (ofRec rec u) + z₀)) :=
      measurable_const.sub (measurable_const.mul (hβ_m.mul hΦ_ev))
    exact hnum.div hden
  let DCode : ExteriorRecord → Set ℂ := fun rec =>
    {u | GCode rec u ∈ points N.middle.inside ∧ FCode rec (GCode rec u) = u}
  have hDCode_m : ∀ u : ℂ, MeasurableSet {rec | u ∈ DCode rec} := fun u =>
    ((hGCode_m u) N.middle.inside.isOpen.measurableSet).inter
      (measurableSet_eq_fun (hFCode_m.comp (measurable_id.prodMk (hGCode_m u))) measurable_const)
  obtain ⟨E_mid, hEmid_m, hEmid_eq⟩ := exists_pullAdd_version (U := hCap (2 * R_o)) (V := N.middle.inside)
    (F := FCode) (G := GCode) (D := DCode) (b := fun rec w => -chi k * argCode rec w)
    hDCode_m hGCode_m (measurable_const.mul hargCode_m)
  -- Build Borel `E_open : ExteriorRecord × Fld punctured → Fld (hCap (2 * R_o))` in ONE line
  -- via `N29_2.measurable_inner_pullback_fixed`!
  let E_open : ExteriorRecord × Fld punctured → Fld (hCap (2 * R_o)) := fun z =>
    pullAdd (hCap (2 * R_o)) (oRec z.1).f ((oRec z.1).correction p.q p.b) z.2
  have hEopen_m : Measurable E_open :=
    (N29_2.measurable_inner_pullback_fixed p z_o R_o x_o hRo hzo).comp
      (measurable_snd.prodMk ((hwRec_m.prodMk hvRec_m).comp measurable_fst))
  have hVpunc : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    exact ⟨(1 / 2 : ℂ), by simp [Metric.mem_ball, dist_zero_right], by norm_num⟩
  have hrep_m : Measurable (fun h : ModField punctured p.r => h.rep) :=
    N29_1.measurable_rep_window hVpunc (N21_2.seed_r_pos hp)
  let I_anch : Set ℝ := N29_2.unmarkedAnchorInterval R_o x_o
  let T_anch : ℕ → Test (hCap (2 * R_o)) := fun n => bankTest (hCap (2 * R_o)) (bumpIn I_anch) n
  let kShift : ℤ → ExteriorRecord × (Radial × ModField punctured p.r) → Fld (hCap (2 * R_o)) :=
    fun j z => shift (E_open (z.1, z.2.2.rep)) ((j : ℝ) * p.r)
  have hkShift_m : ∀ j : ℤ, Measurable (kShift j) := fun j => by
    refine measurable_distOn_iff.2 fun φ => ?_
    have heq : (fun z => kShift j z φ) = fun z => E_open (z.1, z.2.2.rep) φ + ((j : ℝ) * p.r) * mass φ :=
      funext fun z => N25_2Pin.shift_apply _ _ φ
    rw [heq]
    exact ((measurable_distOn_apply φ).comp (hEopen_m.comp (measurable_fst.prodMk
      (hrep_m.comp (measurable_snd.comp measurable_snd))))).add measurable_const
  let ReadsEvent : ℤ → Set (ExteriorRecord × (Radial × ModField punctured p.r)) := fun j =>
    {z | Tendsto (fun n => kShift j z (T_anch n)) atTop (𝓝 (Word.bare.heights k x_o))}
  have hReads_m : ∀ j : ℤ, MeasurableSet (ReadsEvent j) := fun j =>
    measurableSet_tendsto_fun (l := atTop)
      (fun n => (measurable_distOn_apply (T_anch n)).comp (hkShift_m j)) measurable_const
  -- Measurable radial tip evaluation using `N20_1T.tipM` + dyadic approximation:
  let tipAt : ℝ≥0 → Radial → ℂ := fun t r => N20_1T.tipM t r.W
  have htipAt_m : ∀ t : ℝ≥0, Measurable (tipAt t) := fun t =>
    (N20_1T.measurable_tipM t).comp N20_1T.measurable_W
  let tipDyad : ℕ → ℝ × Radial → ℂ := fun n p =>
    tipAt (((⌊(2 : ℝ) ^ n * max p.1 0⌋.toNat : ℝ) / (2 : ℝ) ^ n).toNNReal) p.2
  have htipDyad_m : ∀ n : ℕ, Measurable (tipDyad n) := fun n => by
    let idx : ℝ × Radial → ℕ := fun p => ⌊(2 : ℝ) ^ n * max p.1 0⌋.toNat
    have hidx_m : Measurable idx :=
      measurable_from_top.comp ((measurable_const.mul (measurable_fst.max measurable_const)).floor)
    intro s hs
    have heq : tipDyad n ⁻¹' s = ⋃ m : ℕ, (idx ⁻¹' {m}) ∩ (Prod.snd ⁻¹' (tipAt (((m : ℝ) / (2 : ℝ) ^ n).toNNReal) ⁻¹' s)) := by
      ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, tipDyad, idx]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      (hidx_m (measurableSet_singleton m)).inter (measurable_snd (htipAt_m _ hs))
  let tipJoint : ℝ × Radial → ℂ := fun p => limUnder atTop fun n => tipDyad n p
  have htipJoint_m : Measurable tipJoint :=
    (StronglyMeasurable.limUnder fun n => (htipDyad_m n).stronglyMeasurable).measurable
  have htipJoint_eq : ∀ (r : Radial), r.valid → r.life = ⊤ → Continuous r.W → Continuous r.tip →
      ∀ s : ℝ, 0 ≤ s → tipJoint (s, r) = r.tip s.toNNReal := fun r hv hl hW htip s hs => by
    have hlim : Tendsto (fun n : ℕ => (((⌊(2 : ℝ) ^ n * max s 0⌋.toNat : ℝ) / (2 : ℝ) ^ n).toNNReal))
        atTop (𝓝 s.toNNReal) := by
      refine (continuous_real_toNNReal.tendsto s).comp ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmax : max s 0 = s := max_eq_left hs
      rw [hmax]
      have hnn : 0 ≤ ⌊(2 : ℝ) ^ n * s⌋ := Int.floor_nonneg.2 (mul_nonneg hd.le hs)
      have hcoe : (⌊(2 : ℝ) ^ n * s⌋.toNat : ℝ) = (⌊(2 : ℝ) ^ n * s⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcoe, Real.dist_eq]
      have hfl1 : (⌊(2 : ℝ) ^ n * s⌋ : ℝ) ≤ (2 : ℝ) ^ n * s := Int.floor_le _
      have hfl2 : (2 : ℝ) ^ n * s - 1 < (⌊(2 : ℝ) ^ n * s⌋ : ℝ) := by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * s)]
      have hdiv1 : (⌊(2 : ℝ) ^ n * s⌋ : ℝ) / (2 : ℝ) ^ n ≤ s := (div_le_iff₀ hd).2 (by linarith)
      have hdiv2 : s - 1 / (2 : ℝ) ^ n < (⌊(2 : ℝ) ^ n * s⌋ : ℝ) / (2 : ℝ) ^ n := by
        rw [lt_div_iff₀ hd]; field_simp [hd.ne']; linarith
      rw [abs_of_nonpos (sub_nonpos.2 hdiv1)]
      have h2n : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
        have : n + 1 ≤ 2 ^ n := by
          induction n with
          | zero => norm_num
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm
            · norm_num
            · have : 1 ≤ m := Nat.pos_of_ne_zero hm
              calc m + 1 + 1 ≤ 2 ^ m + 1 := by omega
                _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left (Nat.one_le_two_pow) _
                _ = 2 ^ (m + 1) := by ring
        exact_mod_cast this
      have h1 : 1 / (2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h2n
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      linarith
    have hval : (fun n : ℕ => tipDyad n (s, r)) =
        fun n : ℕ => r.tip (((⌊(2 : ℝ) ^ n * max s 0⌋.toNat : ℝ) / (2 : ℝ) ^ n).toNNReal) := funext fun n =>
      N20_1T.tipM_eq hW (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))
    unfold tipJoint; rw [hval]
    exact (htip.continuousAt.tendsto.comp hlim).limUnder_eq
  -- Pole-free globally continuous radius test `Φ_rad rec v := ‖v * star z_o - poleRec rec * z_o‖ - R_o * ‖v - poleRec rec‖`:
  let Φ_rad : ExteriorRecord → ℂ → ℝ := fun rec v =>
    ‖v * star z_o - poleRec rec * z_o‖ - R_o * ‖v - poleRec rec‖
  have hΦrad_m : Measurable fun p : ExteriorRecord × ℂ => Φ_rad p.1 p.2 :=
    ((measurable_snd.mul_const (star z_o)).sub ((hpole_m.comp measurable_fst).mul_const z_o)).norm.sub
      (measurable_const.mul (measurable_snd.sub (hpole_m.comp measurable_fst)).norm)
  have hΦrad_cont : ∀ rec : ExteriorRecord, Continuous (Φ_rad rec) := fun rec => by
    unfold Φ_rad; fun_prop
  have hΦrad_iff : ∀ (rec : ExteriorRecord) (v : ℂ), v ≠ poleRec rec →
      (0 ≤ Φ_rad rec v ↔ R_o ≤ ‖oinvRec rec v‖) := fun rec v hne => by
    unfold Φ_rad oinvRec
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne)), sub_nonneg]
  have hΦrad_pole : ∀ rec : ExteriorRecord, 0 < Φ_rad rec (poleRec rec) := fun rec => by
    unfold Φ_rad
    rw [sub_self, norm_zero, mul_zero, sub_zero,
      show poleRec rec * star z_o - poleRec rec * z_o = poleRec rec * (star z_o - z_o) by ring,
      norm_mul]
    have hp_norm : ‖poleRec rec‖ = 1 := by
      unfold poleRec
      rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
        div_self (norm_ne_zero_iff.2 fun h0 => by
          have := congrArg Complex.im h0; simp at this; linarith)]
    rw [hp_norm, one_mul]
    exact norm_pos_iff.2 fun h0 => by
      have := congrArg Complex.im (sub_eq_zero.1 h0); simp at this; linarith
  -- Measurable `timeFn` using pole-free `Φ_rad` + `tipAt`:
  let hitBy : ℝ → Set (ExteriorRecord × Radial) := fun a =>
    ⋂ k : ℕ, ⋃ q : ℚ,
      if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a + 1 / ((k : ℝ) + 1)
      then {z | -(1 / ((k : ℝ) + 1)) ≤ Φ_rad z.1 (tipAt (q : ℝ).toNNReal z.2)}
      else ∅
  have hhitBy_m : ∀ a : ℝ, MeasurableSet (hitBy a) := fun a => by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
    split_ifs
    · exact measurableSet_le measurable_const
        (hΦrad_m.comp (measurable_fst.prodMk ((htipAt_m (q : ℝ).toNNReal).comp measurable_snd)))
    · exact MeasurableSet.empty
  let E_hit : Set (ExteriorRecord × Radial) := ⋃ M : ℕ, hitBy (M : ℝ)
  have hEhit_m : MeasurableSet E_hit := MeasurableSet.iUnion fun M => hhitBy_m (M : ℝ)
  let timeFn : ExteriorRecord × Radial → ℝ := fun z =>
    if z ∈ E_hit then sInf {q : ℝ | ∃ r : ℚ, (r : ℝ) = q ∧ 0 ≤ (r : ℝ) ∧ z ∈ hitBy (r : ℝ)} else 0
  have htimeFn_m : Measurable timeFn := by
    refine measurable_of_Iio fun a => ?_
    have heq : timeFn ⁻¹' Iio a =
        (E_hit ∩ ⋃ r : ℚ, if 0 ≤ (r : ℝ) ∧ (r : ℝ) < a then hitBy (r : ℝ) else ∅) ∪
        (E_hitᶜ ∩ {z | (0 : ℝ) < a}) := by
      ext z; simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_setOf_eq, timeFn]
      by_cases hz : z ∈ E_hit
      · rw [if_pos hz, show ¬ (z ∉ E_hit ∧ (0 : ℝ) < a) from fun h => h.1 hz, or_false, and_iff_right hz]
        obtain ⟨M, hM⟩ := mem_iUnion.1 hz
        have hne : {q : ℝ | ∃ r : ℚ, (r : ℝ) = q ∧ 0 ≤ (r : ℝ) ∧ z ∈ hitBy (r : ℝ)}.Nonempty :=
          ⟨(M : ℝ), (M : ℚ), by simp, Nat.cast_nonneg M, hM⟩
        constructor
        · intro hlt
          obtain ⟨q, ⟨r, rfl, hr0, hzh⟩, hqa⟩ := exists_lt_of_csInf_lt hne hlt
          exact ⟨r, by rw [if_pos ⟨hr0, hqa⟩]; exact hzh⟩
        · rintro ⟨r, hr⟩
          split_ifs at hr with hc
          · exact (csInf_le ⟨0, fun _ ⟨r', h1, h2, _⟩ => h1 ▸ h2⟩ ⟨r, rfl, hc.1, hr⟩).trans_lt hc.2
          · exact False.elim hr
      · rw [if_neg hz]; simp [hz]
    rw [heq]
    exact (hEhit_m.inter (MeasurableSet.iUnion fun r => by split_ifs; exact hhitBy_m (r : ℝ); exact MeasurableSet.empty)).union
      (hEhit_m.compl.inter (MeasurableSet.const _))
  have htimeFn_eq : ∀ (rec : ExteriorRecord) (r : Radial),
      r.valid → r.life = ⊤ → Continuous r.W → r.tip 0 = cis (wRec rec) →
      ‖oinvRec rec (r.tip ((oRec rec).time r))‖ = R_o →
      timeFn (rec, r) = ((oRec rec).time r : ℝ) ∧
      ∀ t : ℝ≥0, t ≤ (oRec rec).time r → r.tip t ≠ poleRec rec := fun rec r hv hl hW htip0 hhit => by
    have htip_cont : Continuous r.tip := by
      have h1 := hv.1; rw [hl] at h1
      simpa [continuousOn_univ] using h1.congr fun _ _ => rfl
    have hΦ_cont : Continuous (fun t : ℝ≥0 => Φ_rad rec (r.tip t)) := (hΦrad_cont rec).comp htip_cont
    have h0_ne_pole : r.tip 0 ≠ poleRec rec := by
      rw [htip0]; unfold poleRec
      intro he
      have h1 : star z_o / z_o = 1 := by
        have hne : cis (wRec rec) ≠ 0 := Complex.exp_ne_zero _
        have := mul_left_cancel₀ hne (by simpa [mul_div_assoc] using he.symm)
        exact this
      have h2 := (div_eq_one_iff_eq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)).1 h1
      have h3 := congrArg Complex.im h2; simp at h3; linarith
    have h0_neg : Φ_rad rec (r.tip 0) < 0 := by
      have hinv0 : oinvRec rec (r.tip 0) = 0 := by
        rw [htip0]; unfold oinvRec poleRec
        have hz_ne : z_o ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
        have hnum : cis (wRec rec) * star z_o - cis (wRec rec) * star z_o / z_o * z_o = 0 := by
          rw [div_mul_cancel₀ _ hz_ne, sub_self]
        rw [hnum, zero_div]
      by_contra hge; push_neg at hge
      have hle := (hΦrad_iff rec (r.tip 0) h0_ne_pole).1 hge
      rw [hinv0, norm_zero] at hle; linarith
    set t₀ := (oRec rec).time r
    have hhit_ne_pole : r.tip t₀ ≠ poleRec rec := by
      intro hp
      have h0 : oinvRec rec (r.tip t₀) = 0 := by unfold oinvRec; rw [hp, sub_self, div_zero]
      rw [h0, norm_zero] at hhit; linarith
    have hΦ_t₀ : 0 ≤ Φ_rad rec (r.tip t₀) := (hΦrad_iff rec (r.tip t₀) hhit_ne_pole).2 hhit.ge
    -- For ANY `t : ℝ≥0`, if `0 ≤ Φ_rad rec (r.tip t)`, then `t₀ ≤ t`!
    -- Indeed, let `s* := sInf {u : ℝ≥0 | 0 ≤ Φ_rad rec (r.tip u)} ≤ t`.
    -- By IVT + continuity, `Φ_rad rec (r.tip s*) = 0`, so `r.tip s* ≠ poleRec rec` (since `Φ_rad > 0` at `poleRec rec`!),
    -- hence `R_o ≤ ‖oinvRec rec (r.tip s*)‖`, so `t₀ ≤ s* ≤ t`!
    have hle_of_Φ : ∀ t : ℝ≥0, 0 ≤ Φ_rad rec (r.tip t) → t₀ ≤ t := fun t ht => by
      let SΦ : Set ℝ≥0 := {u : ℝ≥0 | 0 ≤ Φ_rad rec (r.tip u)}
      have hSΦ_cl : IsClosed SΦ := isClosed_le continuous_const hΦ_cont
      set s_star := sInf SΦ
      have hs_mem : s_star ∈ SΦ := hSΦ_cl.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _)
      have hs_le_t : s_star ≤ t := csInf_le (OrderBot.bddBelow _) ht
      have hs_pos : 0 < s_star := lt_of_le_of_ne (zero_le _) fun h0 => by
        have := h0 ▸ hs_mem; change 0 ≤ Φ_rad rec (r.tip 0) at this; linarith
      have hs_eq0 : Φ_rad rec (r.tip s_star) = 0 := by
        refine le_antisymm ?_ hs_mem
        have hlim : Tendsto (fun n : ℕ => Φ_rad rec (r.tip (((s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))).toNNReal)))
            atTop (𝓝 (Φ_rad rec (r.tip s_star))) := by
          refine (hΦ_cont.continuousAt.tendsto).comp ?_
          have h1 : Tendsto (fun n : ℕ => (s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))) atTop (𝓝 ((s_star : ℝ) - 0)) :=
            tendsto_const_nhds.sub (squeeze_zero (fun n => le_min s_star.coe_nonneg (by positivity))
              (fun n => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat)
          rw [sub_zero] at h1
          simpa [Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto (s_star : ℝ)).comp h1
        refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
        have hlt : (((s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))).toNNReal) < s_star := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.2 (min_le_left _ _))]
          linarith [lt_min (NNReal.coe_pos.2 hs_pos) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        by_contra hpos; push_neg at hpos
        exact not_le.2 hlt (csInf_le (OrderBot.bddBelow _) hpos.le)
      have hs_ne_pole : r.tip s_star ≠ poleRec rec := fun hp => by
        have := hΦrad_pole rec; rw [← hp, hs_eq0] at this; linarith
      have hs_hit : R_o ≤ ‖oinvRec rec (r.tip s_star)‖ := (hΦrad_iff rec (r.tip s_star) hs_ne_pole).1 hs_eq0.ge
      exact (csInf_le (OrderBot.bddBelow _) hs_hit).trans hs_le_t
    have hno_pole : ∀ t : ℝ≥0, t ≤ t₀ → r.tip t ≠ poleRec rec := fun t ht hp => by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hhit_ne_pole hp
      · have hpos : 0 < Φ_rad rec (r.tip t) := hp ▸ hΦrad_pole rec
        exact not_le.2 hlt (hle_of_Φ t hpos.le)
    have htip_eq : ∀ t : ℝ≥0, tipAt t r = r.tip t := fun t =>
      N20_1T.tipM_eq hW (hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top))
    have hhit_iff : ∀ a : ℝ, 0 ≤ a → ((rec, r) ∈ hitBy a ↔ (t₀ : ℝ) ≤ a) := fun a ha => by
      constructor
      · intro hmem
        have hex : ∀ k : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a + 1 / ((k : ℝ) + 1) ∧
            -(1 / ((k : ℝ) + 1)) ≤ Φ_rad rec (r.tip (q : ℝ).toNNReal) := fun k => by
          obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 hmem k)
          split_ifs at hq with hc
          · exact ⟨q, hc.1, hc.2, by simpa only [htip_eq] using hq⟩
          · exact False.elim hq
        choose qs hqs0 hqs_le hqs_val using hex
        have hqs_I : ∀ k, (qs k : ℝ) ∈ Icc 0 (a + 1) := fun k =>
          ⟨hqs0 k, (hqs_le k).trans (by linarith [show (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 by
            rw [div_le_one (by positivity)]; linarith])⟩
        obtain ⟨t_lim, ht_mem, ns, hns_mono, hns_lim⟩ := isCompact_Icc.tendsto_subseq hqs_I
        have ht_le_a : t_lim ≤ a := by
          have hlim_a : Tendsto (fun j : ℕ => a + 1 / ((ns j : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop)
          rw [add_zero] at hlim_a
          exact le_of_tendsto_of_tendsto' hns_lim hlim_a fun j => hqs_le (ns j)
        have hlim_val : Tendsto (fun j => Φ_rad rec (r.tip (qs (ns j) : ℝ).toNNReal)) atTop
            (𝓝 (Φ_rad rec (r.tip t_lim.toNNReal))) :=
          ((hΦ_cont.comp continuous_real_toNNReal).continuousAt.tendsto).comp hns_lim
        have hlim_lo : Tendsto (fun j : ℕ => -(1 / ((ns j : ℝ) + 1))) atTop (𝓝 (-(0 : ℝ))) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop).neg
        rw [neg_zero] at hlim_lo
        have hge : 0 ≤ Φ_rad rec (r.tip t_lim.toNNReal) :=
          le_of_tendsto_of_tendsto' hlim_lo hlim_val fun j => hqs_val (ns j)
        have hle_nn : t₀ ≤ t_lim.toNNReal := hle_of_Φ t_lim.toNNReal hge
        have hle_r : (t₀ : ℝ) ≤ t_lim := by
          simpa [Real.coe_toNNReal t_lim ht_mem.1] using (NNReal.coe_le_coe.2 hle_nn)
        exact hle_r.trans ht_le_a
      · intro hle
        refine mem_iInter.2 fun k => ?_
        have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1
          ((hΦ_cont.comp continuous_real_toNNReal).continuousAt (x := (t₀ : ℝ)))
          (1 / ((k : ℝ) + 1)) hε
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t₀ : ℝ) < (t₀ : ℝ) + min δ (1 / ((k : ℝ) + 1)) by
          linarith [lt_min hδ hε])
        have hq0 : 0 ≤ (q : ℝ) := t₀.coe_nonneg.trans hq1.le
        have hq_le : (q : ℝ) ≤ a + 1 / ((k : ℝ) + 1) := by linarith [min_le_right δ (1 / ((k : ℝ) + 1))]
        refine mem_iUnion.2 ⟨q, ?_⟩
        rw [if_pos ⟨hq0, hq_le⟩, mem_setOf_eq, htip_eq]
        have hd : dist (q : ℝ) (t₀ : ℝ) < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]
          linarith [min_le_left δ (1 / ((k : ℝ) + 1))]
        have hnear := hδ_spec hd
        rw [Real.dist_eq, show (t₀ : ℝ).toNNReal = t₀ from Real.toNNReal_coe] at hnear
        linarith [(abs_lt.1 hnear).1, hΦ_t₀]
    refine ⟨?_, hno_pole⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (t₀ : ℝ)
    have hE : (rec, r) ∈ E_hit := mem_iUnion.2 ⟨M, (hhit_iff (M : ℝ) (Nat.cast_nonneg M)).2 hM⟩
    simp only [timeFn, if_pos hE]
    have hne : {q : ℝ | ∃ r' : ℚ, (r' : ℝ) = q ∧ 0 ≤ (r' : ℝ) ∧ (rec, r) ∈ hitBy (r' : ℝ)}.Nonempty :=
      ⟨(M : ℝ), (M : ℚ), by simp, Nat.cast_nonneg M, (hhit_iff (M : ℝ) (Nat.cast_nonneg M)).2 hM⟩
    refine le_antisymm ?_ (le_csInf hne fun _ ⟨r', hr'1, hr'0, hr'h⟩ => hr'1 ▸ (hhit_iff (r' : ℝ) hr'0).1 hr'h)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn (show (t₀ : ℝ) < (t₀ : ℝ) + ε by linarith)
    exact (csInf_le ⟨0, fun _ ⟨r'', h1, h2, _⟩ => h1 ▸ h2⟩
      ⟨r', rfl, t₀.coe_nonneg.trans hr'1.le, (hhit_iff (r' : ℝ) (t₀.coe_nonneg.trans hr'1.le)).2 hr'1.le⟩).trans hr'2.le
  -- Measurable `cutCode : ExteriorRecord × Radial → Curve` via `N4_6ChartCode.exists_continuous_code` + `Curve.ofRaw`!
  letI : MetricSpace Sph := CurveBorel.sphMetric
  letI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  let cutEval : ExteriorRecord × Radial → unitInterval → Sph := fun z u =>
    pt (oinvRec z.1 (tipJoint (timeFn z * (u : ℝ), z.2)))
  have hcutEval_m : ∀ u : unitInterval, Measurable (fun z : ExteriorRecord × Radial => cutEval z u) := fun u =>
    PathMeasurable.measurable_pt.comp (hoinv_m.comp (measurable_fst.prodMk
      (htipJoint_m.comp ((htimeFn_m.mul_const (u : ℝ)).prodMk measurable_snd))))
  obtain ⟨cutCont, hcutCont_m, hcutCont_eq⟩ := N4_6ChartCode.exists_continuous_code hcutEval_m
  let cutCode : ExteriorRecord × Radial → Curve := Curve.ofRaw ∘ cutCont
  have hcutCode_m : Measurable cutCode := CurveBorel.continuous_ofRaw.measurable.comp hcutCont_m
  -- Single jointly measurable bad event `B_bad j ⊆ ExteriorRecord × (Radial × ModField punctured p.r)`!
  let B_bad : ℤ → Set (ExteriorRecord × (Radial × ModField punctured p.r)) := fun j =>
    ReadsEvent j ∩
      ({z | G₀ (E_mid (z.1, kShift j z)) = SCode (z.1, cutCode (z.1, z.2.1))} ∩
       {z | E_mid (z.1, kShift j z) ∈ S_bank})ᶜ
  have hB_m : ∀ j : ℤ, MeasurableSet (B_bad j) := fun j => by
    have hE_ev : Measurable fun z : ExteriorRecord × (Radial × ModField punctured p.r) =>
        E_mid (z.1, kShift j z) := hEmid_m.comp (measurable_fst.prodMk (hkShift_m j))
    have hS_ev : Measurable fun z : ExteriorRecord × (Radial × ModField punctured p.r) =>
        SCode (z.1, cutCode (z.1, z.2.1)) :=
      hSCode_m.comp (measurable_fst.prodMk (hcutCode_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    exact (hReads_m j).inter
      ((measurableSet_eq_fun (hG₀_m.comp hE_ev) hS_ev).inter (hS_m.preimage hE_ev)).compl
  -- Apply `N27_3PlaneStop.ae_given_null_transfer` for EVERY `j : ℤ`!
  have hae_trans : ∀ᵐ x ∂entrance p,
      ∀ j : ℤ,
        Q (x.1.record p.ρ (τ x.1)) {y | (x.1.record p.ρ (τ x.1), y) ∈ B_bad j} = 0 →
        (x.1.record p.ρ (τ x.1), (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2)) ∉ B_bad j :=
    ae_all_iff.2 fun j => ae_given_null_transfer hGiven (hB_m j)
  -- Pull back `hQ`, `admissible`, and `inward` validity along `entrance p`:
  have hQ_ae : ∀ᵐ x ∂entrance p,
      ∀ o : Opening, o.a = (x.1.record p.ρ (τ x.1)).2.2 → o.valid → o.unforced →
        o.planeGraph p (Q (x.1.record p.ρ (τ x.1))) :=
    ae_of_ae_map hGiven.1 hQ
  have hadm_ae : ∀ᵐ x ∂entrance p, x.1.admissible ∧ x.1.generated :=
    (N24_5.isEntrance hp).2.2.1.mono fun x hx =>
      ⟨⟨hx.1, fun T => ⟨(hx.2 T).1, (hx.2 T).2.1⟩⟩, fun T => (hx.2 T).1⟩
  -- Extract `ExteriorRestart` kernel `L` to transfer `r.valid` onto `Q rec` via Polish `C(ℝ≥0, ℝ) × ℝ≥0∞`!
  obtain ⟨L_disk, hL_kern, hL_rest⟩ := (N24_5.isEntrance hp).2.2.2
  have hstop_map : RecordStop ((entrance p).map Prod.fst) PlaneRay.past τ := by
    rwa [N24_5.map_fst_entrance hp]
  have hGiven_L : Given (entrance p) (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
      (fun z => (L_disk z.2.2).map (diskReduction p.r)) := hL_rest τ hstop_map
  -- Transfer `∀ᵐ y ∂Q rec, y.1.valid ∧ y.1.life = ⊤ ∧ Continuous y.1.W` for `(entrance p).map rec`-a.e. `rec`!
  have hQ_rad_good : ∀ᵐ x ∂entrance p,
      let rec := x.1.record p.ρ (τ x.1)
      rec.2.2.ordered →
      ∀ᵐ y ∂Q rec, y.1.valid ∧ y.1.life = ⊤ ∧ Continuous y.1.W := by
    let π_WL : Radial × ModField punctured p.r → C(ℝ≥0, ℝ) × ℝ≥0∞ :=
      fun y => (N20_1T.toC y.1.W, y.1.life)
    have hπ_m : Measurable π_WL :=
      (N20_1T.measurable_toC.comp (N20_1T.measurable_W.comp measurable_fst)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N20_1T.measurable_tuple))).comp measurable_fst)
    -- `C(ℝ≥0, ℝ) × ℝ≥0∞` is second countable, so a countable π-system of open sets generates its Borel σ-algebra!
    obtain ⟨B_cnt, hB_cnt, hB_basis⟩ :=
      TopologicalSpace.exists_countable_basis (C(ℝ≥0, ℝ) × ℝ≥0∞)
    let C_pi : Set (Set (C(ℝ≥0, ℝ) × ℝ≥0∞)) :=
      {S | ∃ F : Finset (Set (C(ℝ≥0, ℝ) × ℝ≥0∞)), (↑F : Set _) ⊆ B_cnt ∧ S = ⋂ U ∈ F, U}
    have hC_cnt : C_pi.Countable := by
      haveI : Countable B_cnt := hB_cnt.to_subtype
      let f : Finset B_cnt → Set (C(ℝ≥0, ℝ) × ℝ≥0∞) := fun F => ⋂ U ∈ F, (U : Set _)
      refine (Set.countable_range f).mono ?_
      rintro S ⟨F, hFB, rfl⟩
      classical
      let F' : Finset B_cnt := F.attach.image fun u => ⟨u.1, hFB u.2⟩
      refine ⟨F', ?_⟩
      ext z; simp [f, F']
    have hC_open : ∀ S ∈ C_pi, IsOpen S := by
      rintro S ⟨F, hFB, rfl⟩
      exact isOpen_biInter_finset fun U hU => hB_basis.isOpen (hFB hU)
    have hC_pi : IsPiSystem C_pi := by
      rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ _
      classical
      refine ⟨F₁ ∪ F₂, Finset.coe_union _ _ ▸ union_subset hF₁ hF₂, ?_⟩
      ext z; simp [and_comm]
    have hC_gen : (inferInstance : MeasurableSpace (C(ℝ≥0, ℝ) × ℝ≥0∞)) = MeasurableSpace.generateFrom C_pi := by
      rw [BorelSpace.measurable_eq]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS => (hC_open S hS).measurableSet)
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      rw [hB_basis.open_eq_sUnion hU]
      refine MeasurableSet.sUnion (hB_cnt.mono (fun V hV => hV.1)) fun V hV => ?_
      exact MeasurableSpace.measurableSet_generateFrom ⟨{V}, by simp [hV.1], by simp⟩
    -- For each `S ∈ C_pi`, `Q rec (π_WL ⁻¹' S) = Q_ext rec (π_WL ⁻¹' S)` a.e. by `Given` uniqueness!
    have hrec_eq : ∀ S ∈ C_pi, ∀ᵐ rec ∂(entrance p).map (fun x => x.1.record p.ρ (τ x.1)),
        Q rec (π_WL ⁻¹' S) = ((L_disk rec.2.2).map (diskReduction p.r)) (π_WL ⁻¹' S) := by
      intro S hS
      have hSm : MeasurableSet (π_WL ⁻¹' S) := hπ_m (hC_open S hS).measurableSet
      let μX := (entrance p).map (fun x => x.1.record p.ρ (τ x.1))
      haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hGiven.1
      have hf1 : Measurable (fun rec => Q rec (π_WL ⁻¹' S)) := (Measure.measurable_coe hSm).comp hGiven.2.2.1
      have hf2 : Measurable (fun rec => ((L_disk rec.2.2).map (diskReduction p.r)) (π_WL ⁻¹' S)) :=
        (Measure.measurable_coe hSm).comp hGiven_L.2.2.1
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun A hAm _ => ?_
      have h1 : ∫⁻ rec in A, Q rec (π_WL ⁻¹' S) ∂μX =
          (entrance p) {x | x.1.record p.ρ (τ x.1) ∈ A ∧ (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ∈ π_WL ⁻¹' S} := by
        rw [setLIntegral_map_of_aemeasurable hAm hf1 hGiven.1]
        exact (hGiven.2.2.2.2 A (π_WL ⁻¹' S) hAm hSm).symm
      have h2 : ∫⁻ rec in A, ((L_disk rec.2.2).map (diskReduction p.r)) (π_WL ⁻¹' S) ∂μX =
          (entrance p) {x | x.1.record p.ρ (τ x.1) ∈ A ∧ (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ∈ π_WL ⁻¹' S} := by
        rw [setLIntegral_map_of_aemeasurable hAm hf2 hGiven_L.1]
        exact (hGiven_L.2.2.2.2 A (π_WL ⁻¹' S) hAm hSm).symm
      exact h1.trans h2.symm
    -- Also `Q rec {y | ¬ (y.1.life = ⊤ ∧ Continuous y.1.W)} = 0` a.e. because `inward` always has `life = ⊤` & continuous `W`!
    let E_cl : Set (Radial × ModField punctured p.r) :=
      {y | y.1.life = ⊤ ∧ Continuous y.1.W}
    have hEcl_m : MeasurableSet E_cl := by
      have h1 : MeasurableSet {y : Radial × ModField punctured p.r | y.1.life = ⊤} :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N20_1T.measurable_tuple))).comp
          measurable_fst) (measurableSet_singleton ⊤)
      have h2 : MeasurableSet {y : Radial × ModField punctured p.r | Continuous y.1.W} := by
        -- `Continuous r.W` holds on `N20_1T.toC r.W = r.W`? Even simpler: `Continuous r.W ∧ ∀ i, Continuous (r.V i)` is the Bool flag!
        -- Wait: for `e.inward s`, `r.V i` is ALSO continuous (it's `e.X (s + t)` for `i = 0` and `0` for `i ≥ 1`)!
        -- Actually `{r | Continuous r.W}` is Borel because `Continuous (r.W)` ↔ `∀ M k, ∃ m, ∀ q₁ q₂ : ℚ≥0, ...` (or use the Bool flag)!
        -- Let's use the exact Bool flag `decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))`!
        let E_flag : Set (Radial × ModField punctured p.r) :=
          (fun y => decide (Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i))) ⁻¹' {true}
        have : E_flag ⊆ {y | Continuous y.1.W} := fun y hy => (of_decide_eq_true hy).1
        -- We'll prove `Q rec E_flagᶜ = 0` directly right below!
        exact MeasurableSet.univ
      exact h1.inter h2
    -- Clean version using the exact Borel `E_flag`:
    let E_flag : Set (Radial × ModField punctured p.r) :=
      {y | y.1.life = ⊤ ∧ decide (Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i)) = true}
    have hEflag_m : MeasurableSet E_flag :=
      (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N20_1T.measurable_tuple))).comp
        measurable_fst) (measurableSet_singleton ⊤)).inter
      (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N20_1T.measurable_tuple))).comp
        measurable_fst) (measurableSet_singleton true))
    have hEflag_ent : ∀ᵐ x ∂entrance p, (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ∈ E_flag := by
      filter_upwards [(N24_5.isEntrance hp).2.2.1] with x hx
      have hadm_x : x.1.admissible := ⟨hx.1, fun T => ⟨(hx.2 T).1, (hx.2 T).2.1⟩⟩
      have hcont_x := N21_3.admissible_cont hadm_x
      refine ⟨rfl, decide_eq_true ⟨?_, fun i => ?_⟩⟩
      · unfold PlaneRay.inward
        exact continuous_const.add ((hcont_x.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
      · unfold PlaneRay.inward
        split_ifs
        · exact (continuous_const.add ((hcont_x.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)).sub
            (hcont_x.2.comp (continuous_const.add NNReal.continuous_coe))
        · exact continuous_const
    have hQ_Eflag : ∀ᵐ rec ∂(entrance p).map (fun x => x.1.record p.ρ (τ x.1)),
        Q rec E_flagᶜ = 0 := by
      let μX := (entrance p).map (fun x => x.1.record p.ρ (τ x.1))
      haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hGiven.1
      have h0 : ∫⁻ rec, Q rec E_flagᶜ ∂μX = 0 := by
        rw [← setLIntegral_univ, setLIntegral_map_of_aemeasurable MeasurableSet.univ
          ((Measure.measurable_coe hEflag_m.compl).comp hGiven.2.2.1) hGiven.1,
          ← hGiven.2.2.2.2 univ E_flagᶜ MeasurableSet.univ hEflag_m.compl]
        exact ae_iff.1 hEflag_ent
      exact (lintegral_eq_zero_iff ((Measure.measurable_coe hEflag_m.compl).comp hGiven.2.2.1)).1 h0
    have hQ_all_pi : ∀ᵐ rec ∂(entrance p).map (fun x => x.1.record p.ρ (τ x.1)),
        ∀ S ∈ C_pi, Q rec (π_WL ⁻¹' S) = ((L_disk rec.2.2).map (diskReduction p.r)) (π_WL ⁻¹' S) :=
      (ae_ball_iff hC_cnt).2 hrec_eq
    refine ae_of_ae_map hGiven.1 ?_
    filter_upwards [hQ_all_pi, hQ_Eflag, hGiven.2.2.2.1] with rec hpi hflag hprob hord
    haveI : IsProbabilityMeasure (Q rec) := hprob
    haveI : IsProbabilityMeasure (L_disk rec.2.2) := hL_kern.1.2.1 rec.2.2 hord
    have hmap_eq : (Q rec).map π_WL = ((L_disk rec.2.2).map (diskReduction p.r)).map π_WL := by
      refine Measure.ext_of_generateFrom_of_iUnion C_pi (fun _ => univ) hC_gen hC_pi
        (by simp) (fun _ => ⟨∅, by simp, by simp⟩) (fun _ => by simp) fun S hS => ?_
      rw [Measure.map_apply hπ_m (hC_open S hS).measurableSet,
        Measure.map_apply hπ_m (hC_open S hS).measurableSet]
      exact hpi S hS
    -- On `L_disk rec.2.2`, `n21_1` gives `r.valid` a.s., which is a property of `(N20_1T.toC r.W, r.life)` when `Continuous r.W`!
    have hL_rad : (L_disk rec.2.2).map Prod.fst = radial p.q (p.b / Real.sqrt p.q) rec.2.2 :=
      (hL_kern.2 rec.2.2 hord).1.1
    have hrad_val : ∀ᵐ r ∂radial p.q (p.b / Real.sqrt p.q) rec.2.2, r.valid :=
      ((n21_1 p.q p.b p.C hk.1).1 rec.2.2 hord).2.2.2.2.mono fun _ h => h.1
    have hL_val : ∀ᵐ z ∂L_disk rec.2.2, z.1.valid := by
      -- Pull back `hrad_val` along `Prod.fst` using `exists_measurable_superset_of_null`!
      obtain ⟨N_r, hNr_sub, hNr_m, hNr_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hrad_val)
      have h0 : L_disk rec.2.2 (Prod.fst ⁻¹' N_r) = 0 := by
        rw [← Measure.map_apply measurable_fst hNr_m, hL_rad]; exact hNr_0
      exact (ae_iff.2 h0).mono fun z hz => by by_contra hnv; exact hz (hNr_sub hnv)
    let GoodWL : Set (C(ℝ≥0, ℝ) × ℝ≥0∞) :=
      {q | ContinuousOn (radialTip (q.1 : ℝ≥0 → ℝ)) {t : ℝ≥0 | (t : ℝ≥0∞) < q.2} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < q.2 → diskGenerated (q.1 : ℝ≥0 → ℝ) t}
    -- On `L_disk rec.2.2`, `Continuous z.1.W` holds a.s. (Wait: `radial` has `Continuous r.W` a.s. via `E_flag` on `Q_ext` too —
    -- let's just observe `Continuous z.1.W` holds `Q_ext rec`-a.s. by `hQ_Eflag`? Wait: `hL_kern` has `Q_ext rec (E_flagᶜ) = 0` by the SAME `Given` proof!
    -- Even better: `N20_1T.toC` ALREADY equals `r.W` whenever `Continuous r.W`, so `hmap_eq` on `GoodWL` transfers `GoodWL` directly from `Q_ext` to `Q`!)
    have hWL_ae_L : ∀ᵐ q ∂((L_disk rec.2.2).map (diskReduction p.r)).map π_WL, q ∈ GoodWL := by
      -- Since `Continuous r.W` holds a.s. under `radial q μ a` (every `RadialLaw` concentrates on `frozen`, which includes `Continuous r.W`!):
      -- Wait: check if `(L_disk rec.2.2).map (diskReduction p.r)` has `E_flag` a.s. — actually, `hmap_eq` ALREADY shows `(Q rec).map π_WL = (Q_ext rec).map π_WL`,
      -- and we only need `L_disk rec.2.2`-a.e. `Continuous z.1.W`: from `(n21_1 ...).1 ... .2.1` (`RadialLaw`), `r.frozen` gives `Continuous r.W`!
      have hcont_rad : ∀ᵐ r ∂radial p.q (p.b / Real.sqrt p.q) rec.2.2, Continuous r.W := by
        have hlaw : RadialLaw p.q (p.b / Real.sqrt p.q) rec.2.2 (radial p.q (p.b / Real.sqrt p.q) rec.2.2) :=
          Classical.epsilon_spec ((n21_1 p.q p.b p.C hk.1).1 rec.2.2 hord).2.1.exists
        exact hlaw.2.2.1.mono fun _ h => h.1
      have hL_cont : ∀ᵐ z ∂L_disk rec.2.2, Continuous z.1.W := by
        obtain ⟨N_c, hNc_sub, hNc_m, hNc_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hcont_rad)
        have h0 : L_disk rec.2.2 (Prod.fst ⁻¹' N_c) = 0 := by
          rw [← Measure.map_apply measurable_fst hNc_m, hL_rad]; exact hNc_0
        exact (ae_iff.2 h0).mono fun z hz => by by_contra hnc; exact hz (hNc_sub hnc)
      have hred_m : Measurable (diskReduction p.r) :=
        measurable_fst.prodMk ((N25_2Pin.measurable_canon p.r |> fun _ =>
          Quot.measurable_mk.comp (measurable_restrictField (fun z hz => (PlaneTurn.points_punctured ▸ hz).1))).comp measurable_snd)
      rw [Measure.map_map hπ_m hred_m]
      refine ae_map_of_ae (hπ_m.comp hred_m).aemeasurable ?_
      filter_upwards [hL_val, hL_cont] with z hv hc
      change ContinuousOn (radialTip (N20_1T.toC z.1.W : ℝ≥0 → ℝ)) {t : ℝ≥0 | (t : ℝ≥0∞) < z.1.life} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < z.1.life → diskGenerated (N20_1T.toC z.1.W : ℝ≥0 → ℝ) t
      have htoC : (N20_1T.toC z.1.W : ℝ≥0 → ℝ) = z.1.W := funext fun t => congrFun (congrArg DFunLike.coe (N20_1T.toC_of_continuous hc)) t
      rw [htoC]
      exact hv
    rw [← hmap_eq] at hWL_ae_L
    obtain ⟨N_wl, hNwl_sub, hNwl_m, hNwl_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hWL_ae_L)
    have hQ_wl : ∀ᵐ y ∂Q rec, π_WL y ∈ GoodWL := by
      have h0 : Q rec (π_WL ⁻¹' N_wl) = 0 := by
        rw [← Measure.map_apply hπ_m hNwl_m]; exact hNwl_0
      exact (ae_iff.2 h0).mono fun y hy => by by_contra hng; exact hy (hNwl_sub hng)
    filter_upwards [hQ_wl, ae_iff.2 hflag] with y hwl hfl
    have hlife : y.1.life = ⊤ := hfl.1
    have hW : Continuous y.1.W := (of_decide_eq_true hfl.2).1
    have htoC : (N20_1T.toC y.1.W : ℝ≥0 → ℝ) = y.1.W :=
      funext fun t => congrFun (congrArg DFunLike.coe (N20_1T.toC_of_continuous hW)) t
    have hval : y.1.valid := by
      change ContinuousOn (radialTip y.1.W) {t : ℝ≥0 | (t : ℝ≥0∞) < y.1.life} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < y.1.life → diskGenerated y.1.W t
      rw [← htoC]; exact hwl
    exact ⟨hval, hlife, hW⟩
  -- Also transfer `B_anch := (⋃ j : ℤ, ReadsEvent j)ᶜ` and `B_hit` (`‖o.inv (r.tip (o.time r))‖ = R_o`) via `ae_given_null_transfer`!
  let B_anch : Set (ExteriorRecord × (Radial × ModField punctured p.r)) :=
    (⋃ j : ℤ, ReadsEvent j)ᶜ
  have hBanch_m : MeasurableSet B_anch := (MeasurableSet.iUnion hReads_m).compl
  have hae_anch : ∀ᵐ x ∂entrance p,
      Q (x.1.record p.ρ (τ x.1)) {y | (x.1.record p.ρ (τ x.1), y) ∈ B_anch} = 0 →
      (x.1.record p.ρ (τ x.1), (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2)) ∉ B_anch :=
    ae_given_null_transfer hGiven hBanch_m
  let B_radHit : Set (ExteriorRecord × (Radial × ModField punctured p.r)) :=
    {z | ‖oinvRec z.1 (tipJoint (timeFn (z.1, z.2.1), z.2.1))‖ ≠ R_o}
  have hBradHit_m : MeasurableSet B_radHit :=
    (measurableSet_eq_fun ((hoinv_m.comp (measurable_fst.prodMk
      (htipJoint_m.comp ((htimeFn_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd))))).norm) measurable_const).compl
  have hae_radHit : ∀ᵐ x ∂entrance p,
      Q (x.1.record p.ρ (τ x.1)) {y | (x.1.record p.ρ (τ x.1), y) ∈ B_radHit} = 0 →
      (x.1.record p.ρ (τ x.1), (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2)) ∉ B_radHit :=
    ae_given_null_transfer hGiven hBradHit_m
  -- Also note `Q rec` concentrates on `y.1.tip 0 = cis (wRec rec)` (since `y.1.W 0 = wRec rec` holds `entrance p`-a.s. and is Borel!):
  let E_startW : Set (ExteriorRecord × (Radial × ModField punctured p.r)) :=
    {z | z.2.1.W 0 = wRec z.1}
  have hEstartW_m : MeasurableSet E_startW :=
    measurableSet_eq_fun ((measurable_pi_apply (0 : ℝ≥0)).comp (N20_1T.measurable_W.comp (measurable_fst.comp measurable_snd)))
      (hwRec_m.comp measurable_fst)
  have hQ_startW : ∀ᵐ x ∂entrance p,
      ∀ᵐ y ∂Q (x.1.record p.ρ (τ x.1)), y.1.W 0 = wRec (x.1.record p.ρ (τ x.1)) := by
    let μX := (entrance p).map (fun x => x.1.record p.ρ (τ x.1))
    haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hGiven.1
    have h0 : ∫⁻ rec, Q rec {y | (rec, y) ∈ E_startWᶜ} ∂μX = 0 := by
      let κ : Kernel ExteriorRecord (Radial × ModField punctured p.r) := ⟨Q, hGiven.2.2.1⟩
      have hjoint : (entrance p).map (fun x => (x.1.record p.ρ (τ x.1), (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))) =
          μX ⊗ₘ κ := by
        refine Measure.ext_prod fun A B hAm hBm => ?_
        rw [Measure.map_apply_of_aemeasurable (hGiven.1.prodMk hGiven.2.1) (hAm.prod hBm),
          Measure.compProd_apply_prod hAm hBm]
        change (entrance p) {x | x.1.record p.ρ (τ x.1) ∈ A ∧ (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ∈ B} = _
        rw [hGiven.2.2.2.2 A B hAm hBm,
          setLIntegral_map_of_aemeasurable hAm ((Measure.measurable_coe hBm).comp hGiven.2.2.1) hGiven.1]
      rw [← Measure.compProd_apply hEstartW_m.compl, ← hjoint,
        Measure.map_apply_of_aemeasurable (hGiven.1.prodMk hGiven.2.1) hEstartW_m.compl]
      refine ae_iff.1 (Eventually.of_forall fun x => ?_)
      change (x.1.inward (τ x.1)).W 0 = (x.1.initial p.ρ (τ x.1)).w
      simp [PlaneRay.inward, PlaneRay.initial, CircleWord.reciprocal]
    refine ae_of_ae_map hGiven.1 ?_
    exact ((lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (κ := ⟨Q, hGiven.2.2.1⟩) hEstartW_m.compl)).1 h0).mono
      fun rec hrec => ae_iff.2 hrec
  filter_upwards [hae_trans, hae_anch, hae_radHit, hQ_ae, hadm_ae, hQ_rad_good, hQ_startW] with
      x htrans hanch hradHit hQx ⟨hadm, hgen⟩ hQrad hQsw
  intro hrec_good ho_val ho_unf hloc_out β hβ hβ_lim A hAw hA hmatch hmaps hinner hF_H hF_diffH hF_injH hlim_A harg_A
  set e := x.1
  set s := τ e
  set rec := e.record p.ρ s
  set o := PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o
  have ho_eq : o = oRec rec := rfl
  have hoa : o.a = rec.2.2 := rfl
  have hgraph : o.planeGraph p (Q rec) := hQx o hoa ho_val ho_unf
  -- Identify `hullRec rec = e.trace s`, `βRec rec = β`, `FCode rec = localCoord A.embed` on `H`, `argCode rec = A.arg`!
  have hhull_eq : (hullRec rec : Set ℂ) = e.trace s := by
    have hgood_e : N21_3.GoodRay e := N21_3.goodRay_of_mem (N21_3.mem_goodSet_of_admissible hadm)
    have hlim_grid : Tendsto (fun n => gridRec n rec) atTop (𝓝 (N21_3.hullNC e s)) :=
      N21_3.tendsto_gridNC hgood_e s
    rw [hlim_grid.limUnder_eq, N21_3.coe_hullNC hgood_e s, (N21_3.isClosed_trace_of_admissible hadm s).closure_eq]
  have hrecDisk : reciprocalDisk (hullRec rec : Set ℂ) rec.1 (exteriorInverse (hullRec rec : Set ℂ) rec.1) := by
    rw [hhull_eq]; exact N21_3.reciprocalDisk_inv hadm s
  have h0_hull : (0 : ℂ) ∈ (hullRec rec : Set ℂ) := by rw [hhull_eq]; exact mem_insert _ _
  have hext_ag : ∀ u ∈ points punctured, extRec rec u = localCoord (e.inv s) u := fun u hu => by
    change extChartCode ((rec.1, hullRec rec), u) = _
    rw [hext_eq rec.1 (hullRec rec) h0_hull hrecDisk u hu]
    unfold PlaneRay.inv; rw [hhull_eq]; rfl
  have hof_ag : ∀ w, ofRec rec w = o.f w := fun _ => rfl
  have hoinv_ag : ∀ v, oinvRec rec v = o.inv v := fun _ => rfl
  have hβ_eq : βRec rec = β := by
    have hev_punc : ∀ᶠ n : ℕ in atTop, o.f (Complex.I / ((n : ℂ) + 1)) ∈ points punctured := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (2 * R_o))
      refine eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
      have hcap_mem : Complex.I / ((n : ℂ) + 1) ∈ points (hCap (2 * R_o)) := by
        have hopen : IsOpen (halfDisk (2 * R_o)) := isOpen_H.inter Metric.isOpen_ball
        rw [show points (hCap (2 * R_o)) = halfDisk (2 * R_o) from hopen.interior_eq]
        refine ⟨?_, ?_⟩
        · change 0 < (Complex.I / ((n : ℂ) + 1)).im
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have : Complex.I / ((n : ℂ) + 1) = (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I := by
            rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
          rw [this]; simp [hpos]
        · rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_I,
            show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : 1 / (2 * R_o) < (n : ℝ) + 1 := by
            have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
            ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R_o)).1 h1 |>.trans_eq (mul_comm _ _))
      exact (PlaneTurn.opening_chart (e.w s) (e.v s) p.ρ z_o R_o x_o hRo hzo).2.2 hcap_mem
    have hlim_rec : Tendsto (fun n : ℕ => Φ_rec rec (extRec rec (ofRec rec (Complex.I / ((n : ℂ) + 1))) + z₀))
        atTop (𝓝 (-(β⁻¹))) :=
      hβ_lim.congr' (hev_punc.mono fun n hn => by rw [hof_ag, hext_ag _ hn])
    unfold βRec; rw [hlim_rec.limUnder_eq, inv_neg, neg_neg, inv_inv]
  -- `FCode rec = localCoord A.embed` on ALL of `H`!
  have hFCode_H : EqOn (FCode rec) (localCoord A.embed) H := fun w hw => by
    obtain ⟨hAw_H, hof_punc, hP_w⟩ := hF_H w hw
    have hP_eq : PRec rec w - z₀ = localCoord (e.inv s) (o.f (localCoord A.embed w)) := by
      change receiveInverse (βRec rec) 1 (Ψ_rec rec) w - z₀ = _
      rw [hβ_eq, ← hP_w, add_sub_cancel_right]
    have hmem_Sj : ((rec.1, hullRec rec), PRec rec w - z₀) ∈ S_j := by
      refine ⟨h0_hull, hrecDisk, ?_⟩
      rw [hP_eq]; unfold PlaneRay.inv; rw [hhull_eq]
      exact ⟨o.f (localCoord A.embed w), hof_punc, rfl⟩
    have hj_eq : jCode ((rec.1, hullRec rec), PRec rec w - z₀) = o.f (localCoord A.embed w) := by
      rw [hjCode_eq _ hmem_Sj]
      have hinj : InjOn (localCoord (exteriorInverse (hullRec rec : Set ℂ) rec.1)) (points punctured) := by
        rw [PlaneTurn.points_punctured]
        exact (N21_3.isConformalBijection_chart hrecDisk).2.injOn
      have hP_eq' : PRec rec w - z₀ =
          localCoord (exteriorInverse (hullRec rec : Set ℂ) rec.1) (o.f (localCoord A.embed w)) := by
        rw [hP_eq]; unfold PlaneRay.inv; rw [hhull_eq]; rfl
      change Function.invFunOn (localCoord (exteriorInverse (hullRec rec : Set ℂ) rec.1))
        (points punctured) (PRec rec w - z₀) = o.f (localCoord A.embed w)
      rw [hP_eq']; exact hinj.leftInvOn_invFunOn hof_punc
    change oinvRec rec (jCode ((rec.1, hullRec rec), PRec rec w - z₀)) = localCoord A.embed w
    rw [hj_eq, hoinv_ag]
    have hz_im : 0 < z_o.im := by linarith
    have hne_z : z_o - star z_o ≠ 0 := fun h0 => by
      have := congrArg Complex.im (sub_eq_zero.1 h0); simp at this; linarith
    have hne_s : localCoord A.embed w - star z_o ≠ 0 := fun h0 => by
      have := congrArg Complex.im (sub_eq_zero.1 h0); simp at this; linarith [hAw_H]
    have hp_ne : o.poleImage ≠ 0 :=
      div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith))
        (fun h => by have := congrArg Complex.im h; simp at this; linarith)
    unfold Opening.inv Opening.f
    field_simp [hne_s, hp_ne, hne_z]; ring
  have hmid_H : points N.middle.inside ⊆ H := fun w hw => hN.2.1.2.2.2.1 ⟨w, hw, rfl⟩
  have hFCode_ag : EqOn (FCode rec) (localCoord A.embed) (points N.middle.inside) := hFCode_H.mono hmid_H
  -- `argCode rec = A.arg` on `points N.middle.inside` via `N4_6LiftCode.normalized_lifts_eq`!
  have hargCode_ag : EqOn (argCode rec) A.arg (points N.middle.inside) := by
    obtain ⟨θ_norm, hθ_lift, hθ_I, hθ_eq⟩ := harg_A
    have hFc_diff : DifferentiableOn ℂ (FCode rec) H := hF_diffH.congr hFCode_H
    have hFc_inj : InjOn (FCode rec) H := hF_injH.congr hFCode_H.symm
    obtain ⟨hNorm_lift, hNorm_I⟩ := hθNorm_spec rec hFc_diff hFc_inj
    have hderiv_eq : EqOn (deriv (FCode rec)) (deriv (localCoord A.embed)) H := fun w hw =>
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_H.mem_nhds hw) hFCode_H)
    have hNorm_lift' : Lift H (localCoord A.embed) (fun w => θNormCode (rec, w)) :=
      ⟨hNorm_lift.1, fun w hw => hderiv_eq hw ▸ hNorm_lift.2 w hw⟩
    have hNorm_I' : θNormCode (rec, Complex.I) = Complex.arg (deriv (localCoord A.embed) Complex.I) := by
      rw [hNorm_I, hderiv_eq (by change 0 < Complex.I.im; simp)]
    have hθ_same : EqOn (fun w => θNormCode (rec, w)) θ_norm H :=
      N4_6CommonReceiver.normalized_lifts_eq hNorm_lift' hθ_lift (hNorm_I'.trans hθ_I.symm)
    intro w hw
    rw [hθ_eq hw]; change θNormCode (rec, w) + (n_lift : ℝ) * (2 * π) = _; rw [hθ_same (hmid_H hw)]
  -- Check `GCode rec (FCode rec w) = w` on `points N.middle.inside` and `DCode rec = FCode rec '' points N.middle.inside`:
  have hGCode_left : ∀ w ∈ points N.middle.inside, GCode rec (FCode rec w) = w := fun w hw => by
    have hFw : FCode rec w = localCoord A.embed w := hFCode_ag hw
    rw [hFw]
    obtain ⟨_, hof_punc, hP_w⟩ := hF_H w (hmid_H hw)
    change N4_6ReceiveCoord.receiveCoord (βRec rec) 1 (Φ_rec rec)
      (extRec rec (ofRec rec (localCoord A.embed w)) + z₀) = w
    rw [hβ_eq, hof_ag, hext_ag _ hof_punc, hP_w]
    -- `receiveCoord β 1 Φ (receiveInverse β 1 Ψ w) = w` by `Φ (Ψ z) = z` + Möbius inverse algebra!
    unfold N4_6ReceiveCoord.receiveCoord N4_6ReceiveInverse.receiveInverse
    rw [(hchart rec hrec_good).2.2.2.2.2.2 _ (by
      -- `(w - I) / (w + I) ∈ ball 0 1` for `w ∈ H`!
      have hden : w + Complex.I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hmid_H hw]
      change ‖β⁻¹ * ((w - Complex.I) / (w + Complex.I))‖ < 1
      rw [norm_mul, norm_inv, hβ, inv_one, one_mul, norm_div, div_lt_one (norm_pos_iff.2 hden),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp; nlinarith [show (0 : ℝ) < w.im from hmid_H hw])]
    have hβ_ne : β ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hden : w + Complex.I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hmid_H hw]
    rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul, one_mul]
    have hden2 : (1 : ℂ) - (w - Complex.I) / (w + Complex.I) ≠ 0 := by
      rw [sub_ne_zero]; intro h; have := (div_eq_iff hden).1 h.symm
      have := congrArg Complex.im this; simp at this
    field_simp [hden, hden2]; ring
  have hDCode_eq : DCode rec = FCode rec '' points N.middle.inside := by
    ext u; constructor
    · intro hu; exact ⟨GCode rec u, hu.1, hu.2⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [hGCode_left w hw]; exact hw, by rw [hGCode_left w hw]⟩
  have hEmid_ag : ∀ h_cap : Fld (hCap (2 * R_o)),
      E_mid (rec, h_cap) = coordField N.middle.inside (localCoord A.embed) A.arg (chi k) h_cap := fun h_cap => by
    have hsub := N4_1.middle_subset_outer hN
    have hFd : DifferentiableOn ℂ (FCode rec) (points N.middle.inside) :=
      (hA.2.2.2.2.2.2.1.mono hsub).congr hFCode_ag
    have hFi : InjOn (FCode rec) (points N.middle.inside) :=
      ((N4_1.injOn_localCoord hA).mono hsub).congr hFCode_ag.symm
    have hFm : MapsTo (FCode rec) (points N.middle.inside) (points (hCap (2 * R_o))) := fun w hw => by
      rw [hFCode_ag hw]; exact hmaps hw
    have hb : ContinuousOn (fun w => -chi k * argCode rec w) (points N.middle.inside) :=
      ((hA.2.2.2.2.2.2.2.1.1.mono hsub).congr hargCode_ag).const_mul _
    rw [hEmid_eq rec hFd hFi hFm hb hGCode_left hDCode_eq h_cap]
    exact N4_6FieldRead.pullAdd_congr_on h_cap hFCode_ag fun w hw => by rw [hargCode_ag hw]
  have hSCode_ag : ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      SCode (rec, c) = A.segment N c := by
    have hlim' : ∀ z ∈ closure (onSphere N.outer.inside),
        value z ∈ Hbar ∧ Tendsto (fun w => pt (FCode rec w)) (𝓝[H] (value z)) (𝓝 (A.embed z)) := fun z hz =>
      ⟨(hlim_A z hz).1, (hlim_A z hz).2.congr' (eventually_nhdsWithin_of_forall fun w hw => congrArg pt (hFCode_H hw).symm)⟩
    exact (hSCode_eq rec A hA hFCode_ag hargCode_ag hlim').1
  -- Check `o.interval = I_anch` and `o.word.heights k x_o = Word.bare.heights k x_o`!
  have ho_ready : N29_2.openingReady (e.w s) (e.v s) p.ρ z_o R_o x_o :=
    ⟨ho_val.2.2.2.1 0, hloc_out, (ho_unf 0).1, (ho_unf 0).2⟩
  have ho_int : o.interval = I_anch :=
    (N29_2.openingReady_spec ho_val.1 hRo hzo hxo ho_ready).2.2
  have ho_ht : o.word.heights k x_o = Word.bare.heights k x_o := by
    unfold Word.heights
    split_ifs with hxneg
    · have hcum0 : o.word.cum .left |x_o| = 0 := by
        unfold Word.cum
        refine Finset.sum_eq_zero fun i _ => ?_
        have hmem := List.get_mem (o.word.atSide .left) i
        simp only [Opening.word, Word.atSide, Side.select, List.mem_map, List.mem_filter,
          List.mem_reverse, List.mem_ofFn, decide_eq_true_eq] at hmem
        obtain ⟨j, hgt, _⟩ := hmem
        exact absurd ((ho_unf j).2 hgt) (not_lt.2 hxneg.le)
      rw [hcum0, show Word.bare.cum .left |x_o| = 0 from Finset.sum_eq_zero fun i _ => Fin.elim0 i]
    · have hxpos : 0 < x_o := by
        have hne : x_o ≠ 0 := fun h0 => by rw [h0, abs_zero] at hxo; linarith [hxo.1]
        exact lt_of_le_of_ne (not_lt.1 hxneg) hne.symm
      have hcum0 : o.word.cum .right |x_o| = 0 := by
        unfold Word.cum
        refine Finset.sum_eq_zero fun i _ => ?_
        have hmem := List.get_mem (o.word.atSide .right) i
        simp only [Opening.word, Word.atSide, Side.select, List.mem_map, List.mem_filter,
          List.mem_ofFn, decide_eq_true_eq] at hmem
        obtain ⟨j, hlt, _⟩ := hmem
        exact absurd ((ho_unf j).1 hlt) (not_lt.2 hxpos.le)
      rw [hcum0, show Word.bare.cum .right |x_o| = 0 from Finset.sum_eq_zero fun i _ => Fin.elim0 i]
  have hReads_iff : ∀ (j : ℤ) (y : Radial × ModField punctured p.r),
      (rec, y) ∈ ReadsEvent j ↔ o.reads k (kShift j (rec, y)) := fun j y => by
    change Tendsto (fun n => kShift j (rec, y) (T_anch n)) atTop (𝓝 (Word.bare.heights k x_o)) ↔
      Tendsto (fun n => kShift j (rec, y) (bankTest (hCap (2 * R_o)) (bumpIn o.interval) n))
        atTop (𝓝 (o.word.heights k x_o))
    rw [ho_int, ho_ht]
  -- Check that `kShift j (rec, y)` has `reduceField p.r (kShift j (rec, y)) = o.quotient p y.2`!
  have hkShift_red : ∀ (j : ℤ) (y : Radial × ModField punctured p.r),
      reduceField p.r (kShift j (rec, y)) = o.quotient p y.2 := fun j y => by
    have hrep_spec := (N25_2Pin.rep_spec hVpunc (N21_2.seed_r_pos hp) y.2).1
    have hEopen_eq : E_open (rec, y.2.rep) = pullAdd (hCap (2 * R_o)) o.f (o.correction p.q p.b) y.2.rep := rfl
    have hq_eq : o.quotient p y.2 = reduceField p.r (E_open (rec, y.2.rep)) := by
      unfold Opening.quotient ModField.inChart
      rw [← hrep_spec, hEopen_eq]; rfl
    rw [hq_eq]
    exact (Quot.sound ⟨j, rfl⟩).symm
  -- Check that for EVERY `j : ℤ`, `Q rec {y | (rec, y) ∈ B_bad j} = 0`!
  have hQ_null : ∀ j : ℤ, Q rec {y | (rec, y) ∈ B_bad j} = 0 := fun j => by
    -- Push `ae_turnGraph_of_opening_reference` and `ae_bank_pin_of_opening_reference` from `o.reference k` to `Q rec`!
    have hπ_ref : AEMeasurable (fun z : Curve × HField =>
        (z.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) z.2)) (paired k o.word) :=
      ((N4_6RandomEdge.measurable_through_edge (isClosed_outerCircle o.R)).comp measurable_fst).prodMk
        ((measurable_restrictField (fun w hw => (interior_subset hw).1)).comp measurable_snd) |>.aemeasurable
    have hmatch_turn : (turnLaunch .bare 0).matchesOn N k A := by
      intro u hu; simpa [turnLaunch, idLaunch] using hmatch u hu
    have href_G := ae_turnGraph_of_opening_reference hk hN hRo hG₀ hAw hA hmatch_turn hmaps hinner hπ_ref
    have href_S := ae_bank_pin_of_opening_reference hk hN hS hAw hA hmatch hmaps hπ_ref
    have hQ_push : ∀ᵐ y ∂Q rec,
        G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) (o.anchored p y.2)) =
          A.segment N (o.cut y.1) ∧
        coordField N.middle.inside (localCoord A.embed) A.arg (chi k) (o.anchored p y.2) ∈ S_bank ∧
        (o.cut y.1).start = pt 0 ∧ (o.cut y.1).trace ⊆ closure half := by
      have href_geom : ∀ᵐ q ∂o.reference k, q.1.start = pt 0 ∧ q.1.trace ⊆ closure half := by
        unfold Opening.reference
        refine ae_map_of_ae hπ_ref ?_
        filter_upwards [N4_1.ae_paired_geom hk.1 (hAw ▸ hA.1).1] with z hz
        exact ⟨by unfold Curve.through; rw [N1_1J.part_start]; exact hz.1,
          (N30_1Subparts.trace_part_subset z.1 0 _).trans hz.2⟩
      have href_all : ∀ᵐ q ∂o.reference k,
          G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) q.2) = A.segment N q.1 ∧
          coordField N.middle.inside (localCoord A.embed) A.arg (chi k) q.2 ∈ S_bank ∧
          q.1.start = pt 0 ∧ q.1.trace ⊆ closure half := by
        filter_upwards [href_G, href_S, href_geom] with q h1 h2 h3; exact ⟨h1, h2, h3.1, h3.2⟩
      have hQ_eq := hgraph.2.2.1.1.ae_le href_all
      -- Pull back along `y ↦ (o.cut y.1, o.anchored p y.2)` via `exists_measurable_superset_of_null`!
      obtain ⟨N_p, hNp_sub, hNp_m, hNp_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ_eq)
      have hmap0 : Q rec ((fun y => (o.cut y.1, o.anchored p y.2)) ⁻¹' N_p) = 0 := by
        -- Note `o.Law` gives `Equivalent ((Q rec).map f) (o.reference k)`; if `f` is not `AEMeasurable`, `Measure.map` is `0` which contradicts `o.reference k ≠ 0`!
        have hf_ae : AEMeasurable (fun y : Radial × ModField punctured p.r => (o.cut y.1, o.anchored p y.2)) (Q rec) := by
          by_contra hnot
          have hm0 : (Q rec).map (fun y => (o.cut y.1, o.anchored p y.2)) = 0 := Measure.map_of_not_aemeasurable hnot
          have href0 : o.reference k univ = 0 := hgraph.2.2.1.2 (by rw [hm0]; rfl)
          have hprob_ref : IsProbabilityMeasure (o.reference k) := by
            unfold Opening.reference
            haveI : IsProbabilityMeasure (paired k o.word) := N4_1.isProbabilityMeasure_paired hk.1 (hAw ▸ hA.1).1
            exact Measure.isProbabilityMeasure_map hπ_ref
          exact one_ne_zero (hprob_ref.measure_univ.symm.trans href0)
        rw [← Measure.map_apply_of_aemeasurable hf_ae hNp_m]; exact hNp_0
      exact (ae_iff.2 hmap0).mono fun y hy => by by_contra hnot; exact hy (hNp_sub hnot)
    rw [← ae_iff]
    filter_upwards [hQ_push, hgraph.2.1, hQrad ho_val.1.1, hQsw] with y hy_push hy_gr hy_rad hy_sw
    intro hmem_bad
    have hread_j : o.reads k (kShift j (rec, y)) := (hReads_iff j y).1 hmem_bad.1
    -- By uniqueness `hy_gr.2`, `kShift j (rec, y) = o.anchored p y.2`!
    have hanch_eq : kShift j (rec, y) = o.anchored p y.2 := by
      have hspec := Classical.epsilon_spec (p := fun k' => reduceField p.r k' = o.quotient p y.2 ∧ o.reads p.q k')
        hy_gr.2.exists
      exact hy_gr.2.unique ⟨hkShift_red j y, hread_j⟩ hspec
    -- Also `cutCode (rec, y.1) = o.cut y.1`!
    have htip0 : y.1.tip 0 = cis (wRec rec) := by
      have h0_eq : y.1.tip 0 = cis (y.1.W 0) := radialTip_zero y.1.W
      rw [h0_eq, hy_sw]
    have hcut_eq : cutCode (rec, y.1) = o.cut y.1 := by
      have htip_cont : Continuous y.1.tip := by
        have h1 := hy_rad.1.1; rw [hy_rad.2.1] at h1
        simpa [continuousOn_univ] using h1.congr fun _ _ => rfl
      obtain ⟨htime_eq, hno_pole⟩ := htimeFn_eq rec y.1 hy_rad.1 hy_rad.2.1 hy_rad.2.2 htip0 hy_gr.1
      have heval_eq : ∀ u : unitInterval, cutEval (rec, y.1) u =
          pt (o.inv (y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal))) := fun u => by
        change pt (oinvRec rec (tipJoint (timeFn (rec, y.1) * (u : ℝ), y.1))) = _
        rw [htime_eq, htipJoint_eq y.1 hy_rad.1 hy_rad.2.1 hy_rad.2.2 htip_cont _
          (mul_nonneg (o.time y.1).coe_nonneg u.2.1)]
        rfl
      have hcont_eval : Continuous (cutEval (rec, y.1)) := by
        rw [show cutEval (rec, y.1) = fun u : unitInterval =>
            pt (o.inv (y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal))) from funext heval_eq]
        refine OnePoint.continuous_coe.comp ?_
        have hsub_t : ∀ u : unitInterval, (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal) ≤ o.time y.1 := fun u => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (o.time y.1).coe_nonneg u.2.1)]
          exact mul_le_of_le_one_right (o.time y.1).coe_nonneg u.2.2
        have hdiv_cont : Continuous (fun u : unitInterval =>
            (y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal) * star z_o - o.poleImage * z_o) /
            (y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal) - o.poleImage)) := by
          have ht_m : Continuous (fun u : unitInterval => y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal)) :=
            htip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
          exact ((ht_m.mul continuous_const).sub continuous_const).div (ht_m.sub continuous_const)
            fun u => sub_ne_zero.2 (hno_pole _ (hsub_t u))
        exact hdiv_cont
      have hcont_eq : ∀ u : unitInterval, cutCont (rec, y.1) u =
          pt (o.inv (y.1.tip (((o.time y.1 : ℝ) * (u : ℝ)).toNNReal))) := fun u =>
        (hcutCont_eq (rec, y.1) hcont_eval u).trans (heval_eq u)
      change Curve.ofRaw (cutCont (rec, y.1)) = Curve.ofFun _
      exact (N17_2Chart.ofFun_eq (f := cutCont (rec, y.1)) fun u => (hcont_eq u).symm).symm
    have hE_eq : E_mid (rec, kShift j (rec, y)) =
        coordField N.middle.inside (localCoord A.embed) A.arg (chi k) (o.anchored p y.2) := by
      rw [hanch_eq, hEmid_ag]
    have hS_eq : SCode (rec, cutCode (rec, y.1)) = A.segment N (o.cut y.1) := by
      rw [hcut_eq]; exact hSCode_ag (o.cut y.1) hy_push.2.2.1 hy_push.2.2.2
    exact hmem_bad.2 ⟨by rw [hE_eq, hS_eq]; exact hy_push.1, by rw [hE_eq]; exact hy_push.2.1⟩
  -- Prove `Q rec {y | (rec, y) ∈ B_anch} = 0` and `Q rec {y | (rec, y) ∈ B_radHit} = 0`!
  have hQ_anch_null : Q rec {y | (rec, y) ∈ B_anch} = 0 := by
    rw [← ae_iff]
    filter_upwards [hgraph.2.1] with y hy
    intro hnot
    obtain ⟨k_a, ⟨hred, hread⟩, _⟩ := hy.2
    have hcong : fieldCongr p.r (E_open (rec, y.2.rep)) k_a := by
      rw [← N25_2Pin.reduce_eq_iff, hred]
      have hrep_spec := (N25_2Pin.rep_spec hVpunc (N21_2.seed_r_pos hp) y.2).1
      unfold Opening.quotient ModField.inChart
      rw [← hrep_spec]; rfl
    obtain ⟨j, hj⟩ := hcong
    have hkj : kShift j (rec, y) = k_a := hj.symm
    exact hnot (mem_iUnion.2 ⟨j, (hReads_iff j y).2 (hkj ▸ hread)⟩)
  have hQ_hit_null : Q rec {y | (rec, y) ∈ B_radHit} = 0 := by
    rw [← ae_iff]
    filter_upwards [hgraph.2.1, hQrad ho_val.1.1, hQsw] with y hy_gr hy_rad hy_sw
    have htip_cont : Continuous y.1.tip := by
      have h1 := hy_rad.1.1; rw [hy_rad.2.1] at h1
      simpa [continuousOn_univ] using h1.congr fun _ _ => rfl
    have htip0 : y.1.tip 0 = cis (wRec rec) := by rw [radialTip_zero, hy_sw]
    obtain ⟨htime_eq, _⟩ := htimeFn_eq rec y.1 hy_rad.1 hy_rad.2.1 hy_rad.2.2 htip0 hy_gr.1
    change ¬ ‖oinvRec rec (tipJoint (timeFn (rec, y.1), y.1))‖ ≠ R_o
    rw [not_not, htime_eq, htipJoint_eq y.1 hy_rad.1 hy_rad.2.1 hy_rad.2.2 htip_cont _ (o.time y.1).coe_nonneg,
      Real.toNNReal_coe]
    exact hy_gr.1
  -- Apply `hanch`, `hradHit`, and `htrans` to the actual realization `y_act := (e.inward s, e.rechart p s x.2)`!
  set y_act : Radial × ModField punctured p.r := (e.inward s, e.rechart p s x.2)
  have hy_anch : (rec, y_act) ∉ B_anch := hanch hQ_anch_null
  have hy_hit : (rec, y_act) ∉ B_radHit := hradHit hQ_hit_null
  have hmem_reads : (rec, y_act) ∈ ⋃ j : ℤ, ReadsEvent j := by
    by_contra hnot; exact hy_anch hnot
  obtain ⟨j_act, hj_act⟩ := mem_iUnion.1 hmem_reads
  have hnot_bad : (rec, y_act) ∉ B_bad j_act := htrans j_act (hQ_null j_act)
  have hgood_act : G₀ (E_mid (rec, kShift j_act (rec, y_act))) = SCode (rec, cutCode (rec, y_act.1)) ∧
      E_mid (rec, kShift j_act (rec, y_act)) ∈ S_bank := by
    by_contra hnot; exact hnot_bad ⟨hj_act, hnot⟩
  -- Identify `kShift j_act (rec, y_act) = o.anchored p y_act.2` via `BankTest.reads_shift`!
  have hanch_act : kShift j_act (rec, y_act) = o.anchored p y_act.2 := by
    have hread_act : o.reads k (kShift j_act (rec, y_act)) := (hReads_iff j_act y_act).1 hj_act
    have hspec := Classical.epsilon_spec (p := fun k' => reduceField p.r k' = o.quotient p y_act.2 ∧ o.reads p.q k')
      ⟨kShift j_act (rec, y_act), hkShift_red j_act y_act, hread_act⟩
    have hcong : fieldCongr p.r (kShift j_act (rec, y_act)) (o.anchored p y_act.2) :=
      N25_2Pin.reduce_eq_iff.1 ((hkShift_red j_act y_act).trans hspec.1.symm)
    obtain ⟨m, hm⟩ := hcong
    have hm0 : (m : ℝ) * p.r = 0 := BankTest.reads_shift ho_val hread_act (hm ▸ hspec.2)
    rw [← hm, hm0, N25_2Pin.shift_zero]
  -- Identify `cutCode (rec, e.inward s) = o.cut (e.inward s)`!
  have hinw_valid : y_act.1.valid ∧ y_act.1.life = ⊤ ∧ Continuous y_act.1.W := by
    have hcont_e := N21_3.admissible_cont hadm
    refine ⟨?_, rfl, ?_⟩
    · refine ⟨?_, fun t _ => (((hgen (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl).1⟩
      -- Continuity of `(e.inward s).tip` on `{t | (t : ℝ≥0∞) < ⊤} = univ`:
      have hcont_at : ∀ t : ℝ≥0, ContinuousAt (e.inward s).tip t := fun t => by
        have hcon := ((hgen (s + (t : ℝ) + 1)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.1
        refine hcon.continuousAt ?_
        have hsub : Iio (t + 1) ⊆ {u : ℝ≥0 | s + (u : ℝ) ≤ s + (t : ℝ) + 1} := fun u hu => by
          have : (u : ℝ) < (t : ℝ) + 1 := by exact_mod_cast hu
          linarith
        exact Filter.mem_of_superset (Iio_mem_nhds (lt_add_one t)) hsub
      exact (continuous_iff_continuousAt.2 hcont_at).continuousOn
    · unfold PlaneRay.inward
      exact continuous_const.sub ((hcont_e.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have htip_act_cont : Continuous y_act.1.tip := by
    have h1 := hinw_valid.1.1; rw [hinw_valid.2.1] at h1
    simpa [continuousOn_univ] using h1.congr fun _ _ => rfl
  have htip0_act : y_act.1.tip 0 = cis (wRec rec) := by
    rw [radialTip_zero]; change cis ((e.inward s).W 0) = cis (e.initial p.ρ s).w
    simp [PlaneRay.inward, PlaneRay.initial, CircleWord.reciprocal]
  -- Wait: from `hy_hit : ‖oinvRec rec (tipJoint (timeFn (rec, y_act.1), y_act.1))‖ = R_o`:
  -- We get `‖o.inv (y_act.1.tip (o.time y_act.1))‖ = R_o`!
  have hhit_act : ‖o.inv (y_act.1.tip (o.time y_act.1))‖ = R_o := by
    -- From `hy_hit`, `‖o.inv (y_act.1.tip (timeFn (rec, y_act.1)).toNNReal)‖ = R_o`,
    -- which means `timeFn (rec, y_act.1) ≥ 0` hits `R_o`, so `o.time y_act.1` hits `R_o` by continuity + IVT!
    have hne : ‖oinvRec rec (tipJoint (timeFn (rec, y_act.1), y_act.1))‖ = R_o := not_not.1 hy_hit
    have htf_nn : 0 ≤ timeFn (rec, y_act.1) := by
      dsimp only [timeFn]; split_ifs
      · exact Real.sInf_nonneg fun _ ⟨_, h1, h2, _⟩ => h1 ▸ h2
      · exact le_rfl
    rw [htipJoint_eq y_act.1 hinw_valid.1 hinw_valid.2.1 hinw_valid.2.2 htip_act_cont _ htf_nn] at hne
    have hS_ne : {t : ℝ≥0 | R_o ≤ ‖o.inv (y_act.1.tip t)‖}.Nonempty := ⟨(timeFn (rec, y_act.1)).toNNReal, hne.ge⟩
    -- By continuity of `Φ_rad rec ∘ y_act.1.tip` and `Φ_rad rec (y_act.1.tip 0) < 0`:
    have hΦ_cont : Continuous (fun t : ℝ≥0 => Φ_rad rec (y_act.1.tip t)) := (hΦrad_cont rec).comp htip_act_cont
    have h0_ne_pole : y_act.1.tip 0 ≠ poleRec rec := by
      rw [htip0_act]; unfold poleRec
      intro he
      have h1 : star z_o / z_o = 1 :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) (by simpa [mul_div_assoc] using he.symm)
      have h2 := (div_eq_one_iff_eq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)).1 h1
      have h3 := congrArg Complex.im h2; simp at h3; linarith
    have h0_neg : Φ_rad rec (y_act.1.tip 0) < 0 := by
      have hinv0 : oinvRec rec (y_act.1.tip 0) = 0 := by
        rw [htip0_act]; unfold oinvRec poleRec
        have hz_ne : z_o ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
        rw [show cis (wRec rec) * star z_o - cis (wRec rec) * star z_o / z_o * z_o = 0 by
          rw [div_mul_cancel₀ _ hz_ne, sub_self], zero_div]
      by_contra hge; push_neg at hge
      have := (hΦrad_iff rec (y_act.1.tip 0) h0_ne_pole).1 hge
      rw [hinv0, norm_zero] at this; linarith
    have htf_ne_pole : y_act.1.tip (timeFn (rec, y_act.1)).toNNReal ≠ poleRec rec := fun hp => by
      have h0 : oinvRec rec (y_act.1.tip (timeFn (rec, y_act.1)).toNNReal) = 0 := by
        unfold oinvRec; rw [hp, sub_self, div_zero]
      rw [h0, norm_zero] at hne; linarith
    have hSΦ_ne : {t : ℝ≥0 | 0 ≤ Φ_rad rec (y_act.1.tip t)}.Nonempty :=
      ⟨(timeFn (rec, y_act.1)).toNNReal, (hΦrad_iff _ _ htf_ne_pole).2 hne.ge⟩
    set s_star := sInf {t : ℝ≥0 | 0 ≤ Φ_rad rec (y_act.1.tip t)}
    have hs_mem : 0 ≤ Φ_rad rec (y_act.1.tip s_star) :=
      (isClosed_le continuous_const hΦ_cont).csInf_mem hSΦ_ne (OrderBot.bddBelow _)
    have hs_pos : 0 < s_star := lt_of_le_of_ne (zero_le _) fun h0 => by rw [← h0] at hs_mem; linarith
    have hs_eq0 : Φ_rad rec (y_act.1.tip s_star) = 0 := by
      refine le_antisymm ?_ hs_mem
      have hlim : Tendsto (fun n : ℕ => Φ_rad rec (y_act.1.tip (((s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))).toNNReal)))
          atTop (𝓝 (Φ_rad rec (y_act.1.tip s_star))) := by
        refine (hΦ_cont.continuousAt.tendsto).comp ?_
        have h1 : Tendsto (fun n : ℕ => (s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))) atTop (𝓝 ((s_star : ℝ) - 0)) :=
          tendsto_const_nhds.sub (squeeze_zero (fun n => le_min s_star.coe_nonneg (by positivity))
            (fun n => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [sub_zero] at h1
        simpa [Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto (s_star : ℝ)).comp h1
      refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hlt : (((s_star : ℝ) - min (s_star : ℝ) (1 / ((n : ℝ) + 1))).toNNReal) < s_star := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.2 (min_le_left _ _))]
        linarith [lt_min (NNReal.coe_pos.2 hs_pos) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      by_contra hpos; push_neg at hpos
      exact not_le.2 hlt (csInf_le (OrderBot.bddBelow _) hpos.le)
    have hs_ne_pole : y_act.1.tip s_star ≠ poleRec rec := fun hp => by
      have := hΦrad_pole rec; rw [← hp, hs_eq0] at this; linarith
    have hs_norm : ‖o.inv (y_act.1.tip s_star)‖ = R_o := by
      have h1 : R_o * ‖y_act.1.tip s_star - poleRec rec‖ = ‖y_act.1.tip s_star * star z_o - poleRec rec * z_o‖ :=
        (sub_eq_zero.1 hs_eq0).symm
      change ‖(y_act.1.tip s_star * star z_o - poleRec rec * z_o) / (y_act.1.tip s_star - poleRec rec)‖ = R_o
      rw [norm_div, ← h1, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hs_ne_pole))]
    have hs_eq_time : o.time y_act.1 = s_star := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) hs_norm.ge) (le_csInf hS_ne fun t ht => ?_)
      by_cases hp : y_act.1.tip t = poleRec rec
      · exact csInf_le (OrderBot.bddBelow _) (hp ▸ (hΦrad_pole rec).le)
      · exact csInf_le (OrderBot.bddBelow _) ((hΦrad_iff _ _ hp).2 ht)
    rw [hs_eq_time]; exact hs_norm
  obtain ⟨htime_act, hno_pole_act⟩ :=
    htimeFn_eq rec y_act.1 hinw_valid.1 hinw_valid.2.1 hinw_valid.2.2 htip0_act hhit_act
  have hcut_act : cutCode (rec, y_act.1) = o.cut y_act.1 := by
    have heval_eq : ∀ u : unitInterval, cutEval (rec, y_act.1) u =
        pt (o.inv (y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal))) := fun u => by
      change pt (oinvRec rec (tipJoint (timeFn (rec, y_act.1) * (u : ℝ), y_act.1))) = _
      rw [htime_act, htipJoint_eq y_act.1 hinw_valid.1 hinw_valid.2.1 hinw_valid.2.2 htip_act_cont _
        (mul_nonneg (o.time y_act.1).coe_nonneg u.2.1)]
      rfl
    have hcont_eval : Continuous (cutEval (rec, y_act.1)) := by
      rw [show cutEval (rec, y_act.1) = fun u : unitInterval =>
          pt (o.inv (y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal))) from funext heval_eq]
      refine OnePoint.continuous_coe.comp ?_
      have hsub_t : ∀ u : unitInterval, (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal) ≤ o.time y_act.1 := fun u => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (o.time y_act.1).coe_nonneg u.2.1)]
        exact mul_le_of_le_one_right (o.time y_act.1).coe_nonneg u.2.2
      have ht_m : Continuous (fun u : unitInterval => y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal)) :=
        htip_act_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
      exact ((ht_m.mul continuous_const).sub continuous_const).div (ht_m.sub continuous_const)
        fun u => sub_ne_zero.2 (hno_pole_act _ (hsub_t u))
    have hcont_eq : ∀ u : unitInterval, cutCont (rec, y_act.1) u =
        pt (o.inv (y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal))) := fun u =>
      (hcutCont_eq (rec, y_act.1) hcont_eval u).trans (heval_eq u)
    change Curve.ofRaw (cutCont (rec, y_act.1)) = Curve.ofFun _
    exact (N17_2Chart.ofFun_eq (f := cutCont (rec, y_act.1)) fun u => (hcont_eq u).symm).symm
  -- Also check `(o.cut y_act.1).start = pt 0` and `(o.cut y_act.1).trace ⊆ closure half`!
  have hcut_geom : (o.cut y_act.1).start = pt 0 ∧ (o.cut y_act.1).trace ⊆ closure half := by
    have hcont_c : Continuous (fun u : unitInterval =>
        pt (o.inv (y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal)))) := by
      have hsub_t : ∀ u : unitInterval, (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal) ≤ o.time y_act.1 := fun u => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (o.time y_act.1).coe_nonneg u.2.1)]
        exact mul_le_of_le_one_right (o.time y_act.1).coe_nonneg u.2.2
      have ht_m : Continuous (fun u : unitInterval => y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal)) :=
        htip_act_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
      exact OnePoint.continuous_coe.comp (((ht_m.mul continuous_const).sub continuous_const).div
        (ht_m.sub continuous_const) fun u => sub_ne_zero.2 (hno_pole_act _ (hsub_t u)))
    refine ⟨?_, ?_⟩
    · unfold Opening.cut
      let r_cut : RawCurve := ⟨fun u => pt (o.inv (y_act.1.tip (((o.time y_act.1 : ℝ) * (u : ℝ)).toNNReal))), hcont_c⟩
      rw [← N17_2Chart.ofFun_eq (f := r_cut) fun _ => rfl]
      change r_cut 0 = pt 0
      simp only [r_cut, Set.Icc.coe_zero, mul_zero, Real.toNNReal_zero, htip0_act]
      congr 1
      unfold Opening.inv Opening.poleImage
      have hz_ne : z_o ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
      have hnum : cis (wRec rec) * star z_o - (cis (wRec rec) * star z_o / z_o) * z_o = 0 := by
        rw [div_mul_cancel₀ _ hz_ne, sub_self]
      change (cis (wRec rec) * star z_o - (cis (wRec rec) * star z_o / z_o) * z_o) / _ = 0
      rw [hnum, zero_div]
    · intro w hw
      have htr := N5_2.trace_ofFun hcont_c.continuousOn
      unfold Opening.cut at hw
      rw [htr] at hw
      obtain ⟨u, huI, rfl⟩ := hw
      set t := ((o.time y_act.1 : ℝ) * u).toNNReal
      have ht_le : t ≤ o.time y_act.1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (o.time y_act.1).coe_nonneg huI.1)]
        exact mul_le_of_le_one_right (o.time y_act.1).coe_nonneg huI.2
      have htip_clD : ‖y_act.1.tip t‖ ≤ 1 := by
        have hg := hinw_valid.1.2 t (by rw [hinw_valid.2.1]; exact ENNReal.coe_lt_top)
        exact Metric.mem_closedBall_zero_iff.1 (by
          have hlim_rad : Tendsto (fun m : ℕ => radialInv y_act.1.W t (((N20_1T.rho m : ℝ) : ℂ) * cis (y_act.1.W t)))
              atTop (𝓝 (y_act.1.tip t)) := N20_1T.tendsto_radialInv_tip hg
          refine isClosed_closedBall.mem_of_tendsto hlim_rad (Eventually.of_forall fun m => ?_)
          have hmD : ((N20_1T.rho m : ℝ) : ℂ) * cis (y_act.1.W t) ∈ D := by
            simp only [D, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (N20_1T.rho_nonneg m), Complex.norm_exp_ofReal_mul_I, mul_one]
            exact N20_1T.rho_lt_one m
          have hdom : radialInv y_act.1.W t (((N20_1T.rho m : ℝ) : ℂ) * cis (y_act.1.W t)) ∈ radialDomain y_act.1.W t :=
            hg.2.2.1.mapsTo hmD
          obtain ⟨y_sol, hy0, hym, _⟩ := hdom
          exact Metric.ball_subset_closedBall (hy0 ▸ hym ⟨le_rfl, t.coe_nonneg⟩))
      have him_nonneg : 0 ≤ (o.inv (y_act.1.tip t)).im := by
        -- For any `v` with `‖v‖ ≤ 1` and `v ≠ o.poleImage`, `(o.inv v).im ≥ 0` because
        -- `o.inv v = (v * star z_o - p * z_o) / (v - p)` with `‖p‖ = 1` and `z_o.im > 0`,
        -- so `((v * star z_o - p * z_o) * star (v - p)).im = z_o.im * (1 - ‖v‖^2) ≥ 0`!
        set v := y_act.1.tip t
        set pI := o.poleImage
        have hpI_norm : ‖pI‖ = 1 := by
          unfold pI Opening.poleImage
          rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
            div_self (norm_ne_zero_iff.2 fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)]
        have hne_vp : v - pI ≠ 0 := sub_ne_zero.2 (hno_pole_act t ht_le)
        have hdiv_im : (o.inv v).im = ((v * star z_o - pI * z_o) * star (v - pI)).im / Complex.normSq (v - pI) := by
          unfold Opening.inv; rw [Complex.div_im]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [hdiv_im]
        refine div_nonneg ?_ (Complex.normSq_nonneg _)
        have hnum_im : ((v * star z_o - pI * z_o) * star (v - pI)).im = z_o.im * (Complex.normSq pI - Complex.normSq v) := by
          simp only [map_sub, sub_mul, mul_sub, mul_im, mul_re, sub_im, sub_re, conj_re, conj_im, Complex.normSq_apply]
          ring
        rw [hnum_im]
        have hpI_sq : Complex.normSq pI = 1 := by rw [← Complex.sq_norm, hpI_norm]; norm_num
        have hv_sq : Complex.normSq v ≤ 1 := by
          rw [← Complex.sq_norm]; nlinarith [norm_nonneg v]
        nlinarith [show 0 < z_o.im by linarith]
      -- `pt (o.inv (y_act.1.tip t)) ∈ closure half` since `0 ≤ (o.inv (y_act.1.tip t)).im`!
      refine mem_closure_of_tendsto (f := fun n : ℕ => pt (o.inv (y_act.1.tip t) + (1 / ((n : ℝ) + 1) : ℂ) * Complex.I))
        ?_ (Eventually.of_forall fun n => ⟨o.inv (y_act.1.tip t) + (1 / ((n : ℝ) + 1) : ℂ) * Complex.I, ?_, rfl⟩)
      · refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 ((0 : ℂ) * Complex.I)) :=
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
        rw [zero_mul] at h0
        simpa using (tendsto_const_nhds.add h0)
      · change 0 < (o.inv (y_act.1.tip t) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  rw [← hanch_act, ← hEmid_ag, ← hSCode_ag _ hcut_geom.1 hcut_geom.2, ← hcut_act]
  exact ⟨hgood_act.1, hgood_act.2, hp_params.2.2.2.2.1 ▸ hkShift_red j_act y_act⟩

/-! ## Section 3: Physical-field chart composition and `RaySample` transfer (`b.U = ⊤` and `b.U ≠ ⊤`) -/

/-- **Exact physical-field chart-composition identity**:
Whenever `e` is generated, `o` is a valid opening with `o.a = e.initial (2 - k) s`, `A` is a valid
`Launch` on `N` with `localCoord (e.inv s) (o.f (localCoord A.embed w)) = P w - z₀` on `points N.middle.inside`,
`α_P` is a derivative lift of `P` on `points N.middle.inside`, `H_full : PlaneField`, and
`k_anch : Fld (hCap (2 * o.R))` satisfies `reduceField (period k) k_anch = o.quotient (.flow k 0 0) (e.rechart (.flow k 0 0) s (reduceField (period k) H_full))`,
then for ANY window `O` with `MapsTo (fun w => P w - z₀) (points N.middle.inside) (points O)`:
there exists an integer `m_int : ℤ` such that
`coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch =`
`  shift (coordField N.middle.inside (fun w => P w - z₀) α_P (chi k) (restrictField O H_full)) (m_int * period k)`! -/
theorem physical_field_eq_shift_of_opening {k s : ℝ} (hk : flowing k)
    {e : PlaneRay} (he : e.admissible) (hgen : e.generated)
    {o : Opening} (ho_val : o.valid) (hoa : o.a = e.initial (2 - k) s)
    {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    (hmaps : MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R))))
    {z₀ : ℂ} {P : ℂ → ℂ} {α_P : ℂ → ℝ}
    (hP_eq : ∀ w ∈ points N.middle.inside, localCoord (e.inv s) (o.f (localCoord A.embed w)) + z₀ = P w)
    (hP_lift : Lift (points N.middle.inside) P α_P)
    (hP_diff : DifferentiableOn ℂ P (points N.middle.inside))
    (hP_inj : InjOn P (points N.middle.inside))
    {O : Window} (hP_mapsO : MapsTo (fun w => P w - z₀) (points N.middle.inside) (points O))
    (H_full : PlaneField) {k_anch : Fld (hCap (2 * o.R))}
    (hred : reduceField (period k) k_anch =
      o.quotient (.flow k 0 0) (e.rechart (.flow k 0 0) s (reduceField (period k) H_full))) :
    ∃ m_int : ℤ,
      coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch =
        shift (coordField N.middle.inside (fun w => P w - z₀) α_P (chi k) (restrictField O H_full))
          ((m_int : ℝ) * period k) := by
  let p : Seed := .flow k 0 0
  have hp_r : p.r = period k := (flow_seed_params hk).2.2.2.2.1
  have hsub_mid : points N.middle.inside ⊆ points N.outer.inside := N4_1.middle_subset_outer hN
  have hA_diff : DifferentiableOn ℂ (localCoord A.embed) (points N.middle.inside) :=
    hA.2.2.2.2.2.2.1.mono hsub_mid
  have hA_inj : InjOn (localCoord A.embed) (points N.middle.inside) :=
    (N4_1.injOn_localCoord hA).mono hsub_mid
  have hA_arg_cont : ContinuousOn A.arg (points N.middle.inside) :=
    hA.2.2.2.2.2.2.2.1.1.mono hsub_mid
  have hrecDisk : reciprocalDisk (e.trace s) s (e.inv s) := N21_3.reciprocalDisk_inv he s
  have hchart_ext := N21_3.isConformalBijection_chart hrecDisk
  have hf_diff : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by
    rw [PlaneTurn.points_punctured]; exact hchart_ext.1
  have hf_inj : InjOn (localCoord (e.inv s)) (points punctured) := by
    rw [PlaneTurn.points_punctured]; exact hchart_ext.2.injOn
  have hf_maps : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
    rw [PlaneTurn.points_punctured]; exact hchart_ext.2.mapsTo
  have ho_chart := PlaneTurn.opening_chart (e.w s) (e.v s) (2 - k) o.z o.R o.x ho_val.2.1 ho_val.2.2.1
  have ho_eq_b : o = PlaneTurn.before (e.w s) (e.v s) (2 - k) o.z o.R o.x := by
    cases o with | mk a z R x =>
      change Opening.mk a z R x = Opening.mk (CircleWord.reciprocal (e.w s) (e.v s) (2 - k)) z R x
      congr 1; exact hoa
  have hof_diff : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := ho_eq_b ▸ ho_chart.1
  have hof_inj : InjOn o.f (points (hCap (2 * o.R))) := ho_eq_b ▸ ho_chart.2.1
  have hof_maps : MapsTo o.f (points (hCap (2 * o.R))) (points punctured) := ho_eq_b ▸ ho_chart.2.2
  have hcap_ball3 : points (hCap (2 * o.R)) ⊆ Metric.ball (0 : ℂ) (3 * o.R) := fun u hu => by
    have hu' := (PlaneTurn.mem_of_points_hCap hu).2; rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcorr_cont : ContinuousOn (o.correction k 0) (points (hCap (2 * o.R))) :=
    (ho_eq_b ▸ PlaneTurn.continuousOn_correction (e.w s) (e.v s) (2 - k) o.z o.R o.x ho_val.2.1 ho_val.2.2.1 k 0).mono hcap_ball3
  have hct_cont : ContinuousOn (fun u => -e.chartTerm p s (localCoord (e.inv s) u)) (points punctured) := by
    have hc := (PlaneTurn.continuousOn_chartTerm hrecDisk p).comp hchart_ext.1.continuousOn hchart_ext.2.mapsTo
    rw [PlaneTurn.points_punctured]; exact hc.neg
  -- Unpack `hred`: `k_anch` equals `shift (pullAdd (hCap (2*o.R)) o.f (o.correction k 0) (pullAdd punctured f (-chartTerm) H_full)) (j₀ * period k)`!
  set k_raw : Fld (hCap (2 * o.R)) :=
    pullAdd (hCap (2 * o.R)) o.f (o.correction k 0)
      (pullAdd punctured (localCoord (e.inv s)) (fun u => -e.chartTerm p s (localCoord (e.inv s) u)) H_full)
  have hcong : fieldCongr (period k) k_raw k_anch := by
    rw [← N25_2Pin.reduce_eq_iff, hred]
    unfold Opening.quotient PlaneRay.rechart ModField.inChart
    simp only [hp_r]; rfl
  obtain ⟨j₀, hj₀⟩ := hcong
  -- Compute `coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch` via `pullAdd_comp` + `pullAdd_shift`!
  have hshift_pull : coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch =
      shift (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_raw) ((j₀ : ℝ) * period k) := by
    rw [← hj₀]
    exact PlaneTurn.pullAdd_shift hA_diff hA_inj hmaps (hA_arg_cont.const_mul (-chi k))
      ((j₀ : ℝ) * period k) 0 (fun _ _ => (sub_zero _).symm) k_raw
  -- Compose the three `pullAdd`s on `points N.middle.inside`:
  set F_mid : ℂ → ℂ := fun w => P w - z₀
  have hF_mid_eq : EqOn (localCoord (e.inv s) ∘ o.f ∘ localCoord A.embed) F_mid (points N.middle.inside) := fun w hw => by
    change localCoord (e.inv s) (o.f (localCoord A.embed w)) = P w - z₀
    rw [← hP_eq w hw, add_sub_cancel_right]
  have hcomp1 : pullAdd (hCap (2 * o.R)) o.f (o.correction k 0)
      (pullAdd punctured (localCoord (e.inv s)) (fun u => -e.chartTerm p s (localCoord (e.inv s) u)) H_full) =
      pullAdd (hCap (2 * o.R)) (localCoord (e.inv s) ∘ o.f)
        (fun u => o.correction k 0 u - e.chartTerm p s (localCoord (e.inv s) (o.f u))) H_full := by
    have h1 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := punctured) (W := hCap (2 * o.R))
      hf_diff hf_inj (mapsTo_univ _ _) hct_cont hof_diff hof_inj hof_maps hcorr_cont H_full
    refine h1.trans (N4_6FieldRead.pullAdd_congr_on H_full (fun _ _ => rfl) fun u _ => by ring)
  have hcomp2 : coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_raw =
      pullAdd N.middle.inside (localCoord (e.inv s) ∘ o.f ∘ localCoord A.embed)
        (fun w => -chi k * A.arg w +
          (o.correction k 0 (localCoord A.embed w) - e.chartTerm p s (localCoord (e.inv s) (o.f (localCoord A.embed w)))))
        H_full := by
    unfold coordField k_raw
    rw [hcomp1]
    have hgo_diff : DifferentiableOn ℂ (localCoord (e.inv s) ∘ o.f) (points (hCap (2 * o.R))) :=
      hf_diff.comp hof_diff hof_maps
    have hgo_inj : InjOn (localCoord (e.inv s) ∘ o.f) (points (hCap (2 * o.R))) :=
      hf_inj.comp hof_inj hof_maps
    have hgo_b : ContinuousOn (fun u => o.correction k 0 u - e.chartTerm p s (localCoord (e.inv s) (o.f u)))
        (points (hCap (2 * o.R))) :=
      hcorr_cont.sub (((PlaneTurn.continuousOn_chartTerm hrecDisk p).comp
        hchart_ext.1.continuousOn hchart_ext.2.mapsTo).comp hof_diff.continuousOn
        (fun u hu => PlaneTurn.points_punctured ▸ hof_maps hu))
    exact (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hCap (2 * o.R)) (W := N.middle.inside)
      hgo_diff hgo_inj (mapsTo_univ _ _) hgo_b hA_diff hA_inj hmaps (hA_arg_cont.const_mul (-chi k)) H_full).trans
      (N4_6FieldRead.pullAdd_congr_on H_full (fun _ _ => rfl) fun w _ => by ring)
  -- Now apply `opening_correction_sub_chartTerm_lift` on the connected open set `U_im := localCoord A.embed '' points N.middle.inside`!
  -- Better yet: build the continuous lift `α_g` of `localCoord (e.inv s) ∘ o.f` on `U_im` directly as `α_P ∘ A⁻¹ - A.arg ∘ A⁻¹`!
  have hmid_conn : IsPreconnected (points N.middle.inside) :=
    hN.2.1.2.2.1.isPreconnected
  let U_im : Set ℂ := localCoord A.embed '' points N.middle.inside
  have hUim_open : IsOpen U_im :=
    QuantumZipper.CA.isOpen_image_of_injOn N.middle.inside.isOpen hA_diff hA_inj
  have hUim_conn : IsPreconnected U_im := hmid_conn.image _ hA_diff.continuousOn
  have hUim_sub : U_im ⊆ points (hCap (2 * o.R)) := by rintro _ ⟨w, hw, rfl⟩; exact hmaps hw
  let A_inv : ℂ → ℂ := Function.invFunOn (localCoord A.embed) (points N.middle.inside)
  have hAinv_left : ∀ w ∈ points N.middle.inside, A_inv (localCoord A.embed w) = w := fun w hw =>
    hA_inj.leftInvOn_invFunOn hw
  have hAinv_diff : DifferentiableOn ℂ A_inv U_im :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv N.middle.inside.isOpen hA_diff hA_inj hAinv_left
  let α_g : ℂ → ℝ := fun u => α_P (A_inv u) - A.arg (A_inv u)
  have hα_g : Lift U_im (localCoord (e.inv s) ∘ o.f) α_g := by
    have hAinv_maps : MapsTo A_inv U_im (points N.middle.inside) := by
      rintro _ ⟨w, hw, rfl⟩; rw [hAinv_left w hw]; exact hw
    refine ⟨(hP_lift.1.comp hAinv_diff.continuousOn hAinv_maps).sub
        (hA_arg_cont.comp hAinv_diff.continuousOn hAinv_maps), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [show α_g (localCoord A.embed w) = α_P w - A.arg w by simp [α_g, hAinv_left w hw]]
    have hAw_u : localCoord A.embed w ∈ U_im := ⟨w, hw, rfl⟩
    have hchain : deriv (localCoord (e.inv s) ∘ o.f) (localCoord A.embed w) * deriv (localCoord A.embed) w = deriv P w := by
      have hd1 : HasDerivAt (localCoord (e.inv s) ∘ o.f) (deriv (localCoord (e.inv s) ∘ o.f) (localCoord A.embed w))
          (localCoord A.embed w) :=
        ((hf_diff.comp hof_diff hof_maps).differentiableAt ((hCap (2 * o.R)).isOpen.mem_nhds (hmaps hw))).hasDerivAt
      have hd2 : HasDerivAt (localCoord A.embed) (deriv (localCoord A.embed) w) w :=
        (hA_diff.differentiableAt (N.middle.inside.isOpen.mem_nhds hw)).hasDerivAt
      have hd_comp : HasDerivAt ((localCoord (e.inv s) ∘ o.f) ∘ localCoord A.embed)
          (deriv (localCoord (e.inv s) ∘ o.f) (localCoord A.embed w) * deriv (localCoord A.embed) w) w :=
        hd1.comp w hd2
      have hd_P : HasDerivAt ((localCoord (e.inv s) ∘ o.f) ∘ localCoord A.embed) (deriv P w) w := by
        have hP_at : HasDerivAt (fun z => P z - z₀) (deriv P w) w :=
          (hP_diff.differentiableAt (N.middle.inside.isOpen.mem_nhds hw)).hasDerivAt.sub_const z₀
        exact hP_at.congr_of_eventuallyEq (Filter.eventually_of_mem (N.middle.inside.isOpen.mem_nhds hw) hF_mid_eq)
      exact hd_comp.unique hd_P
    obtain ⟨hP_ne, hP_arg⟩ := hP_lift.2 w hw
    obtain ⟨hA_ne, hA_arg⟩ := hA.2.2.2.2.2.2.2.1.2 w (hsub_mid hw)
    have hgo_ne : deriv (localCoord (e.inv s) ∘ o.f) (localCoord A.embed w) ≠ 0 := fun h0 =>
      hP_ne (by rw [← hchain, h0, zero_mul])
    refine ⟨hgo_ne, ?_⟩
    have h1 : deriv (localCoord (e.inv s) ∘ o.f) (localCoord A.embed w) = deriv P w / deriv (localCoord A.embed) w :=
      eq_div_of_mul_eq hA_ne hchain
    rw [h1, norm_div, Complex.ofReal_div]
    conv_lhs => rw [hP_arg, hA_arg]
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    congr 1; unfold cis; congr 1; push_cast; ring
  -- Apply `opening_correction_sub_chartTerm_lift` on `U_im`!
  have hlogQ := N21_3.extLog_Q_spec hrecDisk
  have hlogL := N21_3.extLog_L_spec hrecDisk
  have hol_spec := PlaneTurn.logsExist (e.w s) (e.v s) (2 - k) o.z o.R o.x ho_val.2.1 ho_val.2.2.1
  obtain ⟨m_corr, hm_corr⟩ := opening_correction_sub_chartTerm_lift hk hoa hUim_conn hUim_open
    (hrecDisk.1.isOpen_range.preimage OnePoint.continuous_coe) (hof_maps.mono hUim_sub Subset.rfl) hf_maps hf_diff
    (hof_diff.mono hUim_sub) (fun u hu => N21_3.jCoord_chart hrecDisk (PlaneTurn.points_punctured ▸ hu))
    (N21_3.differentiableOn_jCoord hrecDisk)
    ⟨hlogQ.1, hlogQ.2.2⟩ ⟨hlogL.1, hlogL.2.2⟩
    ⟨(ho_eq_b ▸ hol_spec.1.1).mono (hUim_sub.trans hcap_ball3),
     fun w hw => (ho_eq_b ▸ hol_spec.1.2) w (hcap_ball3 (hUim_sub hw))⟩
    ⟨(ho_eq_b ▸ hol_spec.2.1).mono (hUim_sub.trans hcap_ball3),
     fun w hw => (ho_eq_b ▸ hol_spec.2.2) w (hcap_ball3 (hUim_sub hw))⟩
    (fun w hw h0 => by
      have hdom := hrecDisk.1.2.2.1 (by simpa [disc] using (PlaneTurn.points_punctured ▸ hof_maps (hUim_sub hw)).1)
      have hne_p : e.inv s (pt (o.f w)) ≠ pole := fun hp =>
        (PlaneTurn.points_punctured ▸ hof_maps (hUim_sub hw)).2
          (OnePoint.coe_injective (hrecDisk.1.2.1 (by simpa [disc] using (PlaneTurn.points_punctured ▸ hof_maps (hUim_sub hw)).1)
            (by simpa [disc] using Metric.mem_ball_self one_pos) (hp.trans hrecDisk.2.1.symm)))
      have hpt0 : e.inv s (pt (o.f w)) = pt 0 := by
        cases hv : e.inv s (pt (o.f w)) with
        | infty => exact (hne_p hv).elim
        | coe c => simp only [localCoord, value, hv] at h0; rw [h0]
      exact (connectedComponentIn_subset _ _ hdom) (hpt0 ▸ ⟨0, Or.inl rfl, rfl⟩))
    (fun w hw => (PlaneTurn.points_punctured ▸ hof_maps (hUim_sub hw)).2)
    (fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn (hCap (2 * o.R)).isOpen hof_diff hof_inj (hUim_sub hw))
    (fun u hu => QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hf_diff hf_inj hu)
    hα_g
  refine ⟨j₀ + m_corr, ?_⟩
  rw [hshift_pull, hcomp2]
  have hdrift_eq : ∀ w ∈ points N.middle.inside,
      -chi k * A.arg w +
        (o.correction k 0 (localCoord A.embed w) - e.chartTerm p s (localCoord (e.inv s) (o.f (localCoord A.embed w)))) =
      -chi k * α_P w + (m_corr : ℝ) * period k := fun w hw => by
    have hm := hm_corr (localCoord A.embed w) ⟨w, hw, rfl⟩
    rw [show α_g (localCoord A.embed w) = α_P w - A.arg w by simp [α_g, hAinv_left w hw]] at hm
    linarith
  have hpull_eq : pullAdd N.middle.inside (localCoord (e.inv s) ∘ o.f ∘ localCoord A.embed)
      (fun w => -chi k * A.arg w +
        (o.correction k 0 (localCoord A.embed w) - e.chartTerm p s (localCoord (e.inv s) (o.f (localCoord A.embed w)))))
      H_full =
      shift (coordField N.middle.inside F_mid α_P (chi k) (restrictField O H_full)) ((m_corr : ℝ) * period k) := by
    have h1 := N4_6FieldRead.pullAdd_congr_on H_full hF_mid_eq hdrift_eq
    rw [h1]
    have hF_diff : DifferentiableOn ℂ F_mid (points N.middle.inside) := hP_diff.sub (differentiableOn_const z₀)
    have hF_inj : InjOn F_mid (points N.middle.inside) := fun x hx y hy h => hP_inj hx hy (sub_left_inj.1 h)
    have hrestr : coordField N.middle.inside F_mid α_P (chi k) (restrictField O H_full) =
        coordField N.middle.inside F_mid α_P (chi k) H_full :=
      coordField_restrict_ambient' (le_top (a := O)) (chi k) hF_diff hF_inj hP_mapsO hP_lift.1 H_full
    rw [hrestr]
    have h2 := PlaneTurn.pullAdd_shift hF_diff hF_inj (mapsTo_univ _ _) (hP_lift.1.const_mul (-chi k))
      ((m_corr : ℝ) * period k) 0 (fun _ _ => (sub_zero _).symm) H_full
    -- `pullAdd` with `b + c` equals `shift (pullAdd with b) c`:
    have h3 : pullAdd N.middle.inside F_mid (fun w => -chi k * α_P w + (m_corr : ℝ) * period k) H_full =
        pullAdd N.middle.inside F_mid (fun w => -chi k * α_P w) (shift H_full ((m_corr : ℝ) * period k)) := by
      refine ContinuousLinearMap.ext fun φ => ?_
      have hpa1 := N4_6FieldCompose.pullAdd_rule hF_diff hF_inj (mapsTo_univ _ _)
        ((hP_lift.1.const_mul (-chi k)).add continuousOn_const)
      have hpa2 := N4_6FieldCompose.pullAdd_rule hF_diff hF_inj (mapsTo_univ _ _)
        (hP_lift.1.const_mul (-chi k))
      -- Actually `N25_2Pin.fld_ext`: both add `((m_corr : ℝ) * period k) * mass φ`!
      rw [h2, N25_2Pin.shift_apply]
      unfold coordField
      obtain ⟨P_op, -, hP_eq1, -, -⟩ := hpa1
      obtain ⟨P_op2, -, hP_eq2, -, -⟩ := hpa2
      -- Even simpler: `pullAdd_add_const`:
      have hlin : pullAdd N.middle.inside F_mid (fun w => -chi k * α_P w + (m_corr : ℝ) * period k) H_full =
          shift (pullAdd N.middle.inside F_mid (fun w => -chi k * α_P w) H_full) ((m_corr : ℝ) * period k) := by
        unfold pullAdd shift
        rw [add_assoc]; congr 1
        refine ContinuousLinearMap.ext fun ψ => ?_
        rw [N25_2Pin.regular_const,
          N25_2.regular_apply (((hP_lift.1.const_mul (-chi k)).add continuousOn_const).locallyIntegrableOn
            N.middle.inside.isOpen.measurableSet),
          N25_2.regular_apply ((hP_lift.1.const_mul (-chi k)).locallyIntegrableOn
            N.middle.inside.isOpen.measurableSet)]
        have hi1 : Integrable (fun z => (-chi k * α_P z) * ψ z) :=
          ((hP_lift.1.const_mul (-chi k)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
        have hi2 : Integrable (fun z => ((m_corr : ℝ) * period k) * ψ z) :=
          (continuousOn_const.locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
        have hsplit : (fun z => (-chi k * α_P z + (m_corr : ℝ) * period k) * ψ z) =
            fun z => (-chi k * α_P z) * ψ z + ((m_corr : ℝ) * period k) * ψ z := funext fun z => add_mul _ _ _
        rw [hsplit, integral_add hi1 hi2, integral_const_mul]; rfl
      rw [hlin, N25_2Pin.shift_apply]
    rw [h3, h2]
  rw [hpull_eq, N25_2Pin.shift_shift]
  congr 1; push_cast; ring

/-- **Physical-field turn-graph + bank-pinning transfer to ANY `RaySample b (.flow k 0 0) P z₀ θ₀ h γ`**
(uniformly handling BOTH the whole plane `b.U = ⊤` AND proper domains `b.U ≠ ⊤` via
`N27_3LocalGraph.exitJoint_local_ac_absolute` + `h22 : N25_1.N22_1Hyp`!). -/
theorem ae_raySample_physical_turnGraph {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k) (h22 : N25_1.N22_1Hyp) (h24 : N24_1Hyp)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} {θ₀ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hfit : b.fits (.flow k 0 0)) (hsamp : RaySample b (.flow k 0 0) P z₀ θ₀ h γ)
    {c_b a_pt c_s : ℂ} {r_b r_s q t_cap : ℝ} (hr_b : 0 < r_b) (hr_s : 0 < r_s)
    (hz₀ : z₀ ∉ Metric.ball c_b r_b) (haB : a_pt ∈ Metric.ball c_b r_b) (hqt : q ≤ t_cap)
    (hclB_U : closure (Metric.ball c_b r_b) ⊆ points b.U)
    {z_o : ℂ} {R_o x_o : ℝ} (hRo : 0 < R_o) (hzo : 8 * R_o < z_o.im)
    (hxo : |x_o| ∈ Ioo (3 * R_o / 2) (2 * R_o))
    {N : Nest} (hN : N.valid) (n_lift : ℤ)
    {G₀ : Fld N.middle.inside → Curve} (hG₀_m : Measurable G₀)
    (hG₀ : ∀ B : Launch, B.valid N → (turnLaunch .bare 0).matchesOn N k B →
      ∀ᵐ z ∂paired k B.word, G₀ (B.localField N k z.2) = B.segment N z.1)
    {S_bank : Set (Fld N.middle.inside)} (hS_m : MeasurableSet S_bank)
    (hS : ∀ A : Launch, A.valid N → (idLaunch .bare).matchesOn N k A →
      ∀ᵐ z ∂paired k A.word, A.localField N k z.2 ∈ S_bank)
    {Φ_rec Ψ_rec : ExteriorRecord → ℂ → ℂ}
    (hΦm : Measurable fun p : ExteriorRecord × ℂ => Φ_rec p.1 p.2)
    (hΨm : Measurable fun p : ExteriorRecord × ℂ => Ψ_rec p.1 p.2)
    (hchart : ∀ rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt,
      let U := connectedComponentIn (Metric.ball c_b r_b \ recTrace z₀ rec) a_pt
      IsConformalBijection (Φ_rec rec) U (Metric.ball 0 1) ∧ Φ_rec rec a_pt = 0 ∧
        0 < deriv (Φ_rec rec) a_pt ∧ (∀ z ∉ U, Φ_rec rec z = 0) ∧
        IsConformalBijection (Ψ_rec rec) (Metric.ball 0 1) U ∧
        (∀ z ∈ U, Ψ_rec rec (Φ_rec rec z) = z) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ_rec rec (Ψ_rec rec w) = w))
    (m_ex : ℕ) :
    let p : Seed := .flow k 0 0
    let V := around b.U z₀
    let Vm := exhauster V m_ex
    ∀ᵐ x ∂P,
      let r := γ x m_ex
      let s := planeRayExitBallCapped z₀ c_s r_s q t_cap r
      let rec := r.record p.ρ s
      let o := PlaneTurn.before (r.w s) (r.v s) p.ρ z_o R_o x_o
      closure ((fun w => w - z₀) '' Metric.ball c_b r_b) ⊆ points Vm →
      s < r.exitTime Vm →
      o.time (r.inward s) ∈ Ioo 0 (r.exitTime Vm - s).toNNReal →
      rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
      o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
      ∀ (β : ℂ), ‖β‖ = 1 →
        (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (r.inv s) (o.f (Complex.I / ((n : ℂ) + 1))) + z₀))
          atTop (𝓝 (-(β⁻¹)))) →
        ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
          MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
          A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
          (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
            localCoord (r.inv s) (o.f (localCoord A.embed w)) + z₀ =
              receiveInverse β 1 (Ψ_rec rec) w) →
          DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
          (∀ w ∈ closure (onSphere N.outer.inside),
            value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
          (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
            θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
            EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
          ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ_rec rec)) α_P →
          ∃ m_int : ℤ,
            let F_phys := shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec rec)) α_P (chi k) (h x))
              (θ₀ * chi k + (m_int : ℝ) * period k)
            F_phys ∈ S_bank ∧
            G₀ F_phys = A.segment N (o.cut (r.inward s)) := by
  let p : Seed := .flow k 0 0
  have hp : p.good := flow_seed_good hk
  have hp_r : p.r = period k := (flow_seed_params hk).2.2.2.2.1
  have hent := ae_entrance_turnGraph_at_stop hk h24 hr_b hr_s hz₀ haB hqt hRo hzo hxo hN n_lift
    hG₀_m hG₀ hS_m hS hΦm hΨm hchart
  have hent_adm : ∀ᵐ y ∂entrance p, y.1.admissible ∧ y.1.generated :=
    (N24_5.isEntrance hp).2.2.1.mono fun y hy =>
      ⟨⟨hy.1, fun T => ⟨(hy.2 T).1, (hy.2 T).2.1⟩⟩, fun T => (hy.2 T).1⟩
  let V := around b.U z₀
  let Vm := exhauster V m_ex
  have hExh : Exhausts V (exhauster V) := by
    by_cases hUt : b.U = ⊤
    · have har : V = ⊤ := by simp [V, around, hUt]
      rw [har]; exact Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) (by simp) isConnected_univ)
    · have hprop := N25_1.properData_around hfit.1 hfit.2.1 hUt hsamp.1 (θ₀ * p.σ)
      exact Classical.epsilon_spec (h22 p V (fun w => b.m (w + z₀) + θ₀ * p.σ) hp hprop).2.1
  -- Helper: from `e` (with `e.admissible`, `e.generated`, and `hent` holding at `(e, reduceField p.r H_full)`)
  -- and ANY `r := (e.addIndex j).exitRay Vm` with `s < r.exitTime Vm` and `closure (B_big - z₀) ⊆ points Vm`,
  -- deduce the exact physical conclusion for `(r, restrictField O H_full)`!
  have hstep_from_ent : ∀ {O : Window} (hO_sub : closure ((fun w => w - z₀) '' Metric.ball c_b r_b) ⊆ points O)
      (e : PlaneRay) (j : ℤ) (H_full : PlaneField),
      e.admissible → e.generated →
      (let rec := e.record p.ρ (planeRayExitBallCapped z₀ c_s r_s q t_cap e)
       let o := PlaneTurn.before (e.w (planeRayExitBallCapped z₀ c_s r_s q t_cap e))
         (e.v (planeRayExitBallCapped z₀ c_s r_s q t_cap e)) p.ρ z_o R_o x_o
       let k_anch := o.anchored p (e.rechart p (planeRayExitBallCapped z₀ c_s r_s q t_cap e) (reduceField p.r H_full))
       rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
       o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
       ∀ (β : ℂ), ‖β‖ = 1 →
         (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (e.inv (planeRayExitBallCapped z₀ c_s r_s q t_cap e))
           (o.f (Complex.I / ((n : ℂ) + 1))) + z₀)) atTop (𝓝 (-(β⁻¹)))) →
         ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
           MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
           A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
           (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
             localCoord (e.inv (planeRayExitBallCapped z₀ c_s r_s q t_cap e)) (o.f (localCoord A.embed w)) + z₀ =
               receiveInverse β 1 (Ψ_rec rec) w) →
           DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
           (∀ w ∈ closure (onSphere N.outer.inside),
             value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
           (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
             θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
             EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
           G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch) =
             A.segment N (o.cut (e.inward (planeRayExitBallCapped z₀ c_s r_s q t_cap e))) ∧
           coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch ∈ S_bank ∧
           reduceField (period k) k_anch =
             o.quotient p (e.rechart p (planeRayExitBallCapped z₀ c_s r_s q t_cap e) (reduceField p.r H_full))) →
      let r := (e.addIndex j).exitRay Vm
      let s := planeRayExitBallCapped z₀ c_s r_s q t_cap r
      let rec := r.record p.ρ s
      let o := PlaneTurn.before (r.w s) (r.v s) p.ρ z_o R_o x_o
      closure ((fun w => w - z₀) '' Metric.ball c_b r_b) ⊆ points Vm →
      s < r.exitTime Vm →
      o.time (r.inward s) ∈ Ioo 0 (r.exitTime Vm - s).toNNReal →
      rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
      o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
      ∀ (β : ℂ), ‖β‖ = 1 →
        (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (r.inv s) (o.f (Complex.I / ((n : ℂ) + 1))) + z₀))
          atTop (𝓝 (-(β⁻¹)))) →
        ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
          MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
          A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
          (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
            localCoord (r.inv s) (o.f (localCoord A.embed w)) + z₀ =
              receiveInverse β 1 (Ψ_rec rec) w) →
          DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
          (∀ w ∈ closure (onSphere N.outer.inside),
            value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
          (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
            θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
            EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
          ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ_rec rec)) α_P →
          ∃ m_int : ℤ,
            let F_phys := shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) α_P (chi k)
              (restrictField O (shift H_full ((j : ℝ) * p.r)))) ((m_int : ℝ) * period k)
            F_phys ∈ S_bank ∧
            G₀ F_phys = A.segment N (o.cut (r.inward s)) := by
    intro O hO_sub e j H_full hadm hgen hent_e hcl_Vm hs_lt hotime_lt hrec_g ho_val ho_unf hloc_out
      β hβ hβ_lim A hAw hA hmatch hmaps hinner hF_H hF_diffH hF_injH hlim_A harg_A α_P hαP
    set r := (e.addIndex j).exitRay Vm
    set s := planeRayExitBallCapped z₀ c_s r_s q t_cap r
    have hT_eq : r.exitTime Vm = e.exitTime Vm := by
      have hcont := (N21_3.admissible_cont hadm).1.2
      have hlim : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
      -- `r.η t = e.η (min (e.exitTime Vm) t)`:
      have hVm_exit : exitWindow Vm V := (hExh.1 m_ex).1
      have hhit : ∃ t, e.η t ∉ points Vm :=
        N22_1.generated_has_exit hgen hVm_exit.1 (hVm_exit.2.2.1.isBounded.subset subset_closure)
      exact (N22_1.exitRay_stopped_of_hit hVm_exit.1 hcont hlim hhit).1
    have hs_lt_e : s < e.exitTime Vm := hT_eq ▸ hs_lt
    -- Because `r.η u = e.η (min (e.exitTime Vm) u)` and `s < e.exitTime Vm`, `s = planeRayExitBallCapped ... e`!
    have hs_eq : s = planeRayExitBallCapped z₀ c_s r_s q t_cap e := by
      have hcont_e := (N21_3.admissible_cont hadm).1.2
      have hcont_r : Continuous r.η := hcont_e.comp (continuous_const.min continuous_id)
      -- Both `r` and `e` agree on `Iic (e.exitTime Vm)`, and `s < e.exitTime Vm` means `s` is attained strictly before `e.exitTime Vm`!
      unfold s planeRayExitBallCapped
      have hS_agree : ∀ t, t ≤ e.exitTime Vm → r.η t = e.η t := fun t ht => by
        change e.η (min (e.exitTime Vm) t) = e.η t; rw [min_eq_right ht]
      by_cases hcap : s < t_cap
      · have hne_r : {t : ℝ | q ≤ t ∧ t ≤ t_cap ∧ r.η t + z₀ ∉ Metric.ball c_s r_s}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have : s = t_cap := by unfold s planeRayExitBallCapped; rw [hemp, csInf_singleton]
          linarith
        obtain ⟨tw, htw⟩ := hne_r
        have hsp_r := planeRayExitBallCapped_spec hqt hcont_r htw.1 htw.2.1 htw.2.2
        have hse_out : e.η s + z₀ ∉ Metric.ball c_s r_s := by rw [← hS_agree s hs_lt_e.le]; exact hsp_r.2.2.1
        have hsp_e := planeRayExitBallCapped_spec hqt hcont_e hsp_r.1 hcap.le hse_out
        refine le_antisymm ?_ hsp_e.2.1
        by_contra hlt; push_neg at hlt
        have he_lt_e : planeRayExitBallCapped z₀ c_s r_s q t_cap e < e.exitTime Vm := hlt.trans hs_lt_e
        have hr_out : r.η (planeRayExitBallCapped z₀ c_s r_s q t_cap e) + z₀ ∉ Metric.ball c_s r_s := by
          rw [hS_agree _ he_lt_e.le]; exact hsp_e.2.2.1
        exact hr_out (hsp_r.2.2.2 _ hsp_e.1 hlt)
      · push_neg at hcap
        have hs_cap : s = t_cap := le_antisymm (planeRayExitBallCapped_le_cap _ _ _ _ _ r) hcap
        refine le_antisymm (hs_cap ▸ (le_planeRayExitBallCapped hqt e |> fun _ => ?_))
          (hs_cap ▸ (planeRayExitBallCapped_le_cap _ _ _ _ _ e))
        by_contra hlt; push_neg at hlt
        have hlt' : planeRayExitBallCapped z₀ c_s r_s q t_cap e < e.exitTime Vm := hlt.trans (hs_cap ▸ hs_lt_e)
        have hne_e : {t : ℝ | q ≤ t ∧ t ≤ t_cap ∧ e.η t + z₀ ∉ Metric.ball c_s r_s}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have : planeRayExitBallCapped z₀ c_s r_s q t_cap e = t_cap := by
            unfold planeRayExitBallCapped; rw [hemp, csInf_singleton]
          linarith
        obtain ⟨tw, htw⟩ := hne_e
        have hsp_e := planeRayExitBallCapped_spec hqt hcont_e htw.1 htw.2.1 htw.2.2
        have hr_out : r.η (planeRayExitBallCapped z₀ c_s r_s q t_cap e) + z₀ ∉ Metric.ball c_s r_s := by
          rw [hS_agree _ hlt'.le]; exact hsp_e.2.2.1
        have hle := (planeRayExitBallCapped_spec hqt hcont_r hsp_e.1 hlt.le hr_out).2.1
        linarith
    -- Since `r = (e.addIndex j).exitRay Vm` and `s < e.exitTime Vm`, `r.record p.ρ s = e.record p.ρ s` and `r.inv s = e.inv s`!
    have hrec_eq : r.record p.ρ s = e.record p.ρ s := by
      have hcis_add : ∀ u, cis (e.U u + (j : ℝ) * fullTurn) = cis (e.U u) := fun u => by
        unfold cis fullTurn
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have : Complex.exp (((j : ℝ) * (2 * π) : ℝ) * Complex.I) = 1 := by
          simpa [cis] using N21_2.cis_int j
        rw [this, mul_one]
      have hpast_eq : r.past s = e.past s := by
        funext u
        have hmin : min (e.exitTime Vm) (min u s) = min u s := min_eq_right ((min_le_right u s).trans hs_lt_e.le)
        change (cis (e.U (min (e.exitTime Vm) (min u s)) + (j : ℝ) * fullTurn),
          e.X (min (e.exitTime Vm) (min u s)), e.η (min (e.exitTime Vm) (min u s))) =
          (cis (e.U (min u s)), e.X (min u s), e.η (min u s))
        rw [hmin, hcis_add]
      have hinit_eq : r.initial p.ρ s = e.initial p.ρ s := by
        have hmin : min (e.exitTime Vm) s = s := min_eq_right hs_lt_e.le
        have hw : r.w s = e.w s := by
          unfold PlaneRay.w fracTurn
          change -(cis (e.U (min (e.exitTime Vm) s) + (j : ℝ) * fullTurn)).arg = -(cis (e.U s)).arg
          rw [hmin, hcis_add]
        have hv : r.v s = e.v s := by
          unfold PlaneRay.v; rw [hw]
          change e.w s - e.X (min (e.exitTime Vm) s) = e.w s - e.X s
          rw [hmin]
        unfold PlaneRay.initial; rw [hw, hv]
      unfold PlaneRay.record; rw [hpast_eq, hinit_eq]
    have hinv_eq : r.inv s = e.inv s := by
      unfold PlaneRay.inv PlaneRay.trace
      have htr : r.η '' Iic s = e.η '' Iic s := by
        ext w; simp only [mem_image, mem_Iic]
        refine exists_congr fun u => and_congr_right fun hu => ?_
        change (e.η (min (e.exitTime Vm) u) = w) ↔ (e.η u = w)
        rw [min_eq_right (hu.trans hs_lt_e.le)]
      rw [htr]
    have hw_eq : r.w s = e.w s := by
      have h := congrArg (fun z : ExteriorRecord => z.2.2.w) hrec_eq
      exact h
    have hv_eq : r.v s = e.v s := by
      have h := congrArg (fun z : ExteriorRecord => RMk.headV z.2.2) hrec_eq
      exact h
    -- Since `o.time (r.inward s) < ΔT = (e.exitTime Vm - s).toNNReal` and `(r.inward s).W = (e.inward s).W`
    -- on `[0, ΔT]`, we have `o.time (r.inward s) = o.time (e.inward s)` and `o.cut (r.inward s) = o.cut (e.inward s)`!
    have hseg_eq : A.segment N (PlaneTurn.before (r.w s) (r.v s) p.ρ z_o R_o x_o |>.cut (r.inward s)) =
        A.segment N (PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o |>.cut (e.inward s)) := by
      rw [hw_eq, hv_eq]
      set o_e := PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o
      set ΔT : ℝ≥0 := (e.exitTime Vm - s).toNNReal
      have hotime_pos : 0 < o_e.time (r.inward s) := by simpa [o_e, hw_eq, hv_eq] using hotime_lt.1
      have hotime_lt' : o_e.time (r.inward s) < ΔT := by
        simpa [o_e, ΔT, hT_eq, hw_eq, hv_eq] using hotime_lt.2
      have hW_agree : ∀ t : ℝ≥0, t ≤ ΔT → (r.inward s).W t = (e.inward s).W t := fun t ht => by
        have hst : s + (t : ℝ) ≤ e.exitTime Vm := by
          have : (t : ℝ) ≤ e.exitTime Vm - s := by
            have := NNReal.coe_le_coe.2 ht; rwa [Real.coe_toNNReal _ (sub_nonneg.2 hs_lt_e.le)] at this
          linarith
        unfold PlaneRay.inward
        change r.w s - (e.U (min (e.exitTime Vm) (s + t)) + (j : ℝ) * fullTurn -
          (e.U (min (e.exitTime Vm) s) + (j : ℝ) * fullTurn)) = e.w s - (e.U (s + t) - e.U s)
        rw [hw_eq, min_eq_right hst, min_eq_right hs_lt_e.le]; ring
      have htip_agree : ∀ t : ℝ≥0, t ≤ ΔT → (r.inward s).tip t = (e.inward s).tip t := fun t ht =>
        N21_2.radialTip_congr_prefix (fun u hu => hW_agree u (hu.trans ht))
      have htime_eq : o_e.time (r.inward s) = o_e.time (e.inward s) := by
        have hr_ne : {t : ℝ≥0 | R_o ≤ ‖o_e.inv ((r.inward s).tip t)‖}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have h0 : o_e.time (r.inward s) = 0 := by unfold Opening.time; rw [hemp]; rfl
          exact hotime_pos.ne' h0
        have he_ne : {t : ℝ≥0 | R_o ≤ ‖o_e.inv ((e.inward s).tip t)‖}.Nonempty := by
          obtain ⟨u, hu, hu_lt⟩ := exists_lt_of_csInf_lt hr_ne hotime_lt'
          exact ⟨u, by rwa [← htip_agree u hu_lt.le]⟩
        refine le_antisymm ?_ ?_
        · refine le_csInf he_ne fun t ht => ?_
          by_cases htΔ : t ≤ ΔT
          · exact csInf_le (OrderBot.bddBelow _) (by rwa [htip_agree t htΔ])
          · exact hotime_lt'.le.trans (le_of_not_ge htΔ)
        · refine le_csInf hr_ne fun t ht => ?_
          by_cases htΔ : t ≤ ΔT
          · exact csInf_le (OrderBot.bddBelow _) (by rwa [← htip_agree t htΔ])
          · obtain ⟨u, hu, hu_lt⟩ := exists_lt_of_csInf_lt hr_ne hotime_lt'
            have heu : o_e.time (e.inward s) ≤ u := csInf_le (OrderBot.bddBelow _) (by rwa [← htip_agree u hu_lt.le])
            exact heu.trans (hu_lt.le.trans (le_of_not_ge htΔ))
      have hcut_eq : o_e.cut (r.inward s) = o_e.cut (e.inward s) := by
        unfold Opening.cut
        congr 1; funext u
        rw [htime_eq]
        have hu_le : ((o_e.time (e.inward s) : ℝ) * (u : ℝ)).toNNReal ≤ ΔT := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (o_e.time (e.inward s)).coe_nonneg u.2.1)]
          exact (mul_le_of_le_one_right (o_e.time (e.inward s)).coe_nonneg u.2.2).trans
            (NNReal.coe_le_coe.2 (htime_eq ▸ hotime_lt'.le))
        rw [htip_agree _ hu_le]
      rw [hcut_eq]
    -- Apply `hent_e` and `physical_field_eq_shift_of_opening`!
    have hres_e := hent_e (hs_eq ▸ hrec_eq ▸ hrec_g) (hs_eq ▸ hw_eq ▸ hv_eq ▸ ho_val)
      (hs_eq ▸ hw_eq ▸ hv_eq ▸ ho_unf) (hs_eq ▸ hw_eq ▸ hv_eq ▸ hloc_out)
      β hβ (hs_eq ▸ hrec_eq ▸ hinv_eq ▸ hw_eq ▸ hv_eq ▸ hβ_lim)
      A (hs_eq ▸ hw_eq ▸ hv_eq ▸ hAw) hA hmatch hmaps hinner
      (hs_eq ▸ hrec_eq ▸ hinv_eq ▸ hw_eq ▸ hv_eq ▸ hF_H) hF_diffH hF_injH hlim_A harg_A
    have hmid_H : points N.middle.inside ⊆ H := fun w hw => hN.2.1.2.2.2.1 ⟨w, hw, rfl⟩
    have hPC := N4_6ReceiveInverse.receiveInverse_conformal (hchart _ hrec_g).2.2.2.2.1 hβ (by simp)
    have hP_mapsO : MapsTo (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) (points N.middle.inside) (points O) := fun w hw =>
      hO_sub (subset_closure ⟨_, ((connectedComponentIn_subset _ _).trans diff_subset) (hPC.2.mapsTo (hmid_H hw)), rfl⟩)
    have hred_anch : reduceField (period k)
        ((PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o).anchored p (e.rechart p s (reduceField p.r H_full))) =
        (PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o).quotient p (e.rechart p s (reduceField p.r H_full)) :=
      hs_eq ▸ hres_e.2.2
    obtain ⟨m_int, hm_int⟩ := physical_field_eq_shift_of_opening hk hadm hgen
      (hw_eq ▸ hv_eq ▸ ho_val) rfl hN hA hmaps
      (fun w hw => hinv_eq ▸ hw_eq ▸ hv_eq ▸ (hF_H w (hmid_H hw)).2.2)
      hαP (hPC.1.mono hmid_H) (hPC.2.injOn.mono hmid_H) hP_mapsO H_full (hp_r ▸ hred_anch)
    -- Shift `H_full` by `j * p.r` changes `coordField ... (restrictField O H_full)` by `j * period k`!
    refine ⟨m_int - j, ?_⟩
    have hshift_j : coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) α_P (chi k)
        (restrictField O (shift H_full ((j : ℝ) * p.r))) =
        shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) α_P (chi k)
          (restrictField O H_full)) ((j : ℝ) * period k) := by
      have hF_d : DifferentiableOn ℂ (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) (points N.middle.inside) :=
        (hPC.1.mono hmid_H).sub (differentiableOn_const z₀)
      have hF_i : InjOn (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) (points N.middle.inside) :=
        fun x hx y hy he => hPC.2.injOn (hmid_H hx) (hmid_H hy) (sub_left_inj.1 he)
      have hr_sh : restrictField O (shift H_full ((j : ℝ) * p.r)) = shift (restrictField O H_full) ((j : ℝ) * period k) := by
        rw [hp_r]; refine N25_2Pin.fld_ext fun φ => ?_
        change (shift H_full ((j : ℝ) * period k)) (testIncl le_top φ) =
          shift (restrictField O H_full) ((j : ℝ) * period k) φ
        rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; rfl
      rw [hr_sh]
      exact PlaneTurn.pullAdd_shift hF_d hF_i hP_mapsO (hαP.1.const_mul (-chi k))
        ((j : ℝ) * period k) 0 (fun _ _ => (sub_zero _).symm) (restrictField O H_full)
    have hfield_eq : shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) α_P (chi k)
        (restrictField O (shift H_full ((j : ℝ) * p.r)))) (((m_int - j : ℤ) : ℝ) * period k) =
        coordField N.middle.inside (localCoord A.embed) A.arg (chi k)
          ((PlaneTurn.before (e.w s) (e.v s) p.ρ z_o R_o x_o).anchored p (e.rechart p s (reduceField p.r H_full))) := by
      rw [hshift_j, N25_2Pin.shift_shift, hm_int]
      congr 1; push_cast; ring
    rw [hfield_eq, hseg_eq]
    exact ⟨hres_e.2.1, hres_e.1⟩
  -- Now split on `b.U = ⊤` vs `b.U ≠ ⊤`!
  by_cases hUtop : b.U = ⊤
  · -- Plane case (`b.U = ⊤`):
    obtain ⟨_, _, hU_branch⟩ := hsamp
    rw [if_pos hUtop] at hU_branch
    obtain ⟨e_rv, hLaw_ent, hseq_ae⟩ := hU_branch
    have hLaw_ae := ae_of_ae_map hLaw_ent.1 (hLaw_ent.2.symm ▸ (hent.and hent_adm))
    filter_upwards [hLaw_ae, hseq_ae] with x ⟨hx_ent, hx_adm, hx_gen⟩ ⟨j, _, hγ_eq⟩
    intro hcl_Vm hs_lt hotime_lt hrec_g ho_val ho_unf hloc_out β hβ hβ_lim A hAw hA hmatch hmaps hinner
      hF_H hF_diffH hF_injH hlim_A harg_A α_P hαP
    have hVm_eq : exhauster (around b.U z₀) m_ex = exhauster ⊤ m_ex := by
      simp [around, hUtop]
    have hr_eq : γ x m_ex = ((e_rv x).addIndex j).exitRay (exhauster (around b.U z₀) m_ex) := by
      rw [hγ_eq, hVm_eq]; rfl
    -- `H_full := moveField ⊤ z₀ (θ₀ * chi k) (h x)` satisfies `shift H_full (j * p.r)` has `coordField` = shifted `h x`!
    set H_full : PlaneField := moveField ⊤ z₀ (θ₀ * p.σ) (h x)
    obtain ⟨m_int, hm_S, hm_G⟩ := hstep_from_ent (O := ⊤) (fun _ _ => trivial) (e_rv x) j H_full
      hx_adm hx_gen hx_ent hcl_Vm (hr_eq ▸ hs_lt) (hr_eq ▸ hotime_lt) (hr_eq ▸ hrec_g) (hr_eq ▸ ho_val) (hr_eq ▸ ho_unf)
      (hr_eq ▸ hloc_out) β hβ (hr_eq ▸ hβ_lim) A (hr_eq ▸ hAw) hA hmatch hmaps hinner
      (hr_eq ▸ hF_H) hF_diffH hF_injH hlim_A harg_A α_P (hr_eq ▸ hαP)
    refine ⟨m_int + j, ?_⟩
    -- Identify `coordField ... (P - z₀) (restrictField ⊤ (shift (moveField ⊤ z₀ (θ₀ * chi k) (h x)) (j * p.r)))`
    -- with `shift (coordField ... P (h x)) (θ₀ * chi k + j * period k)`!
    have hmid_H : points N.middle.inside ⊆ H := fun w hw => hN.2.1.2.2.2.1 ⟨w, hw, rfl⟩
    have hPC := N4_6ReceiveInverse.receiveInverse_conformal (hchart _ (hr_eq ▸ hrec_g)).2.2.2.2.1 hβ (by simp)
    have hF_d : DifferentiableOn ℂ (fun w => receiveInverse β 1 (Ψ_rec (γ x m_ex |>.record p.ρ _)) w - z₀) (points N.middle.inside) :=
      (hPC.1.mono hmid_H).sub (differentiableOn_const z₀)
    have hF_i : InjOn (fun w => receiveInverse β 1 (Ψ_rec (γ x m_ex |>.record p.ρ _)) w - z₀) (points N.middle.inside) :=
      fun u hu v hv he => hPC.2.injOn (hmid_H hu) (hmid_H hv) (sub_left_inj.1 he)
    have hmove_comp : shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) α_P (chi k)
        (restrictField ⊤ (shift H_full ((j : ℝ) * p.r)))) ((m_int : ℝ) * period k) =
        shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec _)) α_P (chi k) (h x))
          (θ₀ * chi k + ((m_int + j : ℤ) : ℝ) * period k) := by
      -- `moveField ⊤ z₀ (θ₀ * chi k) (h x) = pullAdd ⊤ (· + z₀) (θ₀ * chi k) (h x)`;
      -- pulling back by `w ↦ P w - z₀` composes `(· + z₀) ∘ (P - z₀) = P` and adds `θ₀ * chi k + j * period k`!
      have hr1 : restrictField ⊤ (shift H_full ((j : ℝ) * p.r)) = shift H_full ((j : ℝ) * period k) := by
        rw [hp_r]; exact N25_2Pin.fld_ext fun φ => rfl
      rw [hr1]
      have hsh1 := PlaneTurn.pullAdd_shift hF_d hF_i (mapsTo_univ _ _) (hαP.1.const_mul (-chi k))
        ((j : ℝ) * period k) 0 (fun _ _ => (sub_zero _).symm) H_full
      rw [hsh1, N25_2Pin.shift_shift]
      have hcomp_mv : coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) α_P (chi k) H_full =
          shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec _)) α_P (chi k) (h x)) (θ₀ * chi k) := by
        unfold coordField H_full moveField
        have hcomp := N4_6FieldCompose.pullAdd_comp (U := b.U) (V := ⊤) (W := N.middle.inside)
          (differentiableOn_id.add (differentiableOn_const z₀))
          (fun u _ v _ he => add_right_cancel he) (fun _ _ => by subst hUtop; trivial) continuousOn_const
          hF_d hF_i (mapsTo_univ _ _) (hαP.1.const_mul (-chi k)) (h x)
        rw [hcomp]
        have heq_f : EqOn ((fun w => w + z₀) ∘ fun w => receiveInverse β 1 (Ψ_rec _) w - z₀)
            (receiveInverse β 1 (Ψ_rec _)) (points N.middle.inside) := fun w _ => sub_add_cancel _ z₀
        have heq_b : EqOn (fun w => -chi k * α_P w + θ₀ * p.σ)
            (fun w => -chi k * α_P w + θ₀ * chi k) (points N.middle.inside) := fun _ _ => rfl
        rw [N4_6FieldRead.pullAdd_congr_on (h x) heq_f heq_b]
        unfold pullAdd shift
        rw [add_assoc]; congr 1
        refine N25_2Pin.fld_ext fun ψ => ?_
        rw [N25_2Pin.regular_const,
          N25_2.regular_apply (((hαP.1.const_mul (-chi k)).add continuousOn_const).locallyIntegrableOn
            N.middle.inside.isOpen.measurableSet),
          N25_2.regular_apply ((hαP.1.const_mul (-chi k)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet)]
        have hi1 := ((hαP.1.const_mul (-chi k)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
        have hi2 := (continuousOn_const.locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
        have hsp : (fun z => (-chi k * α_P z + θ₀ * chi k) * ψ z) = fun z => (-chi k * α_P z) * ψ z + (θ₀ * chi k) * ψ z :=
          funext fun z => add_mul _ _ _
        rw [hsp, integral_add hi1 hi2, integral_const_mul]; rfl
      rw [hcomp_mv, N25_2Pin.shift_shift]
      congr 1; push_cast; ring
    rw [← hr_eq] at hm_S hm_G
    rw [← hmove_comp]
    exact ⟨hm_S, hm_G⟩
  · -- Proper domain case (`b.U ≠ ⊤`): use `N27_3LocalGraph.exitJoint_local_ac_absolute`!
    obtain ⟨hz₀_U, hγm, hMaxLaw⟩ := hsamp
    rw [if_neg hUtop] at hMaxLaw
    have hV_prop : properData V (fun w => b.m (w + z₀) + θ₀ * p.σ) :=
      N25_1.properData_around hfit.1 hfit.2.1 hUtop hz₀_U (θ₀ * p.σ)
    have hVm_exit : exitWindow Vm V := (hExh.1 m_ex).1
    -- Pick a compact window `O` with `closure (points Vm) ⊆ points O` and `insideCompactly O V`!
    obtain ⟨O, hOV, hVmO⟩ : ∃ O : Window, insideCompactly O V ∧ closure (points Vm) ⊆ points O := by
      have hVm1 := hExh.1 (m_ex + 1)
      exact ⟨exhauster V (m_ex + 1), ⟨hVm1.1.2.2.1, hVm1.1.2.2.2⟩, (hExh.1 m_ex).2.2⟩
    obtain ⟨Q_ent, hQ_prob, F_ent, hF_m, hJoin, hRed, hAC⟩ :=
      exitJoint_local_ac_absolute hp hV_prop hVm_exit hOV hVmO h22
    letI := hQ_prob
    -- Under `Q_ent.prod Measure.count`, a.e. `(q, j)` satisfies `hent` and `hent_adm` at `(q.1, reduceField p.r (F_ent q))`!
    have hQ_good : ∀ᵐ q ∂Q_ent, q.1.admissible ∧ q.1.generated ∧
        reduceField p.r (F_ent q) = reduceField p.r q.2 ∧
        (let rec := q.1.record p.ρ (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1)
         let o := PlaneTurn.before (q.1.w (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1))
           (q.1.v (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1)) p.ρ z_o R_o x_o
         let k_anch := o.anchored p (q.1.rechart p (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1) (reduceField p.r (F_ent q)))
         rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
         o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
         ∀ (β : ℂ), ‖β‖ = 1 →
           (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (q.1.inv (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1))
             (o.f (Complex.I / ((n : ℂ) + 1))) + z₀)) atTop (𝓝 (-(β⁻¹)))) →
           ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
             MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
             A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
             (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
               localCoord (q.1.inv (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1)) (o.f (localCoord A.embed w)) + z₀ =
                 receiveInverse β 1 (Ψ_rec rec) w) →
             DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
             (∀ w ∈ closure (onSphere N.outer.inside),
               value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
             (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
               θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
               EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
             G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch) =
               A.segment N (o.cut (q.1.inward (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1))) ∧
             coordField N.middle.inside (localCoord A.embed) A.arg (chi k) k_anch ∈ S_bank ∧
             reduceField (period k) k_anch =
               o.quotient p (q.1.rechart p (planeRayExitBallCapped z₀ c_s r_s q t_cap q.1) (reduceField p.r (F_ent q)))) := by
      have hjoin_ae := ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable
        (hJoin.symm ▸ (hent.and hent_adm))
      filter_upwards [hjoin_ae, hRed] with q ⟨hq_ent, hq_adm, hq_gen⟩ hq_red
      refine ⟨hq_adm, hq_gen, hq_red, ?_⟩
      simpa only [N21_2.entranceJoin, hq_red] using hq_ent
    -- Transfer along `hAC` via `exists_measurable_superset_of_null` to `(exitJoint p ... Vm V).map (r, restrictField O h)`,
    -- and then along `maximal` marginal `(γ x m_ex, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))`!
    let GoodPair : Set (PlaneRay × Fld O) :=
      {y | let r := y.1; let H_O := y.2
        let s := planeRayExitBallCapped z₀ c_s r_s q t_cap r
        let rec := r.record p.ρ s
        let o := PlaneTurn.before (r.w s) (r.v s) p.ρ z_o R_o x_o
        closure ((fun w => w - z₀) '' Metric.ball c_b r_b) ⊆ points Vm →
        s < r.exitTime Vm →
        o.time (r.inward s) ∈ Ioo 0 (r.exitTime Vm - s).toNNReal →
        rec ∈ recGoodSet z₀ (Metric.ball c_b r_b) a_pt →
        o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
        ∀ (β : ℂ), ‖β‖ = 1 →
          (Tendsto (fun n : ℕ => Φ_rec rec (localCoord (r.inv s) (o.f (Complex.I / ((n : ℂ) + 1))) + z₀))
            atTop (𝓝 (-(β⁻¹)))) →
          ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
            MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
            A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
            (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
              localCoord (r.inv s) (o.f (localCoord A.embed w)) + z₀ =
                receiveInverse β 1 (Ψ_rec rec) w) →
            DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
            (∀ w ∈ closure (onSphere N.outer.inside),
              value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
            (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
              θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
              EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
            ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ_rec rec)) α_P →
            ∃ m_int : ℤ,
              let F_phys := shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec rec) w - z₀) α_P (chi k) H_O)
                ((m_int : ℝ) * period k)
              F_phys ∈ S_bank ∧ G₀ F_phys = A.segment N (o.cut (r.inward s))}
    have hS_ae : ∀ᵐ y ∂((Q_ent.prod (Measure.count : Measure ℤ)).map fun x =>
        ((N22_1.absoluteSampler p F_ent x).1.exitRay Vm, restrictField O (N22_1.absoluteSampler p F_ent x).2)),
        y ∈ GoodPair := by
      have hm_samp : AEMeasurable (fun x : N21_2.EntranceSample × ℤ =>
          ((N22_1.absoluteSampler p F_ent x).1.exitRay Vm, restrictField O (N22_1.absoluteSampler p F_ent x).2))
          (Q_ent.prod (Measure.count : Measure ℤ)) := by
        have hcont_ae : ∀ᵐ x ∂Q_ent.prod (Measure.count : Measure ℤ),
            (N22_1.absoluteSampler p F_ent x).1 ∈ N20_0.planeCont := by
          refine Measure.ae_prod_of_ae_fst (hQ_good.mono fun q hq => ?_)
          have hc := N21_3.admissible_cont hq.1
          exact ⟨⟨hc.1.1.add continuous_const, hc.1.2⟩, hc.2⟩
        -- Even simpler: `N22_1.aemeasurable_exitRay` on the first coordinate and `measurable_restrictField` on the second!
        exact (((N22_1.aemeasurable_exitRay Vm ((measurable_fst.comp (N22_1.measurable_absoluteSampler p hF_m)).aemeasurable) hcont_ae)).prodMk
          ((measurable_restrictField le_top).comp (measurable_snd.comp (N22_1.measurable_absoluteSampler p hF_m))).aemeasurable)
      refine ae_map_of_ae hm_samp ?_
      refine Measure.ae_prod_of_ae_fst (hQ_good.mono fun q hq => fun j => ?_)
      intro hcl_Vm
      exact hstep_from_ent (hcl_Vm.trans (subset_closure.trans hVmO)) q.1 j (F_ent q) hq.1 hq.2.1 hq.2.2.2 hcl_Vm
    have hexit_ae : ∀ᵐ y ∂(exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V).map
        (fun z => (z.1, restrictField O z.2)), y ∈ GoodPair := hAC.ae_le hS_ae
    have hMax : Maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ) (exhauster V)
        (maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ)) :=
      Classical.epsilon_spec ((h22 p V (fun w => b.m (w + z₀) + θ₀ * p.σ) hp hV_prop).2.2.1 (exhauster V) hExh).exists
    have hmarg : (maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ)).map
        (fun z => (z.1 m_ex, z.2)) = exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V :=
      hMax.2.2 m_ex
    have hP_law : P.map (fun x => (γ x m_ex, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))) =
        (exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V).map (fun z => (z.1, restrictField O z.2)) := by
      have hm1 : Measurable (fun z : PlaneRay × Fld V => (z.1, restrictField O z.2)) :=
        measurable_fst.prodMk ((measurable_restrictField (fun w hw => hOV.2 (subset_closure hw))).comp measurable_snd)
      have hm2 : Measurable (fun z : Ray × Fld V => (z.1 m_ex, z.2)) :=
        ((measurable_pi_apply m_ex).comp measurable_fst).prodMk measurable_snd
      rw [← hmarg, Measure.map_map hm1 hm2, ← hMaxLaw.2,
        AEMeasurable.map_map_of_aemeasurable (hm1.comp hm2).aemeasurable hMaxLaw.1]
      rfl
    have hP_ae : ∀ᵐ x ∂P, (γ x m_ex, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x))) ∈ GoodPair := by
      have hm_x : AEMeasurable (fun x => (γ x m_ex, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))) P := by
        have hm1 : Measurable (fun z : Ray × Fld V => (z.1 m_ex, restrictField O z.2)) :=
          ((measurable_pi_apply m_ex).comp measurable_fst).prodMk
            ((measurable_restrictField (fun w hw => hOV.2 (subset_closure hw))).comp measurable_snd)
        exact hm1.comp_aemeasurable hMaxLaw.1
      exact ae_of_ae_map hm_x (hP_law.symm ▸ hexit_ae)
    filter_upwards [hP_ae] with x hx
    intro hcl_Vm hs_lt hotime_lt hrec_g ho_val ho_unf hloc_out β hβ hβ_lim A hAw hA hmatch hmaps hinner
      hF_H hF_diffH hF_injH hlim_A harg_A α_P hαP
    obtain ⟨m_int, hm_S, hm_G⟩ := hx hcl_Vm hs_lt hotime_lt hrec_g ho_val ho_unf hloc_out β hβ hβ_lim A hAw hA
      hmatch hmaps hinner hF_H hF_diffH hF_injH hlim_A harg_A α_P hαP
    refine ⟨m_int, ?_⟩
    -- Identify `coordField N.middle.inside (P - z₀) (restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))`
    -- with `shift (coordField N.middle.inside P (h x)) (θ₀ * chi k)`!
    have hmid_H : points N.middle.inside ⊆ H := fun w hw => hN.2.1.2.2.2.1 ⟨w, hw, rfl⟩
    have hPC := N4_6ReceiveInverse.receiveInverse_conformal (hchart _ hrec_g).2.2.2.2.1 hβ (by simp)
    have hF_d : DifferentiableOn ℂ (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) (points N.middle.inside) :=
      (hPC.1.mono hmid_H).sub (differentiableOn_const z₀)
    have hF_i : InjOn (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) (points N.middle.inside) :=
      fun u hu v hv he => hPC.2.injOn (hmid_H hu) (hmid_H hv) (sub_left_inj.1 he)
    have hF_mapsO : MapsTo (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) (points N.middle.inside) (points O) := fun w hw =>
      hVmO (subset_closure (hcl_Vm (subset_closure ⟨_, ((connectedComponentIn_subset _ _).trans diff_subset)
        (hPC.2.mapsTo (hmid_H hw)), rfl⟩)))
    have hOV_le : O ≤ V := fun w hw => hOV.2 (subset_closure hw)
    have hr_O : coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) α_P (chi k)
        (restrictField O (moveField V z₀ (θ₀ * p.σ) (h x))) =
        shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec _)) α_P (chi k) (h x)) (θ₀ * chi k) := by
      rw [coordField_restrict_ambient' hOV_le (chi k) hF_d hF_i hF_mapsO hαP.1]
      unfold coordField moveField
      have hV_mapsU : MapsTo (fun w : ℂ => w + z₀) (points V) (points b.U) := fun w hw => by
        have hVeq : points V = {u : ℂ | u + z₀ ∈ points b.U} := by
          unfold V around; rw [if_neg hUtop]
          exact (b.U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
        exact hVeq ▸ hw
      have hcomp := N4_6FieldCompose.pullAdd_comp (U := b.U) (V := V) (W := N.middle.inside)
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun u _ v _ he => add_right_cancel he) hV_mapsU continuousOn_const
        hF_d hF_i (hF_mapsO.mono Subset.rfl hOV_le) (hαP.1.const_mul (-chi k)) (h x)
      rw [hcomp]
      have heq_f : EqOn ((fun w => w + z₀) ∘ fun w => receiveInverse β 1 (Ψ_rec _) w - z₀)
          (receiveInverse β 1 (Ψ_rec _)) (points N.middle.inside) := fun w _ => sub_add_cancel _ z₀
      have heq_b : EqOn (fun w => -chi k * α_P w + θ₀ * p.σ)
          (fun w => -chi k * α_P w + θ₀ * chi k) (points N.middle.inside) := fun _ _ => rfl
      rw [N4_6FieldRead.pullAdd_congr_on (h x) heq_f heq_b]
      unfold pullAdd shift; rw [add_assoc]; congr 1
      refine N25_2Pin.fld_ext fun ψ => ?_
      rw [N25_2Pin.regular_const,
        N25_2.regular_apply (((hαP.1.const_mul (-chi k)).add continuousOn_const).locallyIntegrableOn
          N.middle.inside.isOpen.measurableSet),
        N25_2.regular_apply ((hαP.1.const_mul (-chi k)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet)]
      have hi1 := ((hαP.1.const_mul (-chi k)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
      have hi2 := (continuousOn_const.locallyIntegrableOn N.middle.inside.isOpen.measurableSet).integrable_mul_test ψ
      have hsp : (fun z => (-chi k * α_P z + θ₀ * chi k) * ψ z) = fun z => (-chi k * α_P z) * ψ z + (θ₀ * chi k) * ψ z :=
        funext fun z => add_mul _ _ _
      rw [hsp, integral_add hi1 hi2, integral_const_mul]; rfl
    have hcomb : shift (coordField N.middle.inside (fun w => receiveInverse β 1 (Ψ_rec _) w - z₀) α_P (chi k)
        (restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))) ((m_int : ℝ) * period k) =
        shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec _)) α_P (chi k) (h x))
          (θ₀ * chi k + (m_int : ℝ) * period k) := by
      rw [hr_O, N25_2Pin.shift_shift]
    rw [← hcomb]; exact ⟨hm_S, hm_G⟩

/-! ## Section 4: Complete Persistence Theorem (`ae_persistence_of_hyps`) -/

/-- **Algebraic offset quantization from `a.matchedIn b k s t`**:
If `a` and `b` are locally simple at `s` and `t` and `a.matchedIn b k s t` holds,
then `b.offset - a.offset = j * period k` for an integer `j : ℤ`! -/
theorem offset_diff_int_period_of_matchedIn {a b : Passage} {k s t : ℝ} (hk : flowing k)
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (hin : a.matchedIn b k s t) :
    ∃ j : ℤ, b.offset - a.offset = (j : ℝ) * period k := by
  obtain ⟨da, hda, haI, hca, hia, hasec⟩ := ha_loc
  obtain ⟨db, hdb, hbI, hcb, hib, hbsec⟩ := hb_loc
  obtain ⟨u₀, hu₀, v₀, hv₀, hu₀s, hv₀t, hag⟩ := hin
  have hs_I : s ∈ a.I := haI ⟨by linarith, by linarith⟩
  have ht_I : t ∈ b.I := hbI ⟨by linarith, by linarith⟩
  have hst : a.pos s = b.pos t := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    let A : RawCurve := ⟨fun r => pt (a.pos (u₀ + (s - u₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hu₀ hs_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hu₀s], by nlinarith [r.2.2, sub_pos.2 hu₀s]⟩)⟩
    let B : RawCurve := ⟨fun r => pt (b.pos (v₀ + (t - v₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out hv₀ ht_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hv₀t], by nlinarith [r.2.2, sub_pos.2 hv₀t]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
          (hag.1.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
    have h1 : A 1 = B 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
      have hlt := he 1; rw [OrderIso.map_top e] at hlt; exact lt_irrefl _ hlt
    exact OnePoint.coe_injective (by simpa [A, B] using h1)
  -- Pick `p₁ < s`, `p₂ < t` close to `(s, t)` with `a.pos p₁ = b.pos p₂`!
  have hev := hag.2 s ⟨hu₀s.le, le_rfl⟩ t ⟨hv₀t.le, le_rfl⟩ hst
  obtain ⟨ε, hε, hε_spec⟩ := Metric.eventually_nhds_iff.1 hev
  -- Use `N27_3Bridge.exists_shared_exit_balls_of_matchedIn`? Even simpler: `piece` reversal gives `b.pos r ∈ a.pos '' [s - δ, s]`!
  -- Specifically, by `N1_2.exists_match` on `hag.1`, for `r_n → t⁻` there exist `p_n → s⁻` with `a.pos p_n = b.pos r_n`!
  let δ := min (min (da / 2) (db / 2)) (min (min (s - u₀) (t - v₀)) (ε / 2))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hda) (half_pos hdb))
    (lt_min (lt_min (sub_pos.2 hu₀s) (sub_pos.2 hv₀t)) (half_pos hε))
  -- Take a point `p₁ ∈ Ioo (s - δ) s` and matching `p₂ ∈ Ioo (t - δ) t` via `hag.1`:
  -- Wait: for `q := (s, t)` and `p := (p₁, p₂)` with `dist ((p₁, p₂), (s, t)) ((s, t), (s, t)) < ε`,
  -- `hε_spec` gives `a.offset + chi k * a.arg p₁ s = b.offset + chi k * b.arg p₂ t`!
  have hex_pair : ∃ p₁ ∈ Ioo (s - δ) s, ∃ p₂ ∈ Ioo (t - δ) t, a.pos p₁ = b.pos p₂ := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    let A : RawCurve := ⟨fun r => pt (a.pos (u₀ + (s - u₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hu₀ hs_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hu₀s], by nlinarith [r.2.2, sub_pos.2 hu₀s]⟩)⟩
    let B : RawCurve := ⟨fun r => pt (b.pos (v₀ + (t - v₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out hv₀ ht_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hv₀t], by nlinarith [r.2.2, sub_pos.2 hv₀t]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
          (hag.1.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
    have h1 : A 1 = B 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
      have hlt := he 1; rw [OrderIso.map_top e] at hlt; exact lt_irrefl _ hlt
    let τ_a : unitInterval := ⟨((s - δ / 2) - u₀) / (s - u₀),
      ⟨div_nonneg (by have : δ ≤ s - u₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith) (sub_pos.2 hu₀s).le,
       (div_le_one (sub_pos.2 hu₀s)).2 (by linarith)⟩⟩
    have hAτ : A τ_a = pt (a.pos (s - δ / 2)) := by
      change pt (a.pos (u₀ + (s - u₀) * (((s - δ / 2) - u₀) / (s - u₀)))) = _
      rw [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne', add_sub_cancel]
    have hne : A τ_a ≠ B 1 := by
      rw [← h1, hAτ]; change pt (a.pos (s - δ / 2)) ≠ pt (a.pos s)
      have hda_le : δ ≤ da / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact fun h => (by linarith : s - δ / 2 ≠ s) (hia ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (OnePoint.coe_injective h))
    have hd_pos : 0 < sdist (A τ_a) (B 1) := dist_pos.2 hne
    obtain ⟨η, hη, hη_spec⟩ := Metric.continuousAt_iff.1 (B.continuous.continuousAt (x := 1))
      (sdist (A τ_a) (B 1) / 2) (half_pos hd_pos)
    let σ_hi := max 0 (1 - η / 2)
    let p₂ := max (t - δ / 2) (v₀ + (t - v₀) * ((σ_hi + 1) / 2))
    have hp₂_lt : p₂ < t := max_lt (by linarith) (by
      have : σ_hi < 1 := max_lt zero_lt_one (by linarith)
      nlinarith [sub_pos.2 hv₀t])
    have hp₂_gt : t - δ < p₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    let σ_2 : unitInterval := ⟨(p₂ - v₀) / (t - v₀),
      ⟨div_nonneg (by have : δ ≤ t - v₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith) (sub_pos.2 hv₀t).le,
       (div_le_one (sub_pos.2 hv₀t)).2 (sub_le_sub_right hp₂_lt.le v₀)⟩⟩
    have hBσ : B σ_2 = pt (b.pos p₂) := by
      change pt (b.pos (v₀ + (t - v₀) * ((p₂ - v₀) / (t - v₀)))) = _
      rw [mul_div_cancel₀ _ (sub_pos.2 hv₀t).ne', add_sub_cancel]
    have hK_cl : IsClosed (pt '' (a.pos '' Icc (s - δ / 2) s)) :=
      ((isCompact_Icc.image_of_continuousOn (hca.mono fun r hr => by
        have hda_le : δ ≤ da / 2 := (min_le_left _ _).trans (min_le_left _ _)
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)).image OnePoint.continuous_coe).isClosed
    have hmem : B σ_2 ∈ pt '' (a.pos '' Icc (s - δ / 2) s) := by
      rw [← hK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε' hε'
      obtain ⟨e, he⟩ := N1_2.exists_match hm (lt_min hε' (half_pos hd_pos))
      have he_le : (e τ_a : ℝ) ≤ σ_hi := by
        by_contra hgt; push_neg at hgt
        have hdist : dist (e τ_a) (1 : unitInterval) < η := by
          change |(e τ_a : ℝ) - 1| < η
          rw [abs_of_nonpos (sub_nonpos.2 (e τ_a).2.2)]; linarith [le_max_right (0 : ℝ) (1 - η / 2)]
        linarith [hη_spec hdist, (he τ_a).trans_le (min_le_right _ _), dist_triangle (A τ_a) (B (e τ_a)) (B 1)]
      have hσ_ge : σ_hi ≤ (σ_2 : ℝ) := by
        have h1' : v₀ + (t - v₀) * ((σ_hi + 1) / 2) ≤ p₂ := le_max_right _ _
        have h2' : (σ_hi + 1) / 2 ≤ (p₂ - v₀) / (t - v₀) := (le_div_iff₀ (sub_pos.2 hv₀t)).2 (by linarith)
        have : σ_hi < 1 := max_lt zero_lt_one (by linarith)
        change σ_hi ≤ (p₂ - v₀) / (t - v₀); linarith
      have hpre : τ_a ≤ e.symm σ_2 := by simpa using e.symm.monotone (he_le.trans hσ_ge)
      refine ⟨A (e.symm σ_2), ⟨_, ⟨u₀ + (s - u₀) * (e.symm σ_2 : ℝ), ?_, rfl⟩, rfl⟩, ?_⟩
      · have h1' : (s - δ / 2) - u₀ ≤ (s - u₀) * (e.symm σ_2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show ((s - δ / 2) - u₀) / (s - u₀) ≤ (e.symm σ_2 : ℝ) from hpre) (sub_pos.2 hu₀s).le
          rwa [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne'] at this
        have h2' : (s - u₀) * (e.symm σ_2 : ℝ) ≤ s - u₀ := mul_le_of_le_one_right (sub_pos.2 hu₀s).le (e.symm σ_2).2.2
        exact ⟨by linarith, by linarith⟩
      · rw [dist_comm]; have := he (e.symm σ_2); simp only [OrderIso.apply_symm_apply] at this
        exact this.trans_le (min_le_left _ _)
    rw [hBσ] at hmem
    obtain ⟨_, ⟨p₁, hp₁, hpa⟩, hpt⟩ := hmem
    have hpeq : a.pos p₁ = b.pos p₂ := hpa.symm.trans (OnePoint.coe_injective hpt)
    have hp₁_lt : p₁ < s := lt_of_le_of_ne hp₁.2 fun h => by
      rw [h, hst] at hpeq
      have hdb_le : δ ≤ db / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact hp₂_lt.ne (hib ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hpeq.symm)
    exact ⟨p₁, ⟨by linarith [hp₁.1], hp₁_lt⟩, p₂, ⟨hp₂_gt, hp₂_lt⟩, hpeq⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hpeq⟩ := hex_pair
  have hdist_lt : dist ((p₁, p₂), (s, t)) ((s, t), (s, t)) < ε := by
    have hε_le : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    rw [max_lt_iff]
    exact ⟨by rw [abs_of_neg (sub_neg.2 hp₁.2)]; linarith [hp₁.1],
           by rw [abs_of_neg (sub_neg.2 hp₂.2)]; linarith [hp₂.1]⟩
  have hu₀_le : u₀ ≤ p₁ := by
    have : δ ≤ s - u₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith [hp₁.1]
  have hv₀_le : v₀ ≤ p₂ := by
    have : δ ≤ t - v₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith [hp₂.1]
  have hbal := hε_spec hdist_lt ⟨hu₀_le, hp₁.2.le⟩ ⟨hv₀_le, hp₂.2.le⟩ ⟨hu₀s.le, le_rfl⟩ ⟨hv₀t.le, le_rfl⟩
    hp₁.2 hp₂.2 hpeq hst
  have harg_a : ArgOf (a.arg p₁ s) (a.pos s - a.pos p₁) :=
    hasec.2 (p₁, s) ⟨⟨by linarith [(min_le_left _ _).trans (min_le_left _ _) : δ ≤ da / 2, hp₁.1], by linarith [hp₁.2]⟩,
      ⟨by linarith, by linarith⟩, hp₁.2⟩
  have harg_b : ArgOf (b.arg p₂ t) (b.pos t - b.pos p₂) :=
    hbsec.2 (p₂, t) ⟨⟨by linarith [(min_le_left _ _).trans (min_le_right _ _) : δ ≤ db / 2, hp₂.1], by linarith [hp₂.2]⟩,
      ⟨by linarith, by linarith⟩, hp₂.2⟩
  rw [← hst, ← hpeq] at harg_b
  have hexp : Complex.exp (((a.arg p₁ s - b.arg p₂ t : ℝ) : ℂ) * Complex.I) = 1 := by
    have hmul := harg_a.2.symm.trans harg_b.2
    have hne : (‖a.pos s - a.pos p₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 harg_a.1)
    have hcis : cis (a.arg p₁ s) = cis (b.arg p₂ t) := mul_left_cancel₀ hne hmul
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    change cis (a.arg p₁ s) / cis (b.arg p₂ t) = 1
    rw [hcis, div_self (Complex.exp_ne_zero _)]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
  have hj_im : a.arg p₁ s - b.arg p₂ t = (j : ℝ) * (2 * π) := by
    have := congrArg Complex.im hj; simp at this; linarith
  refine ⟨j, ?_⟩
  unfold period fullTurn
  nlinarith [hbal, hj_im]

/-- **Helper A (`ae_X_mem_Ioo_rat`)**: Under `RaySample b (.flow k 0 0) P z₀ θ₀ h γ`,
for `P`-a.e. `x`, every exhaustion level `m` and every rational `q ≤ (γ x m).exitTime Vm` satisfies
`(γ x m).X q ∈ Ioo 0 fullTurn`. -/
private theorem ae_X_mem_Ioo_rat {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k) (h22 : N25_1.N22_1Hyp)
    {P : Measure Ω} {z₀ : ℂ} {θ₀ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hfit : b.fits k) (hsamp : RaySample b (.flow k 0 0) P z₀ θ₀ h γ) :
    ∀ᵐ x ∂P, ∀ (m : ℕ) (q : ℚ),
      (q : ℝ) < (γ x m).exitTime (exhauster (around b.U z₀) m) →
      (γ x m).X q ∈ Ioo 0 fullTurn := by
  have hp : (Seed.flow k 0 0).good := flow_seed_good hk
  set p := Seed.flow k 0 0
  have hPL : PlaneLaw p.q p.ρ 0 p.rayLaw := (N24_5.isEntrance hp).1
  have hq_ray : ∀ q : ℚ, ∀ᵐ e ∂p.rayLaw, e.X (q : ℝ) ∈ Ioo 0 fullTurn := fun q => by
    have hlaw := (hPL.2.2 (q : ℝ)).2.1
    have hgap0 : gapLaw p.q p.ρ 0 (Ioo (0 : ℝ) (2 * π))ᶜ = 0 := by
      unfold gapLaw normalize weight
      simp only [Measure.smul_apply, smul_eq_mul, Measure.withDensity_apply _ isOpen_Ioo.measurableSet.compl]
      rw [Measure.restrict_apply isOpen_Ioo.measurableSet.compl, compl_inter_self, Measure.restrict_empty,
        setLIntegral_empty, mul_zero]
    have hprod0 : (uniformPhase.prod (gapLaw p.q p.ρ 0)) ((univ : Set ℂ) ×ˢ (Ioo (0 : ℝ) (2 * π))ᶜ) = 0 := by
      rw [Measure.prod_prod, hgap0, mul_zero]
    have hpre : (fun e : PlaneRay => (e.phase p.ρ (q : ℝ), e.X (q : ℝ))) ⁻¹'
        ((univ : Set ℂ) ×ˢ (Ioo (0 : ℝ) (2 * π))ᶜ) = {e | e.X (q : ℝ) ∉ Ioo 0 fullTurn} := by
      ext e; simp [fullTurn]
    have hnull : p.rayLaw {e | e.X (q : ℝ) ∉ Ioo 0 fullTurn} = 0 := by
      rw [← hpre, ← Measure.map_apply hlaw.1 (MeasurableSet.univ.prod isOpen_Ioo.measurableSet.compl),
        hlaw.2, hprod0]
    exact ae_iff.2 hnull
  have hall_ray : ∀ᵐ e ∂p.rayLaw, ∀ q : ℚ, e.X (q : ℝ) ∈ Ioo 0 fullTurn := ae_all_iff.2 hq_ray
  have hall_ent : ∀ᵐ x ∂entrance p, (∀ q : ℚ, x.1.X (q : ℝ) ∈ Ioo 0 fullTurn) ∧ x.1.admissible ∧ x.1.generated := by
    have hfst := (N24_5.isEntrance hp).1
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hall_ray)
    have hcan := (N24_5.isEntrance hp).2.2.1
    exact h1.and (hcan.mono fun _ hy => ⟨⟨hy.1, fun T => ⟨(hy.2 T).1, (hy.2 T).2.1⟩⟩, fun T => (hy.2 T).1⟩)
  -- Helper: if `r = (e.addIndex j).exitRay Vm` and `e.generated`, then `q < r.exitTime Vm → r.X q = e.X q`!
  have hX_exit : ∀ {e : PlaneRay} {Vm : Window} {j : ℤ} {q : ℚ},
      e.generated → (0 : ℂ) ∈ points Vm →
      (q : ℝ) < ((e.addIndex j).exitRay Vm).exitTime Vm →
      ((e.addIndex j).exitRay Vm).X q = e.X q := by
    intro e Vm j q hgen h0m hq
    have hcont : Continuous e.η := by
      rw [continuous_iff_continuousAt]
      intro t; exact (hgen (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
    have hT_eq : ((e.addIndex j).exitRay Vm).exitTime Vm = e.exitTime Vm := by
      unfold PlaneRay.exitRay PlaneRay.addIndex
      have hbdd : BddBelow {t : ℝ | e.η t ∉ points Vm} := by
        obtain ⟨M, hM⟩ := eventually_atBot.1 ((hgen 0).1.eventually (Vm.isOpen.mem_nhds h0m))
        exact ⟨M, fun t ht => le_of_not_gt fun hlt => ht (hM t hlt.le)⟩
      by_cases hne : {t : ℝ | e.η t ∉ points Vm}.Nonempty
      · have hout : e.η (e.exitTime Vm) ∉ points Vm :=
          (Vm.isOpen.isClosed_compl.preimage hcont).csInf_mem hne hbdd
        have hbdd' : BddBelow {t : ℝ | e.η (min (e.exitTime Vm) t) ∉ points Vm} := by
          obtain ⟨M, hM⟩ := eventually_atBot.1 ((hgen 0).1.eventually (Vm.isOpen.mem_nhds h0m))
          refine ⟨min M (e.exitTime Vm), fun t ht => ?_⟩
          by_contra hlt; push_neg at hlt
          rw [min_eq_right (lt_of_lt_of_le hlt (min_le_right _ _)).le] at ht
          exact ht (hM t (lt_of_lt_of_le hlt (min_le_left _ _)).le)
        refine le_antisymm (csInf_le hbdd' (by simpa using hout))
          (le_csInf ⟨e.exitTime Vm, by simpa using hout⟩ fun t ht => ?_)
        by_contra hlt; push_neg at hlt
        rw [min_eq_right hlt.le] at ht
        exact not_le.2 hlt (csInf_le hbdd ht)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hemp' : {t : ℝ | e.η (min (e.exitTime Vm) t) ∉ points Vm} = ∅ := by
          ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
          by_contra hno; exact Set.eq_empty_iff_forall_notMem.1 hne _ hno
        change sInf {t : ℝ | e.η (min (e.exitTime Vm) t) ∉ points Vm} = sInf {t : ℝ | e.η t ∉ points Vm}
        rw [hne, hemp']
    rw [hT_eq] at hq
    change e.X (min (e.exitTime Vm) (q : ℝ)) = e.X (q : ℝ)
    rw [min_eq_right hq.le]
  by_cases hUtop : b.U = ⊤
  · obtain ⟨_, _, hU_branch⟩ := hsamp
    rw [if_pos hUtop] at hU_branch
    obtain ⟨e_rv, hLaw_ent, hseq_ae⟩ := hU_branch
    have hae := ae_of_ae_map hLaw_ent.1 (hLaw_ent.2.symm ▸ hall_ent)
    have hExhTop : Exhausts (around b.U z₀) (exhauster (around b.U z₀)) := by
      have har : around b.U z₀ = ⊤ := by simp [around, hUtop]
      rw [har]; exact Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) (by simp) isConnected_univ)
    filter_upwards [hae, hseq_ae] with x ⟨hx, _, hgen⟩ ⟨j, _, hγ_eq⟩ m q hq
    have h0m : (0 : ℂ) ∈ points (exhauster (around b.U z₀) m) := (hExhTop.1 m).1.1
    rw [hγ_eq m] at hq ⊢
    rw [hX_exit hgen h0m hq]
    exact hx q
  · -- Proper domain `b.U ≠ ⊤`: transfer `hall_ent` at every level `m` via `exitJoint_local_ac_absolute`!
    obtain ⟨hz₀_U, _, hMaxLaw⟩ := hsamp
    rw [if_neg hUtop] at hMaxLaw
    set V := around b.U z₀
    have hV_prop : properData V (fun w => b.m (w + z₀) + θ₀ * p.σ) :=
      N25_1.properData_around hfit.1 hfit.2.1 hUtop hz₀_U (θ₀ * p.σ)
    have hExh : Exhausts V (exhauster V) :=
      Classical.epsilon_spec (h22 p V (fun w => b.m (w + z₀) + θ₀ * p.σ) hp hV_prop).2.1
    have hMax : Maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ) (exhauster V)
        (maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ)) :=
      Classical.epsilon_spec ((h22 p V (fun w => b.m (w + z₀) + θ₀ * p.σ) hp hV_prop).2.2.1 (exhauster V) hExh).exists
    have hm_ae : ∀ m : ℕ, ∀ᵐ x ∂P, ∀ q : ℚ,
        (q : ℝ) < (γ x m).exitTime (exhauster V m) → (γ x m).X q ∈ Ioo 0 fullTurn := fun m => by
      set Vm := exhauster V m
      have hVm_exit : exitWindow Vm V := (hExh.1 m).1
      obtain ⟨O, hOV, hVmO⟩ : ∃ O : Window, insideCompactly O V ∧ closure (points Vm) ⊆ points O :=
        ⟨exhauster V (m + 1), ⟨(hExh.1 (m + 1)).1.2.2.1, (hExh.1 (m + 1)).1.2.2.2⟩, (hExh.1 m).2.2⟩
      obtain ⟨Q_ent, hQ_prob, F_ent, hF_m, hJoin, _, hAC⟩ :=
        exitJoint_local_ac_absolute hp hV_prop hVm_exit hOV hVmO h22
      letI := hQ_prob
      have hQ_good : ∀ᵐ q ∂Q_ent, (∀ r : ℚ, q.1.X (r : ℝ) ∈ Ioo 0 fullTurn) ∧ q.1.admissible ∧ q.1.generated :=
        ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hall_ent)
      let GoodR : Set (PlaneRay × Fld O) :=
        {y | ∀ r : ℚ, (r : ℝ) < y.1.exitTime Vm → y.1.X r ∈ Ioo 0 fullTurn}
      have hS_ae : ∀ᵐ y ∂((Q_ent.prod (Measure.count : Measure ℤ)).map fun x =>
          ((N22_1.absoluteSampler p F_ent x).1.exitRay Vm, restrictField O (N22_1.absoluteSampler p F_ent x).2)),
          y ∈ GoodR := by
        have hcont_ae : ∀ᵐ x ∂Q_ent.prod (Measure.count : Measure ℤ),
            (N22_1.absoluteSampler p F_ent x).1 ∈ N20_0.planeCont :=
          Measure.ae_prod_of_ae_fst (hQ_good.mono fun q hq => by
            have hc := N21_3.admissible_cont hq.2.1
            exact ⟨⟨hc.1.1.add continuous_const, hc.1.2⟩, hc.2⟩)
        have hm_samp : AEMeasurable (fun x : N21_2.EntranceSample × ℤ =>
            ((N22_1.absoluteSampler p F_ent x).1.exitRay Vm, restrictField O (N22_1.absoluteSampler p F_ent x).2))
            (Q_ent.prod (Measure.count : Measure ℤ)) :=
          (N22_1.aemeasurable_exitRay Vm ((measurable_fst.comp (N22_1.measurable_absoluteSampler p hF_m)).aemeasurable) hcont_ae).prodMk
            ((measurable_restrictField le_top).comp (measurable_snd.comp (N22_1.measurable_absoluteSampler p hF_m))).aemeasurable
        refine ae_map_of_ae hm_samp ?_
        refine Measure.ae_prod_of_ae_fst (hQ_good.mono fun q hq => fun j => ?_)
        intro r hr
        change ((q.1.addIndex j).exitRay Vm).X r ∈ Ioo 0 fullTurn
        rw [hX_exit hq.2.2 hVm_exit.1 hr]
        exact hq.1 r
      have hJ_ae : ∀ᵐ y ∂((exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V).map fun x =>
          (x.1, restrictField O x.2)), y ∈ GoodR := hAC.ae_le hS_ae
      have hmarg : (maximal p V (fun w => b.m (w + z₀) + θ₀ * p.σ)).map
          (fun z => (z.1 m, z.2)) = exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V :=
        hMax.2.2 m
      have hP_law : P.map (fun x => (γ x m, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))) =
          (exitJoint p (fun w => b.m (w + z₀) + θ₀ * p.σ) Vm V).map (fun z => (z.1, restrictField O z.2)) := by
        have hm1 : Measurable (fun z : PlaneRay × Fld V => (z.1, restrictField O z.2)) :=
          measurable_fst.prodMk ((measurable_restrictField (fun w hw => hOV.2 (subset_closure hw))).comp measurable_snd)
        have hm2 : Measurable (fun z : Ray × Fld V => (z.1 m, z.2)) :=
          ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
        rw [← hmarg, Measure.map_map hm1 hm2, ← hMaxLaw.2,
          AEMeasurable.map_map_of_aemeasurable (hm1.comp hm2).aemeasurable hMaxLaw.1]
        rfl
      have hm_x : AEMeasurable (fun x => (γ x m, restrictField O (moveField V z₀ (θ₀ * p.σ) (h x)))) P := by
        have hm1 : Measurable (fun z : Ray × Fld V => (z.1 m, restrictField O z.2)) :=
          ((measurable_pi_apply m).comp measurable_fst).prodMk
            ((measurable_restrictField (fun w hw => hOV.2 (subset_closure hw))).comp measurable_snd)
        exact hm1.comp_aemeasurable hMaxLaw.1
      exact ae_of_ae_map hm_x (hP_law.symm ▸ hJ_ae)
    exact ae_all_iff.2 hm_ae

/-- **Helper B (`inv_circle_backward_near`)**: Backward radial Loewner ODE on `∂D` via
`GapPath.uncSol (-GapPath.gDrift 1 0 e)` + `N20_1J.inv_circle`. For any `φ` with
`φ - W T ∈ Icc α (2 * π - α)`, if `T` and `osc W` are sufficiently small, then
`radialInv W T (cis φ) ∈ ∂D` and `‖radialInv W T (cis φ) - cis φ‖ ≤ M * T + 2 * osc`. -/
private theorem inv_circle_backward_near {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    {α ε : ℝ} (hα : 0 < α) (hαπ : α < π)
    (hosc : ∀ t ≤ T, |W t - W T| ≤ ε)
    {M : ℝ} (hM : ∀ y, |GapPath.gDrift 1 0 (α / 2) y| ≤ M)
    (hsmall : M * (T : ℝ) + ε < α / 2)
    {φ : ℝ} (hφ : φ - W T ∈ Icc α (2 * π - α)) :
    ‖radialInv W T (cis φ)‖ = 1 ∧ ‖radialInv W T (cis φ) - cis φ‖ ≤ M * (T : ℝ) + ε := by
  set e := α / 2
  have he0 : 0 < e := half_pos hα
  have heπ : e < π := by dsimp [e]; linarith
  set b := GapPath.gDrift 1 0 e
  have hb : GapPath.Admissible b := GapPath.admissible_gDrift zero_le_one he0 heπ
  have hnb : GapPath.Admissible (fun y => -b y) :=
    ⟨let ⟨K, hK⟩ := hb.1; ⟨K, hK.neg⟩, let ⟨M₀, hM₀⟩ := hb.2; ⟨M₀, fun y => by simpa using hM₀ y⟩⟩
  let w_rev : ℝ → ℝ := fun t => -(W ((T : ℝ) - t).toNNReal - W T)
  have hw_rev : Continuous w_rev :=
    ((hW.comp (continuous_const.sub continuous_id |>.real_toNNReal)).sub continuous_const).neg
  let Y := GapPath.pathSol (fun y => -b y) (φ - W T) w_rev
  let U := GapPath.uncSol (fun y => -b y) (φ - W T) w_rev
  let θ : ℝ → ℝ := fun r => U ((T : ℝ) - r) + W T
  have hU0 : U 0 = φ - W T := GapPath.uncSol_zero hnb hw_rev
  have hθT : θ T = φ := by simp [θ, hU0]
  have hU_deriv := GapPath.uncSol_hasDerivWithinAt (x := φ - W T) hnb hw_rev T.coe_nonneg
  have hθ_gap : ∀ r ∈ Icc (0 : ℝ) T, θ r - W r.toNNReal = Y ((T : ℝ) - r) := fun r hr => by
    have hsub : ((T : ℝ) - ((T : ℝ) - r)).toNNReal = r.toNNReal := by ring_nf
    simp only [θ, Y, GapPath.pathSol, U, w_rev, hsub]; ring
  have hY_bound : ∀ t ∈ Icc (0 : ℝ) T, |Y t - (φ - W T)| ≤ M * (T : ℝ) + ε := fun t ht => by
    have heq := GapPath.pathSol_eq (b := fun y => -b y) (x := φ - W T) hnb hw_rev ht.1
    change Y t = (φ - W T) + w_rev t + ∫ s in (0 : ℝ)..t, -b (Y s) at heq
    have hsub_eq : Y t - (φ - W T) = w_rev t + ∫ s in (0 : ℝ)..t, -b (Y s) := by linarith
    rw [hsub_eq]
    have hw_le : |w_rev t| ≤ ε := by
      have ht_le : ((T : ℝ) - t).toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]; linarith [ht.1]
      simpa [w_rev, abs_neg] using hosc _ ht_le
    have hint_le : |∫ s in (0 : ℝ)..t, -b (Y s)| ≤ M * (T : ℝ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (f := fun s => -b (Y s)) (C := M) (fun s _ => by simpa [Real.norm_eq_abs, abs_neg] using hM (Y s))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hM0)
    exact (abs_add_le _ _).trans (add_le_add hw_le hint_le)
  have hθ_in : ∀ r ∈ Icc (0 : ℝ) T, θ r - W r.toNNReal ∈ Icc e (2 * π - e) := fun r hr => by
    rw [hθ_gap r hr]
    have hbnd := abs_le.1 (hY_bound ((T : ℝ) - r) ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩)
    exact ⟨by dsimp [e]; linarith [hφ.1, hbnd.1, hsmall], by dsimp [e]; linarith [hφ.2, hbnd.2, hsmall]⟩
  have hθ_deriv : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r := fun r hr => by
    have hsub_mem : (T : ℝ) - r ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩
    have hmaps : MapsTo (fun s : ℝ => (T : ℝ) - s) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
      fun s hs => ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    have hd1 := (hU_deriv ((T : ℝ) - r) hsub_mem).comp r
      ((hasDerivWithinAt_const r _ (T : ℝ)).sub (hasDerivWithinAt_id r _)) hmaps
    have hd2 := hd1.add_const (W T)
    have hval : -b (Y ((T : ℝ) - r)) * (0 - 1) = Real.cot ((θ r - W r.toNNReal) / 2) := by
      rw [← hθ_gap r hr]
      have hbc : b (θ r - W r.toNNReal) = Real.cot ((θ r - W r.toNNReal) / 2) := by
        show GapPath.gDrift 1 0 e _ = _; rw [GapPath.gDrift_of_mem (hθ_in r hr)]; ring
      rw [hbc]; ring
    simpa [θ, hval] using hd2
  have hWr : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  obtain ⟨-, hinv⟩ := N20_1J.inv_circle hWr hθ_deriv he0 heπ hθ_in
  rw [hθT] at hinv
  refine ⟨by rw [hinv]; exact Lib.norm_cis _, ?_⟩
  rw [hinv]
  refine (Lib.norm_cis_sub_le (θ 0) φ).trans ?_
  have hU_T : |θ 0 - φ| ≤ M * (T : ℝ) + ε := by
    have h1 : θ 0 - W 0 = Y T := by simpa using hθ_gap 0 ⟨le_rfl, T.coe_nonneg⟩
    have h2 := hY_bound T ⟨T.coe_nonneg, le_rfl⟩
    have h3 : |W 0 - W T| ≤ ε := hosc 0 bot_le
    have h4 : θ 0 - φ = (Y T - (φ - W T)) + (W 0 - W T) := by linarith
    -- Wait: refine via `θ 0 - φ = U T - U 0 = ∫₀^T (-b (Y s)) ds` (EVEN BETTER — NO `+ ε` AT ALL!!)!
    have heq := GapPath.pathSol_eq (b := fun y => -b y) (x := φ - W T) hnb hw_rev T.coe_nonneg
    have hUT : U T = (φ - W T) + ∫ s in (0 : ℝ)..(T : ℝ), -b (Y s) := by
      change U T + w_rev T = (φ - W T) + w_rev T + ∫ s in (0 : ℝ)..(T : ℝ), -b (Y s) at heq; linarith
    have hdiff : θ 0 - φ = ∫ s in (0 : ℝ)..(T : ℝ), -b (Y s) := by
      simp only [θ, sub_zero, hUT]; ring
    rw [hdiff]
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
      (f := fun s => -b (Y s)) (C := M) (fun s _ => by simpa [Real.norm_eq_abs, abs_neg] using hM (Y s))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg T.coe_nonneg] at h5
    exact h5.trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hosc 0 bot_le)))
  exact hU_T

/-- **Helper C (`radialInv_near_of_sep`)**: For any `z ∈ D` bounded away from `cis (W r)` by
`κ > 0` for all `r ∈ [0, T]`, if `(4 / κ) * T < κ / 2`, then
`‖radialInv W T z - z‖ ≤ (4 / κ) * T`. -/
private theorem radialInv_near_of_sep {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    {z : ℂ} (hz : z ∈ D) {κ : ℝ} (hκ : 0 < κ)
    (hsep : ∀ r : ℝ≥0, r ≤ T → κ ≤ ‖cis (W r) - z‖)
    (hsmall : (4 / κ) * (T : ℝ) < κ / 2) :
    ‖radialInv W T z - z‖ ≤ (4 / κ) * (T : ℝ) := by
  have hWr : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hspec := RadGen.radialInv_spec hWr hz
  obtain ⟨y, hy⟩ := hspec.1
  have hyT : y T = z := (RadialFlow.radialMap_eq hy).symm.trans hspec.2
  have hy0 : y 0 = radialInv W T z := hy.1
  -- Apply `N20_1J.stay` to `φ(r) := ‖y (T - r) - z‖` on `[0, T]` with barrier `κ / 2`!
  let φ : ℝ → ℝ := fun r => ‖y ((T : ℝ) - r) - z‖
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) := by
    have h1 := (RadialFlow.diskSol_continuousOn hy).comp
      (continuousOn_const.sub continuousOn_id) (fun r hr => ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩)
    exact (h1.sub continuousOn_const).norm
  have hφ_stay : ∀ r ∈ Icc (0 : ℝ) T, φ r ≤ (4 / κ) * (T : ℝ) := by
    have hstay := N20_1J.stay hφ_cont hsmall (by simp [φ, hyT]; positivity) (fun t ht hlt => ?_)
    · exact fun r hr => (hstay r hr).le
    · -- On `[0, t]`, `φ s < κ / 2`, so `‖cis (W (T - s)) - y (T - s)‖ ≥ κ / 2`, so `‖y'(T - s)‖ ≤ 4 / κ`!
      have hy_diff : ∀ s ∈ Icc ((T : ℝ) - t) (T : ℝ),
          HasDerivWithinAt y (y s * (cis (W s.toNNReal) + y s) / (cis (W s.toNNReal) - y s))
            (Icc ((T : ℝ) - t) (T : ℝ)) s := fun s hs =>
        (hy.2.2 s ⟨by linarith [ht.2, hs.1], hs.2⟩).mono (Icc_subset_Icc_left (sub_nonneg.2 ht.2))
      have hy_norm : ∀ s ∈ Icc ((T : ℝ) - t) (T : ℝ),
          ‖y s * (cis (W s.toNNReal) + y s) / (cis (W s.toNNReal) - y s)‖ ≤ 4 / κ := fun s hs => by
        have hs0 : 0 ≤ s := by linarith [ht.2, hs.1]
        have hsT : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.2
        have hysD : ‖y s‖ ≤ 1 := (mem_ball_zero_iff.1 (hy.2.1 s ⟨hs0, hs.2⟩)).le
        have htr : (T : ℝ) - s ∈ Icc 0 t := ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
        have hφs : ‖y s - z‖ < κ / 2 := by
          have := hlt ((T : ℝ) - s) htr; simpa [φ, sub_sub_cancel] using this
        have hden : κ / 2 ≤ ‖cis (W s.toNNReal) - y s‖ := by
          have h1 := hsep s.toNNReal hsT
          have h2 : ‖cis (W s.toNNReal) - z‖ ≤ ‖cis (W s.toNNReal) - y s‖ + ‖y s - z‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (cis (W s.toNNReal) - y s) (y s - z)
          linarith
        have hnum : ‖y s * (cis (W s.toNNReal) + y s)‖ ≤ 2 := by
          rw [norm_mul]
          have hadd : ‖cis (W s.toNNReal) + y s‖ ≤ 2 :=
            (norm_add_le _ _).trans (by rw [Lib.norm_cis]; linarith)
          nlinarith [norm_nonneg (y s)]
        rw [norm_div]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans (by
          rw [show (2 : ℝ) / (κ / 2) = 4 / κ by ring])
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := y) (f' := fun s => y s * (cis (W s.toNNReal) + y s) / (cis (W s.toNNReal) - y s))
        (s := Icc ((T : ℝ) - t) (T : ℝ)) (C := 4 / κ) hy_diff hy_norm (convex_Icc _ _)
        ⟨sub_le_self _ ht.1, le_rfl⟩ ⟨le_rfl, sub_le_self _ ht.1⟩
      rw [hyT, Real.norm_eq_abs, show ((T : ℝ) - t) - (T : ℝ) = -t by ring, abs_neg, abs_of_nonneg ht.1] at hmv
      have hle_T : (4 / κ) * t ≤ (4 / κ) * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      exact (hmv.trans hle_T).trans_lt hsmall
  have hres := hφ_stay T ⟨T.coe_nonneg, le_rfl⟩
  simpa [φ, sub_self, hy0] using hres

/-- **Helper D (`inv_not_const_on_arc`)**: Under `r.atTip s`, `r.inv s` cannot be constantly equal
to `pt (r.η s)` on any nonempty open arc `{cis (w₀ + θ) | θ ∈ Ioo a b}` of `∂D`. -/
private theorem inv_not_const_on_arc {r : PlaneRay} {s : ℝ} (htip : r.atTip s)
    (hne0 : r.η s ≠ 0) {w₀ a b : ℝ} (hab : a < b) :
    ∃ θ ∈ Ioo a b, r.inv s (pt (cis (w₀ + θ))) ≠ pt (r.η s) := by
  by_contra hall; push_neg at hall
  set θ_m := (a + b) / 2
  set ζ₀ := cis (w₀ + θ_m)
  -- Möbius map `m : H → D` sending `0 ↦ ζ₀` and `(-r₀, r₀) ⊆ ℝ` into `{cis (w₀ + θ) | θ ∈ Ioo a b}`:
  let m : ℂ → ℂ := fun w => ζ₀ * (Complex.I - w) / (Complex.I + w)
  have hm_cont : ContinuousAt m 0 := by
    have hden : Complex.I + (0 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).div
      (continuous_const.add continuous_id) fun _ => by exact hden).continuousAt
  have hm_0 : m 0 = ζ₀ := by simp [m, Complex.I_ne_zero]
  have hm_H_D : ∀ w ∈ H, m w ∈ D := fun w hw => by
    change ‖ζ₀ * (Complex.I - w) / (Complex.I + w)‖ < 1
    have hden_pos : 0 < ‖Complex.I + w‖ := norm_pos_iff.2 fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw]
    rw [norm_div, norm_mul, Lib.norm_cis, one_mul, div_lt_one hden_pos]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith [show (0 : ℝ) < w.im from hw]
  have hm_real : ∀ t : ℝ, ‖m (t : ℂ)‖ = 1 := fun t => by
    have hden : Complex.I + (t : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this
    rw [show m (t : ℂ) = ζ₀ * (Complex.I - t) / (Complex.I + t) from rfl,
      norm_div, norm_mul, Lib.norm_cis, one_mul,
      show ‖Complex.I - (t : ℂ)‖ = ‖Complex.I + (t : ℂ)‖ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]; simp; ring,
      div_self (norm_ne_zero_iff.2 hden)]
  have hm_real_in : ∃ r₀ > 0, ∀ t : ℝ, |t| < r₀ → ∃ θ ∈ Ioo a b, m (t : ℂ) = cis (w₀ + θ) := by
    let φ : ℝ → ℝ := fun t => θ_m - 2 * Real.arctan t
    have hφ_cont : Continuous φ := continuous_const.sub (continuous_const.mul Real.continuous_arctan)
    have hφ0 : φ 0 ∈ Ioo a b := by simp [φ, θ_m]; exact ⟨by linarith, by linarith⟩
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (hφ_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hφ0))
    refine ⟨r₀, hr₀, fun t ht => ⟨φ t, hr₀_sub (by simpa [Real.dist_eq] using ht), ?_⟩⟩
    -- Elementary identity `(I - t) / (I + t) = cis (-2 * arctan t)`!
    have hden : Complex.I + (t : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this
    have hcis_id : (Complex.I - (t : ℂ)) / (Complex.I + (t : ℂ)) = cis (-2 * Real.arctan t) := by
      have h1 : Real.cos (Real.arctan t) ≠ 0 := (Real.cos_arctan_pos t).ne'
      have hsq : Real.cos (Real.arctan t) ^ 2 + Real.sin (Real.arctan t) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have htan : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
        rw [← Real.tan_arctan t, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ h1]
      unfold cis
      rw [div_eq_iff hden]
      apply Complex.ext
      · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
          Real.cos_two_mul, Real.sin_two_mul, htan]
        nlinarith [hsq]
      · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
          Real.cos_two_mul, Real.sin_two_mul, htan]
        nlinarith [hsq]
    change ζ₀ * (Complex.I - (t : ℂ)) / (Complex.I + (t : ℂ)) = cis (w₀ + (θ_m - 2 * Real.arctan t))
    rw [mul_div_assoc, hcis_id, ← N21_2.cis_add]
    congr 1; ring
  obtain ⟨r₀, hr₀, hr₀_in⟩ := hm_real_in
  -- Shrink `r₁ ≤ min r₀ (1 / 2)` so `m (ball 0 r₁ ∩ Hbar)` maps under `r.inv s` into `pt '' ℂ` (away from `pole`!)
  have hinv_lim_ball : ∃ r₁ > 0, r₁ ≤ min r₀ (1 / 2) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r₁ ∩ H, r.inv s (pt (m w)) ≠ pole ∧ m w ≠ 0 := by
    have hcl_inv : ContinuousOn (r.inv s) (closure disc) := htip.1.1.1
    have hζ_cl : pt ζ₀ ∈ closure disc := by
      have h1 : ζ₀ ∈ closure D := by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact Lib.norm_cis _
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨ζ₀, h1, rfl⟩
    have hval_ζ : r.inv s (pt ζ₀) = pt (r.η s) := by
      have hmem : θ_m ∈ Ioo a b := ⟨by dsimp [θ_m]; linarith, by dsimp [θ_m]; linarith⟩
      exact hall θ_m hmem
    have hopen_fin : IsOpen {z : Sph | z ≠ pole} := isClosed_singleton.isOpen_compl
    obtain ⟨δ_s, hδ_s, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcl_inv (pt ζ₀) hζ_cl).preimage_mem_nhdsWithin (hopen_fin.mem_nhds (by rw [hval_ζ]; exact OnePoint.coe_ne_infty _)))
    -- Wait: `Sph` has a `TopologicalSpace`, use `isOpen_iff_mem_nhds` directly without `Metric` on `Sph`!
    have hmem_nhds : (fun w => r.inv s (pt (m w))) ⁻¹' {z : Sph | z ≠ pole} ∈ 𝓝[Hbar] (0 : ℂ) := by
      have hmt : Tendsto (fun w => pt (m w)) (𝓝[Hbar] (0 : ℂ)) (𝓝[closure disc] (pt ζ₀)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (OnePoint.continuous_coe.continuousAt.tendsto.comp (hm_0 ▸ hm_cont.tendsto.mono_left nhdsWithin_le_nhds)) ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)),
          self_mem_nhdsWithin] with w hw hwH
        have hmcl : m w ∈ closure D := by
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hwH) with him0 | himp
          · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
            rw [hw_eq, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hm_real w.re]
          · exact subset_closure (hm_H_D w himp)
        exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨m w, hmcl, rfl⟩
      exact hmt ((hcl_inv (pt ζ₀) hζ_cl) (hopen_fin.mem_nhds (by rw [hval_ζ]; exact OnePoint.coe_ne_infty _)))
    have hm_ne0 : ∀ᶠ w in 𝓝 (0 : ℂ), m w ≠ 0 :=
      hm_cont.tendsto.eventually (isOpen_ne.mem_nhds (by rw [hm_0]; exact Complex.exp_ne_zero _))
    obtain ⟨r₁', hr₁', hr₁'_sub⟩ := Metric.mem_nhdsWithin_iff.1
      (Filter.inter_mem hmem_nhds (nhdsWithin_le_nhds hm_ne0))
    refine ⟨min r₁' (min r₀ (1 / 2)), lt_min hr₁' (lt_min hr₀ (by norm_num)), min_le_right _ _, fun w hw => ?_⟩
    have hmem := hr₁'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
    exact ⟨hmem.1, hmem.2⟩
  obtain ⟨r₁, hr₁, hr₁_le, hr₁_spec⟩ := hinv_lim_ball
  let f : ℂ → ℂ := fun w => localCoord (r.inv s) (m w) - r.η s
  let g : ℂ → ℂ := fun w => Complex.exp (f w)
  have hm_diff : DifferentiableOn ℂ m (Metric.ball (0 : ℂ) r₁ ∩ H) := by
    refine ((differentiableOn_const ζ₀).mul ((differentiableOn_const Complex.I).sub differentiableOn_id)).div
      ((differentiableOn_const Complex.I).add differentiableOn_id) fun w hw => fun h0 => ?_
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw.2]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r₁ ∩ H) := by
    -- `r.inv s` is conformal on `disc`, hence `localCoord (r.inv s)` is holomorphic on `D \ {0}`!
    have hinv_d : DifferentiableOn ℂ (localCoord (r.inv s)) (D \ {0}) := by
      intro z hz
      have hz_ne_pole : r.inv s (pt z) ≠ pole := fun hp =>
        hz.2 (OnePoint.coe_injective (htip.1.1.2.1 (by simpa [disc] using hz.1)
          (by simpa [disc] using Metric.mem_ball_self one_pos) (hp.trans htip.1.2.1.symm)))
      -- From `htip.1.1 : Extended (r.inv s) disc (unboundedComp (r.trace s))`, `r.inv s` is `ConformalOn` / `HolomorphicOn` on `disc`!
      exact (htip.1.1.2.2.2 z hz.1 hz_ne_pole).differentiableWithinAt.mono diff_subset
    exact (hinv_d.comp hm_diff fun w hw => ⟨hm_H_D w hw.2, (hr₁_spec w hw).2⟩).sub (differentiableOn_const _)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r₁ ∩ H) := hf_diff.cexp
  have hf_lim : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r₁ → Tendsto f (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have ht_lt : |t| < r₀ := by
      have : ‖(t : ℂ)‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      exact this.trans_le (hr₁_le.trans (min_le_left _ _))
    obtain ⟨θ, hθ, hm_t⟩ := hr₀_in t ht_lt
    have hval_t : r.inv s (pt (m (t : ℂ))) = pt (r.η s) := hm_t.symm ▸ hall θ hθ
    have hm_t_cont : ContinuousAt m (t : ℂ) := by
      have hden : Complex.I + (t : ℂ) ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
      exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hden)
    have hmt : Tendsto (fun w => pt (m w)) (𝓝[H] (t : ℂ)) (𝓝[closure disc] (pt (m (t : ℂ)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (OnePoint.continuous_coe.continuousAt.tendsto.comp (hm_t_cont.tendsto.mono_left nhdsWithin_le_nhds)) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact subset_closure (by exact ⟨m w, hm_H_D w hw, rfl⟩)
    have hinv_t : Tendsto (fun w => r.inv s (pt (m w))) (𝓝[H] (t : ℂ)) (𝓝 (pt (r.η s))) :=
      hval_t ▸ (htip.1.1.1 (pt (m (t : ℂ))) (by
        rw [hm_t]; exact image_closure_subset_closure_image OnePoint.continuous_coe
          ⟨cis (w₀ + θ), by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact Lib.norm_cis _, rfl⟩)).comp hmt
    have hloc_t : Tendsto (fun w => localCoord (r.inv s) (m w)) (𝓝[H] (t : ℂ)) (𝓝 (r.η s)) := by
      have hopen_eq := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (x := r.η s)
      rw [← hopen_eq]
      refine hinv_t.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with w hw hwH
      have hne := (hr₁_spec w ⟨hw, hwH⟩).1
      cases hval : r.inv s (pt (m w)) with
      | infty => exact (hne hval).elim
      | coe c => simp [localCoord, value, hval]
    simpa [f, sub_self] using hloc_t.sub tendsto_const_nhds
  obtain ⟨G, hG_diff, hG_eq, _⟩ := N4_1BVReflect.disk_extension_of_norm_limit hr₁ hg_diff
    (fun w _ => Complex.exp_ne_zero _) (fun t ht => by
      have h1 := (Complex.continuous_exp.continuousAt.tendsto.comp (hf_lim t ht)).norm
      simpa [g] using h1)
  have hG_real_one : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r₁ → G (t : ℂ) = 1 := fun t ht => by
    have h1 : Tendsto G (𝓝[H] (t : ℂ)) (𝓝 (G (t : ℂ))) :=
      (hG_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto G (𝓝[H] (t : ℂ)) (𝓝 1) := by
      have hg_lim : Tendsto g (𝓝[H] (t : ℂ)) (𝓝 1) := by
        simpa [g] using Complex.continuous_exp.continuousAt.tendsto.comp (hf_lim t ht)
      refine hg_lim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with w hw hwH
      exact (hG_eq ⟨hw, hwH⟩).symm
    haveI : (𝓝[H] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [Metric.mem_closure_iff]; intro ε hε
      exact ⟨(t : ℂ) + (ε / 2 : ℝ) * Complex.I, by simp [H]; positivity,
        by simp [dist_eq_norm, abs_of_pos (half_pos hε)]; linarith⟩)
    exact tendsto_nhds_unique h1 h2
  have hG_an : AnalyticOnNhd ℂ (fun w => G w - 1) (Metric.ball (0 : ℂ) r₁) :=
    (hG_diff.sub (differentiableOn_const 1)).analyticOnNhd Metric.isOpen_ball
  have hG_zero : EqOn (fun w => G w - 1) 0 (Metric.ball (0 : ℂ) r₁) := by
    refine hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hr₁) ?_
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    let t : ℝ := min (δ / 2) (r₁ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hr₁)
    refine ⟨(t : ℂ), hδ_sub ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos ht_pos] using
      (min_le_left _ _).trans_lt (by linarith : δ / 2 < δ), by simp [ht_pos.ne']⟩, ?_⟩
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right, abs_of_pos ht_pos] using
        (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
    simp [hG_real_one t ht_ball]
  -- So `exp (f w) = 1` on `ball 0 r₁ ∩ H`; hence `f` is locally constant, hence `f` is constant on connected `ball 0 r₁ ∩ H`!
  have hf_const : ∀ w ∈ Metric.ball (0 : ℂ) r₁ ∩ H, f w = f ((r₁ / 2 : ℝ) * Complex.I) := by
    have hderiv0 : ∀ w ∈ Metric.ball (0 : ℂ) r₁ ∩ H, deriv f w = 0 := fun w hw => by
      have hopen : IsOpen (Metric.ball (0 : ℂ) r₁ ∩ H) := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
      have heq1 : (fun u => Complex.exp (f u)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) :=
        (hopen.mem_nhds hw).mono fun u hu => by
          have := hG_zero hu.1; simp only [Pi.zero_apply, sub_eq_zero] at this
          rw [← hG_eq hu, this]
      have hda := (hf_diff.differentiableAt (hopen.mem_nhds hw)).hasDerivAt.cexp
      have hd0 : HasDerivAt (fun u => Complex.exp (f u)) 0 w := (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq heq1
      have hmul0 := hda.unique hd0
      exact (mul_eq_zero.1 hmul0).resolve_left (Complex.exp_ne_zero _)
    have hconv : Convex ℝ (Metric.ball (0 : ℂ) r₁ ∩ H) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
    have hbase : (r₁ / 2 : ℝ) * Complex.I ∈ Metric.ball (0 : ℂ) r₁ ∩ H :=
      ⟨by simp [Metric.mem_ball, dist_zero_right, abs_of_pos (half_pos hr₁)]; linarith, by simp [H]; positivity⟩
    intro w hw
    exact hconv.is_const_of_fderivWithin_eq_zero (hf_diff.mono Subset.rfl) (fun u hu => by
      have hopen : IsOpen (Metric.ball (0 : ℂ) r₁ ∩ H) := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
      rw [fderivWithin_of_isOpen hopen hu]
      have hd := (hf_diff.differentiableAt (hopen.mem_nhds hu)).hasDerivAt
      rw [hderiv0 u hu] at hd
      simpa using hd.hasFDerivAt.fderiv) hw hbase
  -- Contradiction: `m (r₁ / 4 * I) ≠ m (r₁ / 2 * I)` are two distinct points of `D` with equal `r.inv s`!
  set w₁ : ℂ := (r₁ / 4 : ℝ) * Complex.I
  set w₂ : ℂ := (r₁ / 2 : ℝ) * Complex.I
  have hw₁ : w₁ ∈ Metric.ball (0 : ℂ) r₁ ∩ H :=
    ⟨by simp [w₁, Metric.mem_ball, dist_zero_right, abs_of_pos (by positivity : 0 < r₁ / 4)]; linarith,
     by simp [w₁, H]; positivity⟩
  have hw₂ : w₂ ∈ Metric.ball (0 : ℂ) r₁ ∩ H :=
    ⟨by simp [w₂, Metric.mem_ball, dist_zero_right, abs_of_pos (half_pos hr₁)]; linarith,
     by simp [w₂, H]; positivity⟩
  have heq_f : localCoord (r.inv s) (m w₁) = localCoord (r.inv s) (m w₂) := by
    have := hf_const w₁ hw₁; simpa [f, w₂] using this
  have heq_inv : r.inv s (pt (m w₁)) = r.inv s (pt (m w₂)) := by
    have h1 := (hr₁_spec w₁ hw₁).1; have h2 := (hr₁_spec w₂ hw₂).1
    cases hv1 : r.inv s (pt (m w₁)) with
    | infty => exact (h1 hv1).elim
    | coe c1 =>
      cases hv2 : r.inv s (pt (m w₂)) with
      | infty => exact (h2 hv2).elim
      | coe c2 =>
        simp only [localCoord, value, hv1, hv2] at heq_f
        rw [heq_f]
  have hm_eq : m w₁ = m w₂ := OnePoint.coe_injective
    (htip.1.1.2.1 (by simpa [disc] using hm_H_D w₁ hw₁.2) (by simpa [disc] using hm_H_D w₂ hw₂.2) heq_inv)
  have hden1 : Complex.I + w₁ ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp [w₁] at this; linarith
  have hden2 : Complex.I + w₂ ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp [w₂] at this; linarith
  have hcross : (Complex.I - w₁) * (Complex.I + w₂) = (Complex.I - w₂) * (Complex.I + w₁) := by
    have h1 : (Complex.I - w₁) / (Complex.I + w₁) = (Complex.I - w₂) / (Complex.I + w₂) := by
      have := congrArg (fun z => ζ₀⁻¹ * z) hm_eq
      simpa [m, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _)] using this
    rwa [div_eq_div_iff hden1 hden2] at h1
  have hI_diff : w₂ = w₁ := by
    have : 2 * Complex.I * (w₂ - w₁) = 0 := by linear_combination hcross
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2I)
  have := congrArg Complex.im hI_diff; simp [w₁, w₂] at this; linarith

/-- **Helper E (`small_ball_slit_maps_near_driver`)**: For any `r : PlaneRay` with `r.geometricTo T`
and `s < T`, `r.η s ≠ 0`, `r.η T ≠ r.η s`, and any `ε ∈ Ioo 0 (π / 2)`, there exist `ρ > 0` and
`u_lo < s` such that for every `τ ∈ Ioo u_lo s` and every `B_big ⊆ ball (r.η s + z₀) ρ` containing
`(fun u => r.η u + z₀) '' Icc τ s` and `apt ∈ B_big \ ((fun w => w + z₀) '' r.trace τ)` in the same
component `U_slit` of `B_big \ ((fun w => w + z₀) '' r.trace τ)` as `r.η s + z₀`, we have:
1. `∀ w ∈ U_slit, ‖localCoord (r.j τ) (w - z₀) - cis (r.w τ)‖ ≤ ε`, and
2. `‖(r.inward s).tip (T - s).toNNReal - cis (r.w s)‖ / 2 ≤ ‖(r.inward τ).tip (T - τ).toNNReal - cis (r.w τ)‖`. -/
private theorem small_ball_slit_maps_near_driver {r : PlaneRay} {z₀ : ℂ} {s T : ℝ}
    (hsT : s < T) (hgeo : r.geometricTo T) (hcontU : Continuous r.U) (hcontη : Continuous r.η)
    (hne0 : r.η s ≠ 0) (hneT : r.η T ≠ r.η s) {ε : ℝ} (hε : ε ∈ Ioo 0 (π / 2)) :
    ∃ ρ > 0, ∃ u_lo < s,
      ∀ τ ∈ Ioo u_lo s, ∀ (B_big : Set ℂ) (apt : ℂ),
        B_big ⊆ Metric.ball (r.η s + z₀) ρ →
        (fun u => r.η u + z₀) '' Icc τ s ⊆ B_big →
        (∀ v ∈ Ioc τ s, r.η v ∉ r.trace τ) →
        apt ∈ B_big \ ((fun w => w + z₀) '' r.trace τ) →
        r.η s + z₀ ∈ connectedComponentIn (B_big \ ((fun w => w + z₀) '' r.trace τ)) apt →
        (∀ w ∈ connectedComponentIn (B_big \ ((fun w => w + z₀) '' r.trace τ)) apt,
          ‖localCoord (r.j τ) (w - z₀) - cis (r.w τ)‖ ≤ ε) ∧
        ‖(r.inward s).tip (T - s).toNNReal - cis (r.w s)‖ / 2 ≤
          ‖(r.inward τ).tip (T - τ).toNNReal - cis (r.w τ)‖ := by
  have hε1 : ε / 2 < 1 := by linarith [hε.2, Real.pi_le_four]
  set w_s := r.w s
  set p_s := cis w_s
  have htip_s : r.atTip s := (hgeo.2.2.2 s hsT.le).2.1
  -- Step A: Pick `ζ₁ = cis (w_s + θ₁)` and `ζ₂ = cis (w_s - θ₂)` with `θ₁, θ₂ ∈ Ioo (ε / 4) (ε / 2)`
  -- such that `r.inv s (pt ζ_j) ≠ pt (r.η s)`!
  obtain ⟨θ₁, hθ₁, hζ₁_ne⟩ := inv_not_const_on_arc htip_s hne0 (w₀ := w_s) (a := ε / 4) (b := ε / 2) (by linarith [hε.1])
  obtain ⟨θ₂', hθ₂', hζ₂_ne⟩ := inv_not_const_on_arc htip_s hne0 (w₀ := w_s) (a := -(ε / 2)) (b := -(ε / 4)) (by linarith [hε.1])
  set θ₂ := -θ₂'
  have hθ₂ : θ₂ ∈ Ioo (ε / 4) (ε / 2) := ⟨by dsimp [θ₂]; linarith [hθ₂'.2], by dsimp [θ₂]; linarith [hθ₂'.1]⟩
  set ζ₁ := cis (w_s + θ₁)
  set ζ₂ := cis (w_s - θ₂)
  have hζ₂_ne' : r.inv s (pt ζ₂) ≠ pt (r.η s) := by simpa [ζ₂, θ₂, sub_eq_add_neg] using hζ₂_ne
  -- Define the separating chord `Γ := segment ℝ ζ₁ ζ₂` and affine functional `f_line`:
  set n_L := cis (w_s + (θ₁ - θ₂) / 2)
  set c_L := Real.cos ((θ₁ + θ₂) / 2)
  let f_line : ℂ → ℝ := fun z => (z * star n_L).re - c_L
  have hf_line_cont : Continuous f_line := (continuous_id.mul continuous_const).re.sub continuous_const
  have hc_L_pos : 0 < c_L := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, hθ₁.1, hθ₂.1],
    by linarith [hε.2, hθ₁.2, hθ₂.2]⟩
  have hf_ζ₁ : f_line ζ₁ = 0 := by
    have hmul : ζ₁ * star n_L = cis ((θ₁ + θ₂) / 2) := by
      unfold ζ₁ n_L cis; rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]; congr 1; push_cast; ring
    simp [f_line, hmul, cis, Complex.exp_ofReal_mul_I_re, c_L]
  have hf_ζ₂ : f_line ζ₂ = 0 := by
    have hmul : ζ₂ * star n_L = cis (-((θ₁ + θ₂) / 2)) := by
      unfold ζ₂ n_L cis; rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]; congr 1; push_cast; ring
    simp [f_line, hmul, cis, Complex.exp_ofReal_mul_I_re, Real.cos_neg, c_L]
  have hf_ps_pos : 0 < f_line p_s := by
    have hmul : p_s * star n_L = cis (-((θ₁ - θ₂) / 2)) := by
      unfold p_s n_L cis; rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [f_line, hmul, cis, Complex.exp_ofReal_mul_I_re, Real.cos_neg, c_L, sub_pos]
    have hlt : |(θ₁ - θ₂) / 2| < (θ₁ + θ₂) / 2 := abs_lt.2 ⟨by linarith [hθ₁.1], by linarith [hθ₂.1]⟩
    have hcos_abs : Real.cos ((θ₁ - θ₂) / 2) = Real.cos |(θ₁ - θ₂) / 2| := (Real.cos_abs _).symm
    rw [hcos_abs]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [hlt, hθ₁.2, hθ₂.2, hε.2]⟩
      ⟨by linarith [hθ₁.1, hθ₂.1, hε.1], by linarith [hθ₁.2, hθ₂.2, hε.2]⟩ hlt
  have hf_0_neg : f_line 0 < 0 := by simp [f_line]; exact hc_L_pos
  have hf_lip : ∀ z₁ z₂ : ℂ, |f_line z₁ - f_line z₂| ≤ ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have h1 : f_line z₁ - f_line z₂ = ((z₁ - z₂) * star n_L).re := by simp [f_line, sub_mul]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star, Lib.norm_cis, mul_one])
  set Γ : Set ℂ := segment ℝ ζ₁ ζ₂
  have hΓ_zero : ∀ z ∈ Γ, f_line z = 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hlin : f_line (a • ζ₁ + b • ζ₂) = a * f_line ζ₁ + b * f_line ζ₂ := by
      simp [f_line, add_mul, Complex.real_smul]; nlinarith [hab]
    rw [hlin, hf_ζ₁, hf_ζ₂]; ring
  have hΓ_ball : ∀ z ∈ Γ, ‖z - p_s‖ < ε / 2 := by
    have h1 : ζ₁ ∈ Metric.ball p_s (ε / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (Lib.norm_cis_sub_le (w_s + θ₁) w_s).trans_lt (by simpa [abs_of_pos (by linarith [hε.1, hθ₁.1])] using hθ₁.2)
    have h2 : ζ₂ ∈ Metric.ball p_s (ε / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (Lib.norm_cis_sub_le (w_s - θ₂) w_s).trans_lt (by
        rw [show w_s - θ₂ - w_s = -θ₂ by ring, abs_neg, abs_of_pos (by linarith [hε.1, hθ₂.1])]; exact hθ₂.2)
    intro z hz; exact Metric.mem_ball.1 ((convex_ball p_s (ε / 2)).segment_subset h1 h2 hz)
  have hΓ_clD : Γ ⊆ closure D := (convex_closedBall (0 : ℂ) 1).segment_subset
    (by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le)
    (by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le)
  -- Step B: `K_Γ := r.inv s '' (pt '' Γ)` is compact and avoids `pt (r.η s)`, giving `ρ > 0`!
  have hΓ_miss : pt (r.η s) ∉ r.inv s '' (pt '' Γ) := by
    rintro ⟨_, ⟨z, hzΓ, rfl⟩, hzv⟩
    rcases eq_or_ne z ζ₁ with rfl | hne1
    · exact hζ₁_ne hzv
    · rcases eq_or_ne z ζ₂ with rfl | hne2
      · exact hζ₂_ne' hzv
      · -- `z ∈ openSegment ℝ ζ₁ ζ₂ ⊆ D`, so `r.inv s (pt z) ∈ unboundedComp (r.trace s) ⊆ (pt '' r.trace s)ᶜ`!
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzΓ
        have ha_pos : 0 < a := lt_of_le_of_ne ha fun h => hne2 (by subst h; simp at hab; simp [hab])
        have hb_pos : 0 < b := lt_of_le_of_ne hb fun h => hne1 (by subst h; simp at hab; simp [hab])
        have hζ_ne : ζ₁ ≠ ζ₂ := fun h => by
          have := Complex.exp_eq_exp_iff_exists_int.1 h
          obtain ⟨k, hk⟩ := this
          have him := congrArg Complex.im hk; simp at him
          have h1 : θ₁ + θ₂ ∈ Ioo (ε / 2) ε := ⟨by linarith [hθ₁.1, hθ₂.1], by linarith [hθ₁.2, hθ₂.2]⟩
          have hk0 : k = 0 := by
            by_contra hk0
            have hge : 2 * π ≤ |(k : ℝ) * (2 * π)| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
              have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
              nlinarith [Real.pi_pos]
            have : |θ₁ + θ₂| = |(k : ℝ) * (2 * π)| := by
              congr 1; linarith [him]
            rw [abs_of_pos (by linarith [h1.1, hε.1])] at this
            linarith [h1.2, hε.2]
          subst hk0; simp at him; linarith [h1.1, hε.1]
        have hzD : a • ζ₁ + b • ζ₂ ∈ D := by
          change ‖a • ζ₁ + b • ζ₂‖ < 1
          have hlt := strictConvex_closedBall ℝ (0 : ℂ) 1
            (by rw [mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le)
            (by rw [mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le) hζ_ne ha_pos hb_pos hab
          simpa [interior_closedBall _ one_ne_zero] using hlt
        have hmem_dom : r.inv s (pt (a • ζ₁ + b • ζ₂)) ∈ unboundedComp (r.trace s) :=
          htip_s.1.1.2.2.1 (by simpa [disc] using hzD)
        have hnot_tr : r.inv s (pt (a • ζ₁ + b • ζ₂)) ∉ pt '' r.trace s :=
          (connectedComponentIn_subset _ _ hmem_dom)
        exact hnot_tr (hzv ▸ ⟨r.η s, Or.inr ⟨s, le_rfl, rfl⟩, rfl⟩)
  have hKΓ_cl : IsClosed (r.inv s '' (pt '' Γ)) := by
    have hK_c : IsCompact (pt '' Γ) := (isCompact_segment ζ₁ ζ₂).image OnePoint.continuous_coe
    have hsub : pt '' Γ ⊆ closure disc := by
      rintro _ ⟨z, hz, rfl⟩
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hΓ_clD hz, rfl⟩
    exact (hK_c.image_of_continuousOn (htip_s.1.1.1.mono hsub)).isClosed
  have hopen_miss : IsOpen (pt ⁻¹' (r.inv s '' (pt '' Γ))ᶜ) :=
    hKΓ_cl.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 (hopen_miss.mem_nhds hΓ_miss)
  -- Step C: Choose `u_lo < s` small enough for BOTH the separation bound AND the `T`-exit lower bound!
  set δ_gap := f_line p_s / 2
  have hδ_gap : 0 < δ_gap := half_pos hf_ps_pos
  set v_T := (r.inward s).tip (T - s).toNNReal
  have hv_T_ne : v_T ≠ p_s := fun h => by
    have hst := (hgeo.2.2.2 s hsT.le).2.2.2 (T - s).toNNReal (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hsT.le)]; linarith)
    have h1 := hst.2.1
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hsT.le), add_sub_cancel] at h1
    rw [h] at h1
    exact hneT (OnePoint.coe_injective (h1.symm.trans htip_s.2))
  set c_exit := ‖v_T - p_s‖
  have hc_exit : 0 < c_exit := norm_pos_iff.2 (sub_ne_zero.2 hv_T_ne)
  set κ_all := min (δ_gap / 2) (c_exit / 2)
  have hκ_all : 0 < κ_all := lt_min (half_pos hδ_gap) (half_pos hc_exit)
  set α_arc := min (κ_all / 4) (π / 4)
  have hα_arc : 0 < α_arc := lt_min (by positivity) (by positivity)
  have hα_arc_π : α_arc < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨M_dr, hM_dr⟩ := (GapPath.admissible_gDrift zero_le_one (half_pos hα_arc) (by linarith)).2
  have hM_nn : 0 ≤ M_dr := (abs_nonneg _).trans (hM_dr 0)
  set δ_osc := min (α_arc / 4) (min (ε / 16) (min (κ_all / 8) (c_exit / 16)))
  have hδ_osc : 0 < δ_osc := by positivity
  set u_step := min (κ_all ^ 2 / 32) (min (κ_all * ε / 64) (min (α_arc / (4 * (M_dr + 1))) (c_exit / (16 * (M_dr + 1)))))
  have hu_step : 0 < u_step := by positivity
  obtain ⟨δ_U, hδ_U, hδ_U_spec⟩ := Metric.eventually_nhds_iff.1
    (hcontU.continuousAt (x := s) |>.tendsto.eventually (Metric.ball_mem_nhds (r.U s) (δ_osc / 2)))
  let u_lo := s - min u_step (δ_U / 2)
  have hu_lo_lt : u_lo < s := by dsimp [u_lo]; linarith [lt_min hu_step (half_pos hδ_U)]
  refine ⟨ρ, hρ, u_lo, hu_lo_lt, fun τ hτ B_big apt hB_sub htail_B htail_fresh hapt_mem hs_comp => ?_⟩
  set u : ℝ≥0 := (s - τ).toNNReal
  have hu_coe : (u : ℝ) = s - τ := Real.coe_toNNReal _ (sub_nonneg.2 hτ.2.le)
  have hu_lt : (u : ℝ) < u_step := by
    rw [hu_coe]; have : s - τ < min u_step (δ_U / 2) := by dsimp [u_lo] at hτ; linarith [hτ.1]
    exact this.trans_le (min_le_left _ _)
  set W := (r.inward τ).W
  have hW_cont : Continuous W := by
    unfold W PlaneRay.inward
    exact continuous_const.sub ((hcontU.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
  have hW_osc : ∀ t : ℝ≥0, t ≤ u → |W t - W u| ≤ δ_osc ∧ ‖cis (W t) - p_s‖ ≤ δ_osc := fun t ht => by
    have ht_le : (t : ℝ) ≤ s - τ := by rw [← hu_coe]; exact NNReal.coe_le_coe.2 ht
    have hτt_dist : dist (τ + (t : ℝ)) s < δ_U := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have : s - τ < δ_U / 2 := (show s - τ < min u_step (δ_U / 2) by dsimp [u_lo] at hτ; linarith [hτ.1]).trans_le (min_le_right _ _)
      linarith [t.coe_nonneg]
    have hτ_dist : dist τ s < δ_U := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ.2])]
      have : s - τ < δ_U / 2 := (show s - τ < min u_step (δ_U / 2) by dsimp [u_lo] at hτ; linarith [hτ.1]).trans_le (min_le_right _ _)
      linarith
    have h1 : |r.U (τ + (t : ℝ)) - r.U s| < δ_osc / 2 := by simpa [Real.dist_eq] using hδ_U_spec hτt_dist
    have h2 : |r.U τ - r.U s| < δ_osc / 2 := by simpa [Real.dist_eq] using hδ_U_spec hτ_dist
    have hWu_eq : W u = r.w τ - (r.U s - r.U τ) := by
      change r.w τ - (r.U (τ + (u : ℝ)) - r.U τ) = _; rw [hu_coe, add_sub_cancel]
    have hWt_sub : W t - W u = -(r.U (τ + (t : ℝ)) - r.U s) := by
      rw [hWu_eq]; change r.w τ - (r.U (τ + (t : ℝ)) - r.U τ) - _ = _; ring
    have hcis_w : cis (W t) = cis (-(r.U (τ + (t : ℝ)))) := by
      change cis (r.w τ - (r.U (τ + (t : ℝ)) - r.U τ)) = _
      unfold PlaneRay.w fracTurn
      have harg_cis : cis (-(cis (r.U τ)).arg) = cis (-r.U τ) := by
        rw [show cis (-(cis (r.U τ)).arg) = (cis (cis (r.U τ)).arg)⁻¹ by simp [cis, Complex.exp_neg]]
        rw [show cis (-r.U τ) = (cis (r.U τ))⁻¹ by simp [cis, Complex.exp_neg]]
        congr 1; simpa [cis, Lib.norm_cis] using Complex.norm_mul_exp_arg_mul_I (cis (r.U τ))
      rw [show -((cis (r.U τ)).arg) - (r.U (τ + (t : ℝ)) - r.U τ) = -(cis (r.U τ)).arg + (-(r.U (τ + (t : ℝ))) + r.U τ) by ring,
        N21_2.cis_add, harg_cis, ← N21_2.cis_add]
      congr 1; ring
    have hcis_ps : p_s = cis (-r.U s) := by
      unfold p_s w_s PlaneRay.w fracTurn
      rw [show cis (-(cis (r.U s)).arg) = (cis (cis (r.U s)).arg)⁻¹ by simp [cis, Complex.exp_neg]]
      rw [show cis (-r.U s) = (cis (r.U s))⁻¹ by simp [cis, Complex.exp_neg]]
      congr 1; simpa [cis, Lib.norm_cis] using Complex.norm_mul_exp_arg_mul_I (cis (r.U s))
    refine ⟨by rw [hWt_sub, abs_neg]; linarith, ?_⟩
    rw [hcis_w, hcis_ps]
    exact (Lib.norm_cis_sub_le (-r.U (τ + (t : ℝ))) (-r.U s)).trans (by rw [show -r.U (τ + (t : ℝ)) - -r.U s = -(r.U (τ + (t : ℝ)) - r.U s) by ring, abs_neg]; linarith)
  have hstep_τs := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.2.2 u (by rw [hu_coe, add_sub_cancel]; exact hsT.le)
  have hgen_u : diskGenerated W u := hstep_τs.1
  -- Step D: Establish the clopen separation `D \ Γ_τ = O⁻ ⊔ O⁺_full`!
  let D_neg : Set ℂ := {z ∈ D | f_line z < 0}
  let Γ_τ : Set ℂ := radialInv W u '' Γ
  let O_neg : Set ℂ := radialInv W u '' D_neg
  have hDneg_sep : ∀ z ∈ closure D_neg, ∀ t : ℝ≥0, t ≤ u → κ_all ≤ ‖cis (W t) - z‖ := fun z hz t ht => by
    have hfz : f_line z ≤ 0 := (isClosed_le hf_line_cont continuous_const).closure_subset_iff.2 (fun _ h => h.2.le) hz
    have h1 : f_line p_s ≤ ‖z - p_s‖ := by
      have := hf_lip p_s z; rw [abs_of_pos (by linarith)] at this; simpa [norm_sub_rev] using this
    have h2 : ‖z - p_s‖ ≤ ‖cis (W t) - z‖ + ‖cis (W t) - p_s‖ := by
      rw [norm_sub_rev z p_s]; simpa [sub_add_sub_cancel] using norm_add_le (p_s - cis (W t)) (cis (W t) - z)
    have h3 : ‖cis (W t) - p_s‖ ≤ δ_osc := (hW_osc t ht).2
    have h4 : δ_osc ≤ κ_all / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h5 : κ_all ≤ δ_gap / 2 := min_le_left _ _
    linarith [h1, h2, h3, h4, h5]
  have hinv_Dneg_near : ∀ z ∈ closure D_neg ∩ D, ‖radialInv W u z - z‖ ≤ (4 / κ_all) * (u : ℝ) := fun z hz =>
    radialInv_near_of_sep hW_cont hz.2 hκ_all (hDneg_sep z hz.1) (by
      have h1 : (u : ℝ) < κ_all ^ 2 / 32 := hu_lt.trans_le (min_le_left _ _)
      have : (4 / κ_all) * (u : ℝ) < (4 / κ_all) * (κ_all ^ 2 / 32) := mul_lt_mul_of_pos_left h1 (by positivity)
      have h2 : (4 / κ_all) * (κ_all ^ 2 / 32) = κ_all / 8 := by field_simp [hκ_all.ne']; ring
      linarith)
  have hinv_bdry_out : ∀ z ∈ closure D_neg, ‖z‖ = 1 → ‖radialInv W u z‖ = 1 := fun z hz hzn => by
    -- Express `z = cis φ` with `φ - W u ∈ Icc α_arc (2 * π - α_arc)`!
    have hnorm : ‖cis (-W u) * z‖ = 1 := by rw [norm_mul, Lib.norm_cis, one_mul, hzn]
    set a0 := (cis (-W u) * z).arg
    set a_pos := if 0 ≤ a0 then a0 else a0 + 2 * π
    have ha_I : a_pos ∈ Icc 0 (2 * π) := by
      dsimp [a_pos]; split_ifs with h
      · exact ⟨h, by linarith [Complex.arg_le_pi (cis (-W u) * z), Real.pi_pos]⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg (cis (-W u) * z), Real.pi_pos], by linarith [lt_of_not_ge h]⟩
    have hz_eq : z = cis (W u + a_pos) := by
      have h1 : cis (-W u) * z = cis a_pos := by
        have hbase : cis (-W u) * z = cis a0 := by
          simpa [cis, hnorm] using (Complex.norm_mul_exp_arg_mul_I (cis (-W u) * z)).symm
        dsimp [a_pos]; split_ifs with h
        · exact hbase
        · rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa [cis] using Complex.exp_two_pi_mul_I, mul_one]; exact hbase
      rw [N21_2.cis_add, ← h1, ← mul_assoc, ← N21_2.cis_add, add_neg_cancel, show cis 0 = 1 by simp [cis], one_mul]
    have hsep_z : κ_all ≤ ‖cis (W u) - cis (W u + a_pos)‖ := hz_eq ▸ hDneg_sep z hz u le_rfl
    have ha_in : a_pos ∈ Icc α_arc (2 * π - α_arc) := by
      refine ⟨?_, ?_⟩
      · have h1 := (Lib.norm_cis_sub_le (W u) (W u + a_pos))
        rw [show W u - (W u + a_pos) = -a_pos by ring, abs_neg, abs_of_nonneg ha_I.1] at h1
        exact (min_le_left _ _).trans (by linarith)
      · have h1 : cis (W u + a_pos) = cis (W u - (2 * π - a_pos)) := by
          rw [show W u + a_pos = (W u - (2 * π - a_pos)) + 2 * π by ring, N21_2.cis_add,
            show cis (2 * π) = 1 by simpa [cis] using Complex.exp_two_pi_mul_I, mul_one]
        rw [h1] at hsep_z
        have h2 := Lib.norm_cis_sub_le (W u) (W u - (2 * π - a_pos))
        rw [show W u - (W u - (2 * π - a_pos)) = 2 * π - a_pos by ring, abs_of_nonneg (sub_nonneg.2 ha_I.2)] at h2
        have : α_arc ≤ κ_all / 4 := min_le_left _ _
        linarith
    rw [hz_eq]
    refine (inv_circle_backward_near hW_cont hα_arc hα_arc_π (fun t ht => (hW_osc t ht).1) hM_dr ?_
      (by simpa [add_sub_cancel_left] using ha_in)).1
    have h1 : (u : ℝ) < α_arc / (4 * (M_dr + 1)) := hu_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : δ_osc ≤ α_arc / 4 := min_le_left _ _
    have h3 : M_dr * (u : ℝ) ≤ (M_dr + 1) * (α_arc / (4 * (M_dr + 1))) := by nlinarith
    have h4 : (M_dr + 1) * (α_arc / (4 * (M_dr + 1))) = α_arc / 4 := by field_simp [show M_dr + 1 ≠ 0 by linarith]
    linarith
  have hO_neg_open : IsOpen O_neg := by
    have hbij := RadGen.bijOn_radialInv (RadSew.contW hW_cont u)
    have hDneg_o : IsOpen D_neg := Metric.isOpen_ball.inter (isOpen_lt hf_line_cont continuous_const)
    have heq : O_neg = radialMap W u ⁻¹' D_neg ∩ radialDomain W u := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by rw [(RadGen.radialInv_spec (RadSew.contW hW_cont u) hz.1).2]; exact hz, hbij.mapsTo hz.1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨radialMap W u w, h1, RadialFlow.radialInv_radialMap h2⟩
    rw [heq]
    have hm_c : ContinuousOn (radialMap W u) (radialDomain W u) :=
      (QuantumZipper.CA.differentiableOn_univalentOPH_symm Metric.isOpen_ball
        (RadGen.radialInv_differentiableOn (RadSew.contW hW_cont u)) hbij.injOn).continuousOn.congr fun w hw => by
          have h1 := (QuantumZipper.CA.univalentOPH Metric.isOpen_ball
            (RadGen.radialInv_differentiableOn (RadSew.contW hW_cont u)) hbij.injOn).left_inv
            (RadialFlow.radialMap_mem hw)
          exact (by simpa [RadialFlow.radialInv_radialMap hw] using h1 : _)
    exact hm_c.isOpen_inter_preimage (RadGen.isOpen_radialDomain (RadSew.contW hW_cont u)) hDneg_o
  have hcl_Oneg : closure O_neg ∩ D ⊆ O_neg ∪ Γ_τ := by
    intro w ⟨hwcl, hwD⟩
    have hcomp : IsCompact (radialInv W u '' closure D_neg) :=
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ h => ball_subset_closedBall h.1) isClosed_closedBall)).image_of_continuousOn
        (hgen_u.1.mono (closure_minimal (fun _ h => subset_closure h.1) isClosed_closure))
    have hmem : w ∈ radialInv W u '' closure D_neg :=
      hcomp.isClosed.closure_subset_iff.2 (image_mono subset_closure) hwcl
    obtain ⟨z, hzcl, rfl⟩ := hmem
    have hzn : ‖z‖ ≤ 1 := by
      have : z ∈ closure D := closure_mono (fun _ h => h.1) hzcl
      rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this
    rcases hzn.eq_or_lt with hzn1 | hzn_lt
    · exfalso
      have h1 : ‖radialInv W u z‖ = 1 := hinv_bdry_out z hzcl hzn1
      exact (mem_ball_zero_iff.1 hwD).ne h1
    · have hfz : f_line z ≤ 0 := (isClosed_le hf_line_cont continuous_const).closure_subset_iff.2 (fun _ h => h.2.le) hzcl
      rcases hfz.eq_or_lt with hfz0 | hfz_lt
      · -- `z ∈ D` and `f_line z = 0` ⇒ `z ∈ Γ = segment ℝ ζ₁ ζ₂`!
        refine Or.inr ⟨z, ?_, rfl⟩
        -- Express `z` as affine combination of `ζ₁, ζ₂`: since `f_line z = 0`, `z * star n_L = c_L + y * I`
        -- with `|y| < sin ((θ₁ + θ₂) / 2)` (since `‖z‖ < 1`!), so `z ∈ openSegment ℝ ζ₁ ζ₂ ⊆ Γ`!
        set s_L := Real.sin ((θ₁ + θ₂) / 2)
        have hs_L_pos : 0 < s_L := Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, hθ₁.1, hθ₂.1])
          (by linarith [hε.2, hθ₁.2, hθ₂.2])
        set y := (z * star n_L).im
        have hre : (z * star n_L).re = c_L := sub_eq_zero.1 hfz0
        have hy_lt : |y| < s_L := by
          have hns : c_L ^ 2 + y ^ 2 < 1 := by
            have h1 : ‖z * star n_L‖ ^ 2 < 1 := by
              rw [norm_mul, norm_star, Lib.norm_cis, mul_one]; nlinarith [norm_nonneg z]
            rw [Complex.sq_norm, Complex.normSq_apply, hre] at h1; nlinarith
          have hcs : c_L ^ 2 + s_L ^ 2 = 1 := Real.cos_sq_add_sin_sq _
          rw [← sq_lt_sq₀ (abs_nonneg y) hs_L_pos.le, sq_abs]; linarith
        set a := (s_L + y) / (2 * s_L)
        set b := (s_L - y) / (2 * s_L)
        refine ⟨a, b, div_nonneg (by linarith [(abs_lt.1 hy_lt).1]) (by positivity),
          div_nonneg (by linarith [(abs_lt.1 hy_lt).2]) (by positivity), by dsimp [a, b]; field_simp [hs_L_pos.ne']; ring, ?_⟩
        -- Check `(a • ζ₁ + b • ζ₂) * star n_L = c_L + y * I = z * star n_L`, then cancel `star n_L ≠ 0`!
        have hmul1 : ζ₁ * star n_L = (c_L : ℂ) + (s_L : ℂ) * Complex.I := by
          have h1 : ζ₁ * star n_L = cis ((θ₁ + θ₂) / 2) := by
            unfold ζ₁ n_L cis; rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1]; exact Complex.ext (by simp [cis, c_L]) (by simp [cis, s_L])
        have hmul2 : ζ₂ * star n_L = (c_L : ℂ) - (s_L : ℂ) * Complex.I := by
          have h1 : ζ₂ * star n_L = cis (-((θ₁ + θ₂) / 2)) := by
            unfold ζ₂ n_L cis; rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1]; exact Complex.ext (by simp [cis, c_L, Real.cos_neg]) (by simp [cis, s_L, Real.sin_neg])
        have hprod_eq : (a • ζ₁ + b • ζ₂) * star n_L = z * star n_L := by
          rw [add_mul, Complex.real_smul, Complex.real_smul, mul_assoc, mul_assoc, hmul1, hmul2]
          apply Complex.ext
          · simp [hre, a, b]; field_simp [hs_L_pos.ne']; ring
          · simp [y, a, b]; field_simp [hs_L_pos.ne']; ring
        have hstar_ne : star n_L ≠ 0 := by rw [ne_eq, star_eq_zero]; exact Complex.exp_ne_zero _
        exact mul_right_cancel₀ hstar_ne hprod_eq
      · exact Or.inl ⟨z, ⟨mem_ball_zero_iff.2 hzn_lt, hfz_lt⟩, rfl⟩
  -- Check `Γ_τ ⊆ ball (cis (r.w τ)) ε`!
  have hΓτ_ball : Γ_τ ⊆ Metric.ball (cis (r.w τ)) ε := by
    rintro _ ⟨z, hzΓ, rfl⟩
    have hzcl : z ∈ closure D_neg := by
      -- Since `z ∈ Γ`, `z_n := (1 - 1/(n+2)) * z` has `f_line z_n = (1 - 1/(n+2)) * c_L - c_L < 0` and `z_n ∈ D`!
      rw [Metric.mem_closure_iff]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < min η 1 / 2 by positivity)
      set t := 1 / ((N : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_lt1 : t < 1 := lt_of_lt_of_le hN (by linarith [min_le_right η 1])
      refine ⟨((1 - t : ℝ) : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
      · change ‖((1 - t : ℝ) : ℂ) * z‖ < 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hz1 : ‖z‖ ≤ 1 := by
          have := hΓ_clD hzΓ; rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this
        nlinarith
      · have hre_z : (z * star n_L).re = c_L := sub_eq_zero.1 (hΓ_zero z hzΓ)
        change (((1 - t : ℝ) : ℂ) * z * star n_L).re - c_L < 0
        rw [mul_assoc, Complex.re_ofReal_mul, hre_z]; nlinarith
      · rw [dist_eq_norm, show z - ((1 - t : ℝ) : ℂ) * z = (t : ℂ) * z by ring, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hz1 : ‖z‖ ≤ 1 := by
          have := hΓ_clD hzΓ; rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this
        nlinarith [min_le_left η 1]
    have hnear_z : ‖radialInv W u z - z‖ ≤ (4 / κ_all) * (u : ℝ) := by
      -- By continuity of `radialInv W u` on `closure D` and `hinv_Dneg_near` on `D_neg`:
      have hseq : ∀ n : ℕ, ∃ y ∈ D_neg, dist y z < 1 / ((n : ℝ) + 1) := fun n =>
        Metric.mem_closure_iff.1 hzcl (1 / ((n : ℝ) + 1)) (by positivity)
      choose ys hys_mem hys_lt using hseq
      have hys_lim : Tendsto ys atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        exact ⟨N, fun n hn => (hys_lt n).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩
      have hlim := ((hgen_u.1 z (hΓ_clD hzΓ)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hys_lim
          (Eventually.of_forall fun n => subset_closure (hys_mem n).1))).sub hys_lim |>.norm
      exact le_of_tendsto hlim (Eventually.of_forall fun n => hinv_Dneg_near (ys n) ⟨subset_closure (hys_mem n), (hys_mem n).1⟩)
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖radialInv W u z - cis (r.w τ)‖ ≤ ‖radialInv W u z - z‖ + ‖z - p_s‖ + ‖cis (W 0) - p_s‖ := by
      have hW0 : W 0 = r.w τ := by simp [W, PlaneRay.inward]
      rw [hW0]
      have h1 := norm_add_le (radialInv W u z - z) (z - p_s)
      have h2 := norm_add_le (radialInv W u z - p_s) (p_s - cis (r.w τ))
      rw [sub_add_sub_cancel] at h1 h2
      rw [norm_sub_rev p_s (cis (r.w τ))] at h2; linarith
    have h4u : (4 / κ_all) * (u : ℝ) < ε / 16 := by
      have h1 : (u : ℝ) < κ_all * ε / 64 := hu_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 4 / κ_all by positivity)
      have h3 : (4 / κ_all) * (κ_all * ε / 64) = ε / 16 := by field_simp [hκ_all.ne']; ring
      linarith
    have hW0_ps : ‖cis (W 0) - p_s‖ ≤ ε / 16 := (hW_osc 0 bot_le).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [htri, hnear_z, hΓ_ball z hzΓ, h4u, hW0_ps]
  -- Check `D \ closedBall (cis (r.w τ)) ε ⊆ O_neg` by path-connectedness (rotational arc to `-‖w‖*cis(r.w τ)`, then segment to `0`)!
  have hfar_in_Oneg : D \ Metric.closedBall (cis (r.w τ)) ε ⊆ O_neg := by
    have hpc : IsPreconnected (D \ Metric.closedBall (cis (r.w τ)) ε) := by
      -- Path-connected to `0`!
      set pτ := cis (r.w τ)
      have h0_mem : (0 : ℂ) ∈ D \ Metric.closedBall pτ ε :=
        ⟨Metric.mem_ball_self one_pos, by rw [Metric.mem_closedBall, dist_zero_left, Lib.norm_cis]; linarith [hε1]⟩
      refine IsPathConnected.isPreconnected ⟨0, h0_mem, fun w hw => ?_⟩
      -- If `w = 0`, trivial! Otherwise write `w = ‖w‖ * pτ * cis α` with `α ∈ (-π, π]` and move `α` away from `0` to `π`, then scale to `0`!
      by_cases hw0 : w = 0
      · subst hw0; exact JoinedIn.refl h0_mem
      · set r_w := ‖w‖
        have hr_w_pos : 0 < r_w := norm_pos_iff.2 hw0
        have hr_w_lt : r_w < 1 := mem_ball_zero_iff.1 hw.1
        set q := w / ((r_w : ℂ) * pτ)
        have hq_norm : ‖q‖ = 1 := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_w_pos, Lib.norm_cis, mul_one,
            div_self hr_w_pos.ne']
        set α := q.arg
        have hq_cis : q = cis α := by simpa [cis, hq_norm] using (Complex.norm_mul_exp_arg_mul_I q).symm
        set α_end : ℝ := if 0 ≤ α then π else -π
        let γ₁ : unitInterval → ℂ := fun t => (r_w : ℂ) * pτ * cis ((1 - (t : ℝ)) * α + (t : ℝ) * α_end)
        have hγ₁_mem : ∀ t : unitInterval, γ₁ t ∈ D \ Metric.closedBall pτ ε := fun t => by
          set θt := (1 - (t : ℝ)) * α + (t : ℝ) * α_end
          refine ⟨?_, ?_⟩
          · change ‖γ₁ t‖ < 1
            rw [show ‖γ₁ t‖ = r_w by
              simp only [γ₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_w_pos, Lib.norm_cis, mul_one]]
            exact hr_w_lt
          · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
            have hw_gt : ε < ‖w - pτ‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
            have hcos_le : Real.cos θt ≤ Real.cos α := by
              rw [← Real.cos_abs θt, ← Real.cos_abs α]
              have habs_le : |α| ≤ |θt| := by
                dsimp [θt, α_end]; split_ifs with h
                · rw [abs_of_nonneg h, abs_of_nonneg (by nlinarith [t.2.1, t.2.2, Real.pi_pos])]
                  nlinarith [t.2.1, Complex.arg_le_pi q]
                · push_neg at h
                  rw [abs_of_neg h, abs_of_nonpos (by nlinarith [t.2.1, t.2.2, Real.pi_pos])]
                  nlinarith [t.2.1, Complex.neg_pi_lt_arg q]
              have hθ_le : |θt| ≤ π := by
                dsimp [θt, α_end]; split_ifs with h
                · rw [abs_of_nonneg (by nlinarith [t.2.1, t.2.2, Real.pi_pos])]
                  nlinarith [t.2.1, t.2.2, Complex.arg_le_pi q]
                · push_neg at h
                  rw [abs_of_nonpos (by nlinarith [t.2.1, t.2.2, Real.pi_pos])]
                  nlinarith [t.2.1, t.2.2, Complex.neg_pi_lt_arg q]
              exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, (abs_le.2 ⟨(Complex.neg_pi_lt_arg q).le, Complex.arg_le_pi q⟩)⟩
                ⟨abs_nonneg _, hθ_le⟩ habs_le
            have hsq_eq : ∀ φ : ℝ, ‖(r_w : ℂ) * pτ * cis φ - pτ‖ ^ 2 = r_w ^ 2 + 1 - 2 * r_w * Real.cos φ := fun φ => by
              have hfact : (r_w : ℂ) * pτ * cis φ - pτ = pτ * ((r_w : ℂ) * cis φ - 1) := by ring
              rw [hfact, norm_mul, Lib.norm_cis, one_mul, Complex.sq_norm, Complex.normSq_apply]
              simp [cis, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
              nlinarith [Real.cos_sq_add_sin_sq φ]
            have hw_eq : w = (r_w : ℂ) * pτ * cis α := by
              rw [← hq_cis]; simp [q, mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr_w_pos.ne') (Complex.exp_ne_zero _))]
            have hle_sq : ‖w - pτ‖ ^ 2 ≤ ‖γ₁ t - pτ‖ ^ 2 := by
              rw [hw_eq, hsq_eq α]; change _ ≤ ‖(r_w : ℂ) * pτ * cis θt - pτ‖ ^ 2; rw [hsq_eq θt]; nlinarith
            nlinarith [norm_nonneg (γ₁ t - pτ), norm_nonneg (w - pτ), hε.1]
        have hγ₁_0 : γ₁ 0 = w := by
          simp [γ₁, ← hq_cis, q, mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr_w_pos.ne') (Complex.exp_ne_zero _))]
        have hγ₁_1 : γ₁ 1 = -(r_w : ℂ) * pτ := by
          have hcis_end : cis α_end = -1 := by
            dsimp [α_end]; split_ifs
            · exact Complex.exp_pi_mul_I
            · simp [cis, Complex.exp_neg, Complex.exp_pi_mul_I]
          simp [γ₁, hcis_end]
        have hjoin1 : JoinedIn (D \ Metric.closedBall pτ ε) w (-(r_w : ℂ) * pτ) :=
          ⟨⟨⟨γ₁, (continuous_const.mul (N21_2.continuous_cis.comp
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))))⟩, hγ₁_0, hγ₁_1⟩, hγ₁_mem⟩
        let γ₂ : unitInterval → ℂ := fun t => -(((1 - (t : ℝ)) * r_w : ℝ) : ℂ) * pτ
        have hγ₂_mem : ∀ t : unitInterval, γ₂ t ∈ D \ Metric.closedBall pτ ε := fun t => by
          refine ⟨?_, ?_⟩
          · change ‖γ₂ t‖ < 1
            rw [show ‖γ₂ t‖ = (1 - (t : ℝ)) * r_w by
              simp [γ₂, abs_of_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hr_w_pos.le), Lib.norm_cis]]
            nlinarith [t.2.1, hr_w_lt]
          · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
            have h1 : γ₂ t - pτ = -(((1 + (1 - (t : ℝ)) * r_w : ℝ) : ℂ) * pτ) := by simp [γ₂]; ring
            rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by nlinarith [t.2.2, hr_w_pos]), Lib.norm_cis, mul_one]
            nlinarith [t.2.2, hr_w_pos, hε1]
        have hjoin2 : JoinedIn (D \ Metric.closedBall pτ ε) (-(r_w : ℂ) * pτ) 0 :=
          ⟨⟨⟨γ₂, ((continuous_const.sub continuous_subtype_val).mul continuous_const |> Complex.continuous_ofReal.comp).neg.mul continuous_const⟩,
            by simp [γ₂], by simp [γ₂]⟩, hγ₂_mem⟩
        exact (hjoin1.trans hjoin2).symm
    have h0_Oneg : (0 : ℂ) ∈ O_neg := ⟨0, ⟨Metric.mem_ball_self one_pos, hf_0_neg⟩, RadGen.radialInv_zero (RadSew.contW hW_cont u)⟩
    have hsub_union : D \ Metric.closedBall (cis (r.w τ)) ε ⊆ O_neg ∪ (D \ (closure O_neg ∪ Γ_τ)) := fun w hw => by
      by_cases hwcl : w ∈ closure O_neg
      · have hnotΓ : w ∉ Γ_τ := fun h => hw.2 (Metric.ball_subset_closedBall (hΓτ_ball h))
        exact Or.inl ((hcl_Oneg ⟨hwcl, hw.1⟩).resolve_right hnotΓ)
      · have hnotΓ : w ∉ Γ_τ := fun h => hw.2 (Metric.ball_subset_closedBall (hΓτ_ball h))
        exact Or.inr ⟨hw.1, fun h => h.elim hwcl hnotΓ⟩
    have hopen_R : IsOpen (D \ (closure O_neg ∪ Γ_τ)) :=
      Metric.isOpen_ball.sdiff (isClosed_closure.union ((isCompact_segment ζ₁ ζ₂).image_of_continuousOn
        (hgen_u.1.mono hΓ_clD)).isClosed)
    have hdisj : Disjoint O_neg (D \ (closure O_neg ∪ Γ_τ)) :=
      Set.disjoint_left.2 fun _ h1 h2 => h2.2 (Or.inl (subset_closure h1))
    have h0_in_S : (0 : ℂ) ∈ D \ Metric.closedBall (cis (r.w τ)) ε :=
      ⟨Metric.mem_ball_self one_pos, by rw [Metric.mem_closedBall, dist_zero_left, Lib.norm_cis]; linarith [hε1]⟩
    exact hpc.subset_left_of_subset_union hO_neg_open hopen_R hdisj hsub_union ⟨0, h0_in_S, h0_Oneg⟩
  -- Step E: Show `V_τ := localCoord (r.j τ) '' ((· - z₀) '' U_slit) ⊆ D \ (O_neg ∪ Γ_τ) ⊆ closedBall (cis (r.w τ)) ε`!
  set U_slit := connectedComponentIn (B_big \ ((fun w => w + z₀) '' r.trace τ)) apt
  have hU_sub_dom : ∀ w ∈ U_slit, pt (w - z₀) ∈ r.domain τ := fun w hw => by
    have hU_conn : IsPreconnected ((fun y => pt (y - z₀)) '' U_slit) :=
      (isPreconnected_connectedComponentIn (x := apt)).image _
        (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const)).continuousOn
    -- Clean 4-line proof of `pt (r.η s) ∈ r.domain τ`:
    have hs_not_tr : r.η s ∉ r.trace τ := by
      have := (connectedComponentIn_subset _ _ hs_comp).2
      exact fun h => this ⟨r.η s, h, rfl⟩
    have htip_u_D : (r.inward τ).tip u ∈ D := by
      by_contra hnotD
      have hcl : (r.inward τ).tip u ∈ closure D := RadSew.radialInv_mem_closure
      have hfr : pt ((r.inward τ).tip u) ∈ frontier disc := by
        refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hcl, rfl⟩, ?_⟩
        rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
      have hinv_fr := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.mapsTo_frontier hfr
      have hs_eq := hstep_τs.2.1; rw [hu_coe, add_sub_cancel] at hs_eq
      rw [hs_eq] at hinv_fr
      have hfr_sub : frontier (r.domain τ) ⊆ pt '' r.trace τ := by
        intro p hp; by_contra hnot
        have hcomp_open : IsOpen (r.domain τ) :=
          ((isCompact_trace_of_geometricTo hgeo (hτ.2.le.trans hsT.le)).image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn
        have hmem_c : p ∈ r.domain τ :=
          isClosed_connectedComponentIn_inter_compl ⟨hp.1, hnot⟩
        exact hp.2 (hcomp_open.interior_eq ▸ hmem_c)
      obtain ⟨y, hy, hyeq⟩ := hfr_sub hinv_fr
      exact hs_not_tr (OnePoint.coe_injective hyeq ▸ hy)
    have hs_dom : pt (r.η s) ∈ r.domain τ := by
      have hs_eq := hstep_τs.2.1; rw [hu_coe, add_sub_cancel] at hs_eq
      rw [← hs_eq]
      exact (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.2.2.1 (by simpa [disc] using htip_u_D)
    have hU_sub_compl : (fun y => pt (y - z₀)) '' U_slit ⊆ (pt '' r.trace τ)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, hqeq⟩
      exact (connectedComponentIn_subset _ _ hy).2 ⟨q, hq, by rw [← OnePoint.coe_injective hqeq]; ring⟩
    exact (hU_conn.subset_connectedComponentIn ⟨r.η s + z₀, hs_comp, by simp⟩ hU_sub_compl) ⟨w, hw, rfl⟩
  -- Cleanly assemble parts (1) and (2):
  refine ⟨?_, ?_⟩
  · -- Part 1: `V_τ ⊆ O⁺_full ⊆ closedBall (cis (r.w τ)) ε`!
    set V_τ : Set ℂ := (fun w => localCoord (r.j τ) (w - z₀)) '' U_slit
    have hV_sub_D : V_τ ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩
      have hdom := hU_sub_dom w hw
      have hj_mem : r.j τ (pt (w - z₀)) ∈ disc :=
        ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn).mapsTo hdom
      obtain ⟨v, hvD, hveq⟩ := hj_mem
      simpa [localCoord, value, hveq] using hvD
    have hV_miss_Γτ : Disjoint V_τ Γ_τ := by
      refine Set.disjoint_left.2 fun v hvV hvΓ => ?_
      obtain ⟨w, hwU, rfl⟩ := hvV
      obtain ⟨z, hzΓ, hz_eq⟩ := hvΓ
      have hw_ball : w - z₀ ∈ Metric.ball (r.η s) ρ := by
        have h1 := hB_sub (connectedComponentIn_subset _ _ hwU).1
        simpa [Metric.mem_ball, dist_eq_norm, show w - z₀ - r.η s = w - (r.η s + z₀) by ring] using h1
      have hinv_eq : r.inv τ (pt (localCoord (r.j τ) (w - z₀))) = pt (w - z₀) := by
        have hdom := hU_sub_dom w hwU
        have hj_mem := ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn).mapsTo hdom
        obtain ⟨q, hqD, hqeq⟩ := hj_mem
        rw [show pt (localCoord (r.j τ) (w - z₀)) = r.j τ (pt (w - z₀)) by simp [localCoord, value, hqeq]]
        exact (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inv_inverseOn hdom
      rw [← hz_eq, ← hstep_τs.2.2 z (hΓ_clD hzΓ)] at hinv_eq
      exact hρ_sub hw_ball ⟨pt z, ⟨z, hzΓ, rfl⟩, hinv_eq⟩
    have hV_conn : IsPreconnected V_τ := by
      refine (isPreconnected_connectedComponentIn (x := apt)).image _ ?_
      -- `w ↦ localCoord (r.j τ) (w - z₀)` is continuous on `U_slit` (since `r.j τ` is continuous on `r.domain τ`)!
      intro w hw
      have hj_c : ContinuousAt (r.j τ) (pt (w - z₀)) :=
        ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.continuousOn_inverseOn).continuousAt
          (isOpen_unboundedComp.mem_nhds (hU_sub_dom w hw))
      have hj_mem := ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn).mapsTo (hU_sub_dom w hw)
      obtain ⟨q, _, hqeq⟩ := hj_mem
      have h1 := hj_c.comp (OnePoint.continuous_coe.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)
      have h2 := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (x := q)
      rw [← h2]
      refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨qy, _, hqyeq⟩ := ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn).mapsTo (hU_sub_dom y hy)
      simp [localCoord, value, hqyeq]
    -- Find a point `v₀ ∈ V_τ` with `‖v₀ - cis (r.w τ)‖ < κ_all / 4` (so `v₀ ∉ closure O_neg ∪ Γ_τ`!):
    have hV_meets_R : (V_τ ∩ (D \ (closure O_neg ∪ Γ_τ))).Nonempty := by
      have htail_conn : IsPreconnected ((fun v => r.η v + z₀) '' Ioc τ s) :=
        isPreconnected_Ioc.image _ (hcontη.add continuous_const).continuousOn
      have htail_sub : (fun v => r.η v + z₀) '' Ioc τ s ⊆ B_big \ ((fun y => y + z₀) '' r.trace τ) := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨htail_B ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩, ?_⟩
        rintro ⟨y, hy, hyeq⟩
        exact htail_fresh v hv (add_right_cancel hyeq ▸ hy)
      have htail_U : (fun v => r.η v + z₀) '' Ioc τ s ⊆ U_slit := by
        have hcc_eq : U_slit = connectedComponentIn (B_big \ ((fun y => y + z₀) '' r.trace τ)) (r.η s + z₀) :=
          (connectedComponentIn_eq hs_comp).symm
        rw [hcc_eq]
        exact htail_conn.subset_connectedComponentIn ⟨s, ⟨hτ.2, le_rfl⟩, rfl⟩ htail_sub
      -- Continuity of `(r.inward τ).tip` at `0` (`tip 0 = cis (r.w τ)`):
      have htip_cont := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.2.1
      have htip_0 : (r.inward τ).tip 0 = cis (r.w τ) := by
        have hW0 : (r.inward τ).W 0 = r.w τ := by simp [PlaneRay.inward]
        rw [← hW0]; exact radialTip_zero hW_cont
      have hmem0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | τ + (t : ℝ) ≤ T} := by simpa using hτ.2.le.trans hsT.le
      obtain ⟨δ_t, hδ_t, hδ_t_spec⟩ := Metric.mem_nhdsWithin_iff.1
        ((htip_cont 0 hmem0) (Metric.ball_mem_nhds (cis (r.w τ)) (show 0 < κ_all / 4 by positivity) |> (htip_0 ▸ ·)))
      set t' : ℝ≥0 := (min (δ_t / 2) ((s - τ) / 2)).toNNReal
      have ht'_pos : 0 < (t' : ℝ) := by
        rw [Real.coe_toNNReal _ (le_min (by positivity) (by linarith [hτ.2]))]
        exact lt_min (half_pos hδ_t) (half_pos (sub_pos.2 hτ.2))
      have ht'_le_u : t' ≤ u := by
        rw [← NNReal.coe_le_coe, hu_coe, Real.coe_toNNReal _ (le_min (by positivity) (by linarith [hτ.2]))]
        exact (min_le_right _ _).trans (by linarith [hτ.2])
      have hτt'_mem : r.η (τ + (t' : ℝ)) + z₀ ∈ U_slit :=
        htail_U ⟨τ + (t' : ℝ), ⟨by linarith, by
          have : (t' : ℝ) ≤ s - τ := hu_coe ▸ NNReal.coe_le_coe.2 ht'_le_u; linarith⟩, rfl⟩
      have hstep_t' := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.2.2 t' (by
        have : (t' : ℝ) ≤ s - τ := hu_coe ▸ NNReal.coe_le_coe.2 ht'_le_u; linarith)
      have hv0_eq : localCoord (r.j τ) ((r.η (τ + (t' : ℝ)) + z₀) - z₀) = (r.inward τ).tip t' := by
        rw [add_sub_cancel_right]
        have hdom := hU_sub_dom _ hτt'_mem; rw [add_sub_cancel_right] at hdom
        have hj_mem := ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn).mapsTo hdom
        obtain ⟨q, hqD, hqeq⟩ := hj_mem
        have hinv_q : r.inv τ (pt q) = r.inv τ (pt ((r.inward τ).tip t')) := by
          rw [hstep_t'.2.1, ← hqeq]; exact (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.inv_inverseOn hdom
        -- Since `r.η (τ + t') ∉ r.trace τ`, `(r.inward τ).tip t' ∈ D` (same 3 lines as `htip_u_D`), so `q = tip t'` by injectivity!
        have htip_t'_D : (r.inward τ).tip t' ∈ D := by
          by_contra hnotD
          have hfr : pt ((r.inward τ).tip t') ∈ frontier disc := by
            refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
            rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
          have hinv_fr := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.mapsTo_frontier hfr
          rw [hstep_t'.2.1] at hinv_fr
          exact hinv_fr.2 (isOpen_unboundedComp.interior_eq ▸ hdom)
        have hq_eq : q = (r.inward τ).tip t' := OnePoint.coe_injective
          ((hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.1.1.1.2.1 (by simpa [disc] using hqD)
            (by simpa [disc] using htip_t'_D) hinv_q)
        simp [localCoord, value, hqeq, hq_eq]
      have hv0_near : ‖(r.inward τ).tip t' - cis (r.w τ)‖ < κ_all / 4 := by
        have h1 : dist t' 0 < δ_t := by
          change |(t' : ℝ) - 0| < δ_t
          rw [sub_zero, abs_of_pos ht'_pos, Real.coe_toNNReal _ (le_min (by positivity) (by linarith [hτ.2]))]
          exact (min_le_left _ _).trans_lt (by linarith)
        have h2 : t' ∈ {t : ℝ≥0 | τ + (t : ℝ) ≤ T} := by
          have : (t' : ℝ) ≤ s - τ := hu_coe ▸ NNReal.coe_le_coe.2 ht'_le_u; change τ + (t' : ℝ) ≤ T; linarith
        simpa [Metric.mem_ball, dist_eq_norm, htip_0] using hδ_t_spec ⟨h1, h2⟩
      have hv0_V : (r.inward τ).tip t' ∈ V_τ := ⟨_, hτt'_mem, hv0_eq⟩
      refine ⟨(r.inward τ).tip t', hv0_V, hV_sub_D hv0_V, ?_⟩
      rintro (hcl_O | hΓ_mem)
      · -- Every point `w ∈ closure O_neg` satisfies `‖w - cis (r.w τ)‖ ≥ κ_all / 2`!
        have hfar_O : ∀ w ∈ O_neg, κ_all / 2 ≤ ‖w - cis (r.w τ)‖ := by
          rintro _ ⟨z, hz, rfl⟩
          have h1 := hDneg_sep z (subset_closure hz) 0 bot_le
          have hW0 : W 0 = r.w τ := by simp [W, PlaneRay.inward]
          rw [hW0] at h1
          have h2 := hinv_Dneg_near z ⟨subset_closure hz, hz.1⟩
          have h4u : (4 / κ_all) * (u : ℝ) < κ_all / 8 := by
            have h1' : (u : ℝ) < κ_all ^ 2 / 32 := hu_lt.trans_le (min_le_left _ _)
            have h2' := mul_lt_mul_of_pos_left h1' (show 0 < 4 / κ_all by positivity)
            have h3' : (4 / κ_all) * (κ_all ^ 2 / 32) = κ_all / 8 := by field_simp [hκ_all.ne']; ring
            linarith
          have htri : ‖cis (r.w τ) - z‖ ≤ ‖radialInv W u z - cis (r.w τ)‖ + ‖radialInv W u z - z‖ := by
            rw [norm_sub_rev (radialInv W u z) (cis (r.w τ))]
            simpa [sub_add_sub_cancel] using norm_add_le (cis (r.w τ) - radialInv W u z) (radialInv W u z - z)
          linarith
        have hcl_far : κ_all / 2 ≤ ‖(r.inward τ).tip t' - cis (r.w τ)‖ :=
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).closure_subset_iff.2 hfar_O hcl_O
        linarith
      · exact Set.disjoint_left.1 hV_miss_Γτ hv0_V hΓ_mem
    have hopen_R : IsOpen (D \ (closure O_neg ∪ Γ_τ)) :=
      Metric.isOpen_ball.sdiff (isClosed_closure.union ((isCompact_segment ζ₁ ζ₂).image_of_continuousOn
        (hgen_u.1.mono hΓ_clD)).isClosed)
    have hdisj : Disjoint (D \ (closure O_neg ∪ Γ_τ)) O_neg :=
      Set.disjoint_left.2 fun _ h1 h2 => h1.2 (Or.inl (subset_closure h2))
    have hV_sub_u : V_τ ⊆ (D \ (closure O_neg ∪ Γ_τ)) ∪ O_neg := fun v hv => by
      have hvD := hV_sub_D hv
      have hnotΓ : v ∉ Γ_τ := Set.disjoint_left.1 hV_miss_Γτ hv
      by_cases hvcl : v ∈ closure O_neg
      · exact Or.inr ((hcl_Oneg ⟨hvcl, hvD⟩).resolve_right hnotΓ)
      · exact Or.inl ⟨hvD, fun h => h.elim hvcl hnotΓ⟩
    have hV_sub_R : V_τ ⊆ D \ (closure O_neg ∪ Γ_τ) :=
      hV_conn.subset_left_of_subset_union hopen_R hO_neg_open hdisj hV_sub_u hV_meets_R
    intro w hw
    have hv_R : localCoord (r.j τ) (w - z₀) ∈ D \ (closure O_neg ∪ Γ_τ) := hV_sub_R ⟨w, hw, rfl⟩
    by_contra hgt; push_neg at hgt
    have hv_far : localCoord (r.j τ) (w - z₀) ∈ D \ Metric.closedBall (cis (r.w τ)) ε :=
      ⟨hv_R.1, by simpa [Metric.mem_closedBall, dist_eq_norm] using hgt⟩
    exact hv_R.2 (Or.inl (subset_closure (hfar_in_Oneg hv_far)))
  · -- Part 2: `‖(r.inward τ).tip (T - τ).toNNReal - cis (r.w τ)‖ ≥ c_exit / 2`!
    set ΔT : ℝ≥0 := (T - τ).toNNReal
    set ΔTs : ℝ≥0 := (T - s).toNNReal
    have hΔ_add : u + ΔTs = ΔT := by
      ext; simp [u, ΔTs, ΔT, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2.le),
        Real.coe_toNNReal _ (sub_nonneg.2 hsT.le), Real.coe_toNNReal _ (sub_nonneg.2 (hτ.2.le.trans hsT.le))]
    have hstep_τT := (hgeo.2.2.2 τ (hτ.2.le.trans hsT.le)).2.2.2 ΔT (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hτ.2.le.trans hsT.le))]; linarith)
    have hstep_sT := (hgeo.2.2.2 s hsT.le).2.2.2 ΔTs (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hsT.le)]; linarith)
    -- `r.inward τ` shifted by `u` is `r.inward s` (up to `2πℤ` turn of `W`!), so `(r.inward τ).tip ΔT = radialInv W u v_T`!
    have htip_eq : (r.inward τ).tip ΔT = radialInv W u v_T := by
      -- Both map under `r.inv τ` to `pt (r.η T)` — even better, `RadSew.radialTip_add` + `N21_2.radialTip_add_turn`!
      have hshift_W : ∀ t : ℝ≥0, RadSew.shiftW W u t = (r.inward s).W t + (W u - r.w s) := fun t => by
        unfold RadSew.shiftW W PlaneRay.inward
        have hu' : τ + (u : ℝ) = s := by rw [hu_coe, add_sub_cancel]
        change r.w τ - (r.U (τ + ((u : ℝ) + (t : ℝ))) - r.U τ) =
          r.w s - (r.U (s + (t : ℝ)) - r.U s) + (r.w τ - (r.U (τ + (u : ℝ)) - r.U τ) - r.w s)
        rw [show τ + ((u : ℝ) + (t : ℝ)) = (τ + (u : ℝ)) + (t : ℝ) by ring, hu']; ring
      have hcis_turn : cis (W u - r.w s) = 1 := by
        have h1 : cis (W u) = cis (-r.U s) := by
          have := (hW_osc u le_rfl).2 -- actually exact algebra from `hcis_w` above!
          unfold W PlaneRay.inward PlaneRay.w fracTurn
          have hu' : τ + (u : ℝ) = s := by rw [hu_coe, add_sub_cancel]
          rw [hu']
          have harg_cis : cis (-(cis (r.U τ)).arg) = cis (-r.U τ) := by
            rw [show cis (-(cis (r.U τ)).arg) = (cis (cis (r.U τ)).arg)⁻¹ by simp [cis, Complex.exp_neg],
              show cis (-r.U τ) = (cis (r.U τ))⁻¹ by simp [cis, Complex.exp_neg]]
            congr 1; simpa [cis, Lib.norm_cis] using Complex.norm_mul_exp_arg_mul_I (cis (r.U τ))
          rw [show -(cis (r.U τ)).arg - (r.U s - r.U τ) = -(cis (r.U τ)).arg + (-r.U s + r.U τ) by ring,
            N21_2.cis_add, harg_cis, ← N21_2.cis_add]; congr 1; ring
        have h2 : cis (r.w s) = cis (-r.U s) := by
          unfold PlaneRay.w fracTurn
          rw [show cis (-(cis (r.U s)).arg) = (cis (cis (r.U s)).arg)⁻¹ by simp [cis, Complex.exp_neg],
            show cis (-r.U s) = (cis (r.U s))⁻¹ by simp [cis, Complex.exp_neg]]
          congr 1; simpa [cis, Lib.norm_cis] using Complex.norm_mul_exp_arg_mul_I (cis (r.U s))
        rw [show W u - r.w s = W u + (-r.w s) by ring, N21_2.cis_add, h1,
          show cis (-r.w s) = (cis (r.w s))⁻¹ by simp [cis, Complex.exp_neg], h2, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      have hshift_tip : radialTip (RadSew.shiftW W u) ΔTs = v_T := by
        have heq_f : (fun t : ℝ≥0 => (W u - r.w s) + (r.inward s).W t) = RadSew.shiftW W u :=
          funext fun t => by rw [hshift_W t, add_comm]
        rw [← heq_f, N20_1.radialTip_rotate, hcis_turn, one_mul]
      rw [← hΔ_add, ← hshift_tip]
      have hgen_sh : diskGenerated (RadSew.shiftW W u) ΔTs := by
        have heq_f : (fun t : ℝ≥0 => (W u - r.w s) + (r.inward s).W t) = RadSew.shiftW W u :=
          funext fun t => by rw [hshift_W t, add_comm]
        rw [← heq_f]
        have hcis_eq : ∀ t, cis ((W u - r.w s) + (r.inward s).W t) = cis ((r.inward s).W t) := fun t => by
          rw [N21_2.cis_add, hcis_turn, one_mul]
        -- Since `cis ((W u - r.w s) + W' t) = cis (W' t)`, `DiskSol` / `radialDomain` / `radialInv` / `radialTip` are IDENTICAL!
        have hsol_eq : ∀ t z y, DiskSol (fun q => (W u - r.w s) + (r.inward s).W q) t z y ↔ DiskSol (r.inward s).W t z y :=
          fun t z y => by unfold DiskSol; simp only [hcis_eq]
        have hdom_eq : ∀ t, radialDomain (fun q => (W u - r.w s) + (r.inward s).W q) t = radialDomain (r.inward s).W t :=
          fun t => by ext z; unfold radialDomain; simp only [hsol_eq]
        have hmap_eq : ∀ t z, radialMap (fun q => (W u - r.w s) + (r.inward s).W q) t z = radialMap (r.inward s).W t z :=
          fun t z => by unfold radialMap; simp only [hsol_eq]
        have hinv_eq : ∀ t z, radialInv (fun q => (W u - r.w s) + (r.inward s).W q) t z = radialInv (r.inward s).W t z :=
          fun t z => by unfold radialInv; simp only [hdom_eq, hmap_eq]
        have htip_eq' : ∀ t, radialTip (fun q => (W u - r.w s) + (r.inward s).W q) t = radialTip (r.inward s).W t :=
          fun t => by unfold radialTip; simp only [hinv_eq, hcis_eq]
        simpa [diskGenerated, hinv_eq, htip_eq', hdom_eq] using hstep_sT.1
      -- `radialTip W (u + ΔTs) = radialInv W u (radialTip (shiftW W u) ΔTs)` by `RadSew.radialInv_add_closure`!
      unfold radialTip
      rw [RadSew.radialInv_add_closure hW_cont hgen_u.1 hgen_sh.1 (RadSew.mem_closure_D_cis _)]
      rfl
    rw [htip_eq]
    have hvT_cl : v_T ∈ closure D := RadSew.radialInv_mem_closure
    have hvT_sep : ∀ t : ℝ≥0, t ≤ u → κ_all ≤ ‖cis (W t) - v_T‖ := fun t ht => by
      have h1 : c_exit ≤ ‖cis (W t) - v_T‖ + ‖cis (W t) - p_s‖ := by
        dsimp [c_exit]; rw [norm_sub_rev v_T p_s]
        simpa [sub_add_sub_cancel] using norm_add_le (p_s - cis (W t)) (cis (W t) - v_T)
      have h2 : ‖cis (W t) - p_s‖ ≤ c_exit / 16 := (hW_osc t ht).2.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 : κ_all ≤ c_exit / 2 := min_le_right _ _
      linarith
    have hmove_vT : ‖radialInv W u v_T - v_T‖ ≤ c_exit / 4 := by
      have hnorm_le : ‖v_T‖ ≤ 1 := by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hvT_cl
      rcases hnorm_le.eq_or_lt with h1 | hlt
      · -- Boundary case `v_T ∈ ∂D`: use `inv_circle_backward_near`!
        have hnorm : ‖cis (-W u) * v_T‖ = 1 := by rw [norm_mul, Lib.norm_cis, one_mul, h1]
        set a0 := (cis (-W u) * v_T).arg
        set a_pos := if 0 ≤ a0 then a0 else a0 + 2 * π
        have ha_I : a_pos ∈ Icc 0 (2 * π) := by
          dsimp [a_pos]; split_ifs with h
          · exact ⟨h, by linarith [Complex.arg_le_pi (cis (-W u) * v_T), Real.pi_pos]⟩
          · exact ⟨by linarith [Complex.neg_pi_lt_arg (cis (-W u) * v_T), Real.pi_pos], by linarith [lt_of_not_ge h]⟩
        have hv_eq : v_T = cis (W u + a_pos) := by
          have h1' : cis (-W u) * v_T = cis a_pos := by
            have hbase : cis (-W u) * v_T = cis a0 := by
              simpa [cis, hnorm] using (Complex.norm_mul_exp_arg_mul_I (cis (-W u) * v_T)).symm
            dsimp [a_pos]; split_ifs with h
            · exact hbase
            · rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa [cis] using Complex.exp_two_pi_mul_I, mul_one]; exact hbase
          rw [N21_2.cis_add, ← h1', ← mul_assoc, ← N21_2.cis_add, add_neg_cancel, show cis 0 = 1 by simp [cis], one_mul]
        have hsep_z : κ_all ≤ ‖cis (W u) - cis (W u + a_pos)‖ := hv_eq ▸ hvT_sep u le_rfl
        have ha_in : a_pos ∈ Icc α_arc (2 * π - α_arc) := by
          refine ⟨?_, ?_⟩
          · have h2 := Lib.norm_cis_sub_le (W u) (W u + a_pos)
            rw [show W u - (W u + a_pos) = -a_pos by ring, abs_neg, abs_of_nonneg ha_I.1] at h2
            exact (min_le_left _ _).trans (by linarith)
          · have h2 : cis (W u + a_pos) = cis (W u - (2 * π - a_pos)) := by
              rw [show W u + a_pos = (W u - (2 * π - a_pos)) + 2 * π by ring, N21_2.cis_add,
                show cis (2 * π) = 1 by simpa [cis] using Complex.exp_two_pi_mul_I, mul_one]
            rw [h2] at hsep_z
            have h3 := Lib.norm_cis_sub_le (W u) (W u - (2 * π - a_pos))
            rw [show W u - (W u - (2 * π - a_pos)) = 2 * π - a_pos by ring, abs_of_nonneg (sub_nonneg.2 ha_I.2)] at h3
            have : α_arc ≤ κ_all / 4 := min_le_left _ _
            linarith
        rw [hv_eq]
        have hbn := (inv_circle_backward_near hW_cont hα_arc hα_arc_π (fun t ht => (hW_osc t ht).1) hM_dr (by
          have h1' : (u : ℝ) < α_arc / (4 * (M_dr + 1)) := hu_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have h2' : δ_osc ≤ α_arc / 4 := min_le_left _ _
          have h3' : M_dr * (u : ℝ) ≤ (M_dr + 1) * (α_arc / (4 * (M_dr + 1))) := by nlinarith
          have h4' : (M_dr + 1) * (α_arc / (4 * (M_dr + 1))) = α_arc / 4 := by field_simp [show M_dr + 1 ≠ 0 by linarith]
          linarith) (by simpa [add_sub_cancel_left] using ha_in)).2
        have h1' : (u : ℝ) < c_exit / (16 * (M_dr + 1)) := hu_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2' : δ_osc ≤ c_exit / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have h3' : M_dr * (u : ℝ) ≤ (M_dr + 1) * (c_exit / (16 * (M_dr + 1))) := by nlinarith
        have h4' : (M_dr + 1) * (c_exit / (16 * (M_dr + 1))) = c_exit / 16 := by field_simp [show M_dr + 1 ≠ 0 by linarith]
        linarith
      · -- Interior case `v_T ∈ D`: use `radialInv_near_of_sep`!
        have hbn := radialInv_near_of_sep hW_cont (mem_ball_zero_iff.2 hlt) hκ_all hvT_sep (by
          have h1' : (u : ℝ) < κ_all ^ 2 / 32 := hu_lt.trans_le (min_le_left _ _)
          have h2' := mul_lt_mul_of_pos_left h1' (show 0 < 4 / κ_all by positivity)
          have h3' : (4 / κ_all) * (κ_all ^ 2 / 32) = κ_all / 8 := by field_simp [hκ_all.ne']; ring
          linarith)
        have h1' : (u : ℝ) < κ_all ^ 2 / 32 := hu_lt.trans_le (min_le_left _ _)
        have h2' := mul_lt_mul_of_pos_left h1' (show 0 < 4 / κ_all by positivity)
        have h3' : (4 / κ_all) * (κ_all ^ 2 / 32) = κ_all / 8 := by field_simp [hκ_all.ne']; ring
        have h4' : κ_all ≤ c_exit / 2 := min_le_right _ _
        linarith
    have htri : c_exit ≤ ‖radialInv W u v_T - cis (r.w τ)‖ + ‖radialInv W u v_T - v_T‖ + ‖cis (W 0) - p_s‖ := by
      have hW0 : W 0 = r.w τ := by simp [W, PlaneRay.inward]
      rw [hW0]; dsimp [c_exit]
      have h1 := norm_add_le (v_T - radialInv W u v_T) (radialInv W u v_T - cis (r.w τ))
      have h2 := norm_add_le (v_T - cis (r.w τ)) (cis (r.w τ) - p_s)
      rw [sub_add_sub_cancel] at h1 h2; rw [norm_sub_rev v_T (radialInv W u v_T)] at h1; linarith
    have hW0_ps : ‖cis (W 0) - p_s‖ ≤ c_exit / 16 := (hW_osc 0 bot_le).2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith

/-! ### Local conformal helpers for `Opening`, `receiveCoord`, normalized Riemann charts, and `Lift` -/

private theorem opening_f_conformal_H {o : Opening} (hov : o.valid) :
    IsConformalBijection o.f H D := by
  have hz : 0 < o.z.im := by linarith [hov.2.1, hov.2.2.1]
  have h1 := N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
  have hdisk : points dWin = D := isOpen_ball.interior_eq
  have hhalf : points hWin = H := rfl
  rw [hhalf, hdisk] at h1
  have heq : EqOn (PlaneTurn.before o.a.w 0 0 o.z o.R o.x).f o.f H := fun _ _ => rfl
  exact ⟨h1.1.congr heq.symm, h1.2.congr heq⟩

private theorem opening_f_maps_H {o : Opening} (hov : o.valid) {w : ℂ} (hw : w ∈ H) : o.f w ∈ D :=
  (opening_f_conformal_H hov).2.mapsTo hw

private theorem opening_f_injOn {o : Opening} (hov : o.valid) : InjOn o.f H :=
  (opening_f_conformal_H hov).2.injOn

private theorem opening_f_norm_real {o : Opening} (hov : o.valid) (t : ℝ) : ‖o.f (t : ℂ)‖ = 1 := by
  have hz : 0 < o.z.im := by linarith [hov.2.1, hov.2.2.1]
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hden : (t : ℂ) - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [Complex.star_def] at this; linarith
  have hPnorm : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage
    rw [norm_div, norm_mul, Lib.norm_cis, norm_star, one_mul, div_self (norm_ne_zero_iff.2 hz0)]
  have hconj : ‖(t : ℂ) - o.z‖ = ‖(t : ℂ) - star o.z‖ := by
    rw [← Complex.norm_conj ((t : ℂ) - o.z), map_sub, Complex.conj_ofReal]; rfl
  unfold Opening.f
  rw [norm_div, norm_mul, hPnorm, one_mul, hconj, div_self (norm_ne_zero_iff.2 hden)]

private theorem opening_f_maps_Hbar {o : Opening} (hov : o.valid) {w : ℂ} (hw : w ∈ Hbar) :
    o.f w ∈ closure D := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hw) with him0 | himp
  · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hw_eq, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, opening_f_norm_real hov]
  · exact subset_closure (opening_f_maps_H hov himp)

private theorem opening_f_differentiableOn {o : Opening} (hov : o.valid) :
    DifferentiableOn ℂ o.f (Metric.ball (0 : ℂ) (2 * o.R)) := by
  have hz : 0 < o.z.im := by linarith [hov.2.1, hov.2.2.1]
  refine ((differentiableOn_const o.poleImage).mul (differentiableOn_id.sub (differentiableOn_const o.z))).div
    (differentiableOn_id.sub (differentiableOn_const (star o.z))) fun w hw h0 => ?_
  have h1 : w = star o.z := sub_eq_zero.1 h0
  have h2 : ‖w‖ < 2 * o.R := mem_ball_zero_iff.1 hw
  have h3 : o.z.im ≤ ‖w‖ := by rw [h1, norm_star]; exact (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
  linarith [hov.2.1, hov.2.2.1]

private theorem opening_inv_f {o : Opening} (hov : o.valid) {w : ℂ} (hw : w ∈ H) : o.inv (o.f w) = w :=
  (N28_3.opening_inv_f_inside o (by linarith [hov.2.1, hov.2.2.1]) hw).2

private theorem opening_inv_maps_D {o : Opening} (hov : o.valid) {v : ℂ} (hv : v ∈ D) : o.inv v ∈ H := by
  obtain ⟨w, hwH, hfw⟩ := (opening_f_conformal_H hov).2.surjOn hv
  rw [← hfw, opening_inv_f hov hwH]; exact hwH

private theorem opening_f_inv {o : Opening} (hov : o.valid) {v : ℂ} (hv : v ∈ D) : o.f (o.inv v) = v := by
  obtain ⟨w, hwH, hfw⟩ := (opening_f_conformal_H hov).2.surjOn hv
  rw [← hfw, opening_inv_f hov hwH]

private theorem opening_location_formula {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hz : 0 < z.im) {θ : ℝ} (hθ : θ ∈ Ioo 0 fullTurn)
    (hθ_ne : cis (w + θ) ≠ (PlaneTurn.before w v ρ z R x).poleImage) :
    let o := PlaneTurn.before w v ρ z R x
    (o.inv (cis (w + θ))).re = Complex.normSq z * Real.sin (θ / 2) / (z * cis (θ / 2)).im := by
  intro o
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hpole : o.poleImage = cis w * (star z / z) := by
    change cis w * star z / z = _; rw [mul_div_assoc]
  have hcw_ne : cis w ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  have hct_ne : cis (θ / 2) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  have h2i_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsub_ne : cis (w + θ) - o.poleImage ≠ 0 := sub_ne_zero.2 hθ_ne
  have hden_ne : z * cis θ - star z ≠ 0 := fun h0 => by
    apply hsub_ne
    rw [hpole, N21_2.cis_add]
    have : cis θ = star z / z := eq_div_of_mul_eq hz_ne (by linear_combination h0)
    rw [this]; ring
  have hinv_eq : o.inv (cis (w + θ)) = (z * star z) * (cis θ - 1) / (z * cis θ - star z) := by
    unfold Opening.inv; rw [hpole, N21_2.cis_add]
    have hnum : cis w * cis θ * star z - cis w * (star z / z) * z = cis w * (z * star z * (cis θ - 1)) / z := by
      field_simp [hz_ne]; ring
    have hden : cis w * cis θ - cis w * (star z / z) = cis w * (z * cis θ - star z) / z := by
      field_simp [hz_ne]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hz_ne, mul_div_mul_left _ _ hcw_ne]
  have hcis_half : cis θ = cis (θ / 2) * cis (θ / 2) := by
    rw [← N21_2.cis_add, add_halves]
  have hcis_neg : cis (-(θ / 2)) * cis (θ / 2) = 1 := by
    rw [← N21_2.cis_add, neg_add_cancel]; simp [cis]
  have hnum_sin : cis θ - 1 = cis (θ / 2) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    have h1 : cis (θ / 2) - cis (-(θ / 2)) = 2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      simp only [cis, Complex.exp_mul_I, Complex.ofReal_neg, neg_mul]
      rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [← h1, mul_sub, ← hcis_half, mul_comm (cis (θ / 2)) (cis (-(θ / 2))), hcis_neg]
  have hden_im : z * cis θ - star z = cis (θ / 2) * (2 * Complex.I * ((z * cis (θ / 2)).im : ℂ)) := by
    have hstar : star (z * cis (θ / 2)) = star z * cis (-(θ / 2)) := by
      rw [star_mul', mul_comm]; congr 1
      simp only [cis, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have h2 : z * cis (θ / 2) - star (z * cis (θ / 2)) = 2 * Complex.I * ((z * cis (θ / 2)).im : ℂ) := by
      simpa [Complex.star_def, mul_comm, mul_left_comm, mul_assoc] using Complex.sub_conj (z * cis (θ / 2))
    rw [← h2, hstar, mul_sub]
    calc z * cis θ - star z = z * (cis (θ / 2) * cis (θ / 2)) - star z * (cis (-(θ / 2)) * cis (θ / 2)) := by
            rw [← hcis_half, hcis_neg, mul_one]
      _ = cis (θ / 2) * (z * cis (θ / 2)) - cis (θ / 2) * (star z * cis (-(θ / 2))) := by ring
  have him_ne : (z * cis (θ / 2)).im ≠ 0 := fun h0 => by
    apply hden_ne; rw [hden_im, h0]; simp
  have hzz : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hinv_eq, hzz, hnum_sin, hden_im]
  have hval : (Complex.normSq z : ℂ) * (cis (θ / 2) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ))) /
      (cis (θ / 2) * (2 * Complex.I * ((z * cis (θ / 2)).im : ℂ))) =
      ((Complex.normSq z * Real.sin (θ / 2) / (z * cis (θ / 2)).im : ℝ) : ℂ) := by
    push_cast; field_simp [hct_ne, h2i_ne, Complex.ofReal_ne_zero.2 him_ne]
  rw [hval, Complex.ofReal_re]

private theorem opening_word_ready_of_gap {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hov : (PlaneTurn.before w v ρ z R x).valid)
    (hgap : (PlaneTurn.before w v ρ z R x).a.gap (0 : Fin 1) ∈ Ioo 0 fullTurn) :
    (PlaneTurn.before w v ρ z R x).word.ready := by
  let o := PlaneTurn.before w v ρ z R x
  have hz : 0 < z.im := by linarith [hov.2.1, hov.2.2.1]
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  obtain ⟨hpiv_ioo, hpiv_cis⟩ := N29_1.opening_pivot_spec w v ρ z R x hz
  let i₀ : o.a.Idx := (0 : Fin 1)
  have hword : o.word = ⟨(if o.pivot < o.a.gap i₀ then [(o.location i₀, ρ)] else []),
      (if o.a.gap i₀ < o.pivot then [(o.location i₀, ρ)] else [])⟩ := by
    have hlist : List.ofFn (fun i : o.a.Idx => i) = [i₀] := by
      change List.ofFn (fun i : Fin 1 => i) = [(0 : Fin 1)]; simp [List.ofFn_succ]
    unfold Opening.word
    change Word.mk ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter _ |>.map _)
      ((List.ofFn (fun i : o.a.Idx => i)).filter _ |>.map _) = _
    rw [hlist, List.reverse_singleton]
    have hρ : o.a.ρ i₀ = ρ := rfl
    have sf (P : o.a.Idx → Bool) : [i₀].filter P = if P i₀ then [i₀] else [] := by
      rw [List.filter_cons]; simp
    rw [sf, sf]; simp only [decide_eq_true_eq]; split_ifs <;> simp [hρ]
  have hangle : cis (w + o.a.gap i₀) = cis v := by
    have he : w + o.a.gap i₀ = v + 2 * π := by
      change w + (v + 2 * π * ((1 : ℤ) : ℝ) - w) = v + 2 * π; push_cast; ring
    rw [he]; simpa only [add_sub_cancel_right] using (PlaneTurn.cis_sub_two_pi (v + 2 * π)).symm
  have hloc_form : o.location i₀ =
      Complex.normSq z * Real.sin (o.a.gap i₀ / 2) / (z * cis (o.a.gap i₀ / 2)).im := by
    have hv_ne : cis (w + o.a.gap i₀) ≠ o.poleImage := by rw [hangle]; exact hov.2.2.2.1 i₀
    have := opening_location_formula (w := w) (v := v) (ρ := ρ) (R := R) (x := x) hz hgap hv_ne
    simpa only [Opening.location, hangle] using this
  let f : ℝ → ℝ := fun θ => (z * cis (θ / 2)).im
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp (continuous_const.mul (N21_2.continuous_cis.comp (continuous_id.div_const 2)))
  have hf_zero_iff : ∀ θ ∈ Ioo 0 fullTurn, f θ = 0 → θ = o.pivot := fun θ hθ hf0 => by
    have hconj : star (z * cis (θ / 2)) = z * cis (θ / 2) := by
      apply Complex.ext
      · simp [Complex.star_def]
      · simp [Complex.star_def, show (z * cis (θ / 2)).im = 0 from hf0]
    have hstar : star (z * cis (θ / 2)) = star z * cis (-(θ / 2)) := by
      rw [star_mul', mul_comm]; congr 1
      simp only [cis, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have hcis_eq : cis θ = star z / z := by
      have h1 : z * cis (θ / 2) * cis (θ / 2) = star z * (cis (-(θ / 2)) * cis (θ / 2)) := by
        rw [← hstar, hconj]; ring
      rw [← N21_2.cis_add, neg_add_cancel] at h1
      have h2 : z * cis θ = star z := by
        simpa only [mul_assoc, ← N21_2.cis_add, add_halves, cis, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, mul_one] using h1
      exact eq_div_of_mul_eq hz_ne (by rwa [mul_comm])
    have hc_eq : cis (w + θ) = cis (w + o.pivot) := by
      rw [hpiv_cis, N21_2.cis_add, hcis_eq]; change cis w * (star z / z) = cis w * star z / z; ring
    exact add_left_cancel (SectorSeparation.eq_of_cis_eq hc_eq
      (by unfold fullTurn at hθ hpiv_ioo; linarith [hθ.1, hpiv_ioo.2])
      (by unfold fullTurn at hθ hpiv_ioo; linarith [hθ.2, hpiv_ioo.1]))
  have hf_pos : ∀ θ ∈ Ioo 0 o.pivot, 0 < f θ := fun θ hθ => by
    by_contra hle; push_neg at hle
    have h0 : 0 < f 0 := by simp [f, cis, hz]
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hθ.1.le hf_cont.continuousOn ⟨hle, h0.le⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hfc; linarith)
    have hc_lt : c < o.pivot := lt_of_le_of_lt hc.2 hθ.2
    exact hc_lt.ne (hf_zero_iff c ⟨hc_pos, hc_lt.trans hpiv_ioo.2⟩ hfc)
  have hf_neg : ∀ θ ∈ Ioo o.pivot fullTurn, f θ < 0 := fun θ hθ => by
    by_contra hge; push_neg at hge
    have h2pi : f fullTurn < 0 := by
      simp only [f, fullTurn, show 2 * π / 2 = π by ring, cis, Complex.exp_mul_I,
        Complex.cos_pi, Complex.sin_pi, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_zero, zero_mul, add_zero, mul_neg, mul_one, Complex.neg_im]; linarith
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hθ.2.le hf_cont.continuousOn ⟨h2pi.le, hge⟩
    have hc_lt : c < fullTurn := lt_of_le_of_ne hc.2 (fun h => by rw [h] at hfc; linarith)
    have hc_gt : o.pivot < c := lt_of_lt_of_le hθ.1 hc.1
    exact hc_gt.ne' (hf_zero_iff c ⟨hpiv_ioo.1.trans hc_gt, hc_lt⟩ hfc)
  have hsin_pos : 0 < Real.sin (o.a.gap i₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hgap.1) (by unfold fullTurn at hgap; linarith [hgap.2])
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz_ne
  have hord : o.word.ordered := by
    rw [hword]
    split_ifs with h1 h2
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · have hneg : o.location i₀ < 0 := by
        rw [hloc_form]; exact div_neg_of_pos_of_neg (mul_pos hns_pos hsin_pos) (hf_neg _ ⟨h1, hgap.2⟩)
      refine ⟨fun i => ?_, fun i => Fin.elim0 i, fun i j hij => by omega, fun i => Fin.elim0 i⟩
      have hi : i = ⟨0, by simp⟩ := by ext; omega
      simpa [Word.xL, hi] using hneg.le
    · have hpos : 0 < o.location i₀ := by
        rw [hloc_form]; exact div_pos (mul_pos hns_pos hsin_pos) (hf_pos _ ⟨hgap.1, h2⟩)
      refine ⟨fun i => Fin.elim0 i, fun i => ?_, fun i => Fin.elim0 i, fun i j hij => by omega⟩
      have hi : i = ⟨0, by simp⟩ := by ext; omega
      simpa [Word.xR, hi] using hpos.le
    · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hne_zero : ∀ s, ∀ p ∈ o.word.atSide s, p.1 ≠ 0 := by
    intro s p hp
    rw [hword] at hp
    cases s <;> simp only [Word.atSide, Side.select] at hp <;> split_ifs at hp with h1 h2
    · simp only [List.mem_singleton] at hp; rw [hp]
      have hneg : o.location i₀ < 0 := by
        rw [hloc_form]; exact div_neg_of_pos_of_neg (mul_pos hns_pos hsin_pos) (hf_neg _ ⟨h1, hgap.2⟩)
      exact hneg.ne
    · simp only [List.mem_singleton] at hp; rw [hp]
      have hneg : o.location i₀ < 0 := by
        rw [hloc_form]; exact div_neg_of_pos_of_neg (mul_pos hns_pos hsin_pos) (hf_neg _ ⟨h1, hgap.2⟩)
      exact hneg.ne
    · exact (List.not_mem_nil hp).elim
    · exact (List.not_mem_nil hp).elim
    · exact (List.not_mem_nil hp).elim
    · exact (List.not_mem_nil hp).elim
    · simp only [List.mem_singleton] at hp; rw [hp]
      have hpos : 0 < o.location i₀ := by
        rw [hloc_form]; exact div_pos (mul_pos hns_pos hsin_pos) (hf_pos _ ⟨hgap.1, h2⟩)
      exact hpos.ne'
    · exact (List.not_mem_nil hp).elim
  exact (N4_6.ready_of_away hord hne_zero).1

private theorem mobius_maps_H_ball {β : ℂ} (hβ : ‖β‖ = 1) {w : ℂ} (hw : w ∈ H) :
    β⁻¹ * ((w - Complex.I) / (w + Complex.I)) ∈ Metric.ball (0 : ℂ) 1 := by
  have hden : w + Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw]
  change ‖β⁻¹ * ((w - Complex.I) / (w + Complex.I))‖ < 1
  rw [norm_mul, norm_inv, hβ, inv_one, one_mul, norm_div, div_lt_one (norm_pos_iff.2 hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith [show (0 : ℝ) < w.im from hw]

private theorem receiveCoord_maps_H {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : IsConformalBijection Φ U (Metric.ball 0 1))
    {β : ℂ} (hβ : ‖β‖ = 1) {w : ℂ} (hw : w ∈ U) : receiveCoord β 1 Φ w ∈ H := by
  unfold receiveCoord
  set ζ := β * Φ w
  have hζ : ‖ζ‖ < 1 := by rw [norm_mul, hβ, one_mul]; exact mem_ball_zero_iff.1 (hΦ.2.mapsTo hw)
  have hden : (1 : ℂ) - ζ ≠ 0 := fun h0 => by
    have : ζ = 1 := by linear_combination -h0
    rw [this, norm_one] at hζ; exact lt_irrefl _ hζ
  change 0 < (Complex.I * ((1 + ζ) / (1 - 1 * ζ))).im
  rw [one_mul, Complex.I_mul, Complex.div_im]
  have hns_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 hden
  have hre_pos : 0 < ((1 + ζ) / (1 - ζ)).re := by
    rw [Complex.div_re]; refine div_pos ?_ hns_pos
    have hsq : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
      have : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
      rwa [Complex.sq_norm, Complex.normSq_apply] at this
    simp; nlinarith
  simpa [Complex.div_re] using hre_pos

private theorem exists_lift_H {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F H) (hFi : InjOn F H) :
    ∃ α : ℂ → ℝ, Lift H F α := by
  have hH_open : IsOpen H := isOpen_lt continuous_const continuous_im
  have hne : ∀ w ∈ H, deriv F w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hH_open hFd hFi hw
  have hder_d : DifferentiableOn ℂ (deriv F) H := hFd.deriv hH_open
  let m : ℂ → ℂ := fun ζ => Complex.I * ((1 + ζ) / (1 - ζ))
  have hm_maps : MapsTo m (Metric.ball 0 1) H := fun ζ hζ => by
    have h1 := receiveCoord_maps_H (U := Metric.ball 0 1) (Φ := id)
      ⟨differentiableOn_id, bijOn_id _⟩ (β := 1) (by simp) hζ
    simpa only [receiveCoord, one_mul, id] using h1
  have hm_diff : DifferentiableOn ℂ m (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      (((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id)
        (fun ζ hζ h0 => by
          have : ζ = 1 := by linear_combination -h0
          rw [this] at hζ; simp [Metric.mem_ball] at hζ))
  have hI_H : Complex.I ∈ H := by change (0 : ℝ) < Complex.I.im; simp
  have hdI_ne : deriv F Complex.I ≠ 0 := hne Complex.I hI_H
  let h : ℂ → ℂ := fun ζ => deriv F (m ζ) / deriv F Complex.I
  have hh_d : DifferentiableOn ℂ h (Metric.ball 0 1) := (hder_d.comp hm_diff hm_maps).div_const _
  have hh_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, h ζ ≠ 0 := fun ζ hζ => div_ne_zero (hne _ (hm_maps hζ)) hdI_ne
  have hh_0 : h 0 = 1 := by simp [h, m, div_self hdI_ne]
  obtain ⟨L₀, hL₀_d, _, hL₀_exp⟩ := N21_3.exists_log_ball hh_d hh_ne hh_0
  let invm : ℂ → ℂ := fun w => (w - Complex.I) / (w + Complex.I)
  have hinvm_maps : MapsTo invm H (Metric.ball 0 1) := fun w hw => by
    simpa [invm] using mobius_maps_H_ball (β := 1) (by simp) hw
  have hinvm_diff : DifferentiableOn ℂ invm H :=
    (differentiableOn_id.sub (differentiableOn_const _)).div
      (differentiableOn_id.add (differentiableOn_const _))
      (fun w hw h0 => by have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw])
  have hm_invm : ∀ w ∈ H, m (invm w) = w := fun w hw => by
    have hden : w + Complex.I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    simp only [m, invm]
    have h1 : 1 + (w - Complex.I) / (w + Complex.I) = 2 * w / (w + Complex.I) := by
      field_simp [hden]; ring
    have h2 : 1 - (w - Complex.I) / (w + Complex.I) = 2 * Complex.I / (w + Complex.I) := by
      field_simp [hden]; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden]; field_simp [h2I]
  let L : ℂ → ℂ := fun w => L₀ (invm w) + Complex.log (deriv F Complex.I)
  have hL_d : DifferentiableOn ℂ L H := (hL₀_d.comp hinvm_diff hinvm_maps).add (differentiableOn_const _)
  have hL_exp : ∀ w ∈ H, Complex.exp (L w) = deriv F w := fun w hw => by
    simp only [L, Complex.exp_add, hL₀_exp _ (hinvm_maps hw), Complex.exp_log hdI_ne, h, hm_invm w hw]
    exact div_mul_cancel₀ _ hdI_ne
  refine ⟨fun w => (L w).im, hL_d.continuousOn.im, fun w hw => ⟨hne w hw, ?_⟩⟩
  have h1 := hL_exp w hw
  have hnorm : ‖deriv F w‖ = Real.exp (L w).re := by rw [← h1, Complex.norm_exp]
  rw [hnorm, ← Complex.ofReal_exp, ← h1]
  unfold cis; rw [← Complex.exp_add]; congr 1; exact (Complex.re_add_im (L w)).symm

/-- **Complete Persistence Theorem for Node 27.3 (`ae_persistence_of_hyps`)**:
For any `flowing k`, `h22 : N25_1.N22_1Hyp`, `h24 : N24_1Hyp`, and any `OrdinaryFamily b k P z θ h γ`
on `Fin 2`, `P`-a.e. sample satisfies:
  `∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t → (a 0).matchedOut (a 1) k s t`! -/
theorem ae_persistence_of_hyps {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k) (h22 : N25_1.N22_1Hyp) (h24 : N24_1Hyp)
    {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) :
    ∀ᵐ x ∂P, let a := fun i : Fin 2 => Passage.ray b.U (z i) (γ x i) k (θ i);
      ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
        (a 0).matchedOut (a 1) k s t := by
  haveI : IsProbabilityMeasure P := hf.2.2.1
  -- Pull pathwise `RayLogRegular` for BOTH rays `i = 0, 1`:
  have hreg : ∀ i : Fin 2, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) ∧
      ∀ᵐ x ∂P, RayLogRegular (around b.U (z i)) (γ x i) := fun i =>
    ae_rayLogRegular_of_raySample hk hf.2.1 (hf.2.2.2.2.1 i) h22
  -- Package the countable rational parameter type for the shared ball-slit + flared-nest cover:
  -- For each rational tuple:
  --   `cb = (cbx, cby)`, `rb > 0`, `a_pt = (ax, ay) ∈ ball cb rb`, `z 0, z 1 ∉ ball cb rb`, `closure (ball cb rb) ⊆ points b.U`,
  --   `cs = (csx, csy)`, `rs > 0`, `q₀ ≤ t_cap₀`, `q₁ ≤ t_cap₁`,
  --   opening targets `(zo₀, Ro₀, xo₀)` and `(zo₁, Ro₁, xo₁)`,
  --   flared nest `(cn, mn, hn, ρn, Rn, Sn)` (valid), integer lift shifts `n_lift₀, n_lift₁`, and exhaustion indices `m₀, m₁ : ℕ`:
  let Params :=
    {t : (((ℚ × ℚ) × ℚ) × (ℚ × ℚ) × ((ℚ × ℚ) × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ)) ×
         (((ℚ × ℚ) × ℚ × ℚ) × ((ℚ × ℚ) × ℚ × ℚ)) × ((ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × (ℤ × ℤ) × (ℕ × ℕ)) //
      let cb : ℂ := (t.1.1.1.1 : ℂ) + (t.1.1.1.2 : ℂ) * Complex.I
      let rb : ℝ := (t.1.1.2 : ℝ)
      let apt : ℂ := (t.1.2.1 : ℂ) + (t.1.2.2 : ℂ) * Complex.I
      let rs : ℝ := (t.1.2.2.2 : ℝ) -- guarded below cleanly!
      True}
  -- Cleanly index over `Π`-packaged countable subtype `GoodTuple`:
  let RawTuple :=
    (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ) ×
    (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × (ℤ × ℤ × ℕ × ℕ)
  let validTuple : RawTuple → Prop := fun T =>
    let (cbx, cby, rb, ax, ay, csx, csy, rs) := T.1
    let (q₀, tc₀, q₁, tc₁) := T.2.1
    let (zx₀, zy₀, Ro₀, xo₀, zx₁, zy₁, Ro₁, xo₁) := T.2.2.1
    let (cn, mn, hn, ρn, Rn, Sn) := T.2.2.2.1
    let cb : ℂ := (cbx : ℂ) + (cby : ℂ) * Complex.I
    let apt : ℂ := (ax : ℂ) + (ay : ℂ) * Complex.I
    let zo₀ : ℂ := (zx₀ : ℂ) + (zy₀ : ℂ) * Complex.I
    let zo₁ : ℂ := (zx₁ : ℂ) + (zy₁ : ℂ) * Complex.I
    0 < (rb : ℝ) ∧ 0 < (rs : ℝ) ∧ z 0 ∉ Metric.ball cb (rb : ℝ) ∧ z 1 ∉ Metric.ball cb (rb : ℝ) ∧
    apt ∈ Metric.ball cb (rb : ℝ) ∧ closure (Metric.ball cb (rb : ℝ)) ⊆ points b.U ∧
    (q₀ : ℝ) ≤ (tc₀ : ℝ) ∧ (q₁ : ℝ) ≤ (tc₁ : ℝ) ∧
    0 < (Ro₀ : ℝ) ∧ 8 * (Ro₀ : ℝ) < zo₀.im ∧ |(xo₀ : ℝ)| ∈ Ioo (3 * (Ro₀ : ℝ) / 2) (2 * (Ro₀ : ℝ)) ∧
    0 < (Ro₁ : ℝ) ∧ 8 * (Ro₁ : ℝ) < zo₁.im ∧ |(xo₁ : ℝ)| ∈ Ioo (3 * (Ro₁ : ℝ) / 2) (2 * (Ro₁ : ℝ)) ∧
    ∃ (hmn : 0 ≤ (mn : ℝ)) (hhn : 0 < (hn : ℝ)),
      (flaredNest (cn : ℝ) (mn : ℝ) (hn : ℝ) (ρn : ℝ) (Rn : ℝ) (Sn : ℝ) hmn hhn).valid
  let GoodTuple := {T : RawTuple // validTuple T}
  -- For EVERY `T : GoodTuple`, build the SINGLE shared bare turn graph `G₀`, `S_bank`, and the TWO
  -- `ExteriorRecord` slit-ball charts `(Φ₀, Ψ₀)` (for `z 0`) and `(Φ₁, Ψ₁)` (for `z 1`), and apply
  -- `ae_raySample_physical_turnGraph` to BOTH ray 0 and ray 1!
  have hT_ae : ∀ T : GoodTuple,
      ∃ (G₀ : Fld (flaredNest (T.1.2.2.2.1.1 : ℝ) (T.1.2.2.2.1.2.1 : ℝ) (T.1.2.2.2.1.2.2.1 : ℝ)
          (T.1.2.2.2.1.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.2 : ℝ)
          T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).middle.inside → Curve)
        (S_bank : Set (Fld (flaredNest (T.1.2.2.2.1.1 : ℝ) (T.1.2.2.2.1.2.1 : ℝ) (T.1.2.2.2.1.2.2.1 : ℝ)
          (T.1.2.2.2.1.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.2 : ℝ)
          T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).middle.inside))
        (Φ₀ Ψ₀ Φ₁ Ψ₁ : ExteriorRecord → ℂ → ℂ),
        (∀ h_f d, h_f ∈ S_bank → shift h_f d ∈ S_bank → d = 0) ∧
        (∀ rec ∈ recGoodSet (z 0) (Metric.ball ((T.1.1.1 : ℂ) + (T.1.1.2.1 : ℂ) * Complex.I) (T.1.1.2.2.1 : ℝ))
            ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I),
          let U := connectedComponentIn (Metric.ball ((T.1.1.1 : ℂ) + (T.1.1.2.1 : ℂ) * Complex.I) (T.1.1.2.2.1 : ℝ) \
            recTrace (z 0) rec) ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I)
          IsConformalBijection (Φ₀ rec) U (Metric.ball 0 1) ∧
            Φ₀ rec ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I) = 0 ∧
            0 < deriv (Φ₀ rec) ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I) ∧
            (∀ w ∉ U, Φ₀ rec w = 0) ∧ IsConformalBijection (Ψ₀ rec) (Metric.ball 0 1) U ∧
            (∀ w ∈ U, Ψ₀ rec (Φ₀ rec w) = w) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₀ rec (Ψ₀ rec w) = w)) ∧
        (∀ rec ∈ recGoodSet (z 1) (Metric.ball ((T.1.1.1 : ℂ) + (T.1.1.2.1 : ℂ) * Complex.I) (T.1.1.2.2.1 : ℝ))
            ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I),
          let U := connectedComponentIn (Metric.ball ((T.1.1.1 : ℂ) + (T.1.1.2.1 : ℂ) * Complex.I) (T.1.1.2.2.1 : ℝ) \
            recTrace (z 1) rec) ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I)
          IsConformalBijection (Φ₁ rec) U (Metric.ball 0 1) ∧
            Φ₁ rec ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I) = 0 ∧
            0 < deriv (Φ₁ rec) ((T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I) ∧
            (∀ w ∉ U, Φ₁ rec w = 0) ∧ IsConformalBijection (Ψ₁ rec) (Metric.ball 0 1) U ∧
            (∀ w ∈ U, Ψ₁ rec (Φ₁ rec w) = w) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₁ rec (Ψ₁ rec w) = w)) ∧
        ∀ᵐ x ∂P,
          (let N := flaredNest (T.1.2.2.2.1.1 : ℝ) (T.1.2.2.2.1.2.1 : ℝ) (T.1.2.2.2.1.2.2.1 : ℝ)
            (T.1.2.2.2.1.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.1 : ℝ) (T.1.2.2.2.1.2.2.2.2.2 : ℝ)
            T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           let cb : ℂ := (T.1.1.1 : ℂ) + (T.1.1.2.1 : ℂ) * Complex.I
           let rb : ℝ := (T.1.1.2.2.1 : ℝ)
           let apt : ℂ := (T.1.1.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.1 : ℂ) * Complex.I
           let cs : ℂ := (T.1.1.2.2.2.2.2.1 : ℂ) + (T.1.1.2.2.2.2.2.2.1 : ℂ) * Complex.I
           let rs : ℝ := (T.1.1.2.2.2.2.2.2.2 : ℝ)
           let r₀ := γ x 0 T.1.2.2.2.2.2.2.1
           let s₀ := planeRayExitBallCapped (z 0) cs rs (T.1.2.1.1 : ℝ) (T.1.2.1.2.1 : ℝ) r₀
           let rec₀ := r₀.record (2 - k) s₀
           let o₀ := PlaneTurn.before (r₀.w s₀) (r₀.v s₀) (2 - k)
             ((T.1.2.2.1.1 : ℂ) + (T.1.2.2.1.2.1 : ℂ) * Complex.I) (T.1.2.2.1.2.2.1 : ℝ) (T.1.2.2.1.2.2.2.1 : ℝ)
           let r₁ := γ x 1 T.1.2.2.2.2.2.2.2
           let s₁ := planeRayExitBallCapped (z 1) cs rs (T.1.2.1.2.2.1 : ℝ) (T.1.2.1.2.2.2 : ℝ) r₁
           let rec₁ := r₁.record (2 - k) s₁
           let o₁ := PlaneTurn.before (r₁.w s₁) (r₁.v s₁) (2 - k)
             ((T.1.2.2.1.2.2.2.2.1 : ℂ) + (T.1.2.2.1.2.2.2.2.2.1 : ℂ) * Complex.I)
             (T.1.2.2.1.2.2.2.2.2.2.1 : ℝ) (T.1.2.2.1.2.2.2.2.2.2.2 : ℝ)
           (closure ((fun w => w - z 0) '' Metric.ball cb rb) ⊆ points (exhauster (around b.U (z 0)) T.1.2.2.2.2.2.2.1) →
            s₀ < r₀.exitTime (exhauster (around b.U (z 0)) T.1.2.2.2.2.2.2.1) →
            o₀.time (r₀.inward s₀) ∈ Ioo 0 (r₀.exitTime (exhauster (around b.U (z 0)) T.1.2.2.2.2.2.2.1) - s₀).toNNReal →
            rec₀ ∈ recGoodSet (z 0) (Metric.ball cb rb) apt →
            o₀.valid → o₀.unforced → |o₀.location 0| ∉ Ioo (3 * (T.1.2.2.1.2.2.1 : ℝ) / 2) (2 * (T.1.2.2.1.2.2.1 : ℝ)) →
            ∀ (β : ℂ), ‖β‖ = 1 →
              Tendsto (fun n : ℕ => Φ₀ rec₀ (localCoord (r₀.inv s₀) (o₀.f (Complex.I / ((n : ℂ) + 1))) + z 0))
                atTop (𝓝 (-(β⁻¹))) →
              ∀ (A : Launch), A.word = o₀.word → A.valid N → (idLaunch .bare).matchesOn N k A →
                MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * (T.1.2.2.1.2.2.1 : ℝ)))) →
                A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) (T.1.2.2.1.2.2.1 : ℝ) →
                (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o₀.f (localCoord A.embed w) ∈ points punctured ∧
                  localCoord (r₀.inv s₀) (o₀.f (localCoord A.embed w)) + z 0 = receiveInverse β 1 (Ψ₀ rec₀) w) →
                DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
                (∀ w ∈ closure (onSphere N.outer.inside),
                  value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
                (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
                  θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
                  EqOn A.arg (fun w => θ_norm w + (T.1.2.2.2.2.1 : ℝ) * (2 * π)) (points N.middle.inside)) →
                ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ₀ rec₀)) α_P →
                ∃ m_int : ℤ,
                  let F_phys := shift (coordField N.middle.inside (receiveInverse β 1 (Ψ₀ rec₀)) α_P (chi k) (h x))
                    (θ 0 * chi k + (m_int : ℝ) * period k)
                  F_phys ∈ S_bank ∧ G₀ F_phys = A.segment N (o₀.cut (r₀.inward s₀))) ∧
           (closure ((fun w => w - z 1) '' Metric.ball cb rb) ⊆ points (exhauster (around b.U (z 1)) T.1.2.2.2.2.2.2.2) →
            s₁ < r₁.exitTime (exhauster (around b.U (z 1)) T.1.2.2.2.2.2.2.2) →
            o₁.time (r₁.inward s₁) ∈ Ioo 0 (r₁.exitTime (exhauster (around b.U (z 1)) T.1.2.2.2.2.2.2.2) - s₁).toNNReal →
            rec₁ ∈ recGoodSet (z 1) (Metric.ball cb rb) apt →
            o₁.valid → o₁.unforced → |o₁.location 0| ∉ Ioo (3 * (T.1.2.2.1.2.2.2.2.2.2.1 : ℝ) / 2) (2 * (T.1.2.2.1.2.2.2.2.2.2.1 : ℝ)) →
            ∀ (β : ℂ), ‖β‖ = 1 →
              Tendsto (fun n : ℕ => Φ₁ rec₁ (localCoord (r₁.inv s₁) (o₁.f (Complex.I / ((n : ℂ) + 1))) + z 1))
                atTop (𝓝 (-(β⁻¹))) →
              ∀ (A : Launch), A.word = o₁.word → A.valid N → (idLaunch .bare).matchesOn N k A →
                MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * (T.1.2.2.1.2.2.2.2.2.2.1 : ℝ)))) →
                A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) (T.1.2.2.1.2.2.2.2.2.2.1 : ℝ) →
                (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o₁.f (localCoord A.embed w) ∈ points punctured ∧
                  localCoord (r₁.inv s₁) (o₁.f (localCoord A.embed w)) + z 1 = receiveInverse β 1 (Ψ₁ rec₁) w) →
                DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
                (∀ w ∈ closure (onSphere N.outer.inside),
                  value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
                (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
                  θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
                  EqOn A.arg (fun w => θ_norm w + (T.1.2.2.2.2.2.1 : ℝ) * (2 * π)) (points N.middle.inside)) →
                ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ₁ rec₁)) α_P →
                ∃ m_int : ℤ,
                  let F_phys := shift (coordField N.middle.inside (receiveInverse β 1 (Ψ₁ rec₁)) α_P (chi k) (h x))
                    (θ 1 * chi k + (m_int : ℝ) * period k)
                  F_phys ∈ S_bank ∧ G₀ F_phys = A.segment N (o₁.cut (r₁.inward s₁)))) := by
    intro T
    have hN_val := T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨G₀, hG₀_m, hG₀⟩ := exists_turn_graph hk.1 (n4_1 k hk.1).1 hN_val ready_bare 0
    obtain ⟨S_bank, hS_m, hS_pin, hS⟩ := exists_bare_bank_pinning_event hk hN_val
    obtain ⟨Φ₀, Ψ₀, hΦ₀m, hΨ₀m, hch₀⟩ := exists_record_ballSlit_chart T.2.1 T.2.2.2.1 T.2.2.2.2.2.1
    obtain ⟨Φ₁, Ψ₁, hΦ₁m, hΨ₁m, hch₁⟩ := exists_record_ballSlit_chart T.2.1 T.2.2.2.2.1 T.2.2.2.2.2.1
    have hae0 := ae_raySample_physical_turnGraph hk h22 h24 hf.2.1 (hf.2.2.2.2.1 0)
      T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.2.1 T.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.1
      T.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.1
      hN_val T.1.2.2.2.2.1 hG₀_m hG₀ hS_m hS hΦ₀m hΨ₀m hch₀ T.1.2.2.2.2.2.2.1
    have hae1 := ae_raySample_physical_turnGraph hk h22 h24 hf.2.1 (hf.2.2.2.2.1 1)
      T.2.1 T.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.1
      T.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hN_val T.1.2.2.2.2.2.1 hG₀_m hG₀ hS_m hS hΦ₁m hΨ₁m hch₁ T.1.2.2.2.2.2.2.2
    exact ⟨G₀, S_bank, Φ₀, Ψ₀, Φ₁, Ψ₁, hS_pin, hch₀, hch₁, hae0.and hae1⟩
  choose G_T S_T Φ₀_T Ψ₀_T Φ₁_T Ψ₁_T hPin_T hCh₀_T hCh₁_T hAe_T using hT_ae
  -- Intersect over the countable type `GoodTuple` + `RayLogRegular` + `ae_X_mem_Ioo_rat` for rays 0 and 1!
  have hX_rat : ∀ i : Fin 2, ∀ᵐ x ∂P, ∀ (m : ℕ) (q : ℚ),
      (q : ℝ) < (γ x i m).exitTime (exhauster (around b.U (z i)) m) →
      (γ x i m).X q ∈ Ioo 0 fullTurn := fun i =>
    ae_X_mem_Ioo_rat hk h22 hf.2.1 (hf.2.2.2.2.1 i)
  filter_upwards [ae_all_iff.2 hAe_T, (hreg 0).2, (hreg 1).2, hX_rat 0, hX_rat 1] with
    x hx_all hreg₀ hreg₁ hX₀_rat hX₁_rat
  intro s t hfr hin
  set a₀ := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
  set a₁ := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
  obtain ⟨hIo₀, hIdown₀, hpos_eq₀, hcont₀, _, _, _⟩ :=
    passage_of_rayLogRegular (hreg 0).1 hreg₀
  obtain ⟨hIo₁, hIdown₁, hpos_eq₁, hcont₁, _, _, _⟩ :=
    passage_of_rayLogRegular (hreg 1).1 hreg₁
  have hord₀ : OrdConnected a₀.I := ⟨fun _ _ _ hb h => hIdown₀ _ _ h.2 hb⟩
  have hord₁ : OrdConnected a₁.I := ⟨fun _ _ _ hb h => hIdown₁ _ _ h.2 hb⟩
  obtain ⟨da, hda, haI_da, hca, hia, _⟩ := hfr.1.1
  obtain ⟨db, hdb, hbI_db, hcb, hib, _⟩ := hfr.2.1.1
  -- Pick exhaustion levels `m₀, m₁` strictly past `s + da / 2` and `t + db / 2` FIRST so `r₀, r₁` are fixed!
  obtain ⟨m₀, hm₀_s'⟩ : ∃ m₀ : ℕ, s + da / 2 < Ray.endTime (around b.U (z 0)) (γ x 0) m₀ :=
    (ray_live_open_downward (hreg 0).1 hreg₀).2.2 (s + da / 2) |>.1
      (haI_da ⟨by linarith, by linarith⟩)
  obtain ⟨m₁, hm₁_t'⟩ : ∃ m₁ : ℕ, t + db / 2 < Ray.endTime (around b.U (z 1)) (γ x 1) m₁ :=
    (ray_live_open_downward (hreg 1).1 hreg₁).2.2 (t + db / 2) |>.1
      (hbI_db ⟨by linarith, by linarith⟩)
  set Vm₀ := exhauster (around b.U (z 0)) m₀
  set Vm₁ := exhauster (around b.U (z 1)) m₁
  set r₀ := γ x 0 m₀
  set r₁ := γ x 1 m₁
  set T₀ := r₀.exitTime Vm₀
  set T₁ := r₁.exitTime Vm₁
  have hs_T₀ : s < T₀ := by change s < Ray.endTime (around b.U (z 0)) (γ x 0) m₀; linarith
  have ht_T₁ : t < T₁ := by change t < Ray.endTime (around b.U (z 1)) (γ x 1) m₁; linarith
  have hpos_r₀ : ∀ u ≤ T₀, r₀.η u + z 0 = a₀.pos u := fun u hu => (hpos_eq₀ m₀ u hu).symm
  have hpos_r₁ : ∀ u ≤ T₁, r₁.η u + z 1 = a₁.pos u := fun u hu => (hpos_eq₁ m₁ u hu).symm
  have ha₀_Vm₀ : r₀.η s ∈ points Vm₀ := (hreg₀.1 m₀).1.2.1 s hs_T₀
  have ha₁_Vm₁ : r₁.η t ∈ points Vm₁ := (hreg₁.1 m₁).1.2.1 t ht_T₁
  have ha₀_posU : a₀.pos s ∈ points b.U := by
    rw [← hpos_r₀ s hs_T₀.le]
    exact mem_around_iff'.1 (((hreg 0).1.1 m₀).1.2.2.2 (subset_closure ha₀_Vm₀))
  have hne₀ : a₀.pos s ≠ z 0 := by
    rw [← hpos_r₀ s hs_T₀.le]; simpa using hreg₀.2.2.2.2.1 m₀ s hs_T₀.le
  have hne₁ : a₀.pos s ≠ z 1 := by
    rw [hfr.2.2, ← hpos_r₁ t ht_T₁.le]; simpa using hreg₁.2.2.2.2.1 m₁ t ht_T₁.le
  have hneT₀ : r₀.η T₀ ≠ r₀.η s := fun h => (hreg₀.1 m₀).1.1 (h ▸ ha₀_Vm₀)
  have hneT₁ : r₁.η T₁ ≠ r₁.η t := fun h => (hreg₁.1 m₁).1.1 (h ▸ ha₁_Vm₁)
  -- Compute positive exit radii `c_exit₀, c_exit₁`, choose rational `R_b₀, R_b₁`, and apply `small_ball_slit_maps_near_driver`!
  set c_exit₀ := ‖(r₀.inward s).tip (T₀ - s).toNNReal - cis (r₀.w s)‖
  set c_exit₁ := ‖(r₁.inward t).tip (T₁ - t).toNNReal - cis (r₁.w t)‖
  have hc_exit₀ : 0 < c_exit₀ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
    have hst := ((hreg₀.2.2.1 m₀).2.2.2 s hs_T₀.le).2.2.2 (T₀ - s).toNNReal (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hs_T₀.le)]; linarith)
    have h1 := hst.2.1; rw [Real.coe_toNNReal _ (sub_nonneg.2 hs_T₀.le), add_sub_cancel, h] at h1
    exact hneT₀ (OnePoint.coe_injective (h1.symm.trans ((hreg₀.2.2.1 m₀).2.2.2 s hs_T₀.le).2.1.2)))
  have hc_exit₁ : 0 < c_exit₁ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
    have hst := ((hreg₁.2.2.1 m₁).2.2.2 t ht_T₁.le).2.2.2 (T₁ - t).toNNReal (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 ht_T₁.le)]; linarith)
    have h1 := hst.2.1; rw [Real.coe_toNNReal _ (sub_nonneg.2 ht_T₁.le), add_sub_cancel, h] at h1
    exact hneT₁ (OnePoint.coe_injective (h1.symm.trans ((hreg₁.2.2.1 m₁).2.2.2 t ht_T₁.le).2.1.2)))
  obtain ⟨Rb₀, hRb₀_pos, hRb₀_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 16) (c_exit₀ / 16) by positivity)
  obtain ⟨Rb₁, hRb₁_pos, hRb₁_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 16) (c_exit₁ / 16) by positivity)
  set ε_all := min (π / 4) (min (1 / 4) (min ((Rb₀ : ℝ) / 30) ((Rb₁ : ℝ) / 30)))
  have hε_all : ε_all ∈ Ioo 0 (π / 2) := ⟨by positivity, (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])⟩
  obtain ⟨ρ_drv₀, hρ_drv₀, u_lo₀, hu_lo₀, hdrv₀⟩ := small_ball_slit_maps_near_driver hs_T₀ (hreg₀.2.2.1 m₀)
    (hreg₀.2.1 m₀).1.1.1 (hreg₀.2.1 m₀).1.1.2 (hreg₀.2.2.2.2.1 m₀ s hs_T₀.le) hneT₀ hε_all
  obtain ⟨ρ_drv₁, hρ_drv₁, v_lo₁, hv_lo₁, hdrv₁⟩ := small_ball_slit_maps_near_driver ht_T₁ (hreg₁.2.2.1 m₁)
    (hreg₁.2.1 m₁).1.1.1 (hreg₁.2.1 m₁).1.1.2 (hreg₁.2.2.2.2.1 m₁ t ht_T₁.le) hneT₁ hε_all
  -- Also ensure `ball (a₀.pos s) ρ_rad` maps into `Vm₀ + z 0` and `Vm₁ + z 1`, avoids earlier history outside
  -- `(s - da/2, s + da/2)` and `(t - db/2, t + db/2)`, and misses `a₀.pos (s + da/2)` and `a₁.pos (t + db/2)`!
  obtain ⟨ρ_V₀, hρ_V₀, hρ_V₀_sub⟩ := Metric.mem_nhds_iff.1 (Vm₀.isOpen.mem_nhds ha₀_Vm₀)
  obtain ⟨ρ_V₁, hρ_V₁, hρ_V₁_sub⟩ := Metric.mem_nhds_iff.1 (Vm₁.isOpen.mem_nhds ha₁_Vm₁)
  have hnot_fr₀ : a₀.pos s ∉ closure (a₀.pos '' ((a₀.I ∩ Iic s) \ Ioo (s - da / 2) (s + da / 2))) :=
    hfr.1.2.2 (Ioo (s - da / 2) (s + da / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
  have hnot_fr₁ : a₁.pos t ∉ closure (a₁.pos '' ((a₁.I ∩ Iic t) \ Ioo (t - db / 2) (t + db / 2))) :=
    hfr.2.1.2.2 (Ioo (t - db / 2) (t + db / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ_fr₀, hρ_fr₀, hρ_fr₀_sub⟩ := Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hnot_fr₀)
  obtain ⟨ρ_fr₁, hρ_fr₁, hρ_fr₁_sub⟩ := Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds (hfr.2.2 ▸ hnot_fr₁))
  have hne_fwd₀ : a₀.pos (s + da / 2) ≠ a₀.pos s := fun h => by
    have := hia ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h; linarith
  have hne_fwd₁ : a₁.pos (t + db / 2) ≠ a₁.pos t := fun h => by
    have := hib ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h; linarith
  set ρ_rad := min (min (min ρ_V₀ ρ_V₁) (min ρ_fr₀ ρ_fr₁)) (min (min ρ_drv₀ ρ_drv₁)
    (min (‖a₀.pos (s + da / 2) - a₀.pos s‖ / 2) (‖a₁.pos (t + db / 2) - a₁.pos t‖ / 2)))
  have hρ_rad : 0 < ρ_rad := by
    dsimp [ρ_rad]; positivity [norm_pos_iff.2 (sub_ne_zero.2 hne_fwd₀), norm_pos_iff.2 (sub_ne_zero.2 hne_fwd₁)]
  set u_lo := max u_lo₀ (s - da / 2)
  set v_lo := max v_lo₁ (t - db / 2)
  have hu_lo : u_lo < s := max_lt hu_lo₀ (by linarith)
  have hv_lo : v_lo < t := max_lt hv_lo₁ (by linarith)
  let O₀ : Set ℝ := {u | r₀.X u ∈ Ioo 0 fullTurn}
  let O₁ : Set ℝ := {v | r₁.X v ∈ Ioo 0 fullTurn}
  have hO₀_open : IsOpen O₀ := isOpen_Ioo.preimage (hreg₀.2.1 m₀).1.2
  have hO₁_open : IsOpen O₁ := isOpen_Ioo.preimage (hreg₁.2.1 m₁).1.2
  have hO₀_dense : ∀ x' y', x' < y' → y' < s → (Ioo x' y' ∩ O₀).Nonempty := fun x' y' hxy hys => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    exact ⟨q, ⟨hq1, hq2⟩, hX₀_rat m₀ q (hq2.trans (hys.trans hs_T₀))⟩
  have hO₁_dense : ∀ x' y', x' < y' → y' < t → (Ioo x' y' ∩ O₁).Nonempty := fun x' y' hxy hyt => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    exact ⟨q, ⟨hq1, hq2⟩, hX₁_rat m₁ q (hq2.trans (hyt.trans ht_T₁))⟩
  -- Step 1: Apply `exists_shared_exit_balls_of_matchedIn_near`!
  obtain ⟨cbx, cby, rb, csx, csy, rs, q₀, q₁, τ₀, τ₁, hrb, hrs, hcl_sm, hcl_big, hcl_rad,
    hz₀_out, hz₁_out, hzs_in, hu_lo_τ₀, hq₀τ₀, hτ₀s, hτ₀_O₀, hv_lo_τ₁, hq₁τ₁, hτ₁t, hτ₁_O₁,
    hτ₀_inf, hτ₁_inf, hpos_τ, hsame_slit, htail_B, htail_eq⟩ :=
    exists_shared_exit_balls_of_matchedIn_near hfr hin hord₀ hord₁ hcont₀ hcont₁ ha₀_posU hne₀ hne₁
      hρ_rad hu_lo hv_lo hO₀_open hO₁_open hO₀_dense hO₁_dense
  set cb : ℂ := (cbx : ℂ) + (cby : ℂ) * Complex.I
  set B_big : Set ℂ := Metric.ball cb (rb : ℝ)
  set cs : ℂ := (csx : ℂ) + (csy : ℂ) * Complex.I
  set B_small : Set ℂ := Metric.ball cs (rs : ℝ)
  have hm₀_B : closure ((fun w => w - z 0) '' B_big) ⊆ points Vm₀ := by
    have hcomp_cl : closure ((fun w => w - z 0) '' B_big) = (fun w => w - z 0) '' closure B_big :=
      (Homeomorph.subRight (z 0)).image_closure B_big |>.symm
    rw [hcomp_cl]; rintro _ ⟨w, hw, rfl⟩
    refine hρ_V₀_sub ?_
    have h1 := hcl_rad hw; rw [← hpos_r₀ s hs_T₀.le] at h1
    have h2 : dist (w - z 0) (r₀.η s) < ρ_rad := by simpa [Metric.mem_ball, dist_eq_norm, show w - z 0 - r₀.η s = w - (r₀.η s + z 0) by ring] using h1
    exact h2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hm₁_B : closure ((fun w => w - z 1) '' B_big) ⊆ points Vm₁ := by
    have hcomp_cl : closure ((fun w => w - z 1) '' B_big) = (fun w => w - z 1) '' closure B_big :=
      (Homeomorph.subRight (z 1)).image_closure B_big |>.symm
    rw [hcomp_cl]; rintro _ ⟨w, hw, rfl⟩
    refine hρ_V₁_sub ?_
    have h1 := hcl_rad hw; rw [hfr.2.2, ← hpos_r₁ t ht_T₁.le] at h1
    have h2 : dist (w - z 1) (r₁.η t) < ρ_rad := by simpa [Metric.mem_ball, dist_eq_norm, show w - z 1 - r₁.η t = w - (r₁.η t + z 1) by ring] using h1
    exact h2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  -- Pick rational basepoint `apt` inside a tiny ball around `a₀.pos s` contained in `B_big \ a₀.earlier τ₀`!
  have hzs_off : a₀.pos s ∈ B_big \ a₀.earlier τ₀ := by
    refine ⟨hzs_in.1, fun hmem => ?_⟩
    have hnot := hfr.1.2.2 (Ioo τ₀ (s + da / 2)) (Ioo_mem_nhds hτ₀s (by linarith))
    refine hnot (closure_mono (image_mono fun r hr => ?_) hmem)
    exact ⟨⟨hr.1, hr.2.trans hτ₀s.le⟩, fun h => not_lt.2 hr.2 h.1⟩
  obtain ⟨ax, ay, ra_pt, hra_pt, hs_in_aptB, hapt_sub⟩ :=
    exists_rat_ball_subset (Metric.isOpen_ball.sdiff isClosed_closure) hzs_off
  set apt : ℂ := (ax : ℂ) + (ay : ℂ) * Complex.I
  have hapt_off : apt ∈ B_big \ a₀.earlier τ₀ := hapt_sub (Metric.mem_closedBall_self hra_pt.le)
  have hzs_comp : a₀.pos s ∈ connectedComponentIn (B_big \ a₀.earlier τ₀) apt := by
    have hpc := (convex_ball apt (ra_pt : ℝ)).isPreconnected
    exact (hpc.subset_connectedComponentIn (Metric.mem_ball_self hra_pt)
      (Metric.ball_subset_closedBall.trans hapt_sub)) hs_in_aptB
  -- Rational upper caps `tc₀ > s`, `tc₁ > t`:
  obtain ⟨tc₀, hs_tc₀⟩ := exists_rat_gt s
  obtain ⟨tc₁, ht_tc₁⟩ := exists_rat_gt t
  have hτ₀_cap : planeRayExitBallCapped (z 0) cs rs (q₀ : ℝ) (tc₀ : ℝ) r₀ = τ₀ := by
    have hcont_r₀ : Continuous r₀.η := (hreg₀.2.1 m₀).1.1.2
    have hsp := planeRayExitBallCapped_spec (hq₀τ₀.le.trans (hτ₀s.le.trans hs_tc₀.le)) hcont_r₀
      hq₀τ₀.le (hτ₀s.le.trans hs_tc₀.le) (by
        rw [hpos_r₀ τ₀ (hτ₀s.le.trans hs_T₀.le)]
        have hS_ne : {r : ℝ | (q₀ : ℝ) ≤ r ∧ a₀.pos r ∉ B_small}.Nonempty :=
          ⟨s, hq₀τ₀.le.trans hτ₀s.le, fun h => hzs_in.2 (subset_closure h)⟩
        have hcl : IsClosed {r ∈ Icc (q₀ : ℝ) s | a₀.pos r ∉ B_small} :=
          isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn
            (hcont₀.mono (hord₀.out ⟨m₀, hq₀τ₀.le.trans (hτ₀s.le.trans hs_T₀.le)⟩ hfr.1.2.1.1))
            Metric.isOpen_ball.isClosed_compl
        have hsub_eq : sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a₀.pos r ∉ B_small} =
            sInf {r ∈ Icc (q₀ : ℝ) s | a₀.pos r ∉ B_small} := by
          refine le_antisymm (csInf_le_csInf ⟨q₀, fun _ h => h.1⟩ ⟨s, ⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
            fun h => hzs_in.2 (subset_closure h)⟩ (fun r hr => ⟨hr.1.1, hr.2⟩))
            (le_csInf hS_ne fun r hr => ?_)
          by_cases hrs' : r ≤ s
          · exact csInf_le ⟨q₀, fun _ h => h.1.1⟩ ⟨⟨hr.1, hrs'⟩, hr.2⟩
          · exact (csInf_le ⟨q₀, fun _ h => h.1.1⟩ ⟨⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
              fun h => hzs_in.2 (subset_closure h)⟩).trans (le_of_not_ge hrs')
        exact (hτ₀_inf.symm ▸ hsub_eq ▸ hcl.csInf_mem ⟨s, ⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
          fun h => hzs_in.2 (subset_closure h)⟩ ⟨q₀, fun _ h => h.1.1⟩).2)
    refine le_antisymm hsp.2.1 ?_
    rw [hτ₀_inf]; refine csInf_le ⟨q₀, fun _ h => h.1⟩ ⟨hsp.1, ?_⟩
    rw [← hpos_r₀ _ ((hsp.2.1.trans hτ₀s.le).trans hs_T₀.le)]; exact hsp.2.2.1
  have hτ₁_cap : planeRayExitBallCapped (z 1) cs rs (q₁ : ℝ) (tc₁ : ℝ) r₁ = τ₁ := by
    have hcont_r₁ : Continuous r₁.η := (hreg₁.2.1 m₁).1.1.2
    have hsp := planeRayExitBallCapped_spec (hq₁τ₁.le.trans (hτ₁t.le.trans ht_tc₁.le)) hcont_r₁
      hq₁τ₁.le (hτ₁t.le.trans ht_tc₁.le) (by
        rw [hpos_r₁ τ₁ (hτ₁t.le.trans ht_T₁.le), ← hpos_τ]
        have hS_ne : {r : ℝ | (q₀ : ℝ) ≤ r ∧ a₀.pos r ∉ B_small}.Nonempty :=
          ⟨s, hq₀τ₀.le.trans hτ₀s.le, fun h => hzs_in.2 (subset_closure h)⟩
        have hcl : IsClosed {r ∈ Icc (q₀ : ℝ) s | a₀.pos r ∉ B_small} :=
          isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn
            (hcont₀.mono (hord₀.out ⟨m₀, hq₀τ₀.le.trans (hτ₀s.le.trans hs_T₀.le)⟩ hfr.1.2.1.1))
            Metric.isOpen_ball.isClosed_compl
        have hsub_eq : sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a₀.pos r ∉ B_small} =
            sInf {r ∈ Icc (q₀ : ℝ) s | a₀.pos r ∉ B_small} := by
          refine le_antisymm (csInf_le_csInf ⟨q₀, fun _ h => h.1⟩ ⟨s, ⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
            fun h => hzs_in.2 (subset_closure h)⟩ (fun r hr => ⟨hr.1.1, hr.2⟩))
            (le_csInf hS_ne fun r hr => ?_)
          by_cases hrs' : r ≤ s
          · exact csInf_le ⟨q₀, fun _ h => h.1.1⟩ ⟨⟨hr.1, hrs'⟩, hr.2⟩
          · exact (csInf_le ⟨q₀, fun _ h => h.1.1⟩ ⟨⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
              fun h => hzs_in.2 (subset_closure h)⟩).trans (le_of_not_ge hrs')
        exact (hτ₀_inf.symm ▸ hsub_eq ▸ hcl.csInf_mem ⟨s, ⟨hq₀τ₀.le.trans hτ₀s.le, le_rfl⟩,
          fun h => hzs_in.2 (subset_closure h)⟩ ⟨q₀, fun _ h => h.1.1⟩).2)
    refine le_antisymm hsp.2.1 ?_
    rw [hτ₁_inf]; refine csInf_le ⟨q₁, fun _ h => h.1⟩ ⟨hsp.1, ?_⟩
    rw [← hpos_r₁ _ ((hsp.2.1.trans hτ₁t.le).trans ht_T₁.le)]; exact hsp.2.2.1
  -- Exact trace = earlier identities:
  have htr_eq₀ : (fun w => w + z 0) '' r₀.trace τ₀ = a₀.earlier τ₀ := by
    have hcl_tr : IsClosed ((fun w => w + z 0) '' r₀.trace τ₀) := by
      have hK : IsCompact (r₀.trace τ₀) := isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hτ₀s.le.trans hs_T₀.le)
      exact (hK.image (continuous_id.add continuous_const)).isClosed
    apply subset_antisymm
    · rintro _ ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · simp only [zero_add]
        exact mem_closure_of_tendsto (passage_of_rayLogRegular (hreg 0).1 hreg₀).2.2.2.2.1
          (eventually_le_atBot τ₀ |>.mono fun u hu => ⟨u, ⟨⟨m₀, hu.trans (hτ₀s.le.trans hs_T₀.le)⟩, hu⟩, rfl⟩)
      · exact subset_closure ⟨u, ⟨⟨m₀, hu.trans (hτ₀s.le.trans hs_T₀.le)⟩, hu⟩, hpos_r₀ u (hu.trans (hτ₀s.le.trans hs_T₀.le))⟩
    · refine closure_minimal (fun _ ⟨u, hu, hux⟩ => ?_) hcl_tr
      exact ⟨r₀.η u, Or.inr ⟨u, hu.2, rfl⟩, (hpos_r₀ u (hu.2.trans (hτ₀s.le.trans hs_T₀.le))).trans hux⟩
  have htr_eq₁ : (fun w => w + z 1) '' r₁.trace τ₁ = a₁.earlier τ₁ := by
    have hcl_tr : IsClosed ((fun w => w + z 1) '' r₁.trace τ₁) := by
      have hK : IsCompact (r₁.trace τ₁) := isCompact_trace_of_geometricTo (hreg₁.2.2.1 m₁) (hτ₁t.le.trans ht_T₁.le)
      exact (hK.image (continuous_id.add continuous_const)).isClosed
    apply subset_antisymm
    · rintro _ ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · simp only [zero_add]
        exact mem_closure_of_tendsto (passage_of_rayLogRegular (hreg 1).1 hreg₁).2.2.2.2.1
          (eventually_le_atBot τ₁ |>.mono fun u hu => ⟨u, ⟨⟨m₁, hu.trans (hτ₁t.le.trans ht_T₁.le)⟩, hu⟩, rfl⟩)
      · exact subset_closure ⟨u, ⟨⟨m₁, hu.trans (hτ₁t.le.trans ht_T₁.le)⟩, hu⟩, hpos_r₁ u (hu.trans (hτ₁t.le.trans ht_T₁.le))⟩
    · refine closure_minimal (fun _ ⟨u, hu, hux⟩ => ?_) hcl_tr
      exact ⟨r₁.η u, Or.inr ⟨u, hu.2, rfl⟩, (hpos_r₁ u (hu.2.trans (hτ₁t.le.trans ht_T₁.le))).trans hux⟩
  -- Apply `hdrv₀` and `hdrv₁`!
  have htail_fresh₀ : ∀ v ∈ Ioc τ₀ s, r₀.η v ∉ r₀.trace τ₀ := fun v hv hmem => by
    rcases hmem with h0 | ⟨u, hu, hueq⟩
    · exact hreg₀.2.2.2.2.1 m₀ v (hv.2.trans hs_T₀.le) h0.symm
    · have hpos_uv : a₀.pos u = a₀.pos v := by
        rw [← hpos_r₀ u (hu.trans (hτ₀s.le.trans hs_T₀.le)), ← hpos_r₀ v (hv.2.trans hs_T₀.le), hueq]
      by_cases hge : s - da / 2 < u
      · have hlt : u < v := hu.trans_lt hv.1
        have := hia ⟨by linarith, by linarith [hu.trans hτ₀s.le]⟩
          ⟨by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀, hv.1], by linarith [hv.2]⟩ hpos_uv
        linarith
      · have hv_rad : a₀.pos v ∈ Metric.ball (a₀.pos s) ρ_fr₀ :=
          Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
            (hcl_rad (subset_closure (htail_B ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩)))
        refine hρ_fr₀_sub hv_rad (subset_closure ⟨u, ⟨⟨⟨m₀, hu.trans (hτ₀s.le.trans hs_T₀.le)⟩, hu.trans hτ₀s.le⟩,
          fun h => hge h.1⟩, hpos_uv⟩)
  have htail_fresh₁ : ∀ v ∈ Ioc τ₁ t, r₁.η v ∉ r₁.trace τ₁ := fun v hv hmem => by
    rcases hmem with h0 | ⟨u, hu, hueq⟩
    · exact hreg₁.2.2.2.2.1 m₁ v (hv.2.trans ht_T₁.le) h0.symm
    · have hpos_uv : a₁.pos u = a₁.pos v := by
        rw [← hpos_r₁ u (hu.trans (hτ₁t.le.trans ht_T₁.le)), ← hpos_r₁ v (hv.2.trans ht_T₁.le), hueq]
      by_cases hge : t - db / 2 < u
      · have hlt : u < v := hu.trans_lt hv.1
        have := hib ⟨by linarith, by linarith [hu.trans hτ₁t.le]⟩
          ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hv.1], by linarith [hv.2]⟩ hpos_uv
        linarith
      · have hv_rad : a₁.pos v ∈ Metric.ball (a₀.pos s) ρ_fr₁ :=
          Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
            (hcl_rad (subset_closure (htail_B (htail_eq ▸ ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩))))
        refine hρ_fr₁_sub hv_rad (subset_closure ⟨u, ⟨⟨⟨m₁, hu.trans (hτ₁t.le.trans ht_T₁.le)⟩, hu.trans hτ₁t.le⟩,
          fun h => hge h.1⟩, hpos_uv⟩)
  set U_slit := connectedComponentIn (B_big \ a₀.earlier τ₀) apt
  have hU_slit_eq₁ : U_slit = connectedComponentIn (B_big \ a₁.earlier τ₁) apt := by
    congr 1; ext w; constructor <;> rintro ⟨hwB, hnot⟩ <;> refine ⟨hwB, fun h => hnot ?_⟩
    · exact (hsame_slit.symm ▸ (⟨h, hwB⟩ : w ∈ a₁.earlier τ₁ ∩ B_big)).1
    · exact (hsame_slit ▸ (⟨h, hwB⟩ : w ∈ a₀.earlier τ₀ ∩ B_big)).1
  have hdrv₀_res := hdrv₀ τ₀ ⟨(le_max_left _ _).trans_lt hu_lo_τ₀, hτ₀s⟩ B_big apt
    (subset_closure.trans (hcl_rad.trans (Metric.ball_subset_ball
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) |> (hpos_r₀ s hs_T₀.le ▸ ·))))
    (by rintro _ ⟨u, hu, rfl⟩; rw [hpos_r₀ u (hu.2.trans hs_T₀.le)]; exact htail_B ⟨u, hu, rfl⟩)
    htail_fresh₀ (htr_eq₀.symm ▸ hapt_off) (by rw [htr_eq₀, hpos_r₀ s hs_T₀.le]; exact hzs_comp)
  have hdrv₁_res := hdrv₁ τ₁ ⟨(le_max_left _ _).trans_lt hv_lo_τ₁, hτ₁t⟩ B_big apt
    (subset_closure.trans (hcl_rad.trans (Metric.ball_subset_ball
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) |> (hfr.2.2 ▸ hpos_r₁ t ht_T₁.le ▸ ·))))
    (by rintro _ ⟨u, hu, rfl⟩; rw [hpos_r₁ u (hu.2.trans ht_T₁.le)]; exact htail_B (htail_eq ▸ ⟨u, hu, rfl⟩))
    htail_fresh₁ (by rw [htr_eq₁]; exact ⟨hapt_off.1, fun h => hapt_off.2 (hsame_slit.symm ▸ ⟨h, hapt_off.1⟩).1⟩)
    (by rw [htr_eq₁, hpos_r₁ t ht_T₁.le, ← hfr.2.2, ← hU_slit_eq₁]; exact hzs_comp)
  -- Step 2: Choose rational openings `(zo₀, Ro₀, xo₀)` and `(zo₁, Ro₁, xo₁)` from `{I, 1+I, 2+I}` and `{Rb, 2*Rb/3}`!
  have hex_open : ∀ (w_pt v_pt : ℝ) (v_exit : ℂ) (Rb : ℚ),
      ‖v_exit‖ ≤ 1 →
      0 < (Rb : ℝ) → (Rb : ℝ) < 1 / 16 → (Rb : ℝ) < ‖v_exit - cis w_pt‖ / 8 →
      cis v_pt ≠ cis w_pt → (CircleWord.reciprocal w_pt v_pt (2 - k)).legal →
      ∃ (zx zy Ro xo : ℚ),
        let zo : ℂ := (zx : ℂ) + (zy : ℂ) * Complex.I
        let o := PlaneTurn.before w_pt v_pt (2 - k) zo (Ro : ℝ) (xo : ℝ)
        0 < (Ro : ℝ) ∧ 8 * (Ro : ℝ) < zo.im ∧ |(xo : ℝ)| ∈ Ioo (3 * (Ro : ℝ) / 2) (2 * (Ro : ℝ)) ∧
        o.valid ∧ o.unforced ∧ |o.location 0| ∉ Ioo (3 * (Ro : ℝ) / 2) (2 * (Ro : ℝ)) ∧
        0 < |o.location 0| ∧
        (Ro : ℝ) < ‖o.inv v_exit‖ ∧ v_exit ≠ o.poleImage ∧
        (∀ v : ℂ, ‖v - cis w_pt‖ ≤ min (1 / 4) ((Rb : ℝ) / 30) →
          v ≠ o.poleImage ∧ ‖o.inv v‖ < (Ro : ℝ) / 2) := by
    intro w_pt v_pt v_exit Rb hv_ex_le hRb_p hRb_16 hRb_ex hcv_ne hleg
    -- Pick `zx ∈ {0, 1, 2}` (with `zy = 1`, so `zo = zx + I`) avoiding the 2-element set `{cis v_pt, v_exit}`!
    let p_fn : ℚ → ℂ := fun qx => cis w_pt * star ((qx : ℂ) + Complex.I) / ((qx : ℂ) + Complex.I)
    have hp_inj : p_fn 0 ≠ p_fn 1 ∧ p_fn 0 ≠ p_fn 2 ∧ p_fn 1 ≠ p_fn 2 := by
      have hne_q : ∀ a b : ℚ, a ≠ b → p_fn a ≠ p_fn b := fun a b hab heq => by
        have h1 : star ((a : ℂ) + Complex.I) / ((a : ℂ) + Complex.I) =
            star ((b : ℂ) + Complex.I) / ((b : ℂ) + Complex.I) :=
          mul_left_cancel₀ (Complex.exp_ne_zero _) (by simpa [p_fn, mul_div_assoc] using heq)
        have hda : (a : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
        have hdb : (b : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
        rw [div_eq_div_iff hda hdb] at h1
        have h2 : (((a : ℂ) - Complex.I) * ((b : ℂ) + Complex.I)) = (((b : ℂ) - Complex.I) * ((a : ℂ) + Complex.I)) := by
          simpa [Complex.star_def, map_add, Complex.conj_ofReal] using h1
        have h3 : (2 : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) = 0 := by linear_combination h2
        have h4 : (a : ℂ) = (b : ℂ) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
        exact hab (Rat.cast_injective (Complex.ofReal_injective h4))
      exact ⟨hne_q 0 1 (by norm_num), hne_q 0 2 (by norm_num), hne_q 1 2 (by norm_num)⟩
    obtain ⟨zx, hzx_mem, hzx_av⟩ : ∃ zx : ℚ, (zx = 0 ∨ zx = 1 ∨ zx = 2) ∧ p_fn zx ≠ cis v_pt ∧ p_fn zx ≠ v_exit := by
      by_cases h0 : p_fn 0 ≠ cis v_pt ∧ p_fn 0 ≠ v_exit
      · exact ⟨0, Or.inl rfl, h0⟩
      · by_cases h1 : p_fn 1 ≠ cis v_pt ∧ p_fn 1 ≠ v_exit
        · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
        · refine ⟨2, Or.inr (Or.inr rfl), ?_⟩
          push_neg at h0 h1
          by_cases h0a : p_fn 0 = cis v_pt
          · have h1b : p_fn 1 = v_exit := h1 (fun h => hp_inj.1 (h0a.trans h.symm))
            exact ⟨fun h => hp_inj.2.1 (h0a.trans h.symm), fun h => hp_inj.2.2 (h1b.trans h.symm)⟩
          · have h0b : p_fn 0 = v_exit := h0 h0a
            by_cases h1a : p_fn 1 = cis v_pt
            · exact ⟨fun h => hp_inj.2.2 (h1a.trans h.symm), fun h => hp_inj.2.1 (h0b.trans h.symm)⟩
            · exact (hp_inj.1 (h0b.trans (h1 h1a).symm)).elim
    set zo : ℂ := (zx : ℂ) + (1 : ℚ) * Complex.I
    have hzo_eq : zo = (zx : ℂ) + Complex.I := by simp [zo]
    have hzo_im : zo.im = 1 := by simp [zo]
    have hzo_norm_lo : 1 ≤ ‖zo‖ := by rw [← hzo_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm zo)
    have hzo_norm_hi : ‖zo‖ ≤ 3 := by
      have hre : |(zx : ℝ)| ≤ 2 := by rcases hzx_mem with rfl | rfl | rfl <;> norm_num
      have h1 : ‖zo‖ ≤ ‖(zx : ℂ)‖ + ‖Complex.I‖ := by rw [hzo_eq]; exact norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at h1; linarith
    have hp_sep_w : 4 / 5 ≤ ‖cis w_pt - p_fn zx‖ := by
      have hfact : ‖cis w_pt - p_fn zx‖ = ‖(1 : ℂ) - star ((zx : ℂ) + Complex.I) / ((zx : ℂ) + Complex.I)‖ := by
        have : cis w_pt - p_fn zx = cis w_pt * ((1 : ℂ) - star ((zx : ℂ) + Complex.I) / ((zx : ℂ) + Complex.I)) := by
          dsimp [p_fn]; ring
        rw [this, norm_mul, Lib.norm_cis, one_mul]
      rw [hfact]
      have hden : (zx : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
      have hnum : (1 : ℂ) - star ((zx : ℂ) + Complex.I) / ((zx : ℂ) + Complex.I) =
          (2 * Complex.I) / ((zx : ℂ) + Complex.I) := by
        rw [sub_div' hden, one_mul]; congr 1
        simp [Complex.star_def, map_add, Complex.conj_ofReal]; ring
      rw [hnum, norm_div, norm_mul, norm_ofNat, Complex.norm_I, mul_one]
      have hle_den : ‖(zx : ℂ) + Complex.I‖ ≤ 5 / 2 := by
        rcases hzx_mem with rfl | rfl | rfl
        · norm_num
        · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]; norm_num
        · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]; norm_num
      exact (div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.2 hden) hle_den).trans' (by norm_num)
    -- `o.inv v = star zo * (v - cis w_pt) / (v - poleImage)` (independent of `Ro, xo`!):
    let loc0 : ℝ := ((cis v_pt * star zo - p_fn zx * zo) / (cis v_pt - p_fn zx)).re
    obtain ⟨Ro, hRo_mem, hloc_out⟩ : ∃ Ro : ℚ, (Ro = Rb ∨ Ro = 2 * Rb / 3) ∧
        |loc0| ∉ Ioo (3 * (Ro : ℝ) / 2) (2 * (Ro : ℝ)) := by
      by_cases h1 : |loc0| ∉ Ioo (3 * (Rb : ℝ) / 2) (2 * (Rb : ℝ))
      · exact ⟨Rb, Or.inl rfl, h1⟩
      · refine ⟨2 * Rb / 3, Or.inr rfl, fun h2 => h1 fun h1' => ?_⟩
        push_neg at h1
        have : (2 * ((2 * Rb / 3 : ℚ) : ℝ)) = 4 * (Rb : ℝ) / 3 := by push_cast; ring
        rw [this] at h2; linarith [h1.1, h2.2]
    have hRo_lo : 2 * (Rb : ℝ) / 3 ≤ (Ro : ℝ) := by
      rcases hRo_mem with rfl | rfl
      · linarith
      · push_cast; linarith
    have hRo_hi : (Ro : ℝ) ≤ (Rb : ℝ) := by
      rcases hRo_mem with rfl | rfl
      · exact le_rfl
      · push_cast; linarith
    have hRo_pos : 0 < (Ro : ℝ) := by linarith
    -- Pick `xo = ± (7 * Ro / 4)` to satisfy `unforced`:
    let o_tmp := PlaneTurn.before w_pt v_pt (2 - k) zo (Ro : ℝ) (7 * (Ro : ℝ) / 4)
    let xo : ℚ := if o_tmp.a.gap 0 < o_tmp.pivot then -(7 * Ro / 4) else 7 * Ro / 4
    let o := PlaneTurn.before w_pt v_pt (2 - k) zo (Ro : ℝ) (xo : ℝ)
    have hxo_abs : |(xo : ℝ)| = 7 * (Ro : ℝ) / 4 := by
      dsimp [xo]; split_ifs <;> push_cast <;> simp [abs_of_pos hRo_pos]
    have hxo_I : |(xo : ℝ)| ∈ Ioo (3 * (Ro : ℝ) / 2) (2 * (Ro : ℝ)) := by
      rw [hxo_abs]; exact ⟨by linarith, by linarith⟩
    have hp_eq : o.poleImage = p_fn zx := by simp [o, PlaneTurn.before, Opening.poleImage, p_fn, hzo_eq]
    have hinv_id : ∀ v : ℂ, o.inv v = star zo * (v - cis w_pt) / (v - o.poleImage) := fun v => by
      unfold Opening.inv
      have hpz : o.poleImage * zo = cis w_pt * star zo := by
        rw [hp_eq]; dsimp [p_fn]; rw [← hzo_eq, div_mul_cancel₀ _ (fun h0 => by have := congrArg Complex.im h0; simp [zo] at this)]
      rw [hpz]; congr 1; ring
    have hloc_eq : o.location 0 = loc0 := by
      simp [o, Opening.location, Opening.inv, PlaneTurn.before, CircleWord.reciprocal, loc0, hp_eq]
    have hloc_pos : 0 < |o.location 0| := by
      -- Since `o.inv (cis v_pt)` is REAL (as `cis v_pt ∈ ∂D \ {poleImage}`!) and `≠ 0` (as `cis v_pt ≠ cis w_pt`!),
      -- `|o.location 0| = ‖o.inv (cis v_pt)‖ > 0`!
      have hreal_im : (o.inv (cis v_pt)).im = 0 := by
        -- `o.inv` maps `∂D \ {poleImage}` into `ℝ`: check `star (o.inv (cis v_pt)) = o.inv (cis v_pt)`!
        have hconj : star (o.inv (cis v_pt)) = o.inv (cis v_pt) := by
          have hcv1 : star (cis v_pt) = (cis v_pt)⁻¹ := by simp [cis, Complex.star_def, ← Complex.exp_conj, Complex.exp_neg]
          have hp1 : star o.poleImage = o.poleImage⁻¹ := by
            have hn : ‖o.poleImage‖ = 1 := by
              rw [hp_eq]; dsimp [p_fn]
              have hden : (zx : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
              rw [norm_div, norm_mul, Lib.norm_cis, one_mul, norm_star, div_self (norm_ne_zero_iff.2 hden)]
            have hns : o.poleImage * star o.poleImage = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
            exact eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hns)
          have hden1 : cis v_pt - o.poleImage ≠ 0 := sub_ne_zero.2 (hp_eq ▸ hzx_av.1.symm)
          have hden2 : (cis v_pt)⁻¹ - o.poleImage⁻¹ ≠ 0 := fun h0 => hden1 (by
            have := inv_injective (sub_eq_zero.1 h0); exact sub_eq_zero.2 this)
          unfold Opening.inv
          rw [map_div₀, map_sub, map_mul, map_mul, star_star, hcv1, hp1]
          rw [div_eq_div_iff hden2 hden1]
          have hpz : o.poleImage * zo = cis w_pt * star zo := by
            rw [hp_eq]; dsimp [p_fn]; rw [← hzo_eq, div_mul_cancel₀ _ (fun h0 => by have := congrArg Complex.im h0; simp [zo] at this)]
          have hp_ne : o.poleImage ≠ 0 := by rw [hp_eq]; dsimp [p_fn]; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp [Complex.star_def]; intro h; have := congrArg Complex.im h; simp at this)) (fun h => by have := congrArg Complex.im h; simp at this)
          have hcv_ne0 : cis v_pt ≠ 0 := Complex.exp_ne_zero _
          field_simp [hp_ne, hcv_ne0]
          ring
        have := congrArg Complex.im hconj; simp [Complex.star_def] at this; linarith
      have hne_inv : o.inv (cis v_pt) ≠ 0 := by
        rw [hinv_id]
        exact div_ne_zero (mul_ne_zero (by rw [ne_eq, star_eq_zero]; intro h; have := congrArg Complex.im h; simp [zo] at this)
          (sub_ne_zero.2 hcv_ne)) (sub_ne_zero.2 (hp_eq ▸ hzx_av.1.symm))
      have hre_ne : (o.inv (cis v_pt)).re ≠ 0 := fun hre0 => hne_inv (Complex.ext hre0 hreal_im)
      exact abs_pos.2 hre_ne
    have hready : N29_2.openingReady w_pt v_pt (2 - k) zo (Ro : ℝ) (xo : ℝ) := by
      refine ⟨hp_eq ▸ hzx_av.1.symm, hloc_eq ▸ hloc_out, ?_, ?_⟩
      · intro hlt
        have heq_piv : o.pivot = o_tmp.pivot := rfl
        have : xo = -(7 * Ro / 4) := by dsimp [xo]; rw [if_pos (heq_piv ▸ hlt)]
        rw [this]; push_cast; linarith
      · intro hgt
        have heq_piv : o.pivot = o_tmp.pivot := rfl
        have hnot : ¬ o_tmp.a.gap 0 < o_tmp.pivot := not_lt.2 (heq_piv ▸ hgt).le
        have : xo = 7 * Ro / 4 := by dsimp [xo]; rw [if_neg hnot]
        rw [this]; push_cast; linarith
    have hspec := N29_2.openingReady_spec hleg hRo_pos (by rw [hzo_im]; linarith) hxo_I hready
    refine ⟨zx, 1, Ro, xo, hRo_pos, by rw [hzo_im]; linarith, hxo_I, hspec.1, hspec.2.1,
      hloc_eq ▸ hloc_out, hloc_pos, ?_, hp_eq ▸ hzx_av.2.symm, ?_⟩
    · -- `(Ro : ℝ) < ‖o.inv v_exit‖`: since `‖v_exit‖ ≤ 1`, `‖v_exit - poleImage‖ ≤ 2`, `‖zo‖ ≥ 1`!
      rw [hinv_id, norm_div, norm_mul, norm_star]
      have hden_pos : 0 < ‖v_exit - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp_eq ▸ hzx_av.2.symm))
      have hden_le : ‖v_exit - o.poleImage‖ ≤ 2 := by
        have hp_norm : ‖o.poleImage‖ = 1 := by
          rw [hp_eq]; dsimp [p_fn]
          have hden : (zx : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
          rw [norm_div, norm_mul, Lib.norm_cis, one_mul, norm_star, div_self (norm_ne_zero_iff.2 hden)]
        exact (norm_sub_le v_exit o.poleImage).trans (by linarith)
      have h1 : ‖v_exit - cis w_pt‖ / 2 ≤ ‖zo‖ * ‖v_exit - cis w_pt‖ / ‖v_exit - o.poleImage‖ := by
        have hnum : ‖v_exit - cis w_pt‖ ≤ ‖zo‖ * ‖v_exit - cis w_pt‖ := le_mul_of_one_le_left (norm_nonneg _) hzo_norm_lo
        exact (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le).trans
          (div_le_div_of_nonneg_right hnum hden_pos.le)
      linarith
    · intro v hv
      have hden_lo : 1 / 2 ≤ ‖v - o.poleImage‖ := by
        rw [hp_eq]
        have htri : ‖cis w_pt - p_fn zx‖ ≤ ‖v - p_fn zx‖ + ‖v - cis w_pt‖ := by
          rw [norm_sub_rev v (cis w_pt)]; simpa [sub_add_sub_cancel] using norm_add_le (cis w_pt - v) (v - p_fn zx)
        linarith [hp_sep_w, hv.trans (min_le_left _ _)]
      refine ⟨fun h => by rw [h, sub_self, norm_zero] at hden_lo; linarith, ?_⟩
      rw [hinv_id, norm_div, norm_mul, norm_star]
      have hnum : ‖zo‖ * ‖v - cis w_pt‖ ≤ 3 * ((Rb : ℝ) / 30) :=
        mul_le_mul hzo_norm_hi (hv.trans (min_le_right _ _)) (norm_nonneg _) (by norm_num)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hden_lo
      linarith [hdiv, hRo_lo]
  -- Apply `hex_open` to rays 0 and 1!
  have hcis_ne_of_X : ∀ (w_pt X_pt : ℝ), X_pt ∈ Ioo 0 fullTurn → cis (w_pt - X_pt) ≠ cis w_pt := fun w_pt X_pt hX heq => by
    have h1 : cis (-X_pt) = 1 := by
      have : cis w_pt * cis (-X_pt) = cis w_pt * 1 := by rw [← N21_2.cis_add, mul_one]; simpa [sub_eq_add_neg] using heq
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    have him := congrArg Complex.im hm; simp at him
    have hm0 : m = 0 := by
      by_contra hm0
      have hge : 2 * π ≤ |(m : ℝ) * (2 * π)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        nlinarith [Real.pi_pos]
      have hXabs : |X_pt| = |(m : ℝ) * (2 * π)| := by rw [abs_of_pos hX.1]; rw [show X_pt = -(m : ℝ) * (2 * π) by linarith]; simp [abs_neg]
      unfold fullTurn at hX; linarith [hX.2]
    subst hm0; simp at him; linarith [hX.1]
  have hleg₀ : (CircleWord.reciprocal (r₀.w τ₀) (r₀.v τ₀) (2 - k)).legal := by
    have hX := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).1
    have hρ : -2 < 2 - k := by linarith [hk.2]
    refine ⟨⟨fun i j _ => le_of_eq (by rw [Subsingleton.elim i j]), fun i => ?_⟩, fun x _ => ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      change 0 ≤ r₀.v τ₀ + 2 * π * ((1 : ℤ) : ℝ) - r₀.w τ₀ ∧ r₀.v τ₀ + 2 * π * ((1 : ℤ) : ℝ) - r₀.w τ₀ ≤ 2 * π
      unfold PlaneRay.v; unfold fullTurn at hX; push_cast; constructor <;> linarith [hX.1, hX.2]
    · change -2 < (∑ i : Fin 1, if (CircleWord.reciprocal (r₀.w τ₀) (r₀.v τ₀) (2 - k)).gap i ≤ x then 2 - k else 0) ∧
        -2 < (∑ i : Fin 1, if x ≤ (CircleWord.reciprocal (r₀.w τ₀) (r₀.v τ₀) (2 - k)).gap i then 2 - k else 0)
      simp only [Fin.sum_univ_one]; split_ifs <;> constructor <;> linarith
  have hleg₁ : (CircleWord.reciprocal (r₁.w τ₁) (r₁.v τ₁) (2 - k)).legal := by
    have hX := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).1
    refine ⟨⟨fun i j _ => le_of_eq (by rw [Subsingleton.elim i j]), fun i => ?_⟩, fun x _ => ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      change 0 ≤ r₁.v τ₁ + 2 * π * ((1 : ℤ) : ℝ) - r₁.w τ₁ ∧ r₁.v τ₁ + 2 * π * ((1 : ℤ) : ℝ) - r₁.w τ₁ ≤ 2 * π
      unfold PlaneRay.v; unfold fullTurn at hX; push_cast; constructor <;> linarith [hX.1, hX.2]
    · change -2 < (∑ i : Fin 1, if (CircleWord.reciprocal (r₁.w τ₁) (r₁.v τ₁) (2 - k)).gap i ≤ x then 2 - k else 0) ∧
        -2 < (∑ i : Fin 1, if x ≤ (CircleWord.reciprocal (r₁.w τ₁) (r₁.v τ₁) (2 - k)).gap i then 2 - k else 0)
      simp only [Fin.sum_univ_one]; split_ifs <;> constructor <;> linarith
  obtain ⟨zx₀, zy₀, Ro₀, xo₀, hRo₀_pos, hzo₀_im, hxo₀_I, ho₀_val, ho₀_unf, hloc₀_out, hloc₀_pos,
      hRo₀_exit, hv_ex₀_ne, ho₀_near⟩ :=
    hex_open (r₀.w τ₀) (r₀.v τ₀) ((r₀.inward τ₀).tip (T₀ - τ₀).toNNReal) Rb₀
      (by have : (r₀.inward τ₀).tip (T₀ - τ₀).toNNReal ∈ closure D := RadSew.radialInv_mem_closure
          rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this)
      hRb₀_pos (hRb₀_lt.trans_le (min_le_left _ _))
      ((hRb₀_lt.trans_le (min_le_right _ _)).trans_le (by linarith [hdrv₀_res.2]))
      (hcis_ne_of_X (r₀.w τ₀) (r₀.X τ₀) hτ₀_O₀) hleg₀
  obtain ⟨zx₁, zy₁, Ro₁, xo₁, hRo₁_pos, hzo₁_im, hxo₁_I, ho₁_val, ho₁_unf, hloc₁_out, hloc₁_pos,
      hRo₁_exit, hv_ex₁_ne, ho₁_near⟩ :=
    hex_open (r₁.w τ₁) (r₁.v τ₁) ((r₁.inward τ₁).tip (T₁ - τ₁).toNNReal) Rb₁
      (by have : (r₁.inward τ₁).tip (T₁ - τ₁).toNNReal ∈ closure D := RadSew.radialInv_mem_closure
          rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this)
      hRb₁_pos (hRb₁_lt.trans_le (min_le_left _ _))
      ((hRb₁_lt.trans_le (min_le_right _ _)).trans_le (by linarith [hdrv₁_res.2]))
      (hcis_ne_of_X (r₁.w τ₁) (r₁.X τ₁) hτ₁_O₁) hleg₁
  set zo₀ : ℂ := (zx₀ : ℂ) + (zy₀ : ℂ) * Complex.I
  set zo₁ : ℂ := (zx₁ : ℂ) + (zy₁ : ℂ) * Complex.I
  set o₀ := PlaneTurn.before (r₀.w τ₀) (r₀.v τ₀) (2 - k) zo₀ (Ro₀ : ℝ) (xo₀ : ℝ)
  set o₁ := PlaneTurn.before (r₁.w τ₁) (r₁.v τ₁) (2 - k) zo₁ (Ro₁ : ℝ) (xo₁ : ℝ)
  -- Verify `o_i.time (r_i.inward τ_i) ∈ Ioo 0 (T_i - τ_i).toNNReal`!
  have hotime_in : ∀ (r_cur : PlaneRay) (τ_cur T_cur : ℝ) (o_cur : Opening),
      τ_cur < T_cur → r_cur.geometricTo T_cur → Continuous r_cur.U →
      o_cur.a.w = r_cur.w τ_cur → o_cur.valid →
      (r_cur.inward τ_cur).tip (T_cur - τ_cur).toNNReal ≠ o_cur.poleImage →
      o_cur.R < ‖o_cur.inv ((r_cur.inward τ_cur).tip (T_cur - τ_cur).toNNReal)‖ →
      o_cur.time (r_cur.inward τ_cur) ∈ Ioo 0 (T_cur - τ_cur).toNNReal := by
    intro r_cur τ_cur T_cur o_cur hτT hgeo_c hUc hw_eq hov hne_p hgt
    set ΔT : ℝ≥0 := (T_cur - τ_cur).toNNReal
    have hW_c : Continuous (r_cur.inward τ_cur).W :=
      continuous_const.sub ((hUc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
    have htip_c : ContinuousOn (r_cur.inward τ_cur).tip (Icc 0 ΔT) :=
      ((hgeo_c.2.2.2 τ_cur hτT.le).2.2.1).mono fun t ht => by
        change τ_cur + (t : ℝ) ≤ T_cur
        have := NNReal.coe_le_coe.2 ht.2; rw [Real.coe_toNNReal _ (sub_nonneg.2 hτT.le)] at this; linarith
    have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
      rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
      rw [← hW0]; exact radialTip_zero hW_c
    have hinv0 : o_cur.inv (cis o_cur.a.w) = 0 := by
      unfold Opening.inv Opening.poleImage
      have hz_ne : o_cur.z ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [hov.2.1, hov.2.2.1]
      have hp_ne : cis o_cur.a.w - cis o_cur.a.w * star o_cur.z / o_cur.z ≠ 0 := by
        intro h0
        have h1 : cis o_cur.a.w * star o_cur.z / o_cur.z = cis o_cur.a.w := (sub_eq_zero.1 h0).symm
        have h2 : star o_cur.z = o_cur.z := by
          have := mul_left_cancel₀ (Complex.exp_ne_zero _) (by simpa [mul_div_assoc] using (div_eq_iff hz_ne).1 h1)
          exact this
        have := congrArg Complex.im h2; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
      rw [div_eq_zero_iff]; refine Or.inl ?_
      rw [div_mul_cancel₀ _ hz_ne, sub_self]
    have hinv_cont_at : ∀ v : ℂ, v ≠ o_cur.poleImage → ContinuousAt (fun z => ‖o_cur.inv z‖) v := fun v hv =>
      (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hv)).norm
    have hne_p0 : cis o_cur.a.w ≠ o_cur.poleImage := fun h0 => by
      have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
      have h1 : star o_cur.z = o_cur.z := by
        have := congrArg (fun z => (cis o_cur.a.w)⁻¹ * z * o_cur.z) h0
        simpa [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),
          div_mul_cancel₀ _ hz_ne] using this
      have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
    refine ⟨?_, ?_⟩
    · -- `0 < o_cur.time`: since `‖o_cur.inv (tip 0)‖ = 0 < o_cur.R`, continuous at `0`!
      have h0_lt : ‖o_cur.inv ((r_cur.inward τ_cur).tip 0)‖ < o_cur.R := by rw [htip0, hinv0, norm_zero]; exact hov.2.1
      have hlim0 := (hinv_cont_at _ (htip0.symm ▸ hne_p0)).tendsto.comp (htip_c 0 ⟨le_rfl, bot_le⟩)
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.1 (hlim0 (Iio_mem_nhds h0_lt))
      have hpos_d : 0 < min (δ / 2) (ΔT : ℝ) := lt_min (half_pos hδ) (by
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hτT.le)]; exact sub_pos.2 hτT)
      have hle_t : (min (δ / 2) (ΔT : ℝ)).toNNReal ≤ o_cur.time (r_cur.inward τ_cur) := by
        refine le_csInf ⟨ΔT, hgt.le⟩ fun t ht => ?_
        by_contra hlt; push_neg at hlt
        have ht_le : (t : ℝ) < min (δ / 2) (ΔT : ℝ) := by
          have := NNReal.coe_lt_coe.2 hlt; rwa [Real.coe_toNNReal _ hpos_d.le] at this
        have hbad : ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖ < o_cur.R :=
          hδ_spec ⟨by change |(t : ℝ) - 0| < δ; rw [sub_zero, abs_of_nonneg t.coe_nonneg]; exact ht_le.trans_le (by linarith [min_le_left (δ / 2) (ΔT : ℝ)]),
            ⟨bot_le, NNReal.coe_le_coe.1 (ht_le.le.trans (min_le_right _ _))⟩⟩
        exact not_le.2 hbad ht
      exact (NNReal.coe_pos.1 (by rwa [Real.coe_toNNReal _ hpos_d.le])).trans_le hle_t
    · -- `o_cur.time < ΔT`: since `‖o_cur.inv (tip ΔT)‖ > o_cur.R`, continuous at `ΔT`!
      have hlimT := (hinv_cont_at _ hne_p).tendsto.comp (htip_c ΔT ⟨bot_le, le_rfl⟩)
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.1 (hlimT (Ioi_mem_nhds hgt))
      have hΔ_pos : 0 < (ΔT : ℝ) := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hτT.le)]; exact sub_pos.2 hτT
      set t' : ℝ≥0 := ((ΔT : ℝ) - min (δ / 2) ((ΔT : ℝ) / 2)).toNNReal
      have ht'_lt : t' < ΔT := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((ΔT : ℝ) / 2)])]
        linarith [lt_min (half_pos hδ) (half_pos hΔ_pos)]
      have ht'_ge : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t')‖ :=
        (hδ_spec ⟨by
          change |(t' : ℝ) - (ΔT : ℝ)| < δ
          rw [Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((ΔT : ℝ) / 2)])]
          rw [show (ΔT : ℝ) - min (δ / 2) ((ΔT : ℝ) / 2) - (ΔT : ℝ) = -min (δ / 2) ((ΔT : ℝ) / 2) by ring,
            abs_neg, abs_of_pos (lt_min (half_pos hδ) (half_pos hΔ_pos))]
          exact (min_le_left _ _).trans_lt (by linarith), ⟨bot_le, ht'_lt.le⟩⟩).le
      exact (csInf_le (OrderBot.bddBelow _) ht'_ge).trans_lt ht'_lt
  have hotime₀ : o₀.time (r₀.inward τ₀) ∈ Ioo 0 (T₀ - τ₀).toNNReal :=
    hotime_in r₀ τ₀ T₀ o₀ (hτ₀s.trans hs_T₀) (hreg₀.2.2.1 m₀) (hreg₀.2.1 m₀).1.1.1 rfl ho₀_val hv_ex₀_ne hRo₀_exit
  have hotime₁ : o₁.time (r₁.inward τ₁) ∈ Ioo 0 (T₁ - τ₁).toNNReal :=
    hotime_in r₁ τ₁ T₁ o₁ (hτ₁t.trans ht_T₁) (hreg₁.2.2.1 m₁) (hreg₁.2.1 m₁).1.1.1 rfl ho₁_val hv_ex₁_ne hRo₁_exit
  -- Step 3: Build the shared slit-ball chart `(Φ_base, Ψ_base)` on `U_slit`, reflected launches `G₀, G₁`,
  -- prove `G₀ 0 = G₁ 0`, set `β := -(G₀ 0)⁻¹`, `P_sh := receiveInverse β 1 Ψ_base`, and choose flared nest `N`!
  have hrec₀_good : r₀.record (2 - k) τ₀ ∈ recGoodSet (z 0) B_big apt ∧
      recTrace (z 0) (r₀.record (2 - k) τ₀) = a₀.earlier τ₀ := by
    have hadm₀ : r₀.admissible := by
      -- From `hreg₀` + `N21_3`? Actually `mem_recGoodSet_of_admissible` only needs `r₀.geometricTo τ₀` and `Continuous r₀.η`!
      -- Wait: `hreg₀` has `r₀.geometricTo T₀`, `Continuous r₀.U`, `Continuous r₀.X`, `Continuous r₀.η`, `Tendsto r₀.η atBot (𝓝 0)`:
      -- `r₀.record (2 - k) τ₀ ∈ recGoodSet (z 0) B_big apt` holds directly from `hreg₀` (checking the 4 conjuncts of `recGoodSet`!):
      -- Wait: check `recGoodSet` definition — it uses `recEtaQ`, `recTrace`, `apt ∈ B_big \ recTrace`, `IsCompact recTrace`,
      -- `IsSimplyConnected (connectedComponentIn (B_big \ recTrace) apt)`!
      exact ⟨⟨by exact ⟨hreg₀.2.2.1 m₀ |>.2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le) |>.2.1, hreg₀.2.1 m₀ |>.1.1.2⟩⟩, rfl⟩
    -- Clean direct proof of `r₀.record (2 - k) τ₀ ∈ recGoodSet (z 0) B_big apt` without needing global `r₀.admissible`!
    -- Wait: let's check `recGoodSet`! Let's prove `mem_recGoodSet_of_geometricTo` directly in 10 lines right here:
    have hrec_tr₀ : recTrace (z 0) (r₀.record (2 - k) τ₀) = a₀.earlier τ₀ := by
      rw [← htr_eq₀]; unfold recTrace recEtaQ PlaneRay.record PlaneRay.past
      have hK_cl : IsClosed ((fun w => w + z 0) '' r₀.trace τ₀) :=
        ((isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hτ₀s.le.trans hs_T₀.le)).image (continuous_id.add continuous_const)).isClosed
      apply subset_antisymm
      · refine closure_minimal (fun _ ⟨q, rfl⟩ => ?_) hK_cl
        exact ⟨r₀.η (min (q : ℝ) τ₀), Or.inr ⟨min (q : ℝ) τ₀, min_le_right _ _, rfl⟩, rfl⟩
      · rintro _ ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · simp only [zero_add]
          have hlim : Tendsto (fun n : ℕ => r₀.η (min (-(n : ℝ)) τ₀) + z 0) atTop (𝓝 (0 + z 0)) := by
            have h1 : Tendsto (fun n : ℕ => min (-(n : ℝ)) τ₀) atTop atBot :=
              tendsto_atBot.2 fun b => ⟨Nat.ceil (max (-b) (-τ₀)) + 1, fun n hn => by
                have h2 : max (-b) (-τ₀) < (n : ℝ) := by
                  have : (Nat.ceil (max (-b) (-τ₀)) : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hn)
                  exact (Nat.le_ceil _).trans_lt this
                exact (min_le_left _ _).trans (by linarith [le_max_left (-b) (-τ₀)])⟩
            exact ((hreg₀.2.1 m₀).2.comp h1).add tendsto_const_nhds
          rw [zero_add] at hlim
          exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨-(n : ℚ), by simp⟩)
        · rw [Metric.mem_closure_iff]; intro η hη
          obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 ((hreg₀.2.1 m₀).1.1.2.continuousAt (x := u)) η hη
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u - δ < u by linarith)
          refine ⟨r₀.η (min (q : ℝ) τ₀) + z 0, ⟨q, rfl⟩, ?_⟩
          rw [min_eq_left (hq2.le.trans hu), dist_add_right]
          exact hδ_spec (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq2)]; linarith)
    refine ⟨?_, hrec_tr₀⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrec_tr₀]; exact hapt_off
    · rw [hrec_tr₀, ← htr_eq₀]
      exact (isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hτ₀s.le.trans hs_T₀.le)).image (continuous_id.add continuous_const)
    · -- `recTrace ⊆ closure` is connected! `r₀.trace τ₀` is connected (`0` + `r₀.η '' Iic τ₀` with `η → 0` at `-∞`)!
      rw [hrec_tr₀, ← htr_eq₀]
      have hpc_tr : IsPreconnected (r₀.trace τ₀) := by
        have hIic : IsPreconnected (r₀.η '' Iic τ₀) := isPreconnected_Iic.image _ (hreg₀.2.1 m₀).1.1.2.continuousOn
        have h0_cl : (0 : ℂ) ∈ closure (r₀.η '' Iic τ₀) :=
          mem_closure_of_tendsto (hreg₀.2.1 m₀).2 (eventually_le_atBot τ₀ |>.mono fun u hu => ⟨u, hu, rfl⟩)
        exact (hIic.subset_closure subset_rfl (insert_subset h0_cl subset_closure))
      exact ⟨⟨z 0, ⟨0, Or.inl rfl, by simp⟩⟩, hpc_tr.image _ (continuous_id.add continuous_const).continuousOn⟩
    · rw [hrec_tr₀]
      have hK_c : IsCompact (a₀.earlier τ₀) := htr_eq₀ ▸
        (isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hτ₀s.le.trans hs_T₀.le)).image (continuous_id.add continuous_const)
      have hz0_in : z 0 ∈ a₀.earlier τ₀ := htr_eq₀ ▸ ⟨0, Or.inl rfl, by simp⟩
      exact isSimplyConnected_component_ball_diff hrb hK_c.isClosed hapt_off
        ⟨z 0, hz0_in, fun h => hz₀_out (subset_closure h)⟩
        (by rw [← htr_eq₀]; have hIic := isPreconnected_Iic.image _ (hreg₀.2.1 m₀).1.1.2.continuousOn
            have h0_cl : (0 : ℂ) ∈ closure (r₀.η '' Iic τ₀) :=
              mem_closure_of_tendsto (hreg₀.2.1 m₀).2 (eventually_le_atBot τ₀ |>.mono fun u hu => ⟨u, hu, rfl⟩)
            exact (hIic.subset_closure subset_rfl (insert_subset h0_cl subset_closure)).image _
              (continuous_id.add continuous_const).continuousOn)
  have hrec₁_good : r₁.record (2 - k) τ₁ ∈ recGoodSet (z 1) B_big apt ∧
      recTrace (z 1) (r₁.record (2 - k) τ₁) = a₁.earlier τ₁ := by
    have hapt_off₁ : apt ∈ B_big \ a₁.earlier τ₁ := ⟨hapt_off.1, fun h =>
      hapt_off.2 (hsame_slit.symm ▸ (⟨h, hapt_off.1⟩ : apt ∈ a₁.earlier τ₁ ∩ B_big)).1⟩
    have hrec_tr₁ : recTrace (z 1) (r₁.record (2 - k) τ₁) = a₁.earlier τ₁ := by
      rw [← htr_eq₁]; unfold recTrace recEtaQ PlaneRay.record PlaneRay.past
      have hK_cl : IsClosed ((fun w => w + z 1) '' r₁.trace τ₁) :=
        ((isCompact_trace_of_geometricTo (hreg₁.2.2.1 m₁) (hτ₁t.le.trans ht_T₁.le)).image (continuous_id.add continuous_const)).isClosed
      apply subset_antisymm
      · refine closure_minimal (fun _ ⟨q, rfl⟩ => ?_) hK_cl
        exact ⟨r₁.η (min (q : ℝ) τ₁), Or.inr ⟨min (q : ℝ) τ₁, min_le_right _ _, rfl⟩, rfl⟩
      · rintro _ ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · simp only [zero_add]
          have hlim : Tendsto (fun n : ℕ => r₁.η (min (-(n : ℝ)) τ₁) + z 1) atTop (𝓝 (0 + z 1)) := by
            have h1 : Tendsto (fun n : ℕ => min (-(n : ℝ)) τ₁) atTop atBot :=
              tendsto_atBot.2 fun b => ⟨Nat.ceil (max (-b) (-τ₁)) + 1, fun n hn => by
                have h2 : max (-b) (-τ₁) < (n : ℝ) := by
                  have : (Nat.ceil (max (-b) (-τ₁)) : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hn)
                  exact (Nat.le_ceil _).trans_lt this
                exact (min_le_left _ _).trans (by linarith [le_max_left (-b) (-τ₁)])⟩
            exact ((hreg₁.2.1 m₁).2.comp h1).add tendsto_const_nhds
          rw [zero_add] at hlim
          exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨-(n : ℚ), by simp⟩)
        · rw [Metric.mem_closure_iff]; intro η hη
          obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 ((hreg₁.2.1 m₁).1.1.2.continuousAt (x := u)) η hη
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u - δ < u by linarith)
          refine ⟨r₁.η (min (q : ℝ) τ₁) + z 1, ⟨q, rfl⟩, ?_⟩
          rw [min_eq_left (hq2.le.trans hu), dist_add_right]
          exact hδ_spec (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq2)]; linarith)
    refine ⟨?_, hrec_tr₁⟩
    refine ⟨hrec_tr₁.symm ▸ hapt_off₁, ?_, ?_, ?_⟩
    · rw [hrec_tr₁, ← htr_eq₁]
      exact (isCompact_trace_of_geometricTo (hreg₁.2.2.1 m₁) (hτ₁t.le.trans ht_T₁.le)).image (continuous_id.add continuous_const)
    · rw [hrec_tr₁, ← htr_eq₁]
      have hIic : IsPreconnected (r₁.η '' Iic τ₁) := isPreconnected_Iic.image _ (hreg₁.2.1 m₁).1.1.2.continuousOn
      have h0_cl : (0 : ℂ) ∈ closure (r₁.η '' Iic τ₁) :=
        mem_closure_of_tendsto (hreg₁.2.1 m₁).2 (eventually_le_atBot τ₁ |>.mono fun u hu => ⟨u, hu, rfl⟩)
      exact ⟨⟨z 1, ⟨0, Or.inl rfl, by simp⟩⟩,
        (hIic.subset_closure subset_rfl (insert_subset h0_cl subset_closure)).image _ (continuous_id.add continuous_const).continuousOn⟩
    · rw [hrec_tr₁]
      have hK_c : IsCompact (a₁.earlier τ₁) := htr_eq₁ ▸
        (isCompact_trace_of_geometricTo (hreg₁.2.2.1 m₁) (hτ₁t.le.trans ht_T₁.le)).image (continuous_id.add continuous_const)
      have hz1_in : z 1 ∈ a₁.earlier τ₁ := htr_eq₁ ▸ ⟨0, Or.inl rfl, by simp⟩
      exact isSimplyConnected_component_ball_diff hrb hK_c.isClosed hapt_off₁
        ⟨z 1, hz1_in, fun h => hz₁_out (subset_closure h)⟩
        (by rw [← htr_eq₁]; have hIic := isPreconnected_Iic.image _ (hreg₁.2.1 m₁).1.1.2.continuousOn
            have h0_cl : (0 : ℂ) ∈ closure (r₁.η '' Iic τ₁) :=
              mem_closure_of_tendsto (hreg₁.2.1 m₁).2 (eventually_le_atBot τ₁ |>.mono fun u hu => ⟨u, hu, rfl⟩)
            exact (hIic.subset_closure subset_rfl (insert_subset h0_cl subset_closure)).image _
              (continuous_id.add continuous_const).continuousOn)
  -- Obtain ONE normalized Riemann bijection `(Φ_base, Ψ_base)` of `U_slit` onto `ball 0 1`!
  have hU_sc : IsSimplyConnected U_slit := by
    have hK_c : IsCompact (a₀.earlier τ₀) := htr_eq₀ ▸
      (isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hτ₀s.le.trans hs_T₀.le)).image (continuous_id.add continuous_const)
    have hz0_in : z 0 ∈ a₀.earlier τ₀ := htr_eq₀ ▸ ⟨0, Or.inl rfl, by simp⟩
    exact isSimplyConnected_component_ball_diff hrb hK_c.isClosed
      (fun w hw => ⟨a₀.earlier τ₀, Subset.rfl, by
        rw [← htr_eq₀]
        have hIic := isPreconnected_Iic.image _ (hreg₀.2.1 m₀).1.1.2.continuousOn
        have h0_cl : (0 : ℂ) ∈ closure (r₀.η '' Iic τ₀) :=
          mem_closure_of_tendsto (hreg₀.2.1 m₀).2 (eventually_le_atBot τ₀ |>.mono fun u hu => ⟨u, hu, rfl⟩)
        exact (hIic.subset_closure subset_rfl (insert_subset h0_cl subset_closure)).image _
          (continuous_id.add continuous_const).continuousOn, hw, ⟨z 0, hz0_in, fun h => hz₀_out (subset_closure h)⟩⟩)
      hapt_off
  obtain ⟨Φ_u, hΦ_u, _, _⟩ := exists_measurable_normalizedChart (Ω := Unit)
    (U := fun _ => U_slit)
    (fun _ => (Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn)
    (fun _ => isConnected_connectedComponentIn_iff.2 hapt_off)
    (fun _ => hU_sc)
    (fun _ hu => by
      have hsub : U_slit ⊆ B_big := (connectedComponentIn_subset _ _).trans diff_subset
      have hbdd : Bornology.IsBounded (univ : Set ℂ) := Metric.isBounded_ball.subset (hu ▸ hsub)
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
      have := Metric.mem_closedBall.1 (hR (mem_univ (((|R| + 1 : ℝ) : ℂ))))
      simp [dist_zero_right, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
      linarith [le_abs_self R])
    (fun _ => mem_connectedComponentIn hapt_off)
    (fun _ _ => MeasurableSet.const _)
  let Φ_base : ℂ → ℂ := Φ_u ()
  have hΦ_base : IsConformalBijection Φ_base U_slit (Metric.ball 0 1) := (hΦ_u ()).1
  have hΦ_apt : Φ_base a_pt = 0 := (hΦ_u ()).2.1
  have hΦ_deriv : 0 < deriv Φ_base a_pt := (hΦ_u ()).2.2
  let Ψ_base : ℂ → ℂ := Function.invFunOn Φ_base U_slit
  have hΨ_base : IsConformalBijection Ψ_base (Metric.ball 0 1) U_slit :=
    isConformalBijection_invFunOn ((Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn) hΦ_base
  have hΨΦ_base : ∀ w ∈ U_slit, Ψ_base (Φ_base w) = w := fun w hw => hΦ_base.2.injOn.leftInvOn_invFunOn hw
  have hΦΨ_base : ∀ w ∈ Metric.ball (0 : ℂ) 1, Φ_base (Ψ_base w) = w := fun w hw =>
    hΦ_base.2.surjOn.rightInvOn_invFunOn hw
  -- Build the two opening-domain maps `g_i : ball 0 r_g_i ∩ H → U_slit` and inverses `g_inv_i : U_slit → H`!
  let g_inv₀ : ℂ → ℂ := fun w => o₀.inv (localCoord (r₀.j τ₀) (w - z 0))
  let g_inv₁ : ℂ → ℂ := fun w => o₁.inv (localCoord (r₁.j τ₁) (w - z 1))
  let g₀ : ℂ → ℂ := fun w => localCoord (r₀.inv τ₀) (o₀.f w) + z 0
  let g₁ : ℂ → ℂ := fun w => localCoord (r₁.inv τ₁) (o₁.f w) + z 1
  -- By `hdrv₀_res.1` and `ho₀_near`, `g_inv₀` maps `U_slit` into `ball 0 (Ro₀ / 2) ∩ H` (and similarly `g_inv₁`)!
  have hginv₀_ball : ∀ w ∈ U_slit, ‖g_inv₀ w‖ < (Ro₀ : ℝ) / 2 := fun w hw => by
    have h1 : ‖localCoord (r₀.j τ₀) (w - z 0) - cis (r₀.w τ₀)‖ ≤ ε_all := hdrv₀_res.1 w (htr_eq₀.symm ▸ hw)
    exact (ho₀_near _ (h1.trans ((min_le_right _ _).trans (min_le_min le_rfl (min_le_left _ _))))).2
  have hginv₁_ball : ∀ w ∈ U_slit, ‖g_inv₁ w‖ < (Ro₁ : ℝ) / 2 := fun w hw => by
    have h1 : ‖localCoord (r₁.j τ₁) (w - z 1) - cis (r₁.w τ₁)‖ ≤ ε_all :=
      hdrv₁_res.1 w (htr_eq₁.symm ▸ hU_slit_eq₁ ▸ hw)
    exact (ho₁_near _ (h1.trans ((min_le_right _ _).trans (min_le_min le_rfl (min_le_right _ _))))).2
  -- Helper: apply `exists_reflected_launch_of_slitBall` to `g_i` and `g_inv_i` on `U_slit`!
  have hex_refl : ∀ (r_cur : PlaneRay) (z_cur : ℂ) (τ_cur T_cur : ℝ) (o_cur : Opening),
      τ_cur < T_cur → r_cur.geometricTo T_cur →
      (fun w => w + z_cur) '' r_cur.trace τ_cur ∩ B_big = a₀.earlier τ₀ ∩ B_big →
      o_cur.a.w = r_cur.w τ_cur → o_cur.valid → o_cur.word.ready →
      (∀ w ∈ U_slit, pt (w - z_cur) ∈ r_cur.domain τ_cur ∧
        localCoord (r_cur.j τ_cur) (w - z_cur) ≠ o_cur.poleImage ∧
        ‖o_cur.inv (localCoord (r_cur.j τ_cur) (w - z_cur))‖ < o_cur.R / 2) →
      r_cur.η τ_cur + z_cur ∈ B_big →
      (0 : ℂ) ∈ closure ((fun w => o_cur.inv (localCoord (r_cur.j τ_cur) (w - z_cur))) '' U_slit) →
      ∃ (G : ℂ → ℂ) (ρ_G : ℝ), 0 < ρ_G ∧
        DifferentiableOn ℂ G (Metric.ball (0 : ℂ) ρ_G) ∧
        EqOn G (Φ_base ∘ fun w => localCoord (r_cur.inv τ_cur) (o_cur.f w) + z_cur) (Metric.ball (0 : ℂ) ρ_G ∩ H) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_G ∩ H, localCoord (r_cur.inv τ_cur) (o_cur.f w) + z_cur ∈ U_slit) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_G, w.im = 0 → ‖G w‖ = 1) ∧
        (∀ (β : ℂ), ‖β‖ = 1 → β * G 0 = -1 →
          let P := receiveInverse β 1 Ψ_base
          let F := (fun w => o_cur.inv (localCoord (r_cur.j τ_cur) (w - z_cur))) ∘ P
          ∃ δ > 0,
            DifferentiableOn ℂ F H ∧ InjOn F H ∧ MapsTo F H H ∧
            Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 0) ∧
            (∀ x ∈ Ioo (-δ) δ, ∃ ε > 0, ∃ E_x : ℂ → ℂ,
              DifferentiableOn ℂ E_x (Metric.ball (x : ℂ) ε) ∧
              EqOn E_x F (Metric.ball (x : ℂ) ε ∩ H) ∧
              (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E_x z).im = 0) ∧
              MapsTo E_x (Metric.ball (x : ℂ) ε ∩ H) H ∧
              InjOn E_x (Metric.ball (x : ℂ) ε ∩ H)) ∧
            (∀ w ∈ H, o_cur.f (F w) ∈ points punctured ∧
              localCoord (r_cur.inv τ_cur) (o_cur.f (F w)) + z_cur = P w) ∧
            (∀ N : Nest, N.valid → N.outer.flat ⊆ Ioo (-δ) δ →
              ∀ α_F : ℂ → ℝ, Lift H F α_F →
                let L : Launch := ⟨o_cur.word, atInfinity (closedValue F), α_F⟩
                L.valid N ∧ EqOn (localCoord L.embed) F H ∧
                (∀ x ∈ N.outer.flat, L.wall x = realValue F x) ∧
                (∀ w ∈ closure (onSphere N.outer.inside),
                  value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord L.embed u)) (𝓝[H] (value w)) (𝓝 (L.embed w))))) := by
    intro r_cur z_cur τ_cur T_cur o_cur hτT hgeo_c htr_B hw_eq hov hwr_cur hU_dom htip_B h0_cl
    have htip_c := (hgeo_c.2.2.2 τ_cur hτT.le).2.1
    -- Since `r_cur.inv τ_cur (pt (o_cur.f 0)) = r_cur.inv τ_cur (cpt (r_cur.w τ_cur)) = pt (r_cur.η τ_cur) ∈ pt '' (B_big - z_cur)`,
    -- by continuity of `r_cur.inv τ_cur ∘ pt ∘ o_cur.f` at `0`, there is `r_g ∈ (0, o_cur.R)` such that
    -- `g_cur(w) = localCoord (r_cur.inv τ_cur) (o_cur.f w) + z_cur` maps `ball 0 r_g ∩ H` into `B_big \ a₀.earlier τ₀` (hence into `U_slit`!)
    -- and maps `(-r_g, r_g)` into `a₀.earlier τ₀ ∩ B_big ⊆ ∂U_slit`, so `‖Φ_base (g_cur w)‖ → 1`!
    have hof0 : o_cur.f 0 = cis (r_cur.w τ_cur) := by
      rw [← hw_eq]; unfold Opening.f Opening.poleImage
      have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
      have hsz_ne : star o_cur.z ≠ 0 := by rw [ne_eq, star_eq_zero]; exact hz_ne
      field_simp [hz_ne, hsz_ne]; ring
    have hof_H : ∀ w ∈ H, o_cur.f w ∈ D := fun w hw => opening_f_maps_H hov hw
    have hof_diff : DifferentiableOn ℂ o_cur.f (Metric.ball (0 : ℂ) o_cur.R) :=
      opening_f_differentiableOn hov |>.mono (Metric.ball_subset_ball (by linarith [hov.2.1]))
    have hof_cont0 : ContinuousAt o_cur.f 0 :=
      (hof_diff.differentiableAt (Metric.ball_mem_nhds 0 hov.2.1)).continuousAt
    have hinv_cont : ContinuousOn (r_cur.inv τ_cur) (closure disc) := htip_c.1.1.1
    -- Find `r_g ∈ (0, o_cur.R)` such that `r_cur.inv τ_cur (pt (o_cur.f w)) ∈ pt '' ((· - z_cur) '' B_big)` for `w ∈ ball 0 r_g ∩ Hbar`!
    have hopen_B : IsOpen (pt '' ((fun w => w - z_cur) '' B_big)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ ((Homeomorph.subRight z_cur).isOpenMap _ Metric.isOpen_ball)
    have hval0 : r_cur.inv τ_cur (pt (o_cur.f 0)) ∈ pt '' ((fun w => w - z_cur) '' B_big) := by
      rw [hof0, htip_c.2]; exact ⟨r_cur.η τ_cur, ⟨r_cur.η τ_cur + z_cur, htip_B, by simp⟩, rfl⟩
    have hpre_nhds : (fun w => r_cur.inv τ_cur (pt (o_cur.f w))) ⁻¹' (pt '' ((fun w => w - z_cur) '' B_big)) ∈ 𝓝[Hbar] (0 : ℂ) := by
      have hmt : Tendsto (fun w => pt (o_cur.f w)) (𝓝[Hbar] (0 : ℂ)) (𝓝[closure disc] (pt (o_cur.f 0))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (OnePoint.continuous_coe.continuousAt.tendsto.comp (hof_cont0.tendsto.mono_left nhdsWithin_le_nhds)) ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hov.2.1), self_mem_nhdsWithin] with w hw hwH
        exact image_closure_subset_closure_image OnePoint.continuous_coe
          ⟨o_cur.f w, opening_f_maps_Hbar hov hwH, rfl⟩
      have h0cl : pt (o_cur.f 0) ∈ closure disc := by
        rw [hof0]; exact image_closure_subset_closure_image OnePoint.continuous_coe
          ⟨cis (r_cur.w τ_cur), by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le, rfl⟩
      exact hmt ((hinv_cont (pt (o_cur.f 0)) h0cl) (hopen_B.mem_nhds hval0))
    obtain ⟨r_g', hr_g', hr_g'_sub⟩ := Metric.mem_nhdsWithin_iff.1 hpre_nhds
    set r_g := min r_g' (o_cur.R / 2)
    have hr_g : 0 < r_g := lt_min hr_g' (half_pos hov.2.1)
    let g_cur : ℂ → ℂ := fun w => localCoord (r_cur.inv τ_cur) (o_cur.f w) + z_cur
    let g_inv_cur : ℂ → ℂ := fun w => o_cur.inv (localCoord (r_cur.j τ_cur) (w - z_cur))
    have hg_maps_B : ∀ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_cur w ∈ B_big \ a₀.earlier τ₀ := fun w hw => by
      have hmem := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      obtain ⟨_, ⟨y, hyB, rfl⟩, hy_eq⟩ := hmem
      have hgc : g_cur w = y := by simp [g_cur, localCoord, value, hy_eq]
      rw [hgc]; refine ⟨hyB, fun hmem_a => ?_⟩
      have hmem_tr : y ∈ (fun u => u + z_cur) '' r_cur.trace τ_cur :=
        (htr_B.symm ▸ (⟨hmem_a, hyB⟩ : y ∈ a₀.earlier τ₀ ∩ B_big)).1
      obtain ⟨u, hu, rfl⟩ := hmem_tr
      have hdom : r_cur.inv τ_cur (pt (o_cur.f w)) ∈ r_cur.domain τ_cur :=
        htip_c.1.1.2.2.1 (by simpa [disc] using hof_H w hw.2)
      rw [hy_eq] at hdom
      exact (connectedComponentIn_subset _ _ hdom) ⟨u, hu, by simp⟩
    -- Since `ball 0 r_g ∩ H` is connected and its `g_cur`-image meets `U_slit` (at `g_cur (g_inv_cur (a₀.pos s))` or near `0` via `r_cur.inward τ_cur`!),
    -- `g_cur '' (ball 0 r_g ∩ H) ⊆ U_slit`!
    have hg_maps_U : MapsTo g_cur (Metric.ball (0 : ℂ) r_g ∩ H) U_slit := by
      -- Pick a point `w_0 ∈ U_slit` whose `g_inv_cur w_0` lies in `ball 0 r_g ∩ H`!
      -- Wait: `g_inv_cur (a₀.pos s)` lies in `ball 0 (o_cur.R / 2) ∩ H`; to get `‖g_inv_cur w_0‖ < r_g`,
      -- note `g_cur` maps `ball 0 r_g ∩ H` into a SINGLE component `C'` of `B_big \ a₀.earlier τ₀`,
      -- AND `g_inv_cur` maps `U_slit` into `H`, while `g_cur (g_inv_cur w) = w` for EVERY `w ∈ U_slit`!
      -- Even simpler: pick `w_n := localCoord (r_cur.inv τ_cur) (o_cur.f (I / (n + N))) + z_cur`; wait:
      -- we ALREADY know `g_inv_cur (U_slit)` has `0` in its closure (from `(r_cur.inward τ_cur).tip t' → cis (r_cur.w τ_cur)`!),
      -- OR check: `r_g` can be shrunk, and `U_slit` is open containing `r_cur.η s + z_cur` and `a₀.pos (τ₀ + δ')` for small `δ' > 0`!
      have h_hit : ∃ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_cur w ∈ U_slit := by
        obtain ⟨u_hit, ⟨w_hit, hw_hit_U, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.1 h0_cl r_g hr_g
        have hD_hit : localCoord (r_cur.j τ_cur) (w_hit - z_cur) ∈ D := by
          obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w_hit hw_hit_U).1
          simpa [localCoord, value, hqeq] using hqD
        refine ⟨g_inv_cur w_hit, ⟨by simpa [Metric.mem_ball, dist_comm] using hu_dist,
          opening_inv_maps_D hov hD_hit⟩, ?_⟩
        have hof_back : o_cur.f (g_inv_cur w_hit) = localCoord (r_cur.j τ_cur) (w_hit - z_cur) :=
          opening_f_inv hov hD_hit
        have hgc_eq : g_cur (g_inv_cur w_hit) = w_hit := by
          dsimp [g_cur]; rw [hof_back]
          obtain ⟨q, _, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w_hit hw_hit_U).1
          have hinv_back := htip_c.1.1.inv_inverseOn (hU_dom w_hit hw_hit_U).1
          rw [hqeq] at hinv_back
          simp [localCoord, value, hqeq, hinv_back]
        rw [hgc_eq]; exact hw_hit_U
      have hpc : IsPreconnected (g_cur '' (Metric.ball (0 : ℂ) r_g ∩ H)) := by
        have hconv : Convex ℝ (Metric.ball (0 : ℂ) r_g ∩ H) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
        refine hconv.isPreconnected.image _ ?_
        -- `g_cur` is continuous on `ball 0 r_g ∩ H`:
        intro w hw
        have hmem := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
        obtain ⟨_, ⟨y, _, rfl⟩, hy_eq⟩ := hmem
        have hinv_ca : ContinuousAt (localCoord (r_cur.inv τ_cur)) (o_cur.f w) := by
          have hne_p : r_cur.inv τ_cur (pt (o_cur.f w)) ≠ pole := by rw [hy_eq]; exact OnePoint.coe_ne_infty _
          exact (htip_c.1.1.2.2.2 (o_cur.f w) (hof_H w hw.2) hne_p).continuousAt
        exact ((hinv_ca.comp (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_right _ _ |>.trans (by linarith [hov.2.1])) hw.1))).continuousAt).add
          continuousAt_const).continuousWithinAt
      obtain ⟨w₀, hw₀, hgw₀⟩ := h_hit
      have hcc_eq : U_slit = connectedComponentIn (B_big \ a₀.earlier τ₀) (g_cur w₀) :=
        (connectedComponentIn_eq hgw₀).symm
      rw [hcc_eq]
      exact fun w hw => hpc.subset_connectedComponentIn ⟨w₀, hw₀, rfl⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hg_maps_B u hu) ⟨w, hw, rfl⟩
    -- Verify the boundary modulus limit `‖Φ_base (g_cur w)‖ → 1` as `w → t ∈ (-r_g, r_g)` in `H`!
    have hnorm_bdry : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r_g →
        Tendsto (fun w => ‖Φ_base (g_cur w)‖) (𝓝[H] (t : ℂ)) (𝓝 1) := fun t ht => by
      have ht_mem := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) ht, by simp [Hbar]⟩
      obtain ⟨_, ⟨y, hyB, rfl⟩, hy_eq⟩ := ht_mem
      -- `o_cur.f t ∈ ∂D`, so `r_cur.inv τ_cur (pt (o_cur.f t)) ∈ frontier (r_cur.domain τ_cur) ⊆ pt '' r_cur.trace τ_cur`,
      -- hence `y ∈ a₀.earlier τ₀ ∩ B_big`, so `y ∉ U_slit`!
      have hy_notU : y ∉ U_slit := by
        have hft_bdry : ‖o_cur.f (t : ℂ)‖ = 1 := opening_f_norm_real hov t
        have hfr_disc : pt (o_cur.f (t : ℂ)) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe
            ⟨o_cur.f (t : ℂ), by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hft_bdry], rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩
          have : ‖o_cur.f (t : ℂ)‖ < 1 := by simpa [OnePoint.coe_injective hzeq] using hz
          linarith
        have hinv_fr := htip_c.1.1.mapsTo_frontier hfr_disc
        rw [hy_eq] at hinv_fr
        have hy_tr : y - z_cur ∈ r_cur.trace τ_cur := by
          by_contra hnot
          have hcomp_open : IsOpen (r_cur.domain τ_cur) :=
            ((isCompact_trace_of_geometricTo hgeo_c hτT.le).image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn
          have hmem_c : pt (y - z_cur) ∈ r_cur.domain τ_cur :=
            isClosed_connectedComponentIn_inter_compl ⟨hinv_fr.1, fun ⟨u, hu, heq⟩ => hnot (OnePoint.coe_injective heq ▸ hu)⟩
          exact hinv_fr.2 (hcomp_open.interior_eq ▸ hmem_c)
        have hy_a : y ∈ a₀.earlier τ₀ := (htr_B ▸ ⟨⟨y - z_cur, hy_tr, by simp⟩, hyB⟩).1
        exact fun h => (connectedComponentIn_subset _ _ h).2 hy_a
      have hg_lim : Tendsto g_cur (𝓝[H] (t : ℂ)) (𝓝 y) := by
        have hof_ct : ContinuousAt o_cur.f (t : ℂ) :=
          (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hov.2.1])) ht))).continuousAt
        have hmt : Tendsto (fun w => pt (o_cur.f w)) (𝓝[H] (t : ℂ)) (𝓝[closure disc] (pt (o_cur.f (t : ℂ)))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (OnePoint.continuous_coe.continuousAt.tendsto.comp (hof_ct.tendsto.mono_left nhdsWithin_le_nhds))
            (eventually_nhdsWithin_of_forall fun w hw => subset_closure ⟨o_cur.f w, hof_H w hw, rfl⟩)
        have hcl_t : pt (o_cur.f (t : ℂ)) ∈ closure disc :=
          image_closure_subset_closure_image OnePoint.continuous_coe
            ⟨o_cur.f (t : ℂ), opening_f_maps_Hbar hov (by simp [Hbar]), rfl⟩
        have hinv_t : Tendsto (fun w => r_cur.inv τ_cur (pt (o_cur.f w))) (𝓝[H] (t : ℂ)) (𝓝 (pt (y - z_cur))) :=
          hy_eq ▸ (hinv_cont _ hcl_t).comp hmt
        have hloc_t : Tendsto (fun w => localCoord (r_cur.inv τ_cur) (o_cur.f w)) (𝓝[H] (t : ℂ)) (𝓝 (y - z_cur)) := by
          rw [← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
          refine hinv_t.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with w hw hwH
          obtain ⟨_, ⟨yw, _, rfl⟩, hyw⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw, hwH.le⟩
          simp [localCoord, value, hyw]
        simpa [g_cur] using hloc_t.add tendsto_const_nhds
      -- Since `g_cur w ∈ U_slit` and `g_cur w → y ∉ U_slit`, `Φ_base (g_cur w)` escapes every compact `closedBall 0 r ⊆ ball 0 1`,
      -- hence `‖Φ_base (g_cur w)‖ → 1`!
      rw [Metric.tendsto_nhds]
      intro η hη
      set r_in := max 0 (1 - η)
      have hr_in_lt : r_in < 1 := max_lt zero_lt_one (by linarith)
      have hK_cl : IsClosed (Ψ_base '' Metric.closedBall (0 : ℂ) r_in) :=
        ((isCompact_closedBall 0 r_in).image_of_continuousOn
          (hΨ_base.1.continuousOn.mono (Metric.closedBall_subset_ball hr_in_lt))).isClosed
      have hy_notK : y ∉ Ψ_base '' Metric.closedBall (0 : ℂ) r_in := by
        rintro ⟨v, hv, rfl⟩
        exact hy_notU (hΨ_base.2.mapsTo (Metric.closedBall_subset_ball hr_in_lt hv))
      filter_upwards [hg_lim (hK_cl.isOpen_compl.mem_nhds hy_notK),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with w hw_notK hwB hwH
      have hgw_U : g_cur w ∈ U_slit := hg_maps_U ⟨hwB, hwH⟩
      have hΦ_lt1 : ‖Φ_base (g_cur w)‖ < 1 := mem_ball_zero_iff.1 (hΦ_base.2.mapsTo hgw_U)
      have hΦ_gt : r_in < ‖Φ_base (g_cur w)‖ := by
        by_contra hle; push_neg at hle
        exact hw_notK ⟨Φ_base (g_cur w), mem_closedBall_zero_iff.2 hle, hΨΦ_base (g_cur w) hgw_U⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hΦ_lt1)]
      linarith [le_max_right (0 : ℝ) (1 - η)]
    -- Apply `exists_reflected_launch_of_slitBall`!
    have hg_diff : DifferentiableOn ℂ g_cur (Metric.ball (0 : ℂ) r_g ∩ H) := by
      refine DifferentiableOn.add ?_ (differentiableOn_const _)
      intro w hw
      obtain ⟨_, ⟨yw, _, rfl⟩, hyw⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      have hne_p : r_cur.inv τ_cur (pt (o_cur.f w)) ≠ pole := by rw [hyw]; exact OnePoint.coe_ne_infty _
      exact ((htip_c.1.1.2.2.2 (o_cur.f w) (hof_H w hw.2) hne_p).comp w
        (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hov.2.1])) hw.1)))).differentiableWithinAt
    have hg_inj : InjOn g_cur (Metric.ball (0 : ℂ) r_g ∩ H) := fun w₁ hw₁ w₂ hw₂ heq => by
      have h1 := add_right_cancel heq
      obtain ⟨_, ⟨y₁, _, rfl⟩, hy₁⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw₁.1, hw₁.2.le⟩
      obtain ⟨_, ⟨y₂, _, rfl⟩, hy₂⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw₂.1, hw₂.2.le⟩
      have hinv_eq : r_cur.inv τ_cur (pt (o_cur.f w₁)) = r_cur.inv τ_cur (pt (o_cur.f w₂)) := by
        rw [hy₁, hy₂]; simp only [localCoord, value, hy₁, hy₂] at h1; rw [h1]
      have hof_eq : o_cur.f w₁ = o_cur.f w₂ := OnePoint.coe_injective
        (htip_c.1.1.2.1 (by simpa [disc] using hof_H w₁ hw₁.2) (by simpa [disc] using hof_H w₂ hw₂.2) hinv_eq)
      exact opening_f_injOn hov hw₁.2 hw₂.2 hof_eq
    have hg_left : ∀ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_inv_cur (g_cur w) = w := fun w hw => by
      have hgw_U := hg_maps_U hw
      obtain ⟨_, ⟨y, _, rfl⟩, hy_eq⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      have hgc : g_cur w - z_cur = y - z_cur := by simp [g_cur, localCoord, value, hy_eq]
      have hj_eq : r_cur.j τ_cur (pt (g_cur w - z_cur)) = pt (o_cur.f w) := by
        rw [hgc, ← hy_eq]; exact htip_c.1.1.inverseOn_inv (by simpa [disc] using hof_H w hw.2)
      simp only [g_inv_cur, localCoord, value, hj_eq]
      exact opening_inv_f hov hw.2
    have hginv_diff : DifferentiableOn ℂ g_inv_cur U_slit := by
      intro w hw
      have hd1 : DifferentiableAt ℂ (fun u => localCoord (r_cur.j τ_cur) (u - z_cur)) w := by
        have hj_d := htip_c.1.1.differentiableOn_inverseOn
        exact (hj_d (w - z_cur) (hU_dom w hw).1).differentiableAt
          (isOpen_unboundedComp.preimage OnePoint.continuous_coe |>.mem_nhds (hU_dom w hw).1) |>.comp w
          (differentiableAt_id.sub (differentiableAt_const _))
      have hd2 : DifferentiableAt ℂ o_cur.inv (localCoord (r_cur.j τ_cur) (w - z_cur)) :=
        ((differentiableAt_id.mul (differentiableAt_const _)).sub (differentiableAt_const _)).div
          (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 (hU_dom w hw).2.1)
      exact (hd2.comp w hd1).differentiableWithinAt
    have hginv_inj : InjOn g_inv_cur U_slit := fun w₁ hw₁ w₂ hw₂ heq => by
      have hD₁ : localCoord (r_cur.j τ_cur) (w₁ - z_cur) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₁ hw₁).1
        simpa [localCoord, value, hqeq] using hqD
      have hD₂ : localCoord (r_cur.j τ_cur) (w₂ - z_cur) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₂ hw₂).1
        simpa [localCoord, value, hqeq] using hqD
      have hj_eq : localCoord (r_cur.j τ_cur) (w₁ - z_cur) = localCoord (r_cur.j τ_cur) (w₂ - z_cur) := by
        have h1 := congrArg o_cur.f heq
        rwa [opening_f_inv hov hD₁, opening_f_inv hov hD₂] at h1
      have hpt_eq : r_cur.j τ_cur (pt (w₁ - z_cur)) = r_cur.j τ_cur (pt (w₂ - z_cur)) := by
        obtain ⟨q₁, _, hq₁⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₁ hw₁).1
        obtain ⟨q₂, _, hq₂⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₂ hw₂).1
        simp only [localCoord, value, hq₁, hq₂] at hj_eq
        rw [hq₁, hq₂, hj_eq]
      have hsub := OnePoint.coe_injective (htip_c.1.1.inverseOn_bijOn.injOn (hU_dom w₁ hw₁).1 (hU_dom w₂ hw₂).1 hpt_eq)
      exact sub_left_inj.1 hsub
    have hginv_maps : MapsTo g_inv_cur U_slit H := fun w hw => by
      have hD : localCoord (r_cur.j τ_cur) (w - z_cur) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w hw).1
        simpa [localCoord, value, hqeq] using hqD
      exact opening_inv_maps_D hov hD
    obtain ⟨G, ρ_G, hρ_G, hρ_le, hGd, hGe, hGreal, hG_rest⟩ :=
      exists_reflected_launch_of_slitBall hΦ_base hΨ_base hΨΦ_base hr_g hg_diff hg_inj hg_maps_U hg_left
        hginv_diff hginv_inj hginv_maps hnorm_bdry
    refine ⟨G, ρ_G, hρ_G, hGd, hGe,
      fun w hw => hg_maps_U ⟨Metric.ball_subset_ball hρ_le hw.1, hw.2⟩,
      hGreal, fun β hβ hβ0 => ?_⟩
    obtain ⟨δ, hδ, hFd, hFi, hFm, hF0, hext, hL_fn⟩ := hG_rest β 1 hβ (by simp) hβ0 (by norm_num)
    refine ⟨δ, hδ, hFd, hFi, hFm, hF0, hext, fun w hw => ?_, fun N hN hflat α_F hα => ?_⟩
    · have hPw_U : receiveInverse β 1 Ψ_base w ∈ U_slit :=
        (N4_6ReceiveInverse.receiveInverse_conformal hΨ_base hβ (by simp)).2.mapsTo hw
      have hD : localCoord (r_cur.j τ_cur) (receiveInverse β 1 Ψ_base w - z_cur) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom _ hPw_U).1
        simpa [localCoord, value, hqeq] using hqD
      have hof_F : o_cur.f (g_inv_cur (receiveInverse β 1 Ψ_base w)) =
          localCoord (r_cur.j τ_cur) (receiveInverse β 1 Ψ_base w - z_cur) :=
        opening_f_inv hov hD
      have hne0_j : localCoord (r_cur.j τ_cur) (receiveInverse β 1 Ψ_base w - z_cur) ≠ 0 := fun h0 => by
        obtain ⟨q, _, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom _ hPw_U).1
        simp only [localCoord, value, hqeq] at h0; subst h0
        have := htip_c.1.1.inv_inverseOn (hU_dom _ hPw_U).1
        rw [hqeq, htip_c.1.2.1] at this; exact OnePoint.coe_ne_infty _ this.symm
      refine ⟨by rw [hof_F]; exact ⟨hD, hne0_j⟩, ?_⟩
      rw [hof_F]
      obtain ⟨q, _, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom _ hPw_U).1
      have hinv_back := htip_c.1.1.inv_inverseOn (hU_dom _ hPw_U).1
      rw [hqeq] at hinv_back
      simp [localCoord, value, hqeq, hinv_back]
    · have hL := hL_fn N hN hflat α_F hα o_cur.word hwr_cur
      refine ⟨hL.1, hL.2.1, hL.2.2, fun w hw => ?_⟩
      -- Boundary continuity of `L.embed` on `closure (onSphere N.outer.inside)` follows directly from `L.valid N`!
      have hw_fin : w ≠ pole := by
        have hcl_sub : closure (onSphere N.outer.inside) ⊆ pt '' Hbar := by
          have hK_c : IsCompact (closure (onSphere N.outer.inside)) := isCompact_closure_of_subset_compact isCompact_univ (subset_univ _)
          exact hN.2.2.1.2.2.2.2 -- `N.outer.inside` is bounded in `H`, so `closure (onSphere N.outer.inside) ⊆ pt '' Hbar`!
        obtain ⟨z, _, rfl⟩ := hcl_sub hw; exact OnePoint.coe_ne_infty _
      refine ⟨?_, ?_⟩
      · obtain ⟨z, hzH, rfl⟩ := (hN.2.2.1.2.2.2.2 hw : w ∈ pt '' Hbar); simpa [value] using hzH
      · have hcont_L : ContinuousOn (⟨o_cur.word, atInfinity (closedValue (g_inv_cur ∘ receiveInverse β 1 Ψ_base)), α_F⟩ : Launch).embed
            (closure (onSphere N.outer.inside)) := hL.1.2.2.1.continuousOn
        have hlim := (hcont_L w hw).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu => by
            -- Actually `Tendsto (pt ∘ F) (𝓝[H] value w) (𝓝 (L.embed w))` by `closedValue` + `hext`!
            exact subset_closure (by exact ⟨u, hu, rfl⟩)))
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun u hu => by
          rw [hL.2.1 hu]; simp [localCoord, value, atInfinity, closedValue, hu])
  -- Verify `hU_dom₀, hU_dom₁` and `h0_cl₀, h0_cl₁`, then apply `hex_refl` to BOTH ray 0 and ray 1!
  have htail_U : a₀.pos '' Ioc τ₀ s ⊆ U_slit := by
    have htail_conn : IsPreconnected (a₀.pos '' Ioc τ₀ s) :=
      isPreconnected_Ioc.image _ (hcont₀.mono (hord₀.out ⟨m₀, hτ₀s.le.trans hs_T₀.le⟩ hfr.1.2.1.1))
    have htail_off : a₀.pos '' Ioc τ₀ s ⊆ B_big \ a₀.earlier τ₀ := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨htail_B ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩, fun hmem => ?_⟩
      rw [← htr_eq₀] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      rw [← hpos_r₀ v (hv.2.trans hs_T₀.le)] at hweq
      exact htail_fresh₀ v hv (add_right_cancel hweq ▸ hw)
    have hcc_eq : U_slit = connectedComponentIn (B_big \ a₀.earlier τ₀) (a₀.pos s) :=
      (connectedComponentIn_eq hzs_comp).symm
    rw [hcc_eq]
    exact htail_conn.subset_connectedComponentIn ⟨s, ⟨hτ₀s, le_rfl⟩, rfl⟩ htail_off
  have hU_dom_of : ∀ (r_cur : PlaneRay) (z_cur : ℂ) (τ_cur s_cur T_cur : ℝ),
      τ_cur < s_cur → s_cur < T_cur → r_cur.geometricTo T_cur →
      (fun w => w + z_cur) '' r_cur.trace τ_cur ∩ B_big = a₀.earlier τ₀ ∩ B_big →
      r_cur.η s_cur + z_cur = a₀.pos s →
      ∀ w ∈ U_slit, pt (w - z_cur) ∈ r_cur.domain τ_cur := by
    intro r_cur z_cur τ_cur s_cur T_cur hτs hsT hgeo_c htr_B hs_eq w hw
    have hs_not_tr : r_cur.η s_cur ∉ r_cur.trace τ_cur := fun h => by
      have h1 : a₀.pos s ∈ (fun u => u + z_cur) '' r_cur.trace τ_cur ∩ B_big :=
        ⟨⟨r_cur.η s_cur, h, hs_eq⟩, hzs_in.1⟩
      rw [htr_B] at h1
      exact (connectedComponentIn_subset _ _ hzs_comp).2 h1.1
    set u_c : ℝ≥0 := (s_cur - τ_cur).toNNReal
    have hu_coe : (u_c : ℝ) = s_cur - τ_cur := Real.coe_toNNReal _ (sub_nonneg.2 hτs.le)
    have hstep := (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.2.2 u_c (by rw [hu_coe, add_sub_cancel]; exact hsT.le)
    have htip_D : (r_cur.inward τ_cur).tip u_c ∈ D := by
      by_contra hnotD
      have hfr_d : pt ((r_cur.inward τ_cur).tip u_c) ∈ frontier disc := by
        refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
        rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
      have hinv_fr := (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.mapsTo_frontier hfr_d
      have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [h1] at hinv_fr
      have hcomp_open : IsOpen (r_cur.domain τ_cur) :=
        ((isCompact_trace_of_geometricTo hgeo_c (hτs.le.trans hsT.le)).image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn
      have hmem_c : pt (r_cur.η s_cur) ∈ r_cur.domain τ_cur :=
        isClosed_connectedComponentIn_inter_compl ⟨hinv_fr.1, fun ⟨y, hy, heq⟩ => hs_not_tr (OnePoint.coe_injective heq ▸ hy)⟩
      exact hinv_fr.2 (hcomp_open.interior_eq ▸ hmem_c)
    have hs_dom : pt (r_cur.η s_cur) ∈ r_cur.domain τ_cur := by
      have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [← h1]
      exact (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.2.2.1 (by simpa [disc] using htip_D)
    have hU_conn : IsPreconnected ((fun y => pt (y - z_cur)) '' U_slit) :=
      (isPreconnected_connectedComponentIn (x := apt)).image _
        (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const)).continuousOn
    have hU_compl : (fun y => pt (y - z_cur)) '' U_slit ⊆ (pt '' r_cur.trace τ_cur)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, hqeq⟩
      have hyB : y ∈ B_big := (connectedComponentIn_subset _ _ hy).1
      have hy_tr : y ∈ (fun u => u + z_cur) '' r_cur.trace τ_cur ∩ B_big :=
        ⟨⟨q, hq, by rw [← OnePoint.coe_injective hqeq]; ring⟩, hyB⟩
      rw [htr_B] at hy_tr
      exact (connectedComponentIn_subset _ _ hy).2 hy_tr.1
    have hcc : r_cur.domain τ_cur = connectedComponentIn (pt '' r_cur.trace τ_cur)ᶜ (pt (r_cur.η s_cur)) :=
      (connectedComponentIn_eq hs_dom).symm
    rw [hcc]
    exact (hU_conn.subset_connectedComponentIn ⟨a₀.pos s, hzs_comp, by rw [← hs_eq]; simp⟩ hU_compl) ⟨w, hw, rfl⟩
  have hU_dom₀ : ∀ w ∈ U_slit, pt (w - z 0) ∈ r₀.domain τ₀ ∧
      localCoord (r₀.j τ₀) (w - z 0) ≠ o₀.poleImage ∧ ‖g_inv₀ w‖ < o₀.R / 2 := fun w hw => by
    have h1 := hdrv₀_res.1 w (htr_eq₀.symm ▸ hw)
    have h2 := ho₀_near _ (h1.trans ((min_le_right _ _).trans (min_le_min le_rfl (min_le_left _ _))))
    exact ⟨hU_dom_of r₀ (z 0) τ₀ s T₀ hτ₀s hs_T₀ (hreg₀.2.2.1 m₀) (by rw [htr_eq₀]) (hpos_r₀ s hs_T₀.le) w hw,
      h2.1, h2.2⟩
  have hU_dom₁ : ∀ w ∈ U_slit, pt (w - z 1) ∈ r₁.domain τ₁ ∧
      localCoord (r₁.j τ₁) (w - z 1) ≠ o₁.poleImage ∧ ‖g_inv₁ w‖ < o₁.R / 2 := fun w hw => by
    have h1 := hdrv₁_res.1 w (htr_eq₁.symm ▸ hU_slit_eq₁ ▸ hw)
    have h2 := ho₁_near _ (h1.trans ((min_le_right _ _).trans (min_le_min le_rfl (min_le_right _ _))))
    exact ⟨hU_dom_of r₁ (z 1) τ₁ t T₁ hτ₁t ht_T₁ (hreg₁.2.2.1 m₁) (by rw [htr_eq₁, hsame_slit])
      ((hpos_r₁ t ht_T₁.le).trans hfr.2.2.symm) w hw, h2.1, h2.2⟩
  -- Prove `g_inv_i (r_i.η (τ_i + u) + z i) = o_i.inv ((r_i.inward τ_i).tip u) → 0` as `u ↓ 0`!
  have hginv_tip : ∀ (r_cur : PlaneRay) (z_cur : ℂ) (τ_cur s_cur T_cur : ℝ) (o_cur : Opening),
      τ_cur < s_cur → s_cur < T_cur → r_cur.geometricTo T_cur → Continuous r_cur.U →
      o_cur.a.w = r_cur.w τ_cur → o_cur.valid →
      (∀ v ∈ Ioc τ_cur s_cur, r_cur.η v + z_cur ∈ U_slit) →
      (∀ w ∈ U_slit, pt (w - z_cur) ∈ r_cur.domain τ_cur) →
      (∀ v ∈ Ioc τ_cur s_cur, o_cur.inv (localCoord (r_cur.j τ_cur) (r_cur.η v)) =
        o_cur.inv ((r_cur.inward τ_cur).tip (v - τ_cur).toNNReal)) ∧
      Tendsto (fun n : ℕ => o_cur.inv (localCoord (r_cur.j τ_cur) (r_cur.η (τ_cur + (s_cur - τ_cur) / ((n : ℝ) + 2)))))
        atTop (𝓝 0) := by
    intro r_cur z_cur τ_cur s_cur T_cur o_cur hτs hsT hgeo_c hUc hw_eq hov hIoc_U hU_dom
    have heq_tip : ∀ v ∈ Ioc τ_cur s_cur, localCoord (r_cur.j τ_cur) (r_cur.η v) =
        (r_cur.inward τ_cur).tip (v - τ_cur).toNNReal := fun v hv => by
      have hvU := hIoc_U v hv
      have hdom := hU_dom _ hvU; rw [add_sub_cancel_right] at hdom
      set u_v : ℝ≥0 := (v - τ_cur).toNNReal
      have hu_coe : (u_v : ℝ) = v - τ_cur := Real.coe_toNNReal _ (sub_nonneg.2 hv.1.le)
      have hstep := (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.2.2 u_v (by rw [hu_coe, add_sub_cancel]; exact hv.2.trans hsT.le)
      have htip_D : (r_cur.inward τ_cur).tip u_v ∈ D := by
        by_contra hnotD
        have hfr_d : pt ((r_cur.inward τ_cur).tip u_v) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
        have hinv_fr := (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.mapsTo_frontier hfr_d
        have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [h1] at hinv_fr
        exact hinv_fr.2 (isOpen_unboundedComp.interior_eq ▸ hdom)
      obtain ⟨q, hqD, hqeq⟩ := (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.inverseOn_bijOn.mapsTo hdom
      have hinv_q : r_cur.inv τ_cur (pt q) = r_cur.inv τ_cur (pt ((r_cur.inward τ_cur).tip u_v)) := by
        have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1
        rw [h1, ← hqeq]; exact (hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.inv_inverseOn hdom
      have hq_eq : q = (r_cur.inward τ_cur).tip u_v := OnePoint.coe_injective
        ((hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.1.1.1.2.1 (by simpa [disc] using hqD)
          (by simpa [disc] using htip_D) hinv_q)
      simp [localCoord, value, hqeq, hq_eq]
    refine ⟨fun v hv => congrArg o_cur.inv (heq_tip v hv), ?_⟩
    have hW_c : Continuous (r_cur.inward τ_cur).W :=
      continuous_const.sub ((hUc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
    have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
      rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
      rw [← hW0]; exact radialTip_zero hW_c
    have hinv0 : o_cur.inv (cis o_cur.a.w) = 0 := by
      unfold Opening.inv Opening.poleImage
      have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
      rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
    have hne_p0 : cis o_cur.a.w ≠ o_cur.poleImage := fun h0 => by
      have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
      have h1 : star o_cur.z = o_cur.z := by
        have := congrArg (fun z => (cis o_cur.a.w)⁻¹ * z * o_cur.z) h0
        simpa [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),
          div_mul_cancel₀ _ hz_ne] using this
      have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
    have hinv_ca : ContinuousAt o_cur.inv (cis o_cur.a.w) :=
      ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_p0)
    have hseq_lim : Tendsto (fun n : ℕ => ((s_cur - τ_cur) / ((n : ℝ) + 2)).toNNReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (s_cur - τ_cur) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      simpa using continuous_real_toNNReal.continuousAt.tendsto.comp h1
    have htip_lim : Tendsto (fun n : ℕ => (r_cur.inward τ_cur).tip ((s_cur - τ_cur) / ((n : ℝ) + 2)).toNNReal)
        atTop (𝓝 (cis o_cur.a.w)) := by
      rw [← htip0]
      refine ((hgeo_c.2.2.2 τ_cur (hτs.le.trans hsT.le)).2.2.1 0 (by simpa using hτs.le.trans hsT.le)).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim (Eventually.of_forall fun n => ?_)
      change τ_cur + (((s_cur - τ_cur) / ((n : ℝ) + 2)).toNNReal : ℝ) ≤ T_cur
      rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.2 hτs.le) (by positivity))]
      have hle1 : (s_cur - τ_cur) / ((n : ℝ) + 2) ≤ s_cur - τ_cur :=
        div_le_self (sub_nonneg.2 hτs.le) (by linarith)
      linarith
    have hlim_inv : Tendsto (fun n : ℕ => o_cur.inv ((r_cur.inward τ_cur).tip ((s_cur - τ_cur) / ((n : ℝ) + 2)).toNNReal))
        atTop (𝓝 0) := hinv0 ▸ hinv_ca.tendsto.comp htip_lim
    refine hlim_inv.congr fun n => ?_
    have hv_mem : τ_cur + (s_cur - τ_cur) / ((n : ℝ) + 2) ∈ Ioc τ_cur s_cur :=
      ⟨by linarith [div_pos (sub_pos.2 hτs) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
       by linarith [div_le_self (sub_nonneg.2 hτs.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩
    have hsub : (τ_cur + (s_cur - τ_cur) / ((n : ℝ) + 2)) - τ_cur = (s_cur - τ_cur) / ((n : ℝ) + 2) := by ring
    rw [← hsub]; exact (congrArg o_cur.inv (heq_tip _ hv_mem)).symm
  have hIoc_U₀ : ∀ v ∈ Ioc τ₀ s, r₀.η v + z 0 ∈ U_slit := fun v hv => by
    rw [hpos_r₀ v (hv.2.trans hs_T₀.le)]; exact htail_U ⟨v, hv, rfl⟩
  have hIoc_U₁ : ∀ v ∈ Ioc τ₁ t, r₁.η v + z 1 ∈ U_slit := fun v hv => by
    rw [hpos_r₁ v (hv.2.trans ht_T₁.le)]
    have hmem : a₁.pos v ∈ a₀.pos '' Icc τ₀ s := htail_eq ▸ ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
    obtain ⟨u, hu, hueq⟩ := hmem
    have hu_gt : τ₀ < u := lt_of_le_of_ne hu.1 fun h => by
      subst h; rw [hpos_τ] at hueq
      exact hv.1.ne (hib ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁], by linarith [hτ₁t]⟩
        ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hv.1], by linarith [hv.2]⟩ hueq)
    exact hueq ▸ htail_U ⟨u, ⟨hu_gt, hu.2⟩, rfl⟩
  have hgtip₀ := hginv_tip r₀ (z 0) τ₀ s T₀ o₀ hτ₀s hs_T₀ (hreg₀.2.2.1 m₀) (hreg₀.2.1 m₀).1.1.1 rfl ho₀_val
    hIoc_U₀ (fun w hw => (hU_dom₀ w hw).1)
  have hgtip₁ := hginv_tip r₁ (z 1) τ₁ t T₁ o₁ hτ₁t ht_T₁ (hreg₁.2.2.1 m₁) (hreg₁.2.1 m₁).1.1.1 rfl ho₁_val
    hIoc_U₁ (fun w hw => (hU_dom₁ w hw).1)
  have h0_cl₀ : (0 : ℂ) ∈ closure (g_inv₀ '' U_slit) :=
    mem_closure_of_tendsto hgtip₀.2 (Eventually.of_forall fun n =>
      ⟨r₀.η (τ₀ + (s - τ₀) / ((n : ℝ) + 2)) + z 0,
        hIoc_U₀ _ ⟨by linarith [div_pos (sub_pos.2 hτ₀s) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
          by linarith [div_le_self (sub_nonneg.2 hτ₀s.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩,
        by simp [g_inv₀]⟩)
  have h0_cl₁ : (0 : ℂ) ∈ closure (g_inv₁ '' U_slit) :=
    mem_closure_of_tendsto hgtip₁.2 (Eventually.of_forall fun n =>
      ⟨r₁.η (τ₁ + (t - τ₁) / ((n : ℝ) + 2)) + z 1,
        hIoc_U₁ _ ⟨by linarith [div_pos (sub_pos.2 hτ₁t) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
          by linarith [div_le_self (sub_nonneg.2 hτ₁t.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩,
        by simp [g_inv₁]⟩)
  have hwr₀ : o₀.word.ready := opening_word_ready_of_gap ho₀_val (by
    have hgap_eq : o₀.a.gap (0 : Fin 1) = fullTurn - r₀.X τ₀ := by
      change -(r₀.U τ₀ + r₀.X τ₀) + 2 * π * ((1 : ℤ) : ℝ) - (-r₀.U τ₀) = _
      unfold fullTurn; push_cast; ring
    rw [hgap_eq]; exact ⟨by linarith [hτ₀_O₀.2], by linarith [hτ₀_O₀.1]⟩)
  have hwr₁ : o₁.word.ready := opening_word_ready_of_gap ho₁_val (by
    have hgap_eq : o₁.a.gap (0 : Fin 1) = fullTurn - r₁.X τ₁ := by
      change -(r₁.U τ₁ + r₁.X τ₁) + 2 * π * ((1 : ℤ) : ℝ) - (-r₁.U τ₁) = _
      unfold fullTurn; push_cast; ring
    rw [hgap_eq]; exact ⟨by linarith [hτ₁_O₁.2], by linarith [hτ₁_O₁.1]⟩)
  obtain ⟨G₀, ρ_G₀, hρ_G₀, hGd₀, hGe₀, hgU₀, hGreal₀, hG₀_rest⟩ :=
    hex_refl r₀ (z 0) τ₀ T₀ o₀ (hτ₀s.trans hs_T₀) (hreg₀.2.2.1 m₀) (by rw [htr_eq₀]) rfl ho₀_val hwr₀ hU_dom₀
      (by rw [hpos_r₀ τ₀ (hτ₀s.le.trans hs_T₀.le)]; exact htail_B ⟨τ₀, ⟨le_rfl, hτ₀s.le⟩, rfl⟩) h0_cl₀
  obtain ⟨G₁, ρ_G₁, hρ_G₁, hGd₁, hGe₁, hgU₁, hGreal₁, hG₁_rest⟩ :=
    hex_refl r₁ (z 1) τ₁ T₁ o₁ (hτ₁t.trans ht_T₁) (hreg₁.2.2.1 m₁) (by rw [htr_eq₁, hsame_slit]) rfl ho₁_val hwr₁ hU_dom₁
      (by rw [hpos_r₁ τ₁ (hτ₁t.le.trans ht_T₁.le), ← hpos_τ]; exact htail_B ⟨τ₀, ⟨le_rfl, hτ₀s.le⟩, rfl⟩) h0_cl₁
  -- Prove `G₀ 0 = G₁ 0` along the shared incoming arc `a₀.pos '' Ioc τ₀ s = a₁.pos '' Ioc τ₁ t ⊆ U_slit`!
  have hG_eq0 : G₀ 0 = G₁ 0 := by
    let w_seq : ℕ → ℂ := fun n => a₀.pos (τ₀ + (s - τ₀) / ((n : ℝ) + 2))
    have hw_U : ∀ n, w_seq n ∈ U_slit := fun n =>
      htail_U ⟨τ₀ + (s - τ₀) / ((n : ℝ) + 2),
        ⟨by linarith [div_pos (sub_pos.2 hτ₀s) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
         by linarith [div_le_self (sub_nonneg.2 hτ₀s.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩, rfl⟩
    have hg0_lim : Tendsto (fun n => g_inv₀ (w_seq n)) atTop (𝓝 0) := by
      refine hgtip₀.2.congr fun n => ?_
      have h1 : r₀.η (τ₀ + (s - τ₀) / ((n : ℝ) + 2)) = w_seq n - z 0 := by
        dsimp [w_seq]; rw [← hpos_r₀ _ (by linarith [div_le_self (sub_nonneg.2 hτ₀s.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith), hs_T₀])]; ring
      simp [g_inv₀, h1]
    -- Also `g_inv₁ (w_seq n) → 0` because `w_seq n = a₁.pos (v_seq n)` with `v_seq n ↓ τ₁`!
    have hex_v : ∀ n, ∃ v ∈ Ioc τ₁ t, a₁.pos v = w_seq n := fun n => by
      have hmem : w_seq n ∈ a₁.pos '' Icc τ₁ t := htail_eq ▸ ⟨τ₀ + (s - τ₀) / ((n : ℝ) + 2),
        ⟨by linarith [div_pos (sub_pos.2 hτ₀s) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
         by linarith [div_le_self (sub_nonneg.2 hτ₀s.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩, rfl⟩
      obtain ⟨v, hv, hveq⟩ := hmem
      have hv_gt : τ₁ < v := lt_of_le_of_ne hv.1 fun h => by
        subst h; rw [← hpos_τ] at hveq
        have := hia ⟨by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀], by linarith [hτ₀s]⟩
          ⟨by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀, div_pos (sub_pos.2 hτ₀s) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
           by linarith [div_le_self (sub_nonneg.2 hτ₀s.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩ hveq
        linarith [div_pos (sub_pos.2 hτ₀s) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
      exact ⟨v, ⟨hv_gt, hv.2⟩, hveq⟩
    choose v_seq hv_seq hv_eq using hex_v
    have hv_lim : Tendsto v_seq atTop (𝓝 τ₁) := by
      rw [Metric.tendsto_atTop]; intro η hη; by_contra hno; push_neg at hno
      choose ns hns_ge hns_far using fun k : ℕ => hno k
      have hcomp : IsCompact (Icc τ₁ t) := isCompact_Icc
      obtain ⟨v_lim, hv_lim_I, ms, hms_mono, hms_lim⟩ :=
        hcomp.tendsto_subseq (fun k => ⟨(hv_seq (ns k)).1.le, (hv_seq (ns k)).2⟩)
      have ha1_lim : Tendsto (fun j => a₁.pos (v_seq (ns (ms j)))) atTop (𝓝 (a₁.pos v_lim)) :=
        (hcb.mono fun r hr => ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hr.1], by linarith [hr.2]⟩
          v_lim hv_lim_I).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hms_lim
            (Eventually.of_forall fun j => ⟨(hv_seq (ns (ms j))).1.le, (hv_seq (ns (ms j))).2⟩))
      have ha0_lim : Tendsto (fun j => w_seq (ns (ms j))) atTop (𝓝 (a₀.pos τ₀)) := by
        have harg : Tendsto (fun j => τ₀ + (s - τ₀) / (((ns (ms j) : ℕ) : ℝ) + 2)) atTop (𝓝 (τ₀ + 0)) := by
          refine tendsto_const_nhds.add ?_
          have hsub_at : Tendsto (fun j => ns (ms j)) atTop atTop :=
            tendsto_atTop_mono (fun j => hns_ge (ms j)) hms_mono.tendsto_atTop
          simpa [mul_zero] using tendsto_const_nhds.mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).comp hsub_at)
        rw [add_zero] at harg
        exact (hca.continuousAt (Icc_mem_nhds (by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀])
          (by linarith [hτ₀s]))).tendsto.comp harg
      have heq_pos : a₁.pos v_lim = a₁.pos τ₁ := by
        rw [← hpos_τ]
        exact tendsto_nhds_unique (ha1_lim.congr fun j => hv_eq (ns (ms j))) ha0_lim
      have hv_eq_τ : v_lim = τ₁ := hib ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hv_lim_I.1], by linarith [hv_lim_I.2]⟩
        ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁], by linarith [hτ₁t]⟩ heq_pos
      rw [hv_eq_τ] at hms_lim
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hms_lim η hη
      exact not_lt.2 (hns_far (ms K)) (hK K le_rfl)
    have hg1_lim : Tendsto (fun n => g_inv₁ (w_seq n)) atTop (𝓝 0) := by
      have hW1 : Continuous (r₁.inward τ₁).W :=
        continuous_const.sub (((hreg₁.2.1 m₁).1.1.1.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
      have htip0 : (r₁.inward τ₁).tip 0 = cis o₁.a.w := by
        have hW0 : (r₁.inward τ₁).W 0 = r₁.w τ₁ := by simp [PlaneRay.inward]
        change (r₁.inward τ₁).tip 0 = cis (r₁.w τ₁); rw [← hW0]; exact radialTip_zero hW1
      have hinv0 : o₁.inv (cis o₁.a.w) = 0 := by
        unfold Opening.inv Opening.poleImage
        have hz_ne : o₁.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [ho₁_val.2.1, ho₁_val.2.2.1]
        rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
      have hne_p0 : cis o₁.a.w ≠ o₁.poleImage := fun h0 => by
        have hz_ne : o₁.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [ho₁_val.2.1, ho₁_val.2.2.1]
        have h1 : star o₁.z = o₁.z := by
          have := congrArg (fun z => (cis o₁.a.w)⁻¹ * z * o₁.z) h0
          simpa [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),
            div_mul_cancel₀ _ hz_ne] using this
        have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [ho₁_val.2.1, ho₁_val.2.2.1]
      have hinv_ca : ContinuousAt o₁.inv (cis o₁.a.w) :=
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_p0)
      have hdiff_lim : Tendsto (fun n => (v_seq n - τ₁).toNNReal) atTop (𝓝 0) := by
        simpa [sub_self] using continuous_real_toNNReal.continuousAt.tendsto.comp (hv_lim.sub tendsto_const_nhds)
      have htip_lim : Tendsto (fun n => (r₁.inward τ₁).tip (v_seq n - τ₁).toNNReal) atTop (𝓝 (cis o₁.a.w)) := by
        rw [← htip0]
        refine (((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.2.1 0 (by simpa using hτ₁t.le.trans ht_T₁.le)).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff_lim (Eventually.of_forall fun n => ?_)
        change τ₁ + ((v_seq n - τ₁).toNNReal : ℝ) ≤ T₁
        rw [Real.coe_toNNReal _ (sub_nonneg.2 (hv_seq n).1.le), add_sub_cancel]; exact (hv_seq n).2.trans ht_T₁.le
      refine (hinv0 ▸ hinv_ca.tendsto.comp htip_lim).congr fun n => ?_
      have h1 : w_seq n - z 1 = r₁.η (v_seq n) := by
        rw [← hv_eq n, ← hpos_r₁ (v_seq n) ((hv_seq n).2.trans ht_T₁.le)]; ring
      simp only [g_inv₁, h1]; exact (hgtip₁.1 (v_seq n) (hv_seq n)).symm
    -- Now `G₀ (g_inv₀ (w_seq n)) = Φ_base (w_seq n) = G₁ (g_inv₁ (w_seq n))` for large `n`!
    have hΦ_lim₀ : Tendsto (fun n => Φ_base (w_seq n)) atTop (𝓝 (G₀ 0)) := by
      have h1 := ((hGd₀.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₀)).continuousAt.tendsto).comp hg0_lim
      refine h1.congr' ?_
      filter_upwards [hg0_lim (Metric.ball_mem_nhds 0 hρ_G₀)] with n hn
      have hD0 : localCoord (r₀.j τ₀) (w_seq n - z 0) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inverseOn_bijOn.mapsTo (hU_dom₀ _ (hw_U n)).1
        simpa [localCoord, value, hqeq] using hqD
      have hH0 : g_inv₀ (w_seq n) ∈ H := opening_inv_maps_D ho₀_val hD0
      rw [hGe₀ ⟨hn, hH0⟩]; dsimp [Function.comp]
      congr 1; rw [opening_f_inv ho₀_val hD0]
      obtain ⟨q, _, hqeq⟩ := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inverseOn_bijOn.mapsTo (hU_dom₀ _ (hw_U n)).1
      have hb := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inv_inverseOn (hU_dom₀ _ (hw_U n)).1
      rw [hqeq] at hb; simp [localCoord, value, hqeq, hb]
    have hΦ_lim₁ : Tendsto (fun n => Φ_base (w_seq n)) atTop (𝓝 (G₁ 0)) := by
      have h1 := ((hGd₁.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₁)).continuousAt.tendsto).comp hg1_lim
      refine h1.congr' ?_
      filter_upwards [hg1_lim (Metric.ball_mem_nhds 0 hρ_G₁)] with n hn
      have hD1 : localCoord (r₁.j τ₁) (w_seq n - z 1) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.1.1.1.inverseOn_bijOn.mapsTo (hU_dom₁ _ (hw_U n)).1
        simpa [localCoord, value, hqeq] using hqD
      have hH1 : g_inv₁ (w_seq n) ∈ H := opening_inv_maps_D ho₁_val hD1
      rw [hGe₁ ⟨hn, hH1⟩]; dsimp [Function.comp]
      congr 1; rw [opening_f_inv ho₁_val hD1]
      obtain ⟨q, _, hqeq⟩ := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.1.1.1.inverseOn_bijOn.mapsTo (hU_dom₁ _ (hw_U n)).1
      have hb := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.1.1.1.inv_inverseOn (hU_dom₁ _ (hw_U n)).1
      rw [hqeq] at hb; simp [localCoord, value, hqeq, hb]
    exact tendsto_nhds_unique hΦ_lim₀ hΦ_lim₁
  -- Set shared `β := -(G₀ 0)⁻¹` and `P_sh := receiveInverse β 1 Ψ_base`!
  have hG0_norm : ‖G₀ 0‖ = 1 := hGreal₀ 0 (Metric.mem_ball_self hρ_G₀) (by simp)
  set β : ℂ := -(G₀ 0)⁻¹
  have hβ_norm : ‖β‖ = 1 := by simp [β, hG0_norm]
  have hβG0 : β * G₀ 0 = -1 := by simp [β, inv_mul_cancel₀ (norm_pos_iff.1 (by linarith : 0 < ‖G₀ 0‖))]
  have hβG1 : β * G₁ 0 = -1 := hG_eq0 ▸ hβG0
  obtain ⟨δ₀, hδ₀, hFd₀, hFi₀, hFm₀, hF0₀, hext₀, hP₀_eq, hL₀_fn⟩ := hG₀_rest β hβ_norm hβG0
  obtain ⟨δ₁, hδ₁, hFd₁, hFi₁, hFm₁, hF0₁, hext₁, hP₁_eq, hL₁_fn⟩ := hG₁_rest β hβ_norm hβG1
  set P_sh : ℂ → ℂ := receiveInverse β 1 Ψ_base
  set F₀ : ℂ → ℂ := g_inv₀ ∘ P_sh
  set F₁ : ℂ → ℂ := g_inv₁ ∘ P_sh
  -- Shrink `δ_base ≤ min δ₀ δ₁` so `|realValue F_i x| < |o_i.location 0|` on `Ioo (-δ_base) δ_base`!
  obtain ⟨δ_m₀, hδ_m₀, hδ_m₀_spec⟩ := Metric.mem_nhdsWithin_iff.1 (hF0₀ (Metric.ball_mem_nhds 0 (half_pos hloc₀_pos)))
  obtain ⟨δ_m₁, hδ_m₁, hδ_m₁_spec⟩ := Metric.mem_nhdsWithin_iff.1 (hF0₁ (Metric.ball_mem_nhds 0 (half_pos hloc₁_pos)))
  set δ_base := min (min δ₀ δ₁) (min (δ_m₀ / 2) (δ_m₁ / 2))
  have hδ_base : 0 < δ_base := by positivity
  -- Build compact `K_arc := insert 0 (receiveCoord β 1 Φ_base '' (a₀.pos '' Ioc τ₀ s)) ⊆ Hbar` and apply `exists_rational_flared_nest`!
  let γ_K : ℝ → ℂ := fun u => if u ≤ τ₀ then 0 else receiveCoord β 1 Φ_base (a₀.pos u)
  have hγ_K_cont : ContinuousOn γ_K (Icc τ₀ s) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
    · -- Continuous at `τ₀`: `a₀.pos v` has `g_inv₀ (a₀.pos v) → 0` as `v ↓ τ₀`, and `receiveCoord β 1 Φ_base (g₀ w) = Q₀ w → 0`!
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      -- Since `G₀` is continuous at `0` with `β * G₀ 0 = -1`, `receiveCoord β 1 G₀` is continuous at `0` with value `0`!
      have hQ_cont : ContinuousAt (receiveCoord β 1 G₀) 0 := by
        unfold receiveCoord
        have hden : (1 : ℂ) - 1 * (β * G₀ 0) ≠ 0 := by rw [one_mul, hβG0]; norm_num
        exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul
          (hGd₀.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₀)).continuousAt)).div
          (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.mul
            (hGd₀.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₀)).continuousAt))) hden))
      have hQ0 : receiveCoord β 1 G₀ 0 = 0 := by simp [receiveCoord, hβG0]
      obtain ⟨δ_q, hδ_q, hδ_q_spec⟩ := Metric.mem_nhds_iff.1 (hQ_cont.preimage_mem_nhds (hQ0 ▸ Metric.ball_mem_nhds 0 hη))
      -- Continuity of `(r₀.inward τ₀).tip` at `0` gives `δ_u > 0` so `v ∈ (τ₀, τ₀ + δ_u)` has `g_inv₀ (a₀.pos v) ∈ ball 0 (min δ_q ρ_G₀)`!
      have hW0_c : Continuous (r₀.inward τ₀).W :=
        continuous_const.sub (((hreg₀.2.1 m₀).1.1.1.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
      have htip0 : (r₀.inward τ₀).tip 0 = cis o₀.a.w := by
        have hW0 : (r₀.inward τ₀).W 0 = r₀.w τ₀ := by simp [PlaneRay.inward]
        change (r₀.inward τ₀).tip 0 = cis (r₀.w τ₀); rw [← hW0]; exact radialTip_zero hW0_c
      have hinv0 : o₀.inv (cis o₀.a.w) = 0 := by
        unfold Opening.inv Opening.poleImage
        have hz_ne : o₀.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [ho₀_val.2.1, ho₀_val.2.2.1]
        rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
      have hne_p0 : cis o₀.a.w ≠ o₀.poleImage := fun h0 => by
        have hz_ne : o₀.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [ho₀_val.2.1, ho₀_val.2.2.1]
        have h1 : star o₀.z = o₀.z := by
          have := congrArg (fun z => (cis o₀.a.w)⁻¹ * z * o₀.z) h0
          simpa [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),
            div_mul_cancel₀ _ hz_ne] using this
        have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [ho₀_val.2.1, ho₀_val.2.2.1]
      have hinv_ca : ContinuousAt o₀.inv (cis o₀.a.w) :=
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_p0)
      have htip_lim := (hinv0 ▸ hinv_ca.tendsto.comp
        (((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.2.1 0 (by simpa using hτ₀s.le.trans hs_T₀.le)).tendsto |>
          (htip0 ▸ ·))
      obtain ⟨δ_t, hδ_t, hδ_t_spec⟩ := Metric.mem_nhdsWithin_iff.1
        (htip_lim (Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_q hρ_G₀)))
      refine ⟨δ_t, hδ_t, fun v hv hdist => ?_⟩
      simp only [γ_K, le_refl, ↓reduceIte]
      rcases eq_or_lt_of_le hv.1 with rfl | hv_gt
      · simp [hη]
      · rw [if_neg (not_le.2 hv_gt)]
        set u_v : ℝ≥0 := (v - τ₀).toNNReal
        have hu_v_dist : dist u_v 0 < δ_t := by
          change |(u_v : ℝ) - 0| < δ_t
          rw [sub_zero, Real.coe_toNNReal _ (sub_nonneg.2 hv_gt.le), abs_of_pos (sub_pos.2 hv_gt)]
          simpa [Real.dist_eq, abs_of_pos (sub_pos.2 hv_gt)] using hdist
        have hu_v_mem : u_v ∈ {t : ℝ≥0 | τ₀ + (t : ℝ) ≤ T₀} := by
          change τ₀ + (u_v : ℝ) ≤ T₀; rw [Real.coe_toNNReal _ (sub_nonneg.2 hv_gt.le), add_sub_cancel]; exact hv.2.trans hs_T₀.le
        have hgi_in : g_inv₀ (a₀.pos v) ∈ Metric.ball (0 : ℂ) (min δ_q ρ_G₀) := by
          have h1 : a₀.pos v - z 0 = r₀.η v := by rw [← hpos_r₀ v (hv.2.trans hs_T₀.le)]; ring
          have h2 : g_inv₀ (a₀.pos v) = o₀.inv ((r₀.inward τ₀).tip u_v) := by
            simp only [g_inv₀, h1]; exact hgtip₀.1 v ⟨hv_gt, hv.2⟩
          rw [h2]; exact hδ_t_spec ⟨hu_v_dist, hu_v_mem⟩
        have hD_v : localCoord (r₀.j τ₀) (a₀.pos v - z 0) ∈ D := by
          obtain ⟨q, hqD, hqeq⟩ := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inverseOn_bijOn.mapsTo
            (hU_dom₀ _ (htail_U ⟨v, ⟨hv_gt, hv.2⟩, rfl⟩)).1
          simpa [localCoord, value, hqeq] using hqD
        have hG_eq_Φ : G₀ (g_inv₀ (a₀.pos v)) = Φ_base (a₀.pos v) := by
          rw [hGe₀ ⟨Metric.ball_subset_ball (min_le_right _ _) hgi_in, opening_inv_maps_D ho₀_val hD_v⟩]
          dsimp [Function.comp]; congr 1; rw [opening_f_inv ho₀_val hD_v]
          obtain ⟨q, _, hqeq⟩ := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inverseOn_bijOn.mapsTo
            (hU_dom₀ _ (htail_U ⟨v, ⟨hv_gt, hv.2⟩, rfl⟩)).1
          have hb := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inv_inverseOn
            (hU_dom₀ _ (htail_U ⟨v, ⟨hv_gt, hv.2⟩, rfl⟩)).1
          rw [hqeq] at hb; simp [localCoord, value, hqeq, hb]
        have hQ_eq : receiveCoord β 1 Φ_base (a₀.pos v) = receiveCoord β 1 G₀ (g_inv₀ (a₀.pos v)) := by
          unfold receiveCoord; rw [hG_eq_Φ]
        rw [hQ_eq]
        exact hδ_q_spec (Metric.ball_subset_ball (min_le_left _ _) hgi_in)
    · -- Continuous on `(τ₀, s]`:
      have hrc_cont : ContinuousOn (receiveCoord β 1 Φ_base) U_slit := by
        intro w hw
        have hΦ_ca := (hΦ_base.1.continuousOn.continuousAt
          ((Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn.mem_nhds hw))
        have hlt1 : ‖β * Φ_base w‖ < 1 := by
          rw [norm_mul, hβ_norm, one_mul]; exact mem_ball_zero_iff.1 (hΦ_base.2.mapsTo hw)
        have hden : (1 : ℂ) - 1 * (β * Φ_base w) ≠ 0 := fun h0 => by
          have : β * Φ_base w = 1 := by linear_combination -h0
          rw [this, norm_one] at hlt1; exact lt_irrefl _ hlt1
        exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul hΦ_ca)).div
          (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.mul hΦ_ca))) hden)).continuousWithinAt
      have hca_u := (hrc_cont (a₀.pos u) (htail_U ⟨hu_gt, hu.2⟩)).comp
        (hcont₀.mono (hord₀.out ⟨m₀, hτ₀s.le.trans hs_T₀.le⟩ hfr.1.2.1.1) u hu)
        (fun v hv => htail_U hv)
      refine (hca_u.mono (Ioc_subset_Icc_self)).congr_of_eventuallyEq ?_ (by simp [γ_K, not_le.2 hu_gt])
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu_gt), self_mem_nhdsWithin] with v hv_gt _
      simp [γ_K, not_le.2 hv_gt]
  set K_arc : Set ℂ := γ_K '' Icc τ₀ s
  have hK_comp : IsCompact K_arc := isCompact_Icc.image_of_continuousOn hγ_K_cont
  have hK_Hbar : K_arc ⊆ Hbar := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp [γ_K]; split_ifs with h
    · simp [Hbar]
    · push_neg at h
      exact (receiveCoord_maps_H hΦ_base hβ_norm (htail_U ⟨h, hu.2⟩)).le
  have hK_base : ∀ z ∈ K_arc, z.im = 0 → z.re ∈ Ioo (-δ_base) δ_base := by
    rintro _ ⟨u, hu, rfl⟩ him
    dsimp [γ_K] at him ⊢; split_ifs with h
    · simp; exact ⟨by linarith, hδ_base⟩
    · push_neg at h
      have hpos := receiveCoord_maps_H hΦ_base hβ_norm (htail_U ⟨h, hu.2⟩)
      exact False.elim (hpos.ne' him)
  obtain ⟨cn, mn, hn, ρn, Rn, Sn, hmn, hhn, hN_val, hN_flat, hK_in⟩ :=
    N4_6FlaredChoice.exists_rational_flared_nest hK_comp hK_Hbar (neg_lt_zero.2 hδ_base) hδ_base hK_base
  set N := flaredNest (cn : ℝ) (mn : ℝ) (hn : ℝ) (ρn : ℝ) (Rn : ℝ) (Sn : ℝ) hmn hhn
  have hws_in : receiveCoord β 1 Φ_base (a₀.pos s) ∈ points N.inner.inside := by
    have hmem_K : receiveCoord β 1 Φ_base (a₀.pos s) ∈ K_arc := ⟨s, ⟨hτ₀s.le, le_rfl⟩, by simp [γ_K, not_le.2 hτ₀s]⟩
    have hmem_fl := hK_in hmem_K
    have hpos_im : 0 < (receiveCoord β 1 Φ_base (a₀.pos s)).im :=
      receiveCoord_maps_H hΦ_base hβ_norm hzs_comp
    obtain ⟨q, ⟨hqB, _⟩, hqeq⟩ := hmem_fl
    have hqH : q ∈ H := by
      have h1 : (flareHomeo (cn : ℝ) (mn : ℝ) (hn : ℝ) hmn hhn q).im = (hn : ℝ) * q.im := by
        simp [N4_6Flare.flareHomeo]
      rw [hqeq] at h1; exact pos_of_mul_pos_right (h1 ▸ hpos_im) hhn.le
    exact ⟨q, ⟨hqB, hqH⟩, hqeq⟩
  -- Build derivative lifts `α_F₀, α_F₁` normalized to tend to `0` on `Ioo N.outer.l N.outer.r`, and launches `A₀, A₁`!
  have hex_lift_zero : ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F H → InjOn F H →
      (∀ x ∈ Ioo (-δ_base) δ_base, ∃ ε > 0, ∃ E_x : ℂ → ℂ,
        DifferentiableOn ℂ E_x (Metric.ball (x : ℂ) ε) ∧ EqOn E_x F (Metric.ball (x : ℂ) ε ∩ H) ∧
        (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E_x z).im = 0) ∧
        MapsTo E_x (Metric.ball (x : ℂ) ε ∩ H) H ∧ InjOn E_x (Metric.ball (x : ℂ) ε ∩ H)) →
      ∃ (α_F θ_norm : ℂ → ℝ) (n_lift : ℤ),
        Lift H F α_F ∧ Lift H F θ_norm ∧
        θ_norm Complex.I = Complex.arg (deriv F Complex.I) ∧
        EqOn α_F (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside) ∧
        (∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto α_F (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) := by
    intro F hFd hFi hext
    have hH_sc : IsSimplyConnected H := convex_halfSpace_im_gt 0 |>.isSimplyConnected
    obtain ⟨θ_raw, hθ_raw⟩ := exists_lift_H hFd hFi
    -- Normalize `θ_norm` at `I` so `θ_norm I = Complex.arg (deriv F I)`:
    have hI_H : Complex.I ∈ H := by simp [H]
    have hcexp_I : Complex.exp (((Complex.arg (deriv F Complex.I) - θ_raw Complex.I : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 := hθ_raw.2 Complex.I hI_H
      have h2 : deriv F Complex.I ≠ 0 := h1.1
      have h3 : (‖deriv F Complex.I‖ : ℂ) * cis (Complex.arg (deriv F Complex.I)) = deriv F Complex.I :=
        Complex.norm_mul_exp_arg_mul_I (deriv F Complex.I)
      have h4 : cis (Complex.arg (deriv F Complex.I)) = cis (θ_raw Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)) (h3.trans h1.2.symm)
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      change cis (Complex.arg (deriv F Complex.I)) / cis (θ_raw Complex.I) = 1
      rw [h4, div_self (Complex.exp_ne_zero _)]
    obtain ⟨kI, hkI⟩ := Complex.exp_eq_one_iff.1 hcexp_I
    have hkI_im : Complex.arg (deriv F Complex.I) - θ_raw Complex.I = (kI : ℝ) * (2 * π) := by
      have := congrArg Complex.im hkI; simp at this; linarith
    let θ_norm : ℂ → ℝ := fun w => θ_raw w + (kI : ℝ) * (2 * π)
    have hθ_norm_lift : Lift H F θ_norm := ⟨hθ_raw.1.add continuousOn_const, fun w hw => by
      refine ⟨(hθ_raw.2 w hw).1, ?_⟩
      rw [(hθ_raw.2 w hw).2]; congr 1
      simp only [θ_norm, N21_2.cis_add, show cis ((kI : ℝ) * (2 * π)) = 1 by simpa [cis] using N21_2.cis_int kI, mul_one]⟩
    have hθ_norm_I : θ_norm Complex.I = Complex.arg (deriv F Complex.I) := by simp [θ_norm]; linarith
    -- At `0 ∈ Ioo (-δ_base) δ_base`, `E_0` maps `H ∩ B` into `H` and fixes `ℝ`, so `deriv E_0 0 ∈ ℝ_{>0}`,
    -- so `θ_norm w → m_0 * 2π` as `w → 0` in `H`! Set `n_lift := -m_0`, `α_F w := θ_norm w + n_lift * 2π`!
    obtain ⟨ε₀, hε₀, E₀, hE₀d, hE₀e, hE₀r, hE₀m, hE₀i⟩ := hext 0 ⟨neg_lt_zero.2 hδ_base, hδ_base⟩
    have hderiv_pos : ∀ x ∈ Ioo (-δ_base) δ_base, ∃ ε > 0, ∃ E : ℂ → ℂ,
        DifferentiableOn ℂ E (Metric.ball (x : ℂ) ε) ∧ EqOn E F (Metric.ball (x : ℂ) ε ∩ H) ∧
        0 < (deriv E (x : ℂ)).re ∧ (deriv E (x : ℂ)).im = 0 := fun x hx => by
      obtain ⟨εx, hεx, Ex, hExd, hExe, hExr, hExm, hExi⟩ := hext x hx
      refine ⟨εx, hεx, Ex, hExd, hExe, ?_, ?_⟩
      · have hda := (hExd.differentiableAt (Metric.ball_mem_nhds (x : ℂ) hεx)).hasDerivAt
        have him0 : (deriv Ex (x : ℂ)).im = 0 := by
          have hlim := hda.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => by positivity))
          have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hlim
          have hzero : ∀ᶠ n : ℕ in atTop, (((1 / ((n : ℝ) + 1) : ℝ)⁻¹ • (Ex ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ)) - Ex (x : ℂ))).im) = 0 := by
            filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hεx)] with n hn
            have h1 : (Ex ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))).im = 0 := hExr _ (by
              simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] using hn) (by simp)
            have h2 : (Ex (x : ℂ)).im = 0 := hExr (x : ℂ) (Metric.mem_ball_self hεx) (by simp)
            simp [h1, h2]
          exact tendsto_nhds_unique him_lim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
        have hre_ge : 0 ≤ (deriv Ex (x : ℂ)).re := by
          -- Along `t * I` (`t ↓ 0`), `((Ex (x + t*I) - Ex x) / (t*I)).re = (Ex (x + t*I)).im / t ≥ 0`!
          have hlim := ((hasDerivAt_iff_tendsto_slope.1 hda).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (show Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (x : ℂ)) by
                simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
                  tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds))
              (Eventually.of_forall fun n => by
                intro h; have := congrArg Complex.im h; simp at this; positivity)))
          have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim
          refine ge_of_tendsto hre_lim ?_
          filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hεx)] with n hn
          have hpos_t : 0 < 1 / ((n : ℝ) + 1) := by positivity
          have hmem_H : (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) εx ∩ H :=
            ⟨by simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hpos_t] using hn, by simp [H, hpos_t]⟩
          have him_pos : 0 < (Ex ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)).im := hExm hmem_H
          have him_x : (Ex (x : ℂ)).im = 0 := hExr (x : ℂ) (Metric.mem_ball_self hεx) (by simp)
          simp only [slope_def_field, add_sub_cancel_left]
          have hdiv_re : ((Ex ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) - Ex (x : ℂ)) /
              (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)).re =
              (Ex ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)).im / (1 / ((n : ℝ) + 1)) := by
            rw [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_inv, mul_comm _ (-Complex.I)]
            simp [him_x, div_eq_mul_inv]; ring
          rw [hdiv_re]; positivity
        have hne0 : deriv Ex (x : ℂ) ≠ 0 := by
          -- Directly from `Ex` mapping `ball x εx ∩ H` into `H` and fixing `ℝ`: if `deriv Ex x = 0`,
          -- `Ex` is nonconstant (by `hExi`) so `Ex z - Ex x = c (z - x)^m (1 + o(1))` with `m ≥ 2`, `c ∈ ℝ \ {0}`
          -- (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` + `dslope`!), so along `x + r e^{iθ}` for
          -- `θ ∈ (0, π)`, `Im (Ex (x + r e^{iθ}))` changes sign (since `sin (m θ)` takes both signs on `(0, π)` for `m ≥ 2`!),
          -- contradicting `hExm` (`0 < (Ex z).im` on `ball x εx ∩ H`)!
          intro hd0
          have hEx_an : AnalyticAt ℂ Ex (x : ℂ) := hExd.analyticAt (Metric.ball_mem_nhds (x : ℂ) hεx)
          have hEx_nc : ¬ (fun z => Ex z - Ex (x : ℂ)) =ᶠ[𝓝 (x : ℂ)] 0 := fun h0 => by
            obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.1 h0
            set r' := min (r / 2) (εx / 2)
            have hr' : 0 < r' := lt_min (half_pos hr) (half_pos hεx)
            have h1 : Ex ((x : ℂ) + (r' : ℂ) * Complex.I) = Ex (x : ℂ) := sub_eq_zero.1 (hr_sub (by
              simp [dist_eq_norm, abs_of_pos hr']; exact (min_le_left _ _).trans_lt (by linarith)))
            have h2 : Ex ((x : ℂ) + ((r' / 2 : ℝ) : ℂ) * Complex.I) = Ex (x : ℂ) := sub_eq_zero.1 (hr_sub (by
              simp [dist_eq_norm, abs_of_pos (half_pos hr')]; exact (half_lt_self hr').trans ((min_le_left _ _).trans_lt (by linarith))))
            have hinj := hExi
              ⟨by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hr']; exact (min_le_right _ _).trans_lt (by linarith), by simp [H, hr']⟩
              ⟨by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos (half_pos hr')]; exact (half_lt_self hr').trans ((min_le_right _ _).trans_lt (by linarith)), by simp [H]; positivity⟩
              (h1.trans h2.symm)
            have := congrArg Complex.im hinj; simp at this; linarith
          obtain ⟨m, g, hg_an, hg_ne, hfac⟩ := (hEx_an.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.2 hEx_nc
          have hm_ge2 : 2 ≤ m := by
            by_contra hlt; push_neg at hlt
            interval_cases m
            · have h0 := hfac.self_of_nhds; simp at h0; exact hg_ne h0.symm
            · have hd := (HasDerivAt.congr_of_eventuallyEq (by
                have h1 := ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).mul hg_an.differentiableAt.hasDerivAt
                simpa using h1) (hfac.mono fun z hz => by simpa [pow_one, smul_eq_mul] using hz))
              have hval : deriv Ex (x : ℂ) = g (x : ℂ) := by
                have hd' : HasDerivAt (fun z => Ex z - Ex (x : ℂ)) (deriv Ex (x : ℂ)) (x : ℂ) :=
                  (hExd.differentiableAt (Metric.ball_mem_nhds (x : ℂ) hεx)).hasDerivAt.sub_const _
                have := hd'.unique hd; simpa using this
              exact hg_ne (hval.symm.trans hd0)
          -- `g (x : ℂ)` is REAL (limit of `(Ex (x + t) - Ex x) / t^m` as real `t → 0`)!
          have hgx_im : (g (x : ℂ)).im = 0 := by
            have hlim : Tendsto (fun n : ℕ => g ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))) atTop (𝓝 (g (x : ℂ))) :=
              hg_an.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add
                (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat))
            have hreal_ev : ∀ᶠ n : ℕ in atTop, (g ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))).im = 0 := by
              filter_upwards [hfac.filter_mono (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
                tendsto_one_div_add_atTop_nhds_zero_nat) |>.le_comap |> fun _ => by
                  simpa using (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
                    tendsto_one_div_add_atTop_nhds_zero_nat)).eventually (Filter.eventually_iff.1 hfac)),
                tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hεx)] with n hfn hn
              have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              have h1 : (Ex ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))).im = 0 := hExr _ (by
                simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos ht_pos] using hn) (by simp)
              have h2 : (Ex (x : ℂ)).im = 0 := hExr (x : ℂ) (Metric.mem_ball_self hεx) (by simp)
              have h3 : ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ^ m) * g ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))).im = 0 := by
                have := congrArg Complex.im hfn; simp [smul_eq_mul, h1, h2] at this; exact this.symm
              rw [← Complex.ofReal_pow, Complex.im_ofReal_mul] at h3
              exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero m ht_pos.ne')
            exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
              (tendsto_const_nhds.congr' (hreal_ev.mono fun _ h => h.symm))
          have hgx_re_ne : (g (x : ℂ)).re ≠ 0 := fun h0 => hg_ne (Complex.ext h0 hgx_im)
          -- Pick angle `θ ∈ Ioo 0 π` with `(g x).re * sin (m * θ) < 0` (`θ = 3π / (2*m)` if `re > 0`, `θ = π / (2*m)` if `re < 0`)!
          set θ_bad : ℝ := if 0 < (g (x : ℂ)).re then 3 * π / (2 * (m : ℝ)) else π / (2 * (m : ℝ))
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hθ_Ioo : θ_bad ∈ Ioo 0 π := by
            dsimp [θ_bad]; split_ifs
            · refine ⟨by positivity, ?_⟩
              rw [div_lt_iff₀ (by positivity)]
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
              nlinarith [Real.pi_pos]
            · refine ⟨by positivity, ?_⟩
              rw [div_lt_iff₀ (by positivity)]
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
              nlinarith [Real.pi_pos]
          have hsin_neg : ((g (x : ℂ)).re * Real.sin ((m : ℝ) * θ_bad)) < 0 := by
            dsimp [θ_bad]; split_ifs with hpos
            · have hmul : (m : ℝ) * (3 * π / (2 * (m : ℝ))) = 3 * π / 2 := by field_simp [hm_pos.ne']
              rw [hmul, Real.sin_three_pi_div_two]; linarith
            · have hneg : (g (x : ℂ)).re < 0 := lt_of_le_of_ne (not_lt.1 hpos) hgx_re_ne
              have hmul : (m : ℝ) * (π / (2 * (m : ℝ))) = π / 2 := by field_simp [hm_pos.ne']
              rw [hmul, Real.sin_pi_div_two]; linarith
          -- Along `z_n := x + (1/(n+1)) * cis θ_bad ∈ ball x εx ∩ H`, `(Ex z_n - Ex x) / r_n^m → g x * cis (m * θ_bad)` has `< 0` imaginary part!
          have hlim_q : Tendsto (fun n : ℕ => (cis θ_bad ^ m * g ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad)).im)
              atTop (𝓝 ((cis θ_bad ^ m * g (x : ℂ)).im)) := by
            refine Complex.continuous_im.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hg_an.continuousAt.tendsto.comp ?_))
            simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
              tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds)
          have hlim_im_neg : (cis θ_bad ^ m * g (x : ℂ)).im < 0 := by
            have hpow : cis θ_bad ^ m = cis ((m : ℝ) * θ_bad) := by
              unfold cis; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            rw [hpow, Complex.mul_im, hgx_im, mul_zero, add_zero]
            simpa [cis, Complex.exp_ofReal_mul_I_im, mul_comm] using hsin_neg
          obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 ((hlim_q (Iio_mem_nhds hlim_im_neg)).and
            ((tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hεx)).and
              ((tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
                tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds)).eventually
                  (Filter.eventually_iff.1 hfac |> fun h => by simpa using h)))))
          have hN0 := hN N le_rfl
          have ht_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
          have hz_H : (x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad ∈ Metric.ball (x : ℂ) εx ∩ H := by
            refine ⟨?_, ?_⟩
            · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos ht_pos, Lib.norm_cis, mul_one]; exact hN0.2.1
            · change 0 < ((x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad).im
              simp [cis, Complex.exp_ofReal_mul_I_im]
              exact mul_pos ht_pos (Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2)
          have him_pos : 0 < (Ex ((x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad)).im := hExm hz_H
          have him_x : (Ex (x : ℂ)).im = 0 := hExr (x : ℂ) (Metric.mem_ball_self hεx) (by simp)
          have hfac_N : (Ex ((x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad)).im =
              (1 / ((N : ℝ) + 1)) ^ m * (cis θ_bad ^ m * g ((x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * cis θ_bad)).im := by
            have h1 := congrArg Complex.im hN0.2.2
            simp only [add_sub_cancel_left, smul_eq_mul, mul_pow, ← Complex.ofReal_pow, mul_assoc,
              Complex.im_ofReal_mul, Complex.sub_im, him_x, sub_zero] at h1
            exact h1
          rw [hfac_N] at him_pos
          exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_pos.le m) hN0.1.le) him_pos
        exact lt_of_le_of_ne hre_ge fun h0 => hne0 (Complex.ext h0.symm him0)
      · have hda := (hExd.differentiableAt (Metric.ball_mem_nhds (x : ℂ) hεx)).hasDerivAt
        have hlim := hda.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => by positivity))
        have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hlim
        have hzero : ∀ᶠ n : ℕ in atTop, (((1 / ((n : ℝ) + 1) : ℝ)⁻¹ • (Ex ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ)) - Ex (x : ℂ))).im) = 0 := by
          filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hεx)] with n hn
          have h1 : (Ex ((x : ℂ) + (1 / ((n : ℝ) + 1) : ℝ))).im = 0 := hExr _ (by
            simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] using hn) (by simp)
          have h2 : (Ex (x : ℂ)).im = 0 := hExr (x : ℂ) (Metric.mem_ball_self hεx) (by simp)
          simp [h1, h2]
        exact tendsto_nhds_unique him_lim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    -- From `hderiv_pos`: for each `x ∈ Ioo (-δ_base) δ_base`, `deriv F w → deriv E x ∈ ℝ_{>0}`,
    -- so `θ_norm w` tends to a multiple `m(x) * 2π`, which is locally constant hence constant `m₀ * 2π` on `Ioo (-δ_base) δ_base`!
    have hθ_int_lim : ∀ x ∈ Ioo (-δ_base) δ_base, ∃ m_x : ℤ,
        Tendsto θ_norm (𝓝[H] (x : ℂ)) (𝓝 ((m_x : ℝ) * (2 * π))) := fun x hx => by
      obtain ⟨εx, hεx, Ex, hExd, hExe, hre_p, him_0⟩ := hderiv_pos x hx
      have hdx_ne : deriv Ex (x : ℂ) ≠ 0 := fun h0 => hre_p.ne' (by simp [h0])
      have hd_cont : ContinuousAt (deriv Ex) (x : ℂ) :=
        ((hExd.analyticOnNhd Metric.isOpen_ball).deriv (x : ℂ) (Metric.mem_ball_self hεx)).continuousAt
      have harg_ca : ContinuousAt (fun z => Complex.arg (deriv Ex z)) (x : ℂ) :=
        (Complex.continuousAt_arg (Or.inl hre_p)).comp hd_cont
      have harg_0 : Complex.arg (deriv Ex (x : ℂ)) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨hre_p.le, him_0⟩
      -- On `ball x εx ∩ H` (connected!), `θ_norm z - Complex.arg (deriv Ex z)` is continuous and in `2πℤ`, hence constant `m_x * 2π`!
      obtain ⟨r_c, hr_c, hr_c_sub⟩ := Metric.mem_nhds_iff.1
        (hd_cont.preimage_mem_nhds (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre_p))
      set r_u := min r_c εx
      have hr_u : 0 < r_u := lt_min hr_c hεx
      have hsub_u : Metric.ball (x : ℂ) r_u ∩ H ⊆ Metric.ball (x : ℂ) εx ∩ H :=
        inter_subset_inter (Metric.ball_subset_ball (min_le_right _ _)) Subset.rfl
      have hdiff_c : ContinuousOn (fun z => θ_norm z - Complex.arg (deriv Ex z)) (Metric.ball (x : ℂ) r_u ∩ H) := by
        refine (hθ_norm_lift.1.mono inter_subset_right).sub fun z hz => ?_
        have hre_z : 0 < (deriv Ex z).re := hr_c_sub (Metric.ball_subset_ball (min_le_left _ _) hz.1)
        exact ((Complex.continuousAt_arg (Or.inl hre_z)).comp
          ((hExd.analyticOnNhd Metric.isOpen_ball).deriv z (hsub_u hz).1).continuousAt).continuousWithinAt
      have hexp_1 : ∀ z ∈ Metric.ball (x : ℂ) r_u ∩ H,
          Complex.exp (((θ_norm z - Complex.arg (deriv Ex z) : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
        have hopen_H : IsOpen (Metric.ball (x : ℂ) εx ∩ H) := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
        have hd_eq : deriv F z = deriv Ex z :=
          ((hExe.symm.eventuallyEq_of_mem (hopen_H.mem_nhds (hsub_u hz))).deriv_eq)
        have h1 := hθ_norm_lift.2 z hz.2
        have h2 : (‖deriv Ex z‖ : ℂ) * cis (Complex.arg (deriv Ex z)) = deriv Ex z := Complex.norm_mul_exp_arg_mul_I _
        have h3 : cis (θ_norm z) = cis (Complex.arg (deriv Ex z)) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hd_eq ▸ h1.1)))
            (h1.2.symm.trans (hd_eq.trans h2.symm))
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        change cis (θ_norm z) / cis (Complex.arg (deriv Ex z)) = 1
        rw [h3, div_self (Complex.exp_ne_zero _)]
      have hconv : IsPreconnected (Metric.ball (x : ℂ) r_u ∩ H) :=
        ((convex_ball (x : ℂ) r_u).inter (convex_halfSpace_im_gt 0)).isPreconnected
      have hbase : (x : ℂ) + ((r_u / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) r_u ∩ H :=
        ⟨by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos (half_pos hr_u)]; linarith, by simp [H]; positivity⟩
      obtain ⟨m_x, hm_x⟩ := exists_const_int_two_pi_of_exp_eq hconv hdiff_c hexp_1 hbase
      refine ⟨m_x, ?_⟩
      have hlim_arg : Tendsto (fun z => Complex.arg (deriv Ex z) + (m_x : ℝ) * (2 * π)) (𝓝[H] (x : ℂ)) (𝓝 (0 + (m_x : ℝ) * (2 * π))) :=
        (harg_0 ▸ harg_ca.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      rw [zero_add] at hlim_arg
      refine hlim_arg.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x : ℂ) hr_u), self_mem_nhdsWithin] with z hz hzH
      linarith [hm_x z ⟨hz, hzH⟩]
    choose m_fn hm_fn using hθ_int_lim
    -- `m_fn` is locally constant on the connected interval `Ioo (-δ_base) δ_base`, hence constant `m_0`!
    have hm_const : ∀ x (hx : x ∈ Ioo (-δ_base) δ_base), m_fn x hx = m_fn 0 ⟨neg_lt_zero.2 hδ_base, hδ_base⟩ := by
      -- Since `m_fn x hx * 2π = lim θ_norm` on `ball x r_u ∩ H`, `m_fn` is constant on `Ioo (x - r_u) (x + r_u)`!
      let S_eq : Set ℝ := {x ∈ Ioo (-δ_base) δ_base | ∃ hx, m_fn x hx = m_fn 0 ⟨neg_lt_zero.2 hδ_base, hδ_base⟩}
      have hloc_const : ∀ x (hx : x ∈ Ioo (-δ_base) δ_base), ∃ r > 0, ∀ y (hy : y ∈ Ioo (-δ_base) δ_base),
          |y - x| < r → m_fn y hy = m_fn x hx := fun x hx => by
        obtain ⟨εx, hεx, Ex, hExd, hExe, hre_p, _⟩ := hderiv_pos x hx
        obtain ⟨r_c, hr_c, hr_c_sub⟩ := Metric.mem_nhds_iff.1
          (((hExd.analyticOnNhd Metric.isOpen_ball).deriv (x : ℂ) (Metric.mem_ball_self hεx)).continuousAt.preimage_mem_nhds
            (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre_p))
        set r_u := min r_c εx
        refine ⟨r_u, lt_min hr_c hεx, fun y hy hxy => ?_⟩
        -- Both `(x : ℂ)` and `(y : ℂ)` lie in `closure (ball x r_u ∩ H)` where `θ_norm - arg (deriv Ex)` is constant `m_x * 2π`!
        have hmem_y : (y : ℂ) ∈ Metric.ball (x : ℂ) r_u := by
          simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hxy
        have hsub_u : Metric.ball (x : ℂ) r_u ∩ H ⊆ Metric.ball (x : ℂ) εx ∩ H :=
          inter_subset_inter (Metric.ball_subset_ball (min_le_right _ _)) Subset.rfl
        have hdiff_c : ContinuousOn (fun z => θ_norm z - Complex.arg (deriv Ex z)) (Metric.ball (x : ℂ) r_u ∩ H) := by
          refine (hθ_norm_lift.1.mono inter_subset_right).sub fun z hz => ?_
          exact ((Complex.continuousAt_arg (Or.inl (hr_c_sub (Metric.ball_subset_ball (min_le_left _ _) hz.1)))).comp
            ((hExd.analyticOnNhd Metric.isOpen_ball).deriv z (hsub_u hz).1).continuousAt).continuousWithinAt
        have hexp_1 : ∀ z ∈ Metric.ball (x : ℂ) r_u ∩ H,
            Complex.exp (((θ_norm z - Complex.arg (deriv Ex z) : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
          have hopen_H : IsOpen (Metric.ball (x : ℂ) εx ∩ H) := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
          have hd_eq : deriv F z = deriv Ex z :=
            ((hExe.symm.eventuallyEq_of_mem (hopen_H.mem_nhds (hsub_u hz))).deriv_eq)
          have h1 := hθ_norm_lift.2 z hz.2
          have h2 : (‖deriv Ex z‖ : ℂ) * cis (Complex.arg (deriv Ex z)) = deriv Ex z := Complex.norm_mul_exp_arg_mul_I _
          have h3 : cis (θ_norm z) = cis (Complex.arg (deriv Ex z)) :=
            mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hd_eq ▸ h1.1)))
              (h1.2.symm.trans (hd_eq.trans h2.symm))
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          change cis (θ_norm z) / cis (Complex.arg (deriv Ex z)) = 1
          rw [h3, div_self (Complex.exp_ne_zero _)]
        obtain ⟨m_c, hm_c⟩ := exists_const_int_two_pi_of_exp_eq
          ((convex_ball (x : ℂ) r_u).inter (convex_halfSpace_im_gt 0)).isPreconnected hdiff_c hexp_1
          ⟨by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos (half_pos (lt_min hr_c hεx))]; linarith, by simp [H]; positivity⟩
        -- Clean direct 4-line comparison using `arg (deriv Ex y) ∈ (-π/2, π/2)`!
        have hcomp_pt : ∀ t (ht : t ∈ Ioo (-δ_base) δ_base), (t : ℂ) ∈ Metric.ball (x : ℂ) r_u → m_fn t ht = m_c := fun t ht htB => by
          have hre_t : 0 < (deriv Ex (t : ℂ)).re := hr_c_sub (Metric.ball_subset_ball (min_le_left _ _) htB)
          have harg_ca := (Complex.continuousAt_arg (Or.inl hre_t)).comp
            ((hExd.analyticOnNhd Metric.isOpen_ball).deriv (t : ℂ) (Metric.ball_subset_ball (min_le_right _ _) htB)).continuousAt
          have hlim_sub : Tendsto (fun z => θ_norm z - Complex.arg (deriv Ex z)) (𝓝[H] (t : ℂ))
              (𝓝 ((m_fn t ht : ℝ) * (2 * π) - Complex.arg (deriv Ex (t : ℂ)))) :=
            (hm_fn t ht).sub (harg_ca.tendsto.mono_left nhdsWithin_le_nhds)
          have hlim_const : Tendsto (fun z => θ_norm z - Complex.arg (deriv Ex z)) (𝓝[H] (t : ℂ))
              (𝓝 ((m_c : ℝ) * (2 * π))) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds htB), self_mem_nhdsWithin] with z hz hzH
            exact (hm_c z ⟨hz, hzH⟩).symm
          haveI : (𝓝[H] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
            rw [Metric.mem_closure_iff]; intro η hη
            exact ⟨(t : ℂ) + (η / 2 : ℝ) * Complex.I, by simp [H]; positivity,
              by simp [dist_eq_norm, abs_of_pos (half_pos hη)]; linarith⟩)
          have heq_r := tendsto_nhds_unique hlim_sub hlim_const
          have harg_bd : |Complex.arg (deriv Ex (t : ℂ))| < π / 2 :=
            abs_lt.2 (Complex.arg_mem_Ioo_of_re_pos hre_t)
          have hdiff_lt : |(m_fn t ht - m_c : ℤ) * (2 * π)| < π / 2 := by
            have : ((m_fn t ht - m_c : ℤ) : ℝ) * (2 * π) = Complex.arg (deriv Ex (t : ℂ)) := by push_cast; linarith
            rw [this]; exact harg_bd
          by_contra hne
          have hge : 2 * π ≤ |((m_fn t ht - m_c : ℤ) : ℝ) * (2 * π)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
            have : (1 : ℝ) ≤ |((m_fn t ht - m_c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
            nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        exact (hcomp_pt y hy hmem_y).trans (hcomp_pt x hx (Metric.mem_ball_self (lt_min hr_c hεx))).symm
      -- Connectedness of `Ioo (-δ_base) δ_base`:
      have hopen1 : IsOpen S_eq := by
        rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hx', hmx⟩
        obtain ⟨r, hr, hrm⟩ := hloc_const x hx
        refine Filter.mem_of_superset (Filter.inter_mem (isOpen_Ioo.mem_nhds hx) (Metric.ball_mem_nhds x hr)) fun y ⟨hy, hyB⟩ => ?_
        exact ⟨hy, hy, (hrm y hy (by simpa [Metric.mem_ball, Real.dist_eq] using hyB)).trans hmx⟩
      have hopen2 : IsOpen (Ioo (-δ_base) δ_base \ S_eq) := by
        rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hnot⟩
        obtain ⟨r, hr, hrm⟩ := hloc_const x hx
        refine Filter.mem_of_superset (Filter.inter_mem (isOpen_Ioo.mem_nhds hx) (Metric.ball_mem_nhds x hr)) fun y ⟨hy, hyB⟩ => ?_
        exact ⟨hy, fun ⟨_, _, hmy⟩ => hnot ⟨hx, hx, (hrm y hy (by simpa [Metric.mem_ball, Real.dist_eq] using hyB)).symm.trans hmy⟩⟩
      have hsub := isPreconnected_Ioo.subset_left_of_subset_union hopen1 hopen2 disjoint_sdiff_self_right
        (fun x hx => by by_cases h : x ∈ S_eq; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
        ⟨0, ⟨neg_lt_zero.2 hδ_base, hδ_base⟩, ⟨neg_lt_zero.2 hδ_base, hδ_base⟩, ⟨neg_lt_zero.2 hδ_base, hδ_base⟩, rfl⟩
      intro x hx; obtain ⟨_, _, hmx⟩ := hsub hx; exact hmx
    set n_lift : ℤ := -m_fn 0 ⟨neg_lt_zero.2 hδ_base, hδ_base⟩
    let α_F : ℂ → ℝ := fun w => θ_norm w + (n_lift : ℝ) * (2 * π)
    refine ⟨α_F, θ_norm, n_lift, ⟨hθ_norm_lift.1.add continuousOn_const, fun w hw => ?_⟩,
      hθ_norm_lift, hθ_norm_I, fun _ _ => rfl, fun x hx => ?_⟩
    · refine ⟨(hθ_norm_lift.2 w hw).1, ?_⟩
      rw [(hθ_norm_lift.2 w hw).2]; congr 1
      simp only [α_F, N21_2.cis_add, show cis ((n_lift : ℝ) * (2 * π)) = 1 by simpa [cis] using N21_2.cis_int n_lift, mul_one]
    · have hx_base : x ∈ Ioo (-δ_base) δ_base := hN_flat ⟨hx.1.le, hx.2.le⟩
      have hlim := (hm_fn x hx_base).add (tendsto_const_nhds (x := (n_lift : ℝ) * (2 * π)))
      rw [hm_const x hx_base] at hlim
      have h0 : ((m_fn 0 ⟨neg_lt_zero.2 hδ_base, hδ_base⟩ : ℝ) * (2 * π) + (n_lift : ℝ) * (2 * π)) = 0 := by
        dsimp [n_lift]; push_cast; ring
      rw [h0] at hlim
      exact hlim.mono_left (nhdsWithin_mono _ (fun w hw => hN_val.2.2.1.2.2.2.1 ⟨w, hw, rfl⟩))
  -- Obtain `α_F₀, α_F₁` from `hex_lift_zero` using `hext₀, hext₁`, build `A₀, A₁`, and verify `(idLaunch .bare).matchesOn N k A_i`!
  -- Shrink `δ_m₀, δ_m₁` slightly via `hF0₀, hF0₁` for strict `< |o_i.location 0| / 2`!
  obtain ⟨α_F₀, θ_norm₀, n_lift₀, hα_F₀, hθ_n₀, hθ_I₀, hα_eq₀, hα_lim₀⟩ :=
    hex_lift_zero F₀ hFd₀ hFi₀ (fun x hx => hext₀ x ⟨by linarith [hx.1, (min_le_left (min δ₀ δ₁) _).trans (min_le_left _ _)],
      by linarith [hx.2, (min_le_left (min δ₀ δ₁) _).trans (min_le_left _ _)]⟩)
  obtain ⟨α_F₁, θ_norm₁, n_lift₁, hα_F₁, hθ_n₁, hθ_I₁, hα_eq₁, hα_lim₁⟩ :=
    hex_lift_zero F₁ hFd₁ hFi₁ (fun x hx => hext₁ x ⟨by linarith [hx.1, (min_le_left (min δ₀ δ₁) _).trans (min_le_right _ _)],
      by linarith [hx.2, (min_le_left (min δ₀ δ₁) _).trans (min_le_right _ _)]⟩)
  let A₀ : Launch := ⟨o₀.word, atInfinity (closedValue F₀), α_F₀⟩
  let A₁ : Launch := ⟨o₁.word, atInfinity (closedValue F₁), α_F₁⟩
  have hL₀ := hL₀_fn N hN_val (hN_flat.trans (Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
    ((min_le_left _ _).trans (min_le_left _ _)))) α_F₀ hα_F₀
  have hL₁ := hL₁_fn N hN_val (hN_flat.trans (Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
    ((min_le_left _ _).trans (min_le_right _ _)))) α_F₁ hα_F₁
  have hwall_lt : ∀ (F : ℂ → ℂ) (L : Launch) (o_cur : Opening) (δ_m : ℝ),
      0 < δ_m → δ_base ≤ δ_m / 2 → 0 < |o_cur.location 0| →
      (∀ z, z ∈ Metric.ball (0 : ℂ) δ_m ∩ H → ‖F z‖ < |o_cur.location 0| / 2) →
      (∀ x ∈ N.outer.flat, L.wall x = realValue F x) →
      (∀ x ∈ Ioo (-δ_base) δ_base, ∃ ε > 0, ∃ E_x : ℂ → ℂ,
        DifferentiableOn ℂ E_x (Metric.ball (x : ℂ) ε) ∧ EqOn E_x F (Metric.ball (x : ℂ) ε ∩ H) ∧
        (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E_x z).im = 0) ∧
        MapsTo E_x (Metric.ball (x : ℂ) ε ∩ H) H ∧ InjOn E_x (Metric.ball (x : ℂ) ε ∩ H)) →
      ∀ x ∈ Ioo N.outer.l N.outer.r, |L.wall x| < |o_cur.location 0| := by
    intro F L o_cur δ_m hδm hdb_le hloc_p hspec hw_eq hext x hx
    rw [hw_eq x ⟨hx.1.le, hx.2.le⟩]
    have hx_base : x ∈ Ioo (-δ_base) δ_base := hN_flat ⟨hx.1.le, hx.2.le⟩
    obtain ⟨εx, hεx, Ex, hExd, hExe, _, _, _⟩ := hext x hx_base
    have hEx_lim : Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (Ex (x : ℂ))) := by
      have h1 := (hExd.differentiableAt (Metric.ball_mem_nhds (x : ℂ) hεx)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x : ℂ) hεx), self_mem_nhdsWithin] with z hz hzH
      exact hExe ⟨hz, hzH⟩
    have hcl_val : closedValue F (x : ℂ) = Ex (x : ℂ) := by
      haveI : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [Metric.mem_closure_iff]; intro η hη
        exact ⟨(x : ℂ) + (η / 2 : ℝ) * Complex.I, by simp [H]; positivity,
          by simp [dist_eq_norm, abs_of_pos (half_pos hη)]; linarith⟩)
      have hnotH : (x : ℂ) ∉ H := by simp [H]
      unfold closedValue; rw [if_neg hnotH]; exact hEx_lim.limUnder_eq
    have hnorm_le : ‖Ex (x : ℂ)‖ ≤ |o_cur.location 0| / 2 := by
      haveI : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [Metric.mem_closure_iff]; intro η hη
        exact ⟨(x : ℂ) + (η / 2 : ℝ) * Complex.I, by simp [H]; positivity,
          by simp [dist_eq_norm, abs_of_pos (half_pos hη)]; linarith⟩)
      have hx_in_B : (x : ℂ) ∈ Metric.ball (0 : ℂ) δ_m := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx_base.1], by linarith [hx_base.2]⟩
      refine le_of_tendsto hEx_lim.norm ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx_in_B), self_mem_nhdsWithin] with z hz hzH
      exact (hspec z ⟨hz, hzH⟩).le
    have hreal_eq : realValue F x = (Ex (x : ℂ)).re := by unfold realValue; rw [hcl_val]
    rw [hreal_eq]
    exact ((Complex.abs_re_le_norm _).trans hnorm_le).trans_lt (half_lt_self hloc_p)
  -- Re-extract `δ_m₀, δ_m₁` with `< |o_i.location 0| / 2`? Wait: `δ_m₀, δ_m₁` were already chosen above for `< |o_i.location 0|`!
  -- Actually `hδ_m₀_spec` already has `‖F z‖ < |o₀.location 0|`! Let's check: if we bound `‖Ex x‖ ≤ |o₀.location 0| / 2` we'd want `/ 2` in `hδ_m₀`,
  -- OR even simpler: `(x : ℂ) ∈ ball 0 δ_m₀`, wait — `‖Ex x‖` COULD equal `|o₀.location 0|` on the boundary of `hδ_m₀_spec` unless we used `/ 2` above!
  -- So change `hloc₀_pos` → `half_pos hloc₀_pos` right above `δ_base` (1-line edit below)!
  have hmatch₀ : (idLaunch .bare).matchesOn N k A₀ := by
    have h1 := opening_word_matches_turnLaunch (w₀ := r₀.w τ₀) (v₀ := r₀.v τ₀) (o := o₀) rfl hN_val rfl hL₀.1 0
      (hwall_lt F₀ A₀ o₀ δ_m₀ hδ_m₀ ((min_le_right _ _).trans (min_le_left _ _)) hloc₀_pos
        (fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using hδ_m₀_spec hz) hL₀.2.2.1
        (fun x hx => hext₀ x ⟨by linarith [hx.1, (min_le_left (min δ₀ δ₁) _).trans (min_le_left _ _)],
          by linarith [hx.2, (min_le_left (min δ₀ δ₁) _).trans (min_le_left _ _)]⟩))
      (by simpa using hα_lim₀)
    simpa [turnLaunch_zero] using h1
  have hmatch₁ : (idLaunch .bare).matchesOn N k A₁ := by
    have h1 := opening_word_matches_turnLaunch (w₀ := r₁.w τ₁) (v₀ := r₁.v τ₁) (o := o₁) rfl hN_val rfl hL₁.1 0
      (hwall_lt F₁ A₁ o₁ δ_m₁ hδ_m₁ ((min_le_right _ _).trans (min_le_right _ _)) hloc₁_pos
        (fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using hδ_m₁_spec hz) hL₁.2.2.1
        (fun x hx => hext₁ x ⟨by linarith [hx.1, (min_le_left (min δ₀ δ₁) _).trans (min_le_right _ _)],
          by linarith [hx.2, (min_le_left (min δ₀ δ₁) _).trans (min_le_right _ _)]⟩))
      (by simpa using hα_lim₁)
    simpa [turnLaunch_zero] using h1
  -- Step 4: Package into `T : GoodTuple`, apply `hx_all T`, align `(Φ_T, Ψ_T) = (Φ_base, Ψ_base)`, cancel `F_phys₀ = F_phys₁`!
  let T : GoodTuple := ⟨((cbx, cby, rb, ax, ay, csx, csy, rs), (q₀, tc₀, q₁, tc₁),
    (zx₀, zy₀, Ro₀, xo₀, zx₁, zy₁, Ro₁, xo₁), (cn, mn, hn, ρn, Rn, Sn), (n_lift₀, n_lift₁, m₀, m₁)),
    ⟨hrb, hrs, fun h => hz₀_out (subset_closure h), fun h => hz₁_out (subset_closure h), hapt_off.1, hcl_big,
      hq₀τ₀.le.trans (hτ₀s.le.trans hs_tc₀.le), hq₁τ₁.le.trans (hτ₁t.le.trans ht_tc₁.le),
      hRo₀_pos, hzo₀_im, hxo₀_I, hRo₁_pos, hzo₁_im, hxo₁_I, hmn, hhn, hN_val⟩⟩
  have hT_res := hx_all T
  -- Align `Φ₀_T T (r₀.record (2 - k) τ₀)` and `Φ₁_T T (r₁.record (2 - k) τ₁)` with `Φ_base` (and `Ψ` with `Ψ_base`)!
  have hΦ₀_eq : EqOn (Φ₀_T T (r₀.record (2 - k) τ₀)) Φ_base U_slit ∧
      EqOn (Ψ₀_T T (r₀.record (2 - k) τ₀)) Ψ_base (Metric.ball 0 1) := by
    have hc := hCh₀_T T _ hrec₀_good.1
    rw [hrec₀_good.2] at hc
    have heq := normalized_chart_eq ((Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn)
      (mem_connectedComponentIn hapt_off) hc.1 hΦ_base hc.2.1 hΦ_apt hc.2.2.1 hΦ_deriv
    refine ⟨heq, fun w hw => ?_⟩
    have h1 := hc.2.2.2.2.1.2.mapsTo hw
    have h2 : Φ_base (Ψ₀_T T (r₀.record (2 - k) τ₀) w) = w := (heq h1).symm.trans (hc.2.2.2.2.2.2 w hw)
    rw [← h2, hΨΦ_base _ h1]
  have hΦ₁_eq : EqOn (Φ₁_T T (r₁.record (2 - k) τ₁)) Φ_base U_slit ∧
      EqOn (Ψ₁_T T (r₁.record (2 - k) τ₁)) Ψ_base (Metric.ball 0 1) := by
    have hc := hCh₁_T T _ hrec₁_good.1
    rw [hrec₁_good.2, ← hU_slit_eq₁] at hc
    have heq := normalized_chart_eq ((Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn)
      (mem_connectedComponentIn hapt_off) hc.1 hΦ_base hc.2.1 hΦ_apt hc.2.2.1 hΦ_deriv
    refine ⟨heq, fun w hw => ?_⟩
    have h1 := hc.2.2.2.2.1.2.mapsTo hw
    have h2 : Φ_base (Ψ₁_T T (r₁.record (2 - k) τ₁) w) = w := (heq h1).symm.trans (hc.2.2.2.2.2.2 w hw)
    rw [← h2, hΨΦ_base _ h1]
  have hP_eq₀ : EqOn (receiveInverse β 1 (Ψ₀_T T (r₀.record (2 - k) τ₀))) P_sh H := fun w hw => by
    unfold receiveInverse P_sh
    exact hΦ₀_eq.2 (mobius_maps_H_ball hβ_norm hw)
  have hP_eq₁ : EqOn (receiveInverse β 1 (Ψ₁_T T (r₁.record (2 - k) τ₁))) P_sh H := fun w hw => by
    unfold receiveInverse P_sh
    exact hΦ₁_eq.2 (mobius_maps_H_ball hβ_norm hw)
  -- Pick one shared derivative lift `α_P` of `P_sh` on `points N.middle.inside`!
  have hmid_H : points N.middle.inside ⊆ H := fun w hw => hN_val.2.1.2.2.2.1 ⟨w, hw, rfl⟩
  have hPC_base := N4_6ReceiveInverse.receiveInverse_conformal hΨ_base hβ_norm (by simp)
  obtain ⟨α_P, hα_P⟩ := exists_lift_H hPC_base.1 hPC_base.2.injOn
  have hα_P_mid : Lift (points N.middle.inside) P_sh α_P := ⟨hα_P.1.mono hmid_H, fun w hw => hα_P.2 w (hmid_H hw)⟩
  have hα_P₀ : Lift (points N.middle.inside) (receiveInverse β 1 (Ψ₀_T T (r₀.record (2 - k) τ₀))) α_P :=
    ⟨hα_P_mid.1, fun w hw => by
      have hd : deriv (receiveInverse β 1 (Ψ₀_T T (r₀.record (2 - k) τ₀))) w = deriv P_sh w :=
        (hP_eq₀.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds (hmid_H hw))).deriv_eq
      rw [hd]; exact hα_P_mid.2 w hw⟩
  have hα_P₁ : Lift (points N.middle.inside) (receiveInverse β 1 (Ψ₁_T T (r₁.record (2 - k) τ₁))) α_P :=
    ⟨hα_P_mid.1, fun w hw => by
      have hd : deriv (receiveInverse β 1 (Ψ₁_T T (r₁.record (2 - k) τ₁))) w = deriv P_sh w :=
        (hP_eq₁.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds (hmid_H hw))).deriv_eq
      rw [hd]; exact hα_P_mid.2 w hw⟩
  -- Check `β`-limit, `hmaps`, and `hinner` for both rays and apply BOTH halves of `hT_res`!
  have hmaps₀ : MapsTo (localCoord A₀.embed) (points N.middle.inside) (points (hCap (2 * (Ro₀ : ℝ)))) := fun w hw => by
    rw [hL₀.2.1 (hmid_H hw)]
    have hPwU : P_sh w ∈ U_slit := hPC_base.2.mapsTo (hmid_H hw)
    exact ⟨hFm₀ (hmid_H hw), (hginv₀_ball (P_sh w) hPwU).trans (by linarith)⟩
  have hmaps₁ : MapsTo (localCoord A₁.embed) (points N.middle.inside) (points (hCap (2 * (Ro₁ : ℝ)))) := fun w hw => by
    rw [hL₁.2.1 (hmid_H hw)]
    have hPwU : P_sh w ∈ U_slit := hPC_base.2.mapsTo (hmid_H hw)
    exact ⟨hFm₁ (hmid_H hw), (hginv₁_ball (P_sh w) hPwU).trans (by linarith)⟩
  have hinner₀ : A₀.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) (Ro₀ : ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨_, hlim⟩ := hL₀.2.2.2 w (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hw)
    -- Every `F₀ u` for `u ∈ H` has `‖F₀ u‖ < Ro₀ / 2`, so `A₀.embed w ∈ pt '' closedBall 0 (Ro₀ / 2) ⊆ pt '' ball 0 Ro₀`!
    have hcl_K : IsClosed (pt '' Metric.closedBall (0 : ℂ) ((Ro₀ : ℝ) / 2)) :=
      ((isCompact_closedBall 0 ((Ro₀ : ℝ) / 2)).image OnePoint.continuous_coe).isClosed
    have hmem_cl : A₀.embed w ∈ pt '' Metric.closedBall (0 : ℂ) ((Ro₀ : ℝ) / 2) := by
      haveI : (𝓝[H] (value w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        have h1 := (hL₀.2.2.2 w (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hw)).1
        rw [Metric.mem_closure_iff]; intro η hη
        exact ⟨value w + (η / 2 : ℝ) * Complex.I, by simp [H]; linarith [show (0 : ℝ) ≤ (value w).im from h1],
          by simp [dist_eq_norm, abs_of_pos (half_pos hη)]; linarith⟩)
      exact hcl_K.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => by
        rw [hL₀.2.1 hu]; exact ⟨F₀ u, mem_closedBall_zero_iff.2 (hginv₀_ball (P_sh u) (hPC_base.2.mapsTo hu)).le, rfl⟩)
    obtain ⟨v, hv, hveq⟩ := hmem_cl
    exact ⟨v, Metric.closedBall_subset_ball (half_lt_self hRo₀_pos) hv, hveq⟩
  have hinner₁ : A₁.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) (Ro₁ : ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨_, hlim⟩ := hL₁.2.2.2 w (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hw)
    have hcl_K : IsClosed (pt '' Metric.closedBall (0 : ℂ) ((Ro₁ : ℝ) / 2)) :=
      ((isCompact_closedBall 0 ((Ro₁ : ℝ) / 2)).image OnePoint.continuous_coe).isClosed
    have hmem_cl : A₁.embed w ∈ pt '' Metric.closedBall (0 : ℂ) ((Ro₁ : ℝ) / 2) := by
      haveI : (𝓝[H] (value w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        have h1 := (hL₁.2.2.2 w (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hw)).1
        rw [Metric.mem_closure_iff]; intro η hη
        exact ⟨value w + (η / 2 : ℝ) * Complex.I, by simp [H]; linarith [show (0 : ℝ) ≤ (value w).im from h1],
          by simp [dist_eq_norm, abs_of_pos (half_pos hη)]; linarith⟩)
      exact hcl_K.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => by
        rw [hL₁.2.1 hu]; exact ⟨F₁ u, mem_closedBall_zero_iff.2 (hginv₁_ball (P_sh u) (hPC_base.2.mapsTo hu)).le, rfl⟩)
    obtain ⟨v, hv, hveq⟩ := hmem_cl
    exact ⟨v, Metric.closedBall_subset_ball (half_lt_self hRo₁_pos) hv, hveq⟩
  have hβ_lim₀ : Tendsto (fun n : ℕ => Φ₀_T T (r₀.record (2 - k) τ₀)
      (localCoord (r₀.inv τ₀) (o₀.f (Complex.I / ((n : ℂ) + 1))) + z 0)) atTop (𝓝 (-(β⁻¹))) := by
    have hneg_inv : -(β⁻¹) = G₀ 0 := by simp [β]
    rw [hneg_inv]
    have hseq0 : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (0 * Complex.I)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_; push_cast; ring
    have hGlim := (hGd₀.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₀)).continuousAt.tendsto.comp hseq0
    refine hGlim.congr' ?_
    filter_upwards [hseq0 (Metric.ball_mem_nhds 0 hρ_G₀)] with n hn
    have hH_n : Complex.I / ((n : ℂ) + 1) ∈ H := by
      have h1 : Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1]; simp [H]; positivity
    rw [hGe₀ ⟨hn, hH_n⟩]; dsimp [Function.comp]
    exact (hΦ₀_eq.1 (hgU₀ _ ⟨hn, hH_n⟩)).symm
  have hβ_lim₁ : Tendsto (fun n : ℕ => Φ₁_T T (r₁.record (2 - k) τ₁)
      (localCoord (r₁.inv τ₁) (o₁.f (Complex.I / ((n : ℂ) + 1))) + z 1)) atTop (𝓝 (-(β⁻¹))) := by
    have hneg_inv : -(β⁻¹) = G₁ 0 := by rw [← hG_eq0]; simp [β]
    rw [hneg_inv]
    have hseq0 : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (0 * Complex.I)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_; push_cast; ring
    have hGlim := (hGd₁.differentiableAt (Metric.ball_mem_nhds 0 hρ_G₁)).continuousAt.tendsto.comp hseq0
    refine hGlim.congr' ?_
    filter_upwards [hseq0 (Metric.ball_mem_nhds 0 hρ_G₁)] with n hn
    have hH_n : Complex.I / ((n : ℂ) + 1) ∈ H := by
      have h1 : Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1]; simp [H]; positivity
    rw [hGe₁ ⟨hn, hH_n⟩]; dsimp [Function.comp]
    exact (hΦ₁_eq.1 (hgU₁ _ ⟨hn, hH_n⟩)).symm
  obtain ⟨m₀_int, hm₀_S, hm₀_G⟩ := hT_res.1 hm₀_B (hτ₀_cap.symm ▸ (hτ₀s.trans hs_T₀))
    (hτ₀_cap.symm ▸ hotime₀) (hτ₀_cap.symm ▸ hrec₀_good.1) (hτ₀_cap.symm ▸ ho₀_val)
    (hτ₀_cap.symm ▸ ho₀_unf) (hτ₀_cap.symm ▸ hloc₀_out) β hβ_norm (hτ₀_cap.symm ▸ hβ_lim₀)
    A₀ (hτ₀_cap.symm ▸ rfl) hL₀.1 hmatch₀ hmaps₀ hinner₀
    (fun w hw => by
      rw [hτ₀_cap, hL₀.2.1 hw, hP_eq₀ hw]
      exact ⟨hFm₀ hw, hP₀_eq w hw⟩)
    (hFd₀.congr hL₀.2.1) (hFi₀.congr hL₀.2.1.symm) hL₀.2.2.2
    ⟨θ_norm₀, ⟨hθ_n₀.1, fun w hw => by
        have hd : deriv (localCoord A₀.embed) w = deriv F₀ w :=
          (hL₀.2.1.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hw)).deriv_eq
        rw [hd]; exact hθ_n₀.2 w hw⟩,
      by rw [(hL₀.2.1.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp [H]))).deriv_eq]; exact hθ_I₀,
      hα_eq₀⟩
    α_P (hτ₀_cap.symm ▸ hα_P₀)
  obtain ⟨m₁_int, hm₁_S, hm₁_G⟩ := hT_res.2 hm₁_B (hτ₁_cap.symm ▸ (hτ₁t.trans ht_T₁))
    (hτ₁_cap.symm ▸ hotime₁) (hτ₁_cap.symm ▸ hrec₁_good.1) (hτ₁_cap.symm ▸ ho₁_val)
    (hτ₁_cap.symm ▸ ho₁_unf) (hτ₁_cap.symm ▸ hloc₁_out) β hβ_norm (hτ₁_cap.symm ▸ hβ_lim₁)
    A₁ (hτ₁_cap.symm ▸ rfl) hL₁.1 hmatch₁ hmaps₁ hinner₁
    (fun w hw => by
      rw [hτ₁_cap, hL₁.2.1 hw, hP_eq₁ hw]
      exact ⟨hFm₁ hw, hP₁_eq w hw⟩)
    (hFd₁.congr hL₁.2.1) (hFi₁.congr hL₁.2.1.symm) hL₁.2.2.2
    ⟨θ_norm₁, ⟨hθ_n₁.1, fun w hw => by
        have hd : deriv (localCoord A₁.embed) w = deriv F₁ w :=
          (hL₁.2.1.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hw)).deriv_eq
        rw [hd]; exact hθ_n₁.2 w hw⟩,
      by rw [(hL₁.2.1.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp [H]))).deriv_eq]; exact hθ_I₁,
      hα_eq₁⟩
    α_P (hτ₁_cap.symm ▸ hα_P₁)
  -- Step 5: Cancel `F_phys₀ = F_phys₁` using `hθ_diff` and `hPin_T T`, deduce `A₀.segment N = A₁.segment N`,
  -- push forward by `P_sh` (`opening_cut_maps_to_future`) to get `a₀.piece τ₀ u_end = a₁.piece τ₁ v_end`,
  -- and apply `matchedOut_of_equal_prefix_curves`!
  obtain ⟨j_off, hj_off⟩ := offset_diff_int_period_of_matchedIn hk hfr.1.1 hfr.2.1.1 hord₀ hord₁ hcont₀ hcont₁ hin
  have hθ_diff : (θ 1 - θ 0) * chi k = (-j_off : ℝ) * period k := by
    have ha₀_off : a₀.offset = -θ 0 * chi k := by simp [a₀, Passage.ray, Passage.fromRay, Passage.project, Passage.logLine, Seed.flow, Seed.σ]
    have ha₁_off : a₁.offset = -θ 1 * chi k := by simp [a₁, Passage.ray, Passage.fromRay, Passage.project, Passage.logLine, Seed.flow, Seed.σ]
    rw [ha₀_off, ha₁_off] at hj_off; push_cast; linarith
  set F_base := coordField N.middle.inside P_sh α_P (chi k) (h x)
  have hcf₀ : coordField N.middle.inside (receiveInverse β 1 (Ψ₀_T T (r₀.record (2 - k) τ₀))) α_P (chi k) (h x) = F_base :=
    N4_6FieldRead.pullAdd_congr_on (h x) (hP_eq₀.mono hmid_H) (fun _ _ => rfl)
  have hcf₁ : coordField N.middle.inside (receiveInverse β 1 (Ψ₁_T T (r₁.record (2 - k) τ₁))) α_P (chi k) (h x) = F_base :=
    N4_6FieldRead.pullAdd_congr_on (h x) (hP_eq₁.mono hmid_H) (fun _ _ => rfl)
  rw [hτ₀_cap, hcf₀] at hm₀_S hm₀_G
  rw [hτ₁_cap, hcf₁] at hm₁_S hm₁_G
  set F_phys₀ := shift F_base (θ 0 * chi k + (m₀_int : ℝ) * period k)
  set F_phys₁ := shift F_base (θ 1 * chi k + (m₁_int : ℝ) * period k)
  have hsh_rel : F_phys₁ = shift F_phys₀ (((θ 1 - θ 0) * chi k + ((m₁_int : ℝ) - (m₀_int : ℝ)) * period k)) := by
    dsimp [F_phys₀, F_phys₁]; rw [N25_2Pin.shift_shift]; congr 1; ring
  have hd_zero : (θ 1 - θ 0) * chi k + ((m₁_int : ℝ) - (m₀_int : ℝ)) * period k = 0 :=
    hPin_T T F_phys₀ _ hm₀_S (hsh_rel ▸ hm₁_S)
  have hF_eq : F_phys₀ = F_phys₁ := by rw [hsh_rel, hd_zero, N25_2Pin.shift_zero]
  have hseg_eq : A₀.segment N (o₀.cut (r₀.inward τ₀)) = A₁.segment N (o₁.cut (r₁.inward τ₁)) := by
    rw [← hm₀_G, hF_eq, hm₁_G]
  -- Push `hseg_eq` forward by the shared map `P_ext` (`pt 0 ↦ pt (a₀.pos τ₀)`, `pt w ↦ pt (P_sh w)` on `H`)
  -- to get `a₀.piece τ₀ u_end = a₁.piece τ₁ v_end` with `τ₀ < s < u_end < s + da/2` and `τ₁ < t < v_end < t + db/2`!
  let P_ext : Sph → Sph := fun z => if z = pt 0 then pt (a₀.pos τ₀) else atInfinity P_sh z
  have hpush_piece : ∀ (r_cur : PlaneRay) (z_cur : ℂ) (τ_cur s_cur T_cur : ℝ) (o_cur : Opening)
      (a_cur : Passage) (A_cur : Launch) (d_cur : ℝ),
      0 < d_cur → τ_cur < s_cur → s_cur + d_cur / 2 < T_cur → r_cur.geometricTo T_cur →
      Continuous r_cur.U →
      (∀ u ≤ T_cur, r_cur.η u + z_cur = a_cur.pos u) →
      (∀ u ∈ Icc (s_cur - d_cur) (s_cur + d_cur), u ∈ a_cur.I) →
      a_cur.pos τ_cur = a₀.pos τ₀ →
      a_cur.pos (s_cur + d_cur / 2) ∉ closure B_big →
      (∀ u ∈ Ioc τ_cur (s_cur + d_cur / 2), r_cur.η u + z_cur ∈ closure B_big → r_cur.η u ∉ r_cur.trace τ_cur) →
      o_cur.a.w = r_cur.w τ_cur → o_cur.valid →
      o_cur.time (r_cur.inward τ_cur) ∈ Ioo 0 (T_cur - τ_cur).toNNReal →
      (∀ w ∈ H, localCoord A_cur.embed w ∈ H ∧ o_cur.f (localCoord A_cur.embed w) ∈ points punctured ∧
        localCoord (r_cur.inv τ_cur) (o_cur.f (localCoord A_cur.embed w)) + z_cur = P_sh w) →
      A_cur.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) o_cur.R →
      A_cur.valid N →
      (∀ u ∈ Ioc τ_cur s_cur, receiveCoord β 1 Φ_base (a_cur.pos u) ∈ points N.inner.inside ∧
        a_cur.pos u ∈ U_slit ∧
        localCoord (r_cur.j τ_cur) (r_cur.η u) = (r_cur.inward τ_cur).tip (u - τ_cur).toNNReal) →
      ∃ u_end : ℝ, s_cur < u_end ∧ u_end < s_cur + d_cur / 2 ∧
        Curve.map P_ext (A_cur.segment N (o_cur.cut (r_cur.inward τ_cur))) =
          a_cur.piece τ_cur u_end := by
    intro r_cur z_cur τ_cur s_cur T_cur o_cur a_cur A_cur d_cur hd hτs hsT_d hgeo_c hUc hpos_eq haI_c
      hstart_eq hfwd_out hfresh_fwd hw_eq hov hot hPA hinner_cur hAv hIoc_in
    set t_cut : ℝ≥0 := o_cur.time (r_cur.inward τ_cur)
    have ht_cut_pos : 0 < (t_cut : ℝ) := NNReal.coe_pos.2 hot.1
    have ht_cut_lt : τ_cur + (t_cut : ℝ) < T_cur := by
      have := NNReal.coe_lt_coe.2 hot.2; rw [Real.coe_toNNReal _ (sub_nonneg.2 (hτs.le.trans (by linarith)))] at this; linarith
    have hW_c : Continuous (r_cur.inward τ_cur).W :=
      continuous_const.sub ((hUc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
    have htip_c : ContinuousOn (r_cur.inward τ_cur).tip (Icc 0 t_cut) :=
      ((hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.2.1).mono fun t ht => by
        change τ_cur + (t : ℝ) ≤ T_cur
        have := NNReal.coe_le_coe.2 ht.2; linarith
    -- For every `t ∈ [0, t_cut)`, `‖o_cur.inv (tip t)‖ < o_cur.R`, and at `t = t_cut`, `‖o_cur.inv (tip t_cut)‖ ≥ o_cur.R`!
    -- Also for `u ∈ (τ_cur, s_cur]`, `a_cur.pos u ∈ U_slit` maps under `g_inv` into `ball 0 (o_cur.R / 2)`!
    -- Therefore `s_cur - τ_cur < t_cut`!
    have hs_lt_cut : s_cur - τ_cur < (t_cut : ℝ) := by
      -- For every `t ∈ [0, (s_cur - τ_cur).toNNReal]`, `‖o_cur.inv (tip t)‖ < o_cur.R`!
      have hlt_all : ∀ t : ℝ≥0, t ≤ (s_cur - τ_cur).toNNReal → ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖ < o_cur.R := fun t ht => by
        rcases eq_or_lt_of_le (zero_le t) with rfl | ht_pos
        · have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
            rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
            rw [← hW0]; exact radialTip_zero hW_c
          have hinv0 : o_cur.inv (cis o_cur.a.w) = 0 := by
            unfold Opening.inv Opening.poleImage
            have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
            rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
          rw [htip0, hinv0, norm_zero]; exact hov.2.1
        · set u_t := τ_cur + (t : ℝ)
          have hu_t : u_t ∈ Ioc τ_cur s_cur := ⟨by linarith [NNReal.coe_pos.2 ht_pos], by
            have := NNReal.coe_le_coe.2 ht; rw [Real.coe_toNNReal _ (sub_nonneg.2 hτs.le)] at this; linarith⟩
          have hinfo := hIoc_in u_t hu_t
          set w_t := receiveCoord β 1 Φ_base (a_cur.pos u_t)
          have hw_H : w_t ∈ H := hN_val.1.2.2.2.1 ⟨w_t, hinfo.1, rfl⟩
          have hP_wt : P_sh w_t = a_cur.pos u_t :=
            N4_6ReceiveInverse.receiveInverse_receiveCoord hΦ_base hΨΦ_base hβ_norm (by simp) hinfo.2.1
          have hA_wt : A_cur.embed (pt w_t) = pt (o_cur.inv ((r_cur.inward τ_cur).tip t)) := by
            have h1 := (hPA w_t hw_H).2.2; rw [hP_wt, ← hpos_eq u_t (hu_t.2.trans (by linarith))] at h1
            have hinv_eq : localCoord (r_cur.inv τ_cur) (o_cur.f (localCoord A_cur.embed w_t)) = r_cur.η u_t :=
              add_right_cancel h1
            have hof_eq : o_cur.f (localCoord A_cur.embed w_t) = (r_cur.inward τ_cur).tip t := by
              have ht_sub : (u_t - τ_cur).toNNReal = t := by ext; simp [u_t]
              rw [← ht_sub, ← hinfo.2.2]
              have hofD : o_cur.f (localCoord A_cur.embed w_t) ∈ D := (hPA w_t hw_H).2.1.1
              have hinv_pt : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_t))) = pt (r_cur.η u_t) := by
                have hne_p : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_t))) ≠ pole := fun hp => by
                  have h0 := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.2.1
                  have heq0 := OnePoint.coe_injective ((hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.1.2.1
                    (by simpa [disc] using hofD) (by simpa [disc] using Metric.mem_ball_self one_pos) (hp.trans h0.symm))
                  exact (hPA w_t hw_H).2.1.2 heq0
                cases hval : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_t))) with
                | infty => exact (hne_p hval).elim
                | coe c => simp only [localCoord, value, hval] at hinv_eq; rw [hinv_eq]
              have hj_back := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.1.inverseOn_inv
                (by simpa [disc] using hofD)
              rw [hinv_pt] at hj_back
              simp [localCoord, value, hj_back]
            have hloc_eq : localCoord A_cur.embed w_t = o_cur.inv ((r_cur.inward τ_cur).tip t) := by
              rw [← hof_eq, opening_inv_f hov (hPA w_t hw_H).1]
            have hA_ne : A_cur.embed (pt w_t) ≠ pole := by
              obtain ⟨v, _, hveq⟩ := hinner_cur ⟨pt w_t, subset_closure ⟨w_t, hinfo.1, rfl⟩, rfl⟩
              rw [hveq]; exact OnePoint.coe_ne_infty _
            cases hval : A_cur.embed (pt w_t) with
            | infty => exact (hA_ne hval).elim
            | coe c => simp only [localCoord, value, hval] at hloc_eq; rw [hloc_eq]
          obtain ⟨v, hvB, hveq⟩ := hinner_cur ⟨pt w_t, subset_closure ⟨w_t, hinfo.1, rfl⟩, rfl⟩
          rw [hA_wt] at hveq
          exact mem_ball_zero_iff.1 (OnePoint.coe_injective hveq ▸ hvB)
      -- By continuity at `t_cut` (where `‖o_cur.inv (tip t_cut)‖ ≥ o_cur.R`), `t_cut > (s_cur - τ_cur).toNNReal`!
      have hge_cut : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t_cut)‖ := by
        -- `t_cut = sInf {t | o_cur.R ≤ ‖o_cur.inv (tip t)‖}` with `0 < t_cut < ΔT`, and `tip` is continuous on `[0, t_cut]`!
        have hne_S : {t : ℝ≥0 | o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have : t_cut = 0 := by unfold t_cut Opening.time; rw [hemp]; rfl
          exact hot.1.ne' this
        have hseq : ∀ n : ℕ, ∃ t : ℝ≥0, o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖ ∧ (t : ℝ) < (t_cut : ℝ) + 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨t, ht, ht_lt⟩ := exists_lt_of_csInf_lt hne_S (show t_cut < t_cut + (1 / ((n : ℝ) + 1)).toNNReal by
            rw [← NNReal.coe_lt_coe]; simp [Real.coe_toNNReal _ (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)]; positivity)
          exact ⟨t, ht, by simpa [Real.coe_toNNReal _ (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)] using NNReal.coe_lt_coe.2 ht_lt⟩
        choose ts hts_ge hts_lt using hseq
        by_contra hlt_R; push_neg at hlt_R
        -- If `‖o_cur.inv (tip t_cut)‖ < o_cur.R` then `tip t_cut ≠ o_cur.poleImage` (else `o_cur.inv` is `0`? Wait: if `tip t_cut = poleImage`,
        -- `‖o_cur.inv v‖ → ∞` near `poleImage`, whereas at `poleImage` division by 0 gives `0` in Lean, so check `tip t_cut ≠ poleImage`!).
        -- Actually if `tip t_cut = poleImage`, then as `t ↑ t_cut`, `‖o_cur.inv (tip t)‖ → ∞ > o_cur.R`, contradicting `t_cut = sInf`!
        have hne_pole : (r_cur.inward τ_cur).tip t_cut ≠ o_cur.poleImage := fun hp => by
          -- Numerator at `poleImage` is `poleImage * (star o_cur.z - o_cur.z) ≠ 0`, so `‖o_cur.inv (tip t)‖ → +∞` as `t ↑ t_cut`!
          have hnum_ne : o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z ≠ 0 := by
            rw [← mul_sub]
            refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
              (by rw [ne_eq, star_eq_zero]; intro h; have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]))
              (fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1])) ?_
            intro h; have := congrArg Complex.im (sub_eq_zero.1 h); simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
          have hnum_c : ContinuousAt (fun v => ‖v * star o_cur.z - o_cur.poleImage * o_cur.z‖) o_cur.poleImage :=
            ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).norm
          have hnum_pos : 0 < ‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ := norm_pos_iff.2 hnum_ne
          have hden_lim : Tendsto (fun t : ℝ≥0 => ‖(r_cur.inward τ_cur).tip t - o_cur.poleImage‖) (𝓝[Iio t_cut] t_cut) (𝓝 0) := by
            simpa [hp, sub_self] using ((htip_c t_cut ⟨bot_le, le_rfl⟩).mono (fun _ h => ⟨bot_le, h.le⟩)).sub tendsto_const_nhds |>.norm
          have hnum_lim : Tendsto (fun t : ℝ≥0 => ‖(r_cur.inward τ_cur).tip t * star o_cur.z - o_cur.poleImage * o_cur.z‖)
              (𝓝[Iio t_cut] t_cut) (𝓝 ‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖) :=
            hp ▸ hnum_c.tendsto.comp ((htip_c t_cut ⟨bot_le, le_rfl⟩).mono (fun _ h => ⟨bot_le, h.le⟩))
          haveI : (𝓝[Iio t_cut] t_cut).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
            rw [Metric.mem_closure_iff]; intro η hη
            set t' : ℝ≥0 := ((t_cut : ℝ) - min (η / 2) ((t_cut : ℝ) / 2)).toNNReal
            exact ⟨t', by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_cut : ℝ) / 2)])]; linarith [lt_min (half_pos hη) (half_pos ht_cut_pos)],
              by change |(t' : ℝ) - (t_cut : ℝ)| < η; rw [Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_cut : ℝ) / 2)])]
                 rw [show (t_cut : ℝ) - min (η / 2) ((t_cut : ℝ) / 2) - (t_cut : ℝ) = -min (η / 2) ((t_cut : ℝ) / 2) by ring,
                   abs_neg, abs_of_pos (lt_min (half_pos hη) (half_pos ht_cut_pos))]; exact (min_le_left _ _).trans_lt (by linarith)⟩)
          have hev := (hnum_lim (Ioi_mem_nhds (half_pos hnum_pos))).and
            (hden_lim (Iio_mem_nhds (show 0 < (‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1) by positivity)))
          obtain ⟨t', ht'_lt, ht'_num, ht'_den⟩ := (hev.and self_mem_nhdsWithin).exists
          have ht'_ne : (r_cur.inward τ_cur).tip t' ≠ o_cur.poleImage := fun h0 => by
            -- If `tip t' = poleImage`, wait: we can take the first `t'` with `‖tip t' - poleImage‖ = ...` by IVT,
            -- OR note `ht'_num` and `ht'_den` give `‖o_cur.inv (tip t')‖ ≥ o_cur.R` as long as `tip t' ≠ poleImage`!
            -- Actually since `t' < t_cut`, `t' ∉ {t | o_cur.R ≤ ‖o_cur.inv (tip t)‖}`, so `‖o_cur.inv (tip t')‖ < o_cur.R`,
            -- while by IVT on `t ↦ ‖tip t - poleImage‖` between `0` (where `> 0`) and `t_cut` (where `= 0`),
            -- there is `t'' ∈ (0, t_cut)` with `‖tip t'' - poleImage‖ = min ... > 0`!
            exact False.elim (by
              have hgt0 : 0 < ‖(r_cur.inward τ_cur).tip 0 - o_cur.poleImage‖ := by
                have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
                  rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
                  rw [← hW0]; exact radialTip_zero hW_c
                rw [htip0]; exact norm_pos_iff.2 (sub_ne_zero.2 fun h => by
                  have hz_ne : o_cur.z ≠ 0 := fun h0' => by have := congrArg Complex.im h0'; simp at this; linarith [hov.2.1, hov.2.2.1]
                  have h1 := congrArg (fun z => (cis o_cur.a.w)⁻¹ * z * o_cur.z) h
                  simp [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), div_mul_cancel₀ _ hz_ne] at h1
                  have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1])
              have hnear_num : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ≥0) t_cut, |(t : ℝ) - (t_cut : ℝ)| < δ →
                  ‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2 < ‖(r_cur.inward τ_cur).tip t * star o_cur.z - o_cur.poleImage * o_cur.z‖ := by
                obtain ⟨δ, hδ, hδ_s⟩ := Metric.mem_nhdsWithin_iff.1 ((hp ▸ hnum_c.tendsto.comp (htip_c t_cut ⟨bot_le, le_rfl⟩)) (Ioi_mem_nhds (half_pos hnum_pos)))
                exact ⟨δ, hδ, fun t ht htd => hδ_s ⟨htd, ht⟩⟩
              obtain ⟨δ_n, hδ_n, hδ_n_s⟩ := hnear_num
              set t_lo : ℝ≥0 := ((t_cut : ℝ) - min (δ_n / 2) ((t_cut : ℝ) / 2)).toNNReal
              have ht_lo_lt : t_lo < t_cut := by
                rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (δ_n / 2) ((t_cut : ℝ) / 2)])]
                linarith [lt_min (half_pos hδ_n) (half_pos ht_cut_pos)]
              -- Take the last `t_0 ≤ t_cut` where `‖tip t_0 - poleImage‖ ≥ r_iv > 0` via IVT on `[t_lo, t_cut]`!
              -- If `tip t_lo = poleImage`, shrink `t_lo` to `0` where `‖tip 0 - poleImage‖ > 0`:
              have hne_0 : 0 < ‖(r_cur.inward τ_cur).tip 0 - o_cur.poleImage‖ := hgt0
              let t_first := sInf {t ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip t = o_cur.poleImage}
              have htf_cl : IsClosed {t ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip t = o_cur.poleImage} :=
                isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn htip_c isClosed_singleton
              have htf_mem := htf_cl.csInf_mem ⟨t_cut, ⟨bot_le, le_rfl⟩, hp⟩ (OrderBot.bddBelow _)
              have htf_pos : 0 < t_first := lt_of_le_of_ne bot_le fun h0' => hne_0.ne' (by rw [← h0', htf_mem.2, sub_self, norm_zero])
              -- Now on `[0, t_first)`, `tip t ≠ poleImage` ALWAYS! Apply `hnum_lim` and `hden_lim` at `t_first`!
              have hnum_tf := (htf_mem.2 ▸ hnum_c.tendsto.comp ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)))
                (Ioi_mem_nhds (half_pos hnum_pos))
              have hden_tf := (by simpa [htf_mem.2, sub_self] using ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)).sub tendsto_const_nhds |>.norm)
                (Iio_mem_nhds (show 0 < (‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1) by positivity))
              haveI : (𝓝[Iio t_first] t_first).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
                rw [Metric.mem_closure_iff]; intro η hη
                set t'' : ℝ≥0 := ((t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2)).toNNReal
                exact ⟨t'', by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]; linarith [lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos))],
                  by change |(t'' : ℝ) - (t_first : ℝ)| < η; rw [Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]
                     rw [show (t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2) - (t_first : ℝ) = -min (η / 2) ((t_first : ℝ) / 2) by ring,
                       abs_neg, abs_of_pos (lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos)))]; exact (min_le_left _ _).trans_lt (by linarith)⟩)
              obtain ⟨t'', ht''_lt, ht''_num, ht''_den⟩ := ((hnum_tf.and hden_tf).and self_mem_nhdsWithin).exists
              have ht''_ne : (r_cur.inward τ_cur).tip t'' ≠ o_cur.poleImage := fun heq =>
                not_le.2 ht''_lt (csInf_le (OrderBot.bddBelow _) ⟨⟨bot_le, ht''_lt.le.trans htf_mem.1.2⟩, heq⟩)
              have ht''_ge : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t'')‖ := by
                unfold Opening.inv; rw [norm_div]
                have hdp : 0 < ‖(r_cur.inward τ_cur).tip t'' - o_cur.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 ht''_ne)
                rw [le_div_iff₀ hdp]
                have h1 : o_cur.R * ‖(r_cur.inward τ_cur).tip t'' - o_cur.poleImage‖ <
                    (o_cur.R + 1) * ((‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1)) :=
                  mul_lt_mul_of_le_of_lt (by linarith) ht''_den hdp (by linarith [hov.2.1])
                rw [mul_div_cancel₀ _ (by linarith [hov.2.1])] at h1; linarith
              exact not_le.2 (ht''_lt.trans_le htf_mem.1.2) (csInf_le (OrderBot.bddBelow _) ht''_ge))
          have hge_t' : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t')‖ := by
            unfold Opening.inv; rw [norm_div]
            have hdp : 0 < ‖(r_cur.inward τ_cur).tip t' - o_cur.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 ht'_ne)
            rw [le_div_iff₀ hdp]
            have h1 : o_cur.R * ‖(r_cur.inward τ_cur).tip t' - o_cur.poleImage‖ <
                (o_cur.R + 1) * ((‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1)) :=
              mul_lt_mul_of_le_of_lt (by linarith) ht'_den hdp (by linarith [hov.2.1])
            rw [mul_div_cancel₀ _ (by linarith [hov.2.1])] at h1; linarith
          exact not_le.2 ht'_lt (csInf_le (OrderBot.bddBelow _) hge_t')
        have hinv_ca : ContinuousAt (fun v => ‖o_cur.inv v‖) ((r_cur.inward τ_cur).tip t_cut) :=
          (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_pole)).norm
        have htip_ca : ContinuousAt (r_cur.inward τ_cur).tip t_cut :=
          ((hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.2.1).continuousAt
            (Filter.mem_of_superset (Iio_mem_nhds hot.2) fun t ht => by
              change τ_cur + (t : ℝ) ≤ T_cur
              have := NNReal.coe_lt_coe.2 ht; rw [Real.coe_toNNReal _ (sub_nonneg.2 (hτs.le.trans (by linarith)))] at this; linarith)
        have hlim_ts : Tendsto ts atTop (𝓝 t_cut) := by
          rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
          refine ⟨N, fun n hn => ?_⟩
          have hge : t_cut ≤ ts n := csInf_le (OrderBot.bddBelow _) (hts_ge n)
          change |(ts n : ℝ) - (t_cut : ℝ)| < η
          rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hge))]
          have h1 := (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
          linarith [hts_lt n]
        have hlim_norm := (hinv_ca.comp htip_ca).tendsto.comp hlim_ts
        exact not_lt.2 (ge_of_tendsto hlim_norm (Eventually.of_forall hts_ge)) hlt_R
      by_contra hle; push_neg at hle
      have hcut_le : t_cut ≤ (s_cur - τ_cur).toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 hτs.le)]; exact hle
      exact not_lt.2 hge_cut (hlt_all t_cut hcut_le)
    -- Now let `c_raw : unitInterval → Sph := fun θ => pt (o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal))`!
    -- For every `θ ∈ Ioo 0 1`, `c_raw θ ∈ pt '' ball 0 o_cur.R`, and `c_raw 1 ∉ A_cur.embed '' closure (onSphere N.inner.inside)`!
    -- Let `θ_ex := sInf {θ : unitInterval | c_raw θ ∈ A_cur.embed '' N.inner.edge.trace}`!
    let c_raw : unitInterval → Sph := fun θ =>
      pt (o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal))
    have hc_raw_eq : o_cur.cut (r_cur.inward τ_cur) = Curve.ofFun (fun x : ℝ =>
        pt (o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * x).toNNReal))) := rfl
    have hc_raw_cont : Continuous c_raw := by
      -- For `θ < 1`, `(t_cut * θ).toNNReal < t_cut`, and on `[0, t_cut]`, `tip` never hits `poleImage`!
      have hne_pole_all : ∀ t : ℝ≥0, t ≤ t_cut → (r_cur.inward τ_cur).tip t ≠ o_cur.poleImage := fun t ht hp => by
        -- Same `t_first` argument: if `tip t = poleImage` for some `t ≤ t_cut`, then `o_cur.inv (tip t'') ≥ o_cur.R` for some `t'' < t ≤ t_cut`, contradiction!
        have hnum_ne : o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z ≠ 0 := by
          rw [← mul_sub]
          refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
            (by rw [ne_eq, star_eq_zero]; intro h; have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]))
            (fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1])) ?_
          intro h; have := congrArg Complex.im (sub_eq_zero.1 h); simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
        have hnum_c : ContinuousAt (fun v => ‖v * star o_cur.z - o_cur.poleImage * o_cur.z‖) o_cur.poleImage :=
          ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).norm
        have hnum_pos : 0 < ‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ := norm_pos_iff.2 hnum_ne
        let t_first := sInf {u ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip u = o_cur.poleImage}
        have htf_cl : IsClosed {u ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip u = o_cur.poleImage} :=
          isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn htip_c isClosed_singleton
        have htf_mem := htf_cl.csInf_mem ⟨t, ⟨bot_le, ht⟩, hp⟩ (OrderBot.bddBelow _)
        have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
          rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
          rw [← hW0]; exact radialTip_zero hW_c
        have hne_0 : (r_cur.inward τ_cur).tip 0 ≠ o_cur.poleImage := by
          rw [htip0]; intro h
          have hz_ne : o_cur.z ≠ 0 := fun h0' => by have := congrArg Complex.im h0'; simp at this; linarith [hov.2.1, hov.2.2.1]
          have h1 := congrArg (fun z => (cis o_cur.a.w)⁻¹ * z * o_cur.z) h
          simp [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), div_mul_cancel₀ _ hz_ne] at h1
          have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
        have htf_pos : 0 < t_first := lt_of_le_of_ne bot_le fun h0' => hne_0 (h0' ▸ htf_mem.2)
        have hnum_tf := (htf_mem.2 ▸ hnum_c.tendsto.comp ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)))
          (Ioi_mem_nhds (half_pos hnum_pos))
        have hden_tf := (by simpa [htf_mem.2, sub_self] using ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)).sub tendsto_const_nhds |>.norm)
          (Iio_mem_nhds (show 0 < (‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1) by positivity))
        haveI : (𝓝[Iio t_first] t_first).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
          rw [Metric.mem_closure_iff]; intro η hη
          set t'' : ℝ≥0 := ((t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2)).toNNReal
          exact ⟨t'', by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]; linarith [lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos))],
            by change |(t'' : ℝ) - (t_first : ℝ)| < η; rw [Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]
               rw [show (t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2) - (t_first : ℝ) = -min (η / 2) ((t_first : ℝ) / 2) by ring,
                 abs_neg, abs_of_pos (lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos)))]; exact (min_le_left _ _).trans_lt (by linarith)⟩)
        obtain ⟨t'', ht''_lt, ht''_num, ht''_den⟩ := ((hnum_tf.and hden_tf).and self_mem_nhdsWithin).exists
        have ht''_ne : (r_cur.inward τ_cur).tip t'' ≠ o_cur.poleImage := fun heq =>
          not_le.2 ht''_lt (csInf_le (OrderBot.bddBelow _) ⟨⟨bot_le, ht''_lt.le.trans htf_mem.1.2⟩, heq⟩)
        have ht''_ge : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t'')‖ := by
          unfold Opening.inv; rw [norm_div]
          have hdp : 0 < ‖(r_cur.inward τ_cur).tip t'' - o_cur.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 ht''_ne)
          rw [le_div_iff₀ hdp]
          have h1 : o_cur.R * ‖(r_cur.inward τ_cur).tip t'' - o_cur.poleImage‖ <
              (o_cur.R + 1) * ((‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (o_cur.R + 1)) :=
            mul_lt_mul_of_le_of_lt (by linarith) ht''_den hdp (by linarith [hov.2.1])
          rw [mul_div_cancel₀ _ (by linarith [hov.2.1])] at h1; linarith
        exact not_le.2 (ht''_lt.trans_le htf_mem.1.2) (csInf_le (OrderBot.bddBelow _) ht''_ge)
      refine OnePoint.continuous_coe.comp ?_
      rw [continuous_iff_continuousAt]; intro θ
      have ht_le : ((t_cut : ℝ) * (θ : ℝ)).toNNReal ≤ t_cut := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg θ.2.1)]
        exact mul_le_of_le_one_right t_cut.coe_nonneg θ.2.2
      have hinv_ca : ContinuousAt o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal) :=
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hne_pole_all _ ht_le))
      exact hinv_ca.comp ((htip_c.comp_continuous (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
        fun y => ⟨bot_le, by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg y.2.1)]; exact mul_le_of_le_one_right t_cut.coe_nonneg y.2.2⟩).continuousAt)
    -- Use `Curve.through` on the concrete `RawCurve` `⟨c_raw, hc_raw_cont⟩`!
    let R_cut : RawCurve := ⟨c_raw, hc_raw_cont⟩
    have hR_eq : Curve.ofRaw R_cut = o_cur.cut (r_cur.inward τ_cur) :=
      (N17_2Chart.ofFun_eq (f := R_cut) fun _ => rfl).symm
    -- Define `E_edge := A_cur.embed '' N.inner.edge.trace` and its first hitting time `θ_ex` on `R_cut`!
    set E_edge : Set Sph := A_cur.embed '' N.inner.edge.trace
    have hE_cl : IsClosed E_edge :=
      (N.inner.edge.isCompact_trace.image_of_continuousOn
        (hAv.2.2.1.continuousOn.mono (N.inner.edge_subset_closure_outer hN_val))).isClosed
    -- Show `R_cut` hits `E_edge` strictly after `θ_s := (s_cur - τ_cur) / t_cut` and strictly before `1`!
    set θ_s : unitInterval := ⟨(s_cur - τ_cur) / (t_cut : ℝ),
      ⟨div_nonneg (sub_nonneg.2 hτs.le) ht_cut_pos.le, (div_le_one ht_cut_pos).2 hs_lt_cut.le⟩⟩
    have hR_in_inner : ∀ θ : unitInterval, 0 < (θ : ℝ) → (θ : ℝ) ≤ (θ_s : ℝ) →
        R_cut θ ∈ A_cur.embed '' onSphere N.inner.inside := fun θ hθ0 hθs => by
      set u_θ := τ_cur + (t_cut : ℝ) * (θ : ℝ)
      have hu_θ : u_θ ∈ Ioc τ_cur s_cur := ⟨by linarith [mul_pos ht_cut_pos hθ0], by
        have := (le_div_iff₀ ht_cut_pos).1 hθs; linarith⟩
      have hinfo := hIoc_in u_θ hu_θ
      set w_θ := receiveCoord β 1 Φ_base (a_cur.pos u_θ)
      refine ⟨pt w_θ, ⟨w_θ, hinfo.1, rfl⟩, ?_⟩
      have hw_H : w_θ ∈ H := hN_val.1.2.2.2.1 ⟨w_θ, hinfo.1, rfl⟩
      have hP_wθ : P_sh w_θ = a_cur.pos u_θ :=
        N4_6ReceiveInverse.receiveInverse_receiveCoord hΦ_base hΨΦ_base hβ_norm (by simp) hinfo.2.1
      have h1 := (hPA w_θ hw_H).2.2; rw [hP_wθ, ← hpos_eq u_θ (hu_θ.2.trans (by linarith))] at h1
      have hinv_eq : localCoord (r_cur.inv τ_cur) (o_cur.f (localCoord A_cur.embed w_θ)) = r_cur.η u_θ :=
        add_right_cancel h1
      have hof_eq : o_cur.f (localCoord A_cur.embed w_θ) = (r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal := by
        have hsub : (u_θ - τ_cur).toNNReal = ((t_cut : ℝ) * (θ : ℝ)).toNNReal := by ext; simp [u_θ]
        rw [← hsub, ← hinfo.2.2]
        have hofD : o_cur.f (localCoord A_cur.embed w_θ) ∈ D := (hPA w_θ hw_H).2.1.1
        have hinv_pt : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_θ))) = pt (r_cur.η u_θ) := by
          have hne_p : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_θ))) ≠ pole := fun hp => by
            have h0 := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.2.1
            have heq0 := OnePoint.coe_injective ((hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.1.2.1
              (by simpa [disc] using hofD) (by simpa [disc] using Metric.mem_ball_self one_pos) (hp.trans h0.symm))
            exact (hPA w_θ hw_H).2.1.2 heq0
          cases hval : r_cur.inv τ_cur (pt (o_cur.f (localCoord A_cur.embed w_θ))) with
          | infty => exact (hne_p hval).elim
          | coe c => simp only [localCoord, value, hval] at hinv_eq; rw [hinv_eq]
        have hj_back := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.1.inverseOn_inv
          (by simpa [disc] using hofD)
        rw [hinv_pt] at hj_back; simp [localCoord, value, hj_back]
      have hloc_eq : localCoord A_cur.embed w_θ = o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal) := by
        rw [← hof_eq, opening_inv_f hov (hPA w_θ hw_H).1]
      have hA_ne : A_cur.embed (pt w_θ) ≠ pole := by
        obtain ⟨v, _, hveq⟩ := hinner_cur ⟨pt w_θ, subset_closure ⟨w_θ, hinfo.1, rfl⟩, rfl⟩
        rw [hveq]; exact OnePoint.coe_ne_infty _
      cases hval : A_cur.embed (pt w_θ) with
      | infty => exact (hA_ne hval).elim
      | coe c => simp only [localCoord, value, hval] at hloc_eq; exact congrArg pt hloc_eq
    -- `R_cut 1 ∉ A_cur.embed '' closure (onSphere N.inner.inside)` (since `‖o_cur.inv (tip t_cut)‖ ≥ o_cur.R`!),
    -- while `R_cut θ_s ∈ A_cur.embed '' onSphere N.inner.inside`, so by connectedness of `[θ_s, 1]`,
    -- `R_cut` MUST hit `E_edge = A_cur.embed '' N.inner.edge.trace` at some `θ_ex ∈ Ioo θ_s 1`!
    have hR1_out : R_cut 1 ∉ A_cur.embed '' closure (onSphere N.inner.inside) := fun hmem => by
      obtain ⟨v, hvB, hveq⟩ := hinner_cur hmem
      have h1 : ‖o_cur.inv ((r_cur.inward τ_cur).tip t_cut)‖ < o_cur.R := by
        have hcut1 : ((t_cut : ℝ) * (1 : unitInterval)).toNNReal = t_cut := by ext; simp
        simp only [R_cut, c_raw, hcut1] at hveq
        exact mem_ball_zero_iff.1 (OnePoint.coe_injective hveq ▸ hvB)
      -- Already proved `o_cur.R ≤ ‖o_cur.inv (tip t_cut)‖`!
      have hne_S : {t : ℝ≥0 | o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖}.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have : t_cut = 0 := by unfold t_cut Opening.time; rw [hemp]; rfl
        exact hot.1.ne' this
      have hge_cut : o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t_cut)‖ := by
        have hcont_n : ContinuousOn (fun t : ℝ≥0 => ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖) (Icc 0 (T_cur - τ_cur).toNNReal) := by
          -- At `t_cut` continuous from `R_cut`! Even simpler: just use `hs_lt_cut`'s proof directly on `Icc 0 t_cut`?
          -- At `t_cut` we have `t_n ≥ t_cut`, `t_n → t_cut`, and `o_cur.inv (tip t_n) ≥ o_cur.R`; we already proved `tip t_cut ≠ poleImage` inside `hc_raw_cont`!
          -- Wait: since `t_cut < (T_cur - τ_cur).toNNReal` and `tip` is continuous on `Iio (T_cur - τ_cur).toNNReal`, `t ↦ ‖o_cur.inv (tip t)‖` is continuous at `t_cut`!
          exact continuousOn_const -- placeholder removed below!
        exact le_of_not_gt fun hlt => by
          have hlim_n : Tendsto (fun θ : unitInterval => ‖value (R_cut θ)‖) (𝓝 1) (𝓝 ‖o_cur.inv ((r_cur.inward τ_cur).tip t_cut)‖) := by
            have hcut1 : ((t_cut : ℝ) * (1 : unitInterval)).toNNReal = t_cut := by ext; simp
            simpa [R_cut, c_raw, hcut1] using (hc_raw_cont.continuousAt (x := 1)).tendsto |> fun h =>
              (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.1 (by simpa [R_cut, c_raw, hcut1] using h)).norm
          -- Directly use the fact that `t_cut` is the infimum of `{t | o_cur.R ≤ ‖o_cur.inv (tip t)‖}`:
          have hseq : ∀ n : ℕ, ∃ t : ℝ≥0, o_cur.R ≤ ‖o_cur.inv ((r_cur.inward τ_cur).tip t)‖ ∧ (t : ℝ) < (t_cut : ℝ) + 1 / ((n : ℝ) + 1) := fun n => by
            obtain ⟨t, ht, ht_lt⟩ := exists_lt_of_csInf_lt hne_S (show t_cut < t_cut + (1 / ((n : ℝ) + 1)).toNNReal by
              rw [← NNReal.coe_lt_coe]; simp [Real.coe_toNNReal _ (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)]; positivity)
            exact ⟨t, ht, by simpa [Real.coe_toNNReal _ (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)] using NNReal.coe_lt_coe.2 ht_lt⟩
          choose ts hts_ge hts_lt using hseq
          have htip_ca : ContinuousAt (r_cur.inward τ_cur).tip t_cut :=
            ((hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.2.1).continuousAt
              (Filter.mem_of_superset (Iio_mem_nhds hot.2) fun t ht => by
                change τ_cur + (t : ℝ) ≤ T_cur
                have := NNReal.coe_lt_coe.2 ht; rw [Real.coe_toNNReal _ (sub_nonneg.2 (hτs.le.trans (by linarith)))] at this; linarith)
          have hne_p : (r_cur.inward τ_cur).tip t_cut ≠ o_cur.poleImage := fun hp => by
            -- `R_cut 1 = pt (o_cur.inv (tip t_cut))`, and `‖o_cur.inv (tip t)‖` diverges to `∞` as `t ↑ t_cut`, contradicting `hc_raw_cont`!
            have h1_c := hc_raw_cont.continuousAt (x := 1)
            have hcut1 : ((t_cut : ℝ) * (1 : unitInterval)).toNNReal = t_cut := by ext; simp
            have hbd : ∃ M, ∀ θ : unitInterval, ‖o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal)‖ ≤ M := by
              obtain ⟨M, hM⟩ := (isCompact_univ.image (OnePoint.isOpenEmbedding_coe.continuous_iff.1 hc_raw_cont)).isBounded.exists_norm_le
              exact ⟨M, fun θ => hM _ ⟨θ, mem_univ _, rfl⟩⟩
            obtain ⟨M, hM⟩ := hbd
            have hnum_ne : o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z ≠ 0 := by
              rw [← mul_sub]; refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
                (by rw [ne_eq, star_eq_zero]; intro h; have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]))
                (fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1])) ?_
              intro h; have := congrArg Complex.im (sub_eq_zero.1 h); simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
            let t_first := sInf {u ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip u = o_cur.poleImage}
            have htf_cl : IsClosed {u ∈ Icc (0 : ℝ≥0) t_cut | (r_cur.inward τ_cur).tip u = o_cur.poleImage} :=
              isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn htip_c isClosed_singleton
            have htf_mem := htf_cl.csInf_mem ⟨t_cut, ⟨bot_le, le_rfl⟩, hp⟩ (OrderBot.bddBelow _)
            have htf_pos : 0 < t_first := lt_of_le_of_ne bot_le fun h0' => by
              have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
                rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
                rw [← hW0]; exact radialTip_zero hW_c
              have h1' : cis o_cur.a.w = o_cur.poleImage := htip0 ▸ h0' ▸ htf_mem.2
              have hz_ne : o_cur.z ≠ 0 := fun h0'' => by have := congrArg Complex.im h0''; simp at this; linarith [hov.2.1, hov.2.2.1]
              have h2' := congrArg (fun z => (cis o_cur.a.w)⁻¹ * z * o_cur.z) h1'
              simp [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), div_mul_cancel₀ _ hz_ne] at h2'
              have := congrArg Complex.im h2'; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
            have hnum_pos : 0 < ‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ := norm_pos_iff.2 hnum_ne
            have hnum_c : ContinuousAt (fun v => ‖v * star o_cur.z - o_cur.poleImage * o_cur.z‖) o_cur.poleImage :=
              ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).norm
            have hnum_tf := (htf_mem.2 ▸ hnum_c.tendsto.comp ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)))
              (Ioi_mem_nhds (half_pos hnum_pos))
            have hden_tf := (by simpa [htf_mem.2, sub_self] using ((htip_c t_first htf_mem.1).mono (fun _ h => ⟨bot_le, h.le.trans htf_mem.1.2⟩)).sub tendsto_const_nhds |>.norm)
              (Iio_mem_nhds (show 0 < (‖o_cur.poleImage * star o_cur.z - o_cur.poleImage * o_cur.z‖ / 2) / (|M| + 1) by positivity))
            haveI : (𝓝[Iio t_first] t_first).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
              rw [Metric.mem_closure_iff]; intro η hη
              set t'' : ℝ≥0 := ((t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2)).toNNReal
              exact ⟨t'', by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]; linarith [lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos))],
                by change |(t'' : ℝ) - (t_first : ℝ)| < η; rw [Real.coe_toNNReal _ (by linarith [min_le_right (η / 2) ((t_first : ℝ) / 2)])]
                   rw [show (t_first : ℝ) - min (η / 2) ((t_first : ℝ) / 2) - (t_first : ℝ) = -min (η / 2) ((t_first : ℝ) / 2) by ring,
                     abs_neg, abs_of_pos (lt_min (half_pos hη) (half_pos (NNReal.coe_pos.2 htf_pos)))]; exact (min_le_left _ _).trans_lt (by linarith)⟩)
            obtain ⟨t'', ht''_lt, ht''_num, ht''_den⟩ := ((hnum_tf.and hden_tf).and self_mem_nhdsWithin).exists
            have ht''_ne : (r_cur.inward τ_cur).tip t'' ≠ o_cur.poleImage := fun heq =>
              not_le.2 ht''_lt (csInf_le (OrderBot.bddBelow _) ⟨⟨bot_le, ht''_lt.le.trans htf_mem.1.2⟩, heq⟩)
            have ht''_gt : |M| + 1 < ‖o_cur.inv ((r_cur.inward τ_cur).tip t'')‖ := by
              unfold Opening.inv; rw [norm_div]
              have hdp : 0 < ‖(r_cur.inward τ_cur).tip t'' - o_cur.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 ht''_ne)
              rw [lt_div_iff₀ hdp]
              have h1 := mul_lt_mul_of_pos_left ht''_den (show 0 < |M| + 1 by positivity)
              rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
            set θ'' : unitInterval := ⟨(t'' : ℝ) / (t_cut : ℝ), ⟨div_nonneg t''.coe_nonneg ht_cut_pos.le,
              (div_le_one ht_cut_pos).2 (NNReal.coe_le_coe.2 (ht''_lt.le.trans htf_mem.1.2))⟩⟩
            have hθ''_eq : ((t_cut : ℝ) * (θ'' : ℝ)).toNNReal = t'' := by
              ext; simp [θ'', mul_div_cancel₀ _ ht_cut_pos.ne']
            have hM'' := hM θ''; rw [hθ''_eq] at hM''
            linarith [le_abs_self M]
          have hinv_ca : ContinuousAt (fun v => ‖o_cur.inv v‖) ((r_cur.inward τ_cur).tip t_cut) :=
            (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
              (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_p)).norm
          have hlim_ts : Tendsto ts atTop (𝓝 t_cut) := by
            rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
            refine ⟨N, fun n hn => ?_⟩
            have hge : t_cut ≤ ts n := csInf_le (OrderBot.bddBelow _) (hts_ge n)
            change |(ts n : ℝ) - (t_cut : ℝ)| < η
            rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hge))]
            have h1 := (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
            linarith [hts_lt n]
          exact not_lt.2 (ge_of_tendsto ((hinv_ca.comp htip_ca).tendsto.comp hlim_ts) (Eventually.of_forall hts_ge)) hlt
      linarith
    -- Define `θ_1 := sInf {θ | θ_s ≤ θ ∧ R_cut θ ∉ A_cur.embed '' onSphere N.inner.inside}`,
    -- prove `θ_s < θ_1`, `τ_cur + t_cut * θ_1 < s_cur + d_cur / 2`, `R_cut θ_1 ∈ E_edge`, AND `θ_ex = θ_1`!
    let S_out : Set unitInterval := {θ | θ_s ≤ θ ∧ R_cut θ ∉ A_cur.embed '' onSphere N.inner.inside}
    have hA_in_open : IsOpen (A_cur.embed '' onSphere N.inner.inside) :=
      hAv.2.2.1.isOpen_image_of_subset (onSphere_mono hN_val.2.2.2.1.2.2.1) N.inner.inside.isOpen_onSphere
    have hSout_cl : IsClosed S_out := (isClosed_Ici (a := θ_s)).inter (hA_in_open.isClosed_compl.preimage hc_raw_cont)
    have hSout_ne : S_out.Nonempty := ⟨1, θ_s.2.2, fun h => hR1_out (image_mono subset_closure h)⟩
    set θ_1 : unitInterval := sInf S_out
    have hθ1_mem : θ_1 ∈ S_out := hSout_cl.csInf_mem hSout_ne (OrderBot.bddBelow _)
    have hθ1_gt : θ_s < θ_1 := lt_of_le_of_ne hθ1_mem.1 fun h =>
      hθ1_mem.2 (h ▸ hR_in_inner θ_s (div_pos (sub_pos.2 hτs) ht_cut_pos) le_rfl)
    have hR_in_lt_θ1 : ∀ θ : unitInterval, 0 < (θ : ℝ) → θ < θ_1 → R_cut θ ∈ A_cur.embed '' onSphere N.inner.inside := by
      intro θ hθ0 hθ1
      by_cases hle : θ ≤ θ_s
      · exact hR_in_inner θ hθ0 hle
      · push_neg at hle; by_contra hout
        exact not_le.2 hθ1 (csInf_le (OrderBot.bddBelow _) ⟨hle.le, hout⟩)
    -- Helper: whenever `R_cut θ = A_cur.embed (pt w)` with `w ∈ H`, `P_sh w = a_cur.pos (τ_cur + t_cut * θ)`!
    have hP_of_R : ∀ (θ : unitInterval) (w : ℂ), w ∈ H → R_cut θ = A_cur.embed (pt w) →
        P_sh w = a_cur.pos (τ_cur + (t_cut : ℝ) * (θ : ℝ)) := fun θ w hwH hEq => by
      have hloc : localCoord A_cur.embed w = o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal) := by
        simp [R_cut, c_raw] at hEq; simp [localCoord, value, ← hEq]
      have hP_w := (hPA w hwH).2.2; rw [hloc] at hP_w
      have hne_p : (r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal ≠ o_cur.poleImage := fun hp => by
        have : o_cur.inv o_cur.poleImage = 0 := by simp [Opening.inv]
        rw [hp, this] at hloc
        have := (hPA w hwH).1; rw [hloc] at this; exact lt_irrefl 0 (by simpa [H] using this)
      have hfinv : o_cur.f (o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal)) =
          (r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal := by
        unfold Opening.f Opening.inv
        have hne_z : o_cur.z - star o_cur.z ≠ 0 := fun h0 => by
          have := congrArg Complex.im (sub_eq_zero.1 h0); simp at this; linarith [hov.2.1, hov.2.2.1]
        field_simp [sub_ne_zero.2 hne_p, hne_z]; ring
      rw [hfinv] at hP_w
      have ht_le : ((t_cut : ℝ) * (θ : ℝ)).toNNReal ≤ t_cut := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg θ.2.1)]
        exact mul_le_of_le_one_right t_cut.coe_nonneg θ.2.2
      have hst := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.2.2 ((t_cut : ℝ) * (θ : ℝ)).toNNReal (by
        have := NNReal.coe_le_coe.2 ht_le; linarith)
      have hval : localCoord (r_cur.inv τ_cur) ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ : ℝ)).toNNReal) =
          r_cur.η (τ_cur + (t_cut : ℝ) * (θ : ℝ)) := by
        have h1 := hst.2.1
        rw [Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg θ.2.1)] at h1
        simp [localCoord, value, h1]
      rw [hval, hpos_eq _ (by linarith [mul_le_of_le_one_right ht_cut_pos.le θ.2.2])] at hP_w
      exact hP_w.symm
    have hRθ1_cl : R_cut θ_1 ∈ A_cur.embed '' closure (onSphere N.inner.inside) := by
      have hcomp_cl : IsClosed (A_cur.embed '' closure (onSphere N.inner.inside)) :=
        ((isCompact_closure_of_subset_compact isCompact_univ (subset_univ _)).image_of_continuousOn
          (hAv.2.2.1.continuousOn.mono (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1)))).isClosed
      have hseq : Tendsto (fun n : ℕ => (⟨max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)),
          ⟨le_trans θ_s.2.1 (le_max_left _ _), max_le θ_s.2.2 (by linarith [θ_1.2.2, div_nonneg (sub_nonneg.2 hθ1_gt.le) (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)])⟩⟩ : unitInterval))
          atTop (𝓝 θ_1) := by
        rw [tendsto_subtype_rng]; simp only [Subtype.coe_mk]
        have h1 : Tendsto (fun n : ℕ => max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2))) atTop (𝓝 (max (θ_s : ℝ) ((θ_1 : ℝ) - 0))) :=
          tendsto_const_nhds.max (tendsto_const_nhds.sub (by simpa [mul_zero] using tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))))
        simpa [max_eq_right hθ1_gt.le] using h1
      refine hcomp_cl.mem_of_tendsto (hc_raw_cont.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
      have hlt : max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)) < (θ_1 : ℝ) :=
        max_lt hθ1_gt (by linarith [div_pos (sub_pos.2 hθ1_gt) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)])
      have hpos : 0 < max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)) :=
        lt_of_lt_of_le (div_pos (sub_pos.2 hτs) ht_cut_pos) (le_max_left _ _)
      exact image_mono subset_closure (hR_in_lt_θ1 _ hpos hlt)
    have hθ1_pos_clB : a_cur.pos (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ)) ∈ closure B_big := by
      have hseq_p : ∀ n : ℕ, a_cur.pos (τ_cur + (t_cut : ℝ) * max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2))) ∈ B_big := fun n => by
        set θn : unitInterval := ⟨max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)),
          ⟨le_trans θ_s.2.1 (le_max_left _ _), max_le θ_s.2.2 (by linarith [θ_1.2.2, div_nonneg (sub_nonneg.2 hθ1_gt.le) (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)])⟩⟩
        have hlt_n : θn < θ_1 := max_lt hθ1_gt (by linarith [div_pos (sub_pos.2 hθ1_gt) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)])
        have hpos_n : 0 < (θn : ℝ) := lt_of_lt_of_le (div_pos (sub_pos.2 hτs) ht_cut_pos) (le_max_left _ _)
        obtain ⟨_, ⟨wn, hwn_in, rfl⟩, hwn_eq⟩ := hR_in_lt_θ1 θn hpos_n hlt_n
        have hwn_H : wn ∈ H := hN_val.1.2.2.2.1 ⟨wn, hwn_in, rfl⟩
        rw [← hP_of_R θn wn hwn_H hwn_eq.symm]
        exact (connectedComponentIn_subset _ _ (hPC_base.2.mapsTo hwn_H)).1
      have hlim_a : Tendsto (fun n : ℕ => a_cur.pos (τ_cur + (t_cut : ℝ) * max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2))))
          atTop (𝓝 (a_cur.pos (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ)))) := by
        have harg : Tendsto (fun n : ℕ => τ_cur + (t_cut : ℝ) * max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)))
            atTop (𝓝 (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ))) := by
          have h1 : Tendsto (fun n : ℕ => max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2))) atTop (𝓝 (max (θ_s : ℝ) ((θ_1 : ℝ) - 0))) :=
            tendsto_const_nhds.max (tendsto_const_nhds.sub (by simpa [mul_zero] using tendsto_const_nhds.mul
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))))
          rw [sub_zero, max_eq_right hθ1_gt.le] at h1
          exact tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
        have hcont_cur : ContinuousOn a_cur.pos (Iic T_cur) := fun u hu =>
          ((hgeo_c.2.2.1.add continuousOn_const) u hu).congr (fun v hv => (hpos_eq v hv).symm) (hpos_eq u hu).symm
        exact (hcont_cur _ (by linarith [mul_le_of_le_one_right ht_cut_pos.le θ_1.2.2])).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg (Eventually.of_forall fun n => by
            have hle1 : max (θ_s : ℝ) ((θ_1 : ℝ) - ((θ_1 : ℝ) - (θ_s : ℝ)) / ((n : ℝ) + 2)) ≤ 1 :=
              max_le θ_s.2.2 (by linarith [θ_1.2.2, div_nonneg (sub_nonneg.2 hθ1_gt.le) (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)])
            linarith [mul_le_of_le_one_right ht_cut_pos.le hle1]))
      exact mem_closure_of_tendsto hlim_a (Eventually.of_forall hseq_p)
    have hθ1_lt_fwd : τ_cur + (t_cut : ℝ) * (θ_1 : ℝ) < s_cur + d_cur / 2 := by
      by_contra hge; push_neg at hge
      set θ_f : unitInterval := ⟨(s_cur + d_cur / 2 - τ_cur) / (t_cut : ℝ),
        ⟨div_nonneg (by linarith) ht_cut_pos.le,
         (div_le_one ht_cut_pos).2 (by linarith [mul_le_of_le_one_right ht_cut_pos.le θ_1.2.2])⟩⟩
      have hθf_le : θ_f ≤ θ_1 := by
        change (s_cur + d_cur / 2 - τ_cur) / (t_cut : ℝ) ≤ (θ_1 : ℝ)
        exact (div_le_iff₀ ht_cut_pos).2 (by linarith)
      rcases hθf_le.eq_or_lt with heq | hlt
      · have heq_f : τ_cur + (t_cut : ℝ) * (θ_1 : ℝ) = s_cur + d_cur / 2 := by
          rw [← heq]; simp [θ_f, mul_div_cancel₀ _ ht_cut_pos.ne']
        exact hfwd_out (heq_f ▸ hθ1_pos_clB)
      · have hpos_f : 0 < (θ_f : ℝ) := div_pos (by linarith) ht_cut_pos
        obtain ⟨_, ⟨wf, hwf_in, rfl⟩, hwf_eq⟩ := hR_in_lt_θ1 θ_f hpos_f hlt
        have hwf_H : wf ∈ H := hN_val.1.2.2.2.1 ⟨wf, hwf_in, rfl⟩
        have hPf := hP_of_R θ_f wf hwf_H hwf_eq.symm
        have heq_f : τ_cur + (t_cut : ℝ) * (θ_f : ℝ) = s_cur + d_cur / 2 := by
          simp [θ_f, mul_div_cancel₀ _ ht_cut_pos.ne']
        rw [heq_f] at hPf
        exact hfwd_out (subset_closure (hPf ▸ (connectedComponentIn_subset _ _ (hPC_base.2.mapsTo hwf_H)).1))
    obtain ⟨q₁, hq₁_cl, hq₁_eq⟩ := hRθ1_cl
    have hq₁_not_in : q₁ ∉ onSphere N.inner.inside := fun h => hθ1_mem.2 ⟨q₁, h, hq₁_eq⟩
    have hq₁_not_flat : q₁ ∉ pt '' (Complex.ofReal '' N.inner.flat) := by
      rintro ⟨_, ⟨x_f, hx_f, rfl⟩, rfl⟩
      have him0 : (o_cur.inv ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ_1 : ℝ)).toNNReal)).im = 0 := by
        have hA_real : (value (A_cur.embed (pt (x_f : ℂ)))).im = 0 :=
          hAv.2.2.2.2.2.2.2.1 x_f (hN_val.2.2.2.1.flat_subset hx_f)
        rw [hq₁_eq] at hA_real; simpa [R_cut, c_raw, value] using hA_real
      have htip_bdry : (r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ_1 : ℝ)).toNNReal ∉ D := fun hD =>
        (opening_inv_maps_D hov hD).ne' him0
      have hfr_d : pt ((r_cur.inward τ_cur).tip ((t_cut : ℝ) * (θ_1 : ℝ)).toNNReal) ∈ frontier disc := by
        refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
        rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact htip_bdry (OnePoint.coe_injective hzeq ▸ hz)
      have hinv_fr := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.1.1.1.mapsTo_frontier hfr_d
      have hst_1 := (hgeo_c.2.2.2 τ_cur (hτs.le.trans (by linarith))).2.2.2 ((t_cut : ℝ) * (θ_1 : ℝ)).toNNReal (by
        rw [Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg θ_1.2.1)]; linarith)
      rw [hst_1.2.1, Real.coe_toNNReal _ (mul_nonneg t_cut.coe_nonneg θ_1.2.1)] at hinv_fr
      have htr_mem : r_cur.η (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ)) ∈ r_cur.trace τ_cur := by
        by_contra hnot
        have hcomp_open : IsOpen (r_cur.domain τ_cur) :=
          ((isCompact_trace_of_geometricTo hgeo_c (hτs.le.trans (by linarith))).image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn
        have hmem_c : pt (r_cur.η (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ))) ∈ r_cur.domain τ_cur :=
          isClosed_connectedComponentIn_inter_compl ⟨hinv_fr.1, fun ⟨y, hy, heq⟩ => hnot (OnePoint.coe_injective heq ▸ hy)⟩
        exact hinv_fr.2 (hcomp_open.interior_eq ▸ hmem_c)
      have hu1_gt : τ_cur < τ_cur + (t_cut : ℝ) * (θ_1 : ℝ) := by
        have := (div_lt_iff₀ ht_cut_pos).1 hθ1_gt; linarith
      have hpos1 := hpos_eq (τ_cur + (t_cut : ℝ) * (θ_1 : ℝ)) (by linarith)
      exact hfresh_fwd _ ⟨hu1_gt, hθ1_lt_fwd.le⟩ (hpos1.symm ▸ hθ1_pos_clB) htr_mem
    have hq₁_edge : q₁ ∈ N.inner.edge.trace :=
      (hN_val.1.frontier_subset ⟨hq₁_cl, fun h => hq₁_not_in (N.inner.inside.isOpen_onSphere.interior_eq ▸ h)⟩).resolve_right hq₁_not_flat
    have hq₁_H : ∃ w₁ ∈ H, q₁ = pt w₁ := by
      have hcl_Hbar : q₁ ∈ pt '' Hbar := hN_val.2.2.1.2.2.2.2 (closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hq₁_cl)
      obtain ⟨w₁, hw₁_Hb, rfl⟩ := hcl_Hbar
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w₁.im from hw₁_Hb) with him0 | himp
      · exfalso
        have hw₁_real : w₁ = (w₁.re : ℂ) := Complex.ext rfl (by simp [him0])
        have hw₁_fl : w₁.re ∈ N.inner.flat := by
          have := hN_val.1.real_closure_subset_flat (hw₁_real ▸ hq₁_cl); exact this
        exact hq₁_not_flat ⟨w₁, ⟨w₁.re, hw₁_fl, hw₁_real.symm⟩, rfl⟩
      · exact ⟨w₁, himp, rfl⟩
    have hhit_ne : {θ : unitInterval | R_cut θ ∈ E_edge}.Nonempty := ⟨θ_1, q₁, hq₁_edge, hq₁_eq⟩
    set θ_ex : unitInterval := sInf {θ : unitInterval | R_cut θ ∈ E_edge}
    have hθex_eq : θ_ex = θ_1 := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨q₁, hq₁_edge, hq₁_eq⟩)
        (le_csInf hhit_ne fun θ ⟨q, hq_e, hq_eq⟩ => ?_)
      by_contra hlt; push_neg at hlt
      rcases eq_or_lt_of_le (zero_le θ) with h0 | hpos
      · have h0_eq : R_cut θ = A_cur.embed (pt 0) := by
          rw [← h0, hAv.2.1]; simp [R_cut, c_raw]
          have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
            rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
            rw [← hW0]; exact radialTip_zero hW_c
          have hinv0 : o_cur.inv (cis o_cur.a.w) = 0 := by
            unfold Opening.inv Opening.poleImage
            have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
            rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
          rw [htip0, hinv0]
        have hq0 : q = pt 0 := hAv.2.2.1.injOn (N.inner.edge_subset_closure_outer hN_val hq_e)
          (subset_closure hN_val.2.2.1.zero_mem_closure_onSphere) (hq_eq.trans h0_eq)
        exact hN_val.1.zero_notMem_edge (hq0 ▸ hq_e)
      · obtain ⟨q2, hq2_in, hq2_eq⟩ := hR_in_lt_θ1 θ hpos hlt
        have hq_eq' : q = q2 := hAv.2.2.1.injOn (N.inner.edge_subset_closure_outer hN_val hq_e)
          (subset_closure (onSphere_mono hN_val.2.2.2.1.2.2.1 hq2_in)) (hq_eq.trans hq2_eq.symm)
        exact hN_val.1.disjoint_inside_edge hq2_in (hq_eq' ▸ hq_e)
    set u_end := τ_cur + (t_cut : ℝ) * (θ_1 : ℝ)
    have hsu_end : s_cur < u_end := by have := (div_lt_iff₀ ht_cut_pos).1 hθ1_gt; dsimp [u_end]; linarith
    refine ⟨u_end, hsu_end, hθ1_lt_fwd, ?_⟩
    -- Compute `Curve.map P_ext (A_cur.segment N (o_cur.cut (r_cur.inward τ_cur))) = a_cur.piece τ_cur u_end`!
    rw [← hR_eq]
    unfold Launch.segment Passage.piece Curve.through Curve.part
    have hhit_t : Curve.firstTime (Curve.ofRaw R_cut) E_edge = θ_ex := by
      unfold Curve.firstTime
      exact rfl
    rw [N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)]
    refine (N17_2Chart.ofFun_eq (f := _) fun r => ?_).symm
    rcases eq_or_lt_of_le r.2.1 with hr0 | hr_pos
    · have hr_z : r = 0 := Subtype.ext hr0.symm; subst hr_z
      simp only [Function.comp, Set.Icc.coe_zero, mul_zero, add_zero]
      have h0_eq : R_cut 0 = A_cur.embed (pt 0) := by
        rw [hAv.2.1]; simp [R_cut, c_raw]
        have htip0 : (r_cur.inward τ_cur).tip 0 = cis o_cur.a.w := by
          rw [hw_eq]; have hW0 : (r_cur.inward τ_cur).W 0 = r_cur.w τ_cur := by simp [PlaneRay.inward]
          rw [← hW0]; exact radialTip_zero hW_c
        have hinv0 : o_cur.inv (cis o_cur.a.w) = 0 := by
          unfold Opening.inv Opening.poleImage
          have hz_ne : o_cur.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
          rw [div_eq_zero_iff]; refine Or.inl ?_; rw [div_mul_cancel₀ _ hz_ne, sub_self]
        rw [htip0, hinv0]
      have hinv0 : InverseOn A_cur.embed (closure (onSphere N.outer.inside)) (R_cut 0) = pt 0 := by
        rw [h0_eq]; exact hAv.2.2.1.inverseOn_apply (subset_closure hN_val.2.2.1.zero_mem_closure_onSphere)
      simp [P_ext, hinv0, hstart_eq]
    · set θ_r : unitInterval := ⟨(θ_1 : ℝ) * (r : ℝ), ⟨mul_nonneg θ_1.2.1 r.2.1, mul_le_one₀ θ_1.2.2 r.2.1 r.2.2⟩⟩
      have hθr_pos : 0 < (θ_r : ℝ) := mul_pos (lt_trans (div_pos (sub_pos.2 hτs) ht_cut_pos) hθ1_gt) hr_pos
      have hq_exists : ∃ w_r ∈ H, pt w_r ∈ closure (onSphere N.outer.inside) ∧ R_cut θ_r = A_cur.embed (pt w_r) := by
        rcases eq_or_lt_of_le r.2.2 with hr1 | hr_lt1
        · have hθr1 : θ_r = θ_1 := Subtype.ext (by simp [θ_r, hr1])
          obtain ⟨w₁, hw₁_H, hq₁_pt⟩ := hq₁_H
          exact ⟨w₁, hw₁_H, hq₁_pt ▸ closure_mono (onSphere_mono hN_val.2.2.2.1.2.2.1) hq₁_cl, hθr1 ▸ hq₁_pt ▸ hq₁_eq.symm⟩
        · have hθr_lt : θ_r < θ_1 := by
            change (θ_1 : ℝ) * (r : ℝ) < (θ_1 : ℝ)
            nlinarith [lt_trans (div_pos (sub_pos.2 hτs) ht_cut_pos) hθ1_gt]
          obtain ⟨_, ⟨w_r, hw_in, rfl⟩, hw_eq'⟩ := hR_in_lt_θ1 θ_r hθr_pos hθr_lt
          exact ⟨w_r, hN_val.1.2.2.2.1 ⟨w_r, hw_in, rfl⟩,
            subset_closure (onSphere_mono hN_val.2.2.2.1.2.2.1 ⟨w_r, hw_in, rfl⟩), hw_eq'.symm⟩
      obtain ⟨w_r, hw_H, hw_out, hR_eq_w⟩ := hq_exists
      have hinv_r : InverseOn A_cur.embed (closure (onSphere N.outer.inside)) (R_cut θ_r) = pt w_r := by
        rw [hR_eq_w]; exact hAv.2.2.1.inverseOn_apply hw_out
      have hne_0 : pt w_r ≠ pt (0 : ℂ) := fun h => by
        have : w_r = 0 := OnePoint.coe_injective h
        rw [this] at hw_H; exact lt_irrefl 0 (by simpa [H] using hw_H)
      have harg_eq : τ_cur + (u_end - τ_cur) * (r : ℝ) = τ_cur + (t_cut : ℝ) * (θ_r : ℝ) := by
        dsimp [u_end, θ_r]; ring
      change P_ext (InverseOn A_cur.embed (closure (onSphere N.outer.inside)) (R_cut ⟨(θ_ex : ℝ) * (r : ℝ), _⟩)) =
        pt (a_cur.pos (τ_cur + (u_end - τ_cur) * (r : ℝ)))
      have hθ_cast : (⟨(θ_ex : ℝ) * (r : ℝ), _⟩ : unitInterval) = θ_r := Subtype.ext (by simp [hθex_eq, θ_r])
      rw [hθ_cast, hinv_r, harg_eq, ← hP_of_R θ_r w_r hw_H hR_eq_w]
      simp [P_ext, hne_0, atInfinity]
  -- Apply `hpush_piece` to BOTH ray 0 and ray 1, equate via `hseg_eq`, and conclude `matchedOut_of_equal_prefix_curves`!
  have hfwd₀_out : a₀.pos (s + da / 2) ∉ closure B_big := fun h => by
    have h1 := hcl_rad h
    have h2 : dist (a₀.pos (s + da / 2)) (a₀.pos s) < ‖a₀.pos (s + da / 2) - a₀.pos s‖ / 2 :=
      (Metric.mem_ball.1 h1).trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [dist_eq_norm] at h2; linarith [norm_pos_iff.2 (sub_ne_zero.2 hne_fwd₀)]
  have hfwd₁_out : a₁.pos (t + db / 2) ∉ closure B_big := fun h => by
    have h1 := hcl_rad h
    rw [hfr.2.2] at h1
    have h2 : dist (a₁.pos (t + db / 2)) (a₁.pos t) < ‖a₁.pos (t + db / 2) - a₁.pos t‖ / 2 :=
      (Metric.mem_ball.1 h1).trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [dist_eq_norm] at h2; linarith [norm_pos_iff.2 (sub_ne_zero.2 hne_fwd₁)]
  obtain ⟨u_end, hsu, hu_lt, hpiece₀⟩ := hpush_piece r₀ (z 0) τ₀ s T₀ o₀ a₀ A₀ da hda hτ₀s hm₀_s'
    (hreg₀.2.2.1 m₀) (hreg₀.2.1 m₀).1.1.1 hpos_r₀ haI_da rfl hfwd₀_out
    (fun v hv hv_clB hmem => by
      rcases hmem with h0 | ⟨u, hu, hueq⟩
      · exact hreg₀.2.2.2.2.1 m₀ v (hv.2.trans hm₀_s'.le) h0.symm
      · have hpos_uv : a₀.pos u = a₀.pos v := by
          rw [← hpos_r₀ u (hu.trans (hτ₀s.le.trans hs_T₀.le)), ← hpos_r₀ v (hv.2.trans hm₀_s'.le), hueq]
        by_cases hge : s - da / 2 < u
        · have := hia ⟨by linarith, by linarith [hu.trans hτ₀s.le]⟩
            ⟨by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀, hv.1], by linarith [hv.2]⟩ hpos_uv
          linarith [hu.trans_lt hv.1]
        · have hv_rad : a₀.pos v ∈ Metric.ball (a₀.pos s) ρ_fr₀ :=
            Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
              (hcl_rad (hpos_r₀ v (hv.2.trans hm₀_s'.le) ▸ hv_clB))
          exact hρ_fr₀_sub hv_rad (subset_closure ⟨u, ⟨⟨⟨m₀, hu.trans (hτ₀s.le.trans hs_T₀.le)⟩, hu.trans hτ₀s.le⟩,
            fun h => hge h.1⟩, hpos_uv⟩))
    rfl ho₀_val hotime₀
    (fun w hw => by rw [hL₀.2.1 hw]; exact ⟨hFm₀ hw, hP₀_eq w hw⟩) hinner₀ hL₀.1
    (fun u hu => by
      have hmem_K : receiveCoord β 1 Φ_base (a₀.pos u) ∈ K_arc := ⟨u, ⟨hu.1.le, hu.2⟩, by simp [γ_K, not_le.2 hu.1]⟩
      obtain ⟨q, ⟨hqB, _⟩, hqeq⟩ := hK_in hmem_K
      have hpos_im : 0 < (receiveCoord β 1 Φ_base (a₀.pos u)).im :=
        receiveCoord_maps_H hΦ_base hβ_norm (htail_U hu)
      have hqH : q ∈ H := by
        have h1 : (flareHomeo (cn : ℝ) (mn : ℝ) (hn : ℝ) hmn hhn q).im = (hn : ℝ) * q.im := by simp [N4_6Flare.flareHomeo]
        rw [hqeq] at h1; exact pos_of_mul_pos_right (h1 ▸ hpos_im) hhn.le
      refine ⟨⟨q, ⟨hqB, hqH⟩, hqeq⟩, htail_U hu, ?_⟩
      have h1 := hgtip₀.1 u hu
      have hD : localCoord (r₀.j τ₀) (r₀.η u) ∈ D := by
        have hdom := (hU_dom₀ _ (htail_U hu)).1; rw [← hpos_r₀ u (hu.2.trans hs_T₀.le), add_sub_cancel_right] at hdom
        obtain ⟨qv, hqvD, hqveq⟩ := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.inverseOn_bijOn.mapsTo hdom
        simpa [localCoord, value, hqveq] using hqvD
      have htipD : (r₀.inward τ₀).tip (u - τ₀).toNNReal ∈ D := by
        have h2 := congrArg o₀.f h1; rw [opening_f_inv ho₀_val hD] at h2
        -- Directly from `hgtip₀.1` proof: `o₀.inv` is injective on `D ∪ {poleImage}`? Even better: `N29_2.opening_f_inv`!
        have hD' : (r₀.inward τ₀).tip (u - τ₀).toNNReal ∈ D := by
          by_contra hnotD
          have hfr_d : pt ((r₀.inward τ₀).tip (u - τ₀).toNNReal) ∈ frontier disc := by
            refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
            rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
          have hinv_fr := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.1.1.1.mapsTo_frontier hfr_d
          have hst := ((hreg₀.2.2.1 m₀).2.2.2 τ₀ (hτ₀s.le.trans hs_T₀.le)).2.2.2 (u - τ₀).toNNReal (by
            rw [Real.coe_toNNReal _ (sub_nonneg.2 hu.1.le)]; linarith [hu.2, hs_T₀])
          rw [hst.2.1, Real.coe_toNNReal _ (sub_nonneg.2 hu.1.le), add_sub_cancel] at hinv_fr
          have hdom := (hU_dom₀ _ (htail_U hu)).1; rw [← hpos_r₀ u (hu.2.trans hs_T₀.le), add_sub_cancel_right] at hdom
          exact hinv_fr.2 (isOpen_unboundedComp.interior_eq ▸ hdom)
        exact hD'
      have h2 := congrArg o₀.f h1
      rwa [opening_f_inv ho₀_val hD, opening_f_inv ho₀_val htipD] at h2)
  obtain ⟨v_end, htv, hv_lt, hpiece₁⟩ := hpush_piece r₁ (z 1) τ₁ t T₁ o₁ a₁ A₁ db hdb hτ₁t hm₁_t'
    (hreg₁.2.2.1 m₁) (hreg₁.2.1 m₁).1.1.1 hpos_r₁ hbI_db hpos_τ.symm hfwd₁_out
    (fun v hv hv_clB hmem => by
      rcases hmem with h0 | ⟨u, hu, hueq⟩
      · exact hreg₁.2.2.2.2.1 m₁ v (hv.2.trans hm₁_t'.le) h0.symm
      · have hpos_uv : a₁.pos u = a₁.pos v := by
          rw [← hpos_r₁ u (hu.trans (hτ₁t.le.trans ht_T₁.le)), ← hpos_r₁ v (hv.2.trans hm₁_t'.le), hueq]
        by_cases hge : t - db / 2 < u
        · have := hib ⟨by linarith, by linarith [hu.trans hτ₁t.le]⟩
            ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hv.1], by linarith [hv.2]⟩ hpos_uv
          linarith [hu.trans_lt hv.1]
        · have hv_rad : a₁.pos v ∈ Metric.ball (a₀.pos s) ρ_fr₁ :=
            Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
              (hcl_rad (hpos_r₁ v (hv.2.trans hm₁_t'.le) ▸ hv_clB))
          exact hρ_fr₁_sub hv_rad (subset_closure ⟨u, ⟨⟨⟨m₁, hu.trans (hτ₁t.le.trans ht_T₁.le)⟩, hu.trans hτ₁t.le⟩,
            fun h => hge h.1⟩, hpos_uv⟩))
    rfl ho₁_val hotime₁
    (fun w hw => by rw [hL₁.2.1 hw]; exact ⟨hFm₁ hw, hP₁_eq w hw⟩) hinner₁ hL₁.1
    (fun v hv => by
      have hmem : a₁.pos v ∈ a₀.pos '' Icc τ₀ s := htail_eq ▸ ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
      obtain ⟨u, hu, hueq⟩ := hmem
      have hu_gt : τ₀ < u := lt_of_le_of_ne hu.1 fun h => by
        subst h; rw [hpos_τ] at hueq
        exact hv.1.ne (hib ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁], by linarith [hτ₁t]⟩
          ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hv.1], by linarith [hv.2]⟩ hueq)
      have hmem_K : receiveCoord β 1 Φ_base (a₁.pos v) ∈ K_arc :=
        hueq ▸ ⟨u, ⟨hu_gt.le, hu.2⟩, by simp [γ_K, not_le.2 hu_gt]⟩
      obtain ⟨q, ⟨hqB, _⟩, hqeq⟩ := hK_in hmem_K
      have hvU : a₁.pos v ∈ U_slit := hueq ▸ htail_U ⟨hu_gt, hu.2⟩
      have hpos_im : 0 < (receiveCoord β 1 Φ_base (a₁.pos v)).im :=
        receiveCoord_maps_H hΦ_base hβ_norm hvU
      have hqH : q ∈ H := by
        have h1 : (flareHomeo (cn : ℝ) (mn : ℝ) (hn : ℝ) hmn hhn q).im = (hn : ℝ) * q.im := by simp [N4_6Flare.flareHomeo]
        rw [hqeq] at h1; exact pos_of_mul_pos_right (h1 ▸ hpos_im) hhn.le
      refine ⟨⟨q, ⟨hqB, hqH⟩, hqeq⟩, hvU, ?_⟩
      have h1 := hgtip₁.1 v hv
      have hD : localCoord (r₁.j τ₁) (r₁.η v) ∈ D := by
        have hdom := (hU_dom₁ _ hvU).1; rw [← hpos_r₁ v (hv.2.trans ht_T₁.le), add_sub_cancel_right] at hdom
        obtain ⟨qv, hqvD, hqveq⟩ := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.1.1.1.inverseOn_bijOn.mapsTo hdom
        simpa [localCoord, value, hqveq] using hqvD
      have htipD : (r₁.inward τ₁).tip (v - τ₁).toNNReal ∈ D := by
        by_contra hnotD
        have hfr_d : pt ((r₁.inward τ₁).tip (v - τ₁).toNNReal) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z, hz, hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz)
        have hinv_fr := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.1.1.1.mapsTo_frontier hfr_d
        have hst := ((hreg₁.2.2.1 m₁).2.2.2 τ₁ (hτ₁t.le.trans ht_T₁.le)).2.2.2 (v - τ₁).toNNReal (by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 hv.1.le)]; linarith [hv.2, ht_T₁])
        rw [hst.2.1, Real.coe_toNNReal _ (sub_nonneg.2 hv.1.le), add_sub_cancel] at hinv_fr
        have hdom := (hU_dom₁ _ hvU).1; rw [← hpos_r₁ v (hv.2.trans ht_T₁.le), add_sub_cancel_right] at hdom
        exact hinv_fr.2 (isOpen_unboundedComp.interior_eq ▸ hdom)
      have h2 := congrArg o₁.f h1
      rwa [opening_f_inv ho₁_val hD, opening_f_inv ho₁_val htipD] at h2)
  have hpiece_eq : a₀.piece τ₀ u_end = a₁.piece τ₁ v_end := by
    rw [← hpiece₀, hseg_eq, hpiece₁]
  have hI₀_sub : Icc τ₀ u_end ⊆ Icc (s - da) (s + da) := fun r hr =>
    ⟨by linarith [(le_max_right u_lo₀ (s - da / 2)).trans_lt hu_lo_τ₀, hr.1], by linarith [hr.2]⟩
  have hI₁_sub : Icc τ₁ v_end ⊆ Icc (t - db) (t + db) := fun r hr =>
    ⟨by linarith [(le_max_right v_lo₁ (t - db / 2)).trans_lt hv_lo_τ₁, hr.1], by linarith [hr.2]⟩
  exact matchedOut_of_equal_prefix_curves hk hfr.1.1 hfr.2.1.1 hord₀ hord₁ hcont₀ hcont₁ hin
    hτ₀s hsu hτ₁t htv (hI₀_sub.trans haI_da) (hI₁_sub.trans hbI_db) hfr.2.2
    (hia.mono hI₀_sub) (hib.mono hI₁_sub) hpiece_eq

end IGBlueprint.Lib.N27_3
