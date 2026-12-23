import IGBlueprint.Lib.N65_1FinRfw
import IGBlueprint.Lib.N65_1FinFit
import IGBlueprint.Lib.N65_1FinAsm
import IGBlueprint.Lib.N65_1FinGluR
import IGBlueprint.Lib.N65_1FinGluA
import IGBlueprint.Lib.N62_8FinDetMrk
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N65_4FinCut

/-!
# Node 65.1: the almost sure input of the shore line

`Shore`: at each rational time the rest of the first line of the front is a sample of `U`, and the state there has reference worlds (`RefOK`); behind each cut
the line of each gap `n * period / 2` is a sample of `U` and visits no mark at the opposite side. `ae_shore`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK OwnT ftime flow_fin step_flow atStage_succ ownT_of_valid St Path)
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing)
open IGBlueprint.Lib.N47_3Fin (after pre HP mv shiftT mv_append mv_run)
open IGBlueprint.Lib.N59_1Fin (ev LaunchE walk_launchE)
open IGBlueprint.Lib.N62_8Fin (later CoreSet measurableSet_coreSet core_facts ae_coreSet)
open IGBlueprint.Lib.N65_4Fin (first_stage slit_launchAt slit_visAt LaunchAt VisAt)

/-- The gaps. -/
def gaps (k : ℝ) : Set ℝ := {b | (0 < b ∧ b < 2 * lam k) ∧ ∃ n : ℤ, b = n * (period k/2)}

theorem gaps_countable (k : ℝ) : (gaps k).Countable :=
  (countable_range fun n : ℤ => (n:ℝ) * (period k/2)).mono fun _ hb => by obtain ⟨-, n, rfl⟩ := hb; exact ⟨n, rfl⟩

/-- The turn at the constant time `q`. -/
def constT (q : ℚ) (s : Side) : BoundaryTurn := ⟨s.θ, s, fun _ _ => ((q:ℝ).toNNReal : ℝ≥0∞), fun _ _ => ⊤⟩

theorem constT_valid (q : ℚ) (s : Side) : (constT q s).valid := ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

theorem plan_valid {τ : BoundaryTurn} (h : τ.valid) : BoundaryPlan.valid [τ] :=
  ⟨by simp, fun i hi => by rw [List.mem_singleton.1 hi]; exact h, fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le⟩

/-- The tests of all cuts. -/
def tests (K : ℝ) (w : Word) (u : ℂ) (τ : cuts K w u) : WordLog → Stage → ℝ≥0∞ := τ.1.test

/-- **The almost sure input of the shore line.** -/
structure Shore (U : Set (Word × (Curve × HField))) (d : Fusion) (c : Candidate) : Prop where
  fit : Fit d c
  self : ∀ q : ℚ, 0 < (q:ℝ).toNNReal → ((q:ℝ).toNNReal : ℝ≥0∞) < (str d c).life →
    ((str d c).reword (strW d c) (q:ℝ).toNNReal, ((later (str d c) (strW d c) (q:ℝ).toNNReal).path,
      (str d c).active (dual d.K) (strF d c) (q:ℝ).toNNReal)) ∈ U
  ref : ∀ q : ℚ, 0 < (q:ℝ).toNNReal → ((q:ℝ).toNNReal : ℝ≥0∞) < (str d c).life → ∃ e : WordLog,
    (∀ z : HP, pt (mv ((slt d c).log ++ e) z) = (slt d c).state.chart ((str d c).zipChart (q:ℝ).toNNReal (pt z))) ∧
      RefOK (dual d.K) U (tests d.K d.w d.u) (gaps (dual d.K)) (((str d c).reword (strW d c) (q:ℝ).toNNReal, (slt d c).log ++ e),
        (str d c).active (dual d.K) (strF d c) (q:ℝ).toNNReal)
  low : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) < (str d c).life → ∀ s : Side, ∀ x ∈ s.ray, (str d c).η T = (x : ℂ) → -2 < (strW d c).cum s |x|
  cut : ∀ m, ∀ b ∈ gaps (dual d.K), let x := (run d c m b 1).state
    x.runs (dual d.K) (heldT d b).θ → (x.turn (dual d.K) (heldT d b).θ, ((x.strand (dual d.K) (heldT d b).θ).path,
      shift x.h ((heldT d b).θ * chi (dual d.K)))) ∈ U ∧
        SideOK (dual d.K) (Fusion.side d).opp (x.turn (dual d.K) (heldT d b).θ) (x.strand (dual d.K) (heldT d b).θ)

/-- **The readings at the visited points.** The landings right before a visit restart regularly. -/
theorem visit_low {k : ℝ} {v : Word} {a : Stage} (h : StrandOK k v a) (hv : v.ordered) (hs : SimpleStage a)
    (hl : ∀ s m t, a.landingEnd v s m t → (a.reword v t).ready) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) {s : Side} {x : ℝ}
    (hx : x ∈ s.ray) (he : a.η T = (x : ℂ)) : -2 < v.cum s |x| := by
  have hR := h.reg
  have hm : x ∉ v.marks := fun hm => by
    obtain ⟨m, hm, e⟩ := N42_1Fin.mark_side hv hx hm
    exact (h.visit T h0 hT.le s x hx he).1 ⟨m.2, by rw [← e]; exact hm⟩
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ s.ray ∧ y ∉ v.marks ∧ v.cum s |y| = v.cum s |x| :=
    Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, 0 < s.sign * y from
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hx)) (Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, y ∉ v.marks from
      (N7_1H.finite_marks v).isClosed.isOpen_compl.mem_nhds hm) ((continuous_abs.tendsto x).eventually (cum_flat hv hx hm)))
  have h2 : Tendsto (fun t => (a.η t).re) (𝓝 T) (𝓝 x) := by
    have h3 : Tendsto (fun t => (a.η t).re) (𝓝 T) (𝓝 (a.η T).re) := (Complex.continuous_re.comp hR.cont).tendsto T
    rwa [he, Complex.ofReal_re] at h3
  obtain ⟨u, hu, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 (mem_nhdsWithin_of_mem_nhds (h2.eventually h1))
  obtain ⟨y, hy, hland⟩ := N4_6LandingDensity.exists_landingEnd_after (w := v) (s := s) (v := v.cum s |x|) hR.gen hR.fr.1 hR.zero hs hu hT
    (by rw [he]; simp) fun r hr _ => h3 hr
  have h4 := (N42_1Fin.ready_iff.1 (hl _ _ _ hland)).2 s
  rwa [(N62_8Fin.landing_facts hv hR.gen hR.fr.1 hR.zero hR.tr hland).1.1] at h4

variable {K : ℝ} {w : Word} {u : ℂ} {U : Set (Word × (Curve × HField))}

theorem ae_shore (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hU : MarkSet (dual K) U) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ c ∈ radialComparisons K w u, before d c → Shore U d c := by
  have hK4 : 4 < K := hK.1
  have hk := dual_flowing hK4
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  have hcc : Countable (cuts K w u) := (cuts_countable hfam.1).to_subtype
  have hcv : ∀ τ : cuts K w u, τ.1.valid := by
    rintro ⟨_, c, hc, s, m, rfl⟩
    exact (cut_valid (hfam.2.1 c hc) s m).1
  -- the sample at the rational times
  set E₀ : Set (Word × (Stage × HField)) := {p | ((p.1, ([] : WordLog)), p.2) ∈ testCarrier (dual K) (fun (q : ℚ) _ _ => ((q:ℝ).toNNReal : ℝ≥0∞)) U}
    with hE₀
  have hE₀m : MeasurableSet E₀ := ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
    Measurable fun p : Word × (Stage × HField) => ((p.1, ([] : WordLog)), p.2)) (measurableSet_testCarrier (dual K) (fun q => measurable_const) hU.car.1)
  have hE₀f : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E₀ := fun w hr =>
    ae_testCarrier (T := fun _ (q : ℚ) _ => ((q:ℝ).toNNReal : ℝ≥0∞)) hk hr [] (fun q => ⟨measurable_const, fun _ _ _ _ => Iff.rfl⟩) hU.car.1 fun u hu => hU.car.2.2 u hu
  obtain ⟨E, hE, hf, hT⟩ := N59_1Fin.exists_tested hk hU.car
  set E₁ : Set (Word × (Stage × HField)) := {p | (p.1, p.2.1) ∈ CoreSet} ∩ E with hE₁
  have hE₁m : MeasurableSet E₁ := ((measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
    Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1)) measurableSet_coreSet).inter hE
  have hE₁f : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E₁ := fun w hr => by
    have h1 := ae_coreSet hk hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, hf w hr] with p a1 a2 using ⟨a1, a2⟩
  have hRm : Ev (RefOK (dual K) U (tests K w u) (gaps (dual K))) := ev_ref hU.car.1 (gaps_countable _) fun τ => (hcv τ).1
  have hpt : ∀ᵐ g ∂w.field K, ∀ c ∈ radialComparisons K w u, ∀ s : Side,
      St (dual K) ((c.profile K w).moved c.x) (c.plan ++ N47_2Fin.tipPlan) (c.slit K w g) ∧
      (c.available K w g → (∀ n, LaunchE (dual K) E₀ [ev s] (runOf (dual K) [ev s] (c.slit K w g) n)) ∧
        (∀ n, LaunchE (dual K) E₁ [ev s] (runOf (dual K) [ev s] (c.slit K w g) n)) ∧
        (∀ q : ℚ, Path (dual K) ((c.slit K w g).stepMean (dual K)) (after [constT q s] (c.slit K w g).log) (c.slit K w g).state.h) ∧
        ∀ m, ∀ b ∈ gaps (dual K), (let θ := s.θ - s.sign * b / chi (dual K)
          LaunchAt (dual K) θ E (runOf (dual K) [shiftT (c.slit K w g).log (cutT c s m)] (c.slit K w g) 1) ∧
            VisAt (dual K) θ s.opp (runOf (dual K) [shiftT (c.slit K w g).log (cutT c s m)] (c.slit K w g) 1))) ∧
      ∀ q : ℚ, (c.slit K w g).state.done = false → (runL (dual K) [constT q s] (c.slit K w g) 1).state.done = false →
        RefOK (dual K) U (tests K w u) (gaps (dual K)) (dat (dual K) (runL (dual K) [constT q s] (c.slit K w g) 1)) := by
    refine (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => ?_
    have hd := hfam.2.1 c hc
    have a1 := N47_2Fin.slit_ae hK4 hw hd (N47_2Fin.slit_state hK4 hw hd)
    have a2 := walk_launchE hK4 hw hd s hE₀m hE₀f
    have a2' := walk_launchE hK4 hw hd s hE₁m hE₁f
    have a3 : ∀ q : ℚ, _ := fun q => N47_3Fin.cand_path hK4 hw hd (V := [constT q s]) (plan_valid (constT_valid q s)) fun i hi => by
      rw [List.mem_singleton.1 hi]; exact N47_2Fin.abs_θ s
    have a4 : ∀ m : ℚ × ℚ × ℚ, ∀ᵐ g ∂w.field K, ∀ b ∈ gaps (dual K), c.available K w g → (let θ := s.θ - s.sign * b / chi (dual K)
          LaunchAt (dual K) θ E (runOf (dual K) [shiftT (c.slit K w g).log (cutT c s m)] (c.slit K w g) 1) ∧
            VisAt (dual K) θ s.opp (runOf (dual K) [shiftT (c.slit K w g).log (cutT c s m)] (c.slit K w g) 1)) := fun m =>
      (ae_ball_iff (gaps_countable _)).2 fun b hb => by
        filter_upwards [slit_launchAt hK4 hw hd (cut_valid hd s m).1 (s := s) rfl (s.θ - s.sign * b / chi (dual K)) hE hf,
          slit_visAt hK4 hw hd (cut_valid hd s m).1 (s := s) (σ := s.opp) rfl (φ := s.θ - s.sign * b / chi (dual K)) (by
            have h1 : 0 < b / chi (dual K) := div_pos hb.1.1 (N43_1Fin.chi_pos hk)
            show 0 ≤ s.opp.sign * (s.θ - s.sign * b / chi (dual K) - s.θ)
            have h2 : s.opp.sign * (s.θ - s.sign * b / chi (dual K) - s.θ) = b / chi (dual K) := by
              cases s <;> simp [Side.opp, Side.sign] <;> ring
            rw [h2]; exact h1.le)] with g b1 b2 ha
        exact ⟨b1 ha 1, b2 ha 1⟩
    have a5 : ∀ q : ℚ, _ := fun q => slit_state hK4 hw hd (v := [constT q s]) (plan_valid (constT_valid q s))
      (fun i hi => ⟨s, by rw [List.mem_singleton.1 hi]; rfl⟩) hRm
      (fun w' l hw' => ae_ref hk hU (gaps_countable _) (fun b hb => hb.1) (fun l τ => ownT_of_valid (hcv τ) l) w' l hw') 1
    filter_upwards [a1, a2, a2', ae_all_iff.2 a3, ae_all_iff.2 a4, ae_all_iff.2 a5] with g b1 b2 b2' b3 b4 b5
    exact ⟨b1, fun ha => ⟨b2 ha, b2' ha, fun q => ((b3 q).2 ha).2.2, fun m b hb => b4 m b hb ha⟩, b5⟩
  filter_upwards [fitStep h35 h47 K w u hK hw hu, hpt] with g h1 h2
  intro d c hc hbf
  have hF : Fit d c := h1 c hc hbf
  obtain ⟨t, ht, hrep⟩ := hbf
  have ha : c.available K w g := hrep.1
  obtain ⟨h3, h4, h5⟩ := h2 c hc (Fusion.side d)
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  obtain ⟨hlE, hlE', hP, hcut⟩ := h4 ha
  have hreg := hF.ok.reg
  have hT₁ : (strW d c, (str d c, strF d c)) ∈ E₁ := hlE' 0 (ev (Fusion.side d)) rfl hF.runs
  have hTs := hT _ _ _ hT₁.2
  have hT₀ : (strW d c, (str d c, strF d c)) ∈ E₀ := hlE 0 (ev (Fusion.side d)) rfl hF.runs
  refine ⟨hF, fun q hq hql => ?_, fun q hq hql => ?_, fun T h0 hTl s x hx he => visit_low hF.ok hF.runs.2.1 (core_facts hT₁.1).2.2.1
    (fun s m t h => (hTs.land s m t h).2.2.1) h0 hTl hx he, fun m b hb => ?_⟩
  · have h6 := testCarrier_at (T := fun (q : ℚ) _ _ => ((q:ℝ).toNNReal : ℝ≥0∞)) hT₀ (j := q) rfl hq hql
    have R := (hF.rat q hq hql).1
    rwa [N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift] at h6
  · set L := c.slit K w g with hLd
    set τ := shiftT L.log (constT q (Fusion.side d)) with hτ
    set t' := (q:ℝ).toNNReal with ht'
    have e2 : ftime (ini d c) (dual K) τ = t' := min_eq_left hql.le
    have e1 : Outward.atStage (dual K) (L.stepMean (dual K)) (after [constT q (Fusion.side d)] L.log) L.state.h 1 = (ini d c).flow (dual K) τ := by
      refine (atStage_succ 0).trans (step_flow (fun h => ?_) rfl hF.runs)
      rcases h with h | h
      · exact Bool.false_ne_true h
      · exact absurd h (by show ¬ 1 ≤ 0; norm_num)
    have e3 := flow_fin (k := dual K) (i := τ) (c := ini d c) (by rw [e2]; exact ENNReal.coe_lt_top)
    rw [e2] at e3
    rw [← e1] at e3
    have h7 := mv_run (hP q) 1
    have h8 := h5 q hl
    rw [runL_eq, e3] at h8
    rw [e3] at h7
    have h9 := h8 rfl
    have h10 := fun z => h7 rfl z
    refine ⟨?ev, fun z => ?h1, ?h2⟩
    case h2 =>
      unfold strF
      rw [N42_1Fin.active_shift hreg hql.le]
      exact h9
    case h1 =>
      rw [mv_append, hF.log]
      refine congrArg _ ((h10 z).trans ?_)
      have e5 : (ini d c).state.chart = id := N42_1Fin.translate_zero
      show (ini d c).state.chart ((str d c).zipChart t' (pt z)) = _
      rw [e5]; rfl
  · intro x hx
    have e1 : run d c m b 1 = runOf (dual K) [shiftT (c.slit K w g).log (cutT c (Fusion.side d) m)] (c.slit K w g) 1 := first_stage ..
    obtain ⟨h6, h7⟩ := hcut m b hb
    have h8 : LaunchAt (dual K) (heldT d b).θ E (run d c m b 1) := by rw [e1]; exact h6
    have h9 : VisAt (dual K) (heldT d b).θ (Fusion.side d).opp (run d c m b 1) := by rw [e1]; exact h7
    have h10 := hT _ _ _ (h8 hx)
    have h11 := h9 hx
    refine ⟨h10.self, h10.reg, h10.life, fun t ht htl y hy he => ?_⟩
    exact h11.visit ht htl hy he

end IGBlueprint.Lib.N65_1Fin
