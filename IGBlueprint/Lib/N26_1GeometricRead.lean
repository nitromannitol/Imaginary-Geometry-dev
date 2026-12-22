import IGBlueprint.Capacity
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1ExitSeamSetup
import IGBlueprint.Lib.N22_1PassiveUnique
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1LiftTransport
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.CurveRepMeasurable
import LQGMetric.Field.ExistGFF

/-!
# Node 26.1, Stage 2: Geometric Exit Reading and `readSigma` Equality

Establishes:
* `ExitUniquePremise p U m`: the sole missing upstream premise (from `n22_1`)
* `flow_seed_params`: `Seed.flow k 0 0` satisfies `good`, `r = period k > 0`, `b = 0` for `flowing k`
* `exitJoint_passive_ae`: `∀ᵐ x ∂exitJoint p m V U, x.1.passiveTo (x.1.exitTime V)` for all
  `0 < k < 4` (via `forward_absolute_exit_graph_ac` + `exists_absolute_exit_with_source` +
  `ExitUniquePremise`)
* `geometricExit_to_exitStop`: `GeometricExit V J τ → exitStop V J τ`
* `reciprocalDisk_time_unique`: equal traces with normalized exterior maps have equal capacities
* `prefixTo_inj_noLift`: on continuous generated passive rays, `e.prefixTo s` uniquely determines
  `(s, e.noLift s)`
* `recovers_noLift_of_prefix`: Borel left inverse `decodePrefix : Curve → ℝ × PlaneRay` via
  `exists_measurable_superset_of_null` + Lusin–Suslin (`exists_measurable_leftInverse_of_injOn`)
* `readSigma_prefix_index_eq`: `readSigma J (fun x => (Z x, N x)) = readSigma J H`
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N24_5 N30_1PrefixParts
  N74_1Scale CurveBorel CurveRepMeasurable LQGMetric

/-! ### Explicit upstream premise and `Seed.flow k 0 0` parameters -/

/-- The sole missing upstream input from `IGBlueprint.n22_1` used by `n26_1`. -/
def ExitUniquePremise (p : Seed) (U : Window) (m : ℂ → ℝ) : Prop :=
  ∀ V, exitWindow V U → ∃! J' : Measure (ExitPair U), ExitPrescription p m V J'

theorem exitJoint_spec_of_premise {p : Seed} {U V : Window} {m : ℂ → ℝ}
    (hU : ExitUniquePremise p U m) (hV : exitWindow V U) :
    ExitPrescription p m V (exitJoint p m V U) :=
  Classical.epsilon_spec (hU V hV).exists

theorem exitJoint_unique_of_premise {p : Seed} {U V : Window} {m : ℂ → ℝ}
    (hU : ExitUniquePremise p U m) (hV : exitWindow V U) {J' : Measure (ExitPair U)}
    (hJ' : ExitPrescription p m V J') :
    J' = exitJoint p m V U :=
  (hU V hV).unique hJ' (exitJoint_spec_of_premise hU hV)

theorem flow_seed_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  simp only [Seed.flow, mul_zero, zero_div, add_zero]
  linarith [hk.2]

theorem flow_seed_r {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).r = period k := by
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ k = t ^ 2 :=
    ⟨Real.sqrt k, hk0, (Real.sq_sqrt hk.1.le).symm⟩
  unfold Seed.r Seed.flow period chi lam InteractingSLE.sleLambda QuantumZipper.chiC
  simp only [mul_zero, zero_div, add_zero]
  rw [Real.sqrt_sq ht.le]
  field_simp
  ring

theorem flow_seed_r_pos {k : ℝ} (hk : flowing k) : 0 < (Seed.flow k 0 0).r :=
  seed_r_pos (flow_seed_good hk)

theorem period_pos {k : ℝ} (hk : flowing k) : 0 < period k := by
  rw [← flow_seed_r hk]
  exact flow_seed_r_pos hk

/-! ### Passivity `J`-a.e. for all `0 < k < 4` -/

theorem oldPoint_addIndex (e : PlaneRay) (j : ℤ) (s t x y : ℝ) :
    (e.addIndex j).oldPoint s t x y ↔ e.oldPoint s t x y := by
  unfold PlaneRay.oldPoint PlaneRay.addIndex
  constructor
  · rintro ⟨g, hgs, hgt, h⟩
    refine ⟨fun u => g u + j * fullTurn, by linarith, by linarith, fun u hu => ?_⟩
    have e1 : g u + (j : ℝ) * fullTurn + e.U u = g u + (e.U u + (j : ℝ) * fullTurn) := by ring
    constructor
    · show g u + (j : ℝ) * fullTurn + e.U u ∈ Ioo 0 fullTurn
      rw [e1]; exact (h u hu).1
    · show HasDerivWithinAt (fun u => g u + (j : ℝ) * fullTurn)
        (Real.cot ((g u + (j : ℝ) * fullTurn + e.U u) / 2)) (Icc s t) u
      rw [e1]
      have hd := (h u hu).2.add (hasDerivWithinAt_const u (Icc s t) ((j : ℝ) * fullTurn))
      rw [add_zero] at hd
      exact hd
  · rintro ⟨g, hgs, hgt, h⟩
    refine ⟨fun u => g u - j * fullTurn, ?_, ?_, fun u hu => ?_⟩
    · show g s - (j : ℝ) * fullTurn + (e.U s + (j : ℝ) * fullTurn) = x
      rw [← hgs]; ring
    · show g t - (j : ℝ) * fullTurn + (e.U t + (j : ℝ) * fullTurn) = y
      rw [← hgt]; ring
    have e1 : g u - (j : ℝ) * fullTurn + (e.U u + (j : ℝ) * fullTurn) = g u + e.U u := by ring
    constructor
    · show g u - (j : ℝ) * fullTurn + (e.U u + (j : ℝ) * fullTurn) ∈ Ioo 0 fullTurn
      rw [e1]; exact (h u hu).1
    · show HasDerivWithinAt (fun u => g u - (j : ℝ) * fullTurn)
        (Real.cot ((g u - (j : ℝ) * fullTurn + (e.U u + (j : ℝ) * fullTurn)) / 2)) (Icc s t) u
      rw [e1]
      have hd := (h u hu).2.sub (hasDerivWithinAt_const u (Icc s t) ((j : ℝ) * fullTurn))
      rw [sub_zero] at hd
      exact hd

theorem passiveTo_addIndex {e : PlaneRay} {T : ℝ} (h : e.passiveTo T) (j : ℤ) :
    (e.addIndex j).passiveTo T := by
  refine ⟨fun s t hst ht x y ho => h.1 s t hst ht x y ((oldPoint_addIndex e j s t x y).1 ho), ?_⟩
  intro s t hst ht S hne
  have hS : S = {y | ∃ x, e.oldPoint s t x y} := by
    ext y; simp [S, oldPoint_addIndex]
  rw [hS] at hne ⊢
  obtain ⟨hcl, huniq⟩ := h.2 s t hst ht hne
  exact ⟨hcl, fun y ho => huniq y ((oldPoint_addIndex e j s t _ y).1 ho)⟩

/-- Under `ExitUniquePremise`, `exitJoint p m V U` inherits `passiveTo (exitTime V)` a.e.
from the canonical whole-plane entrance law via `forward_absolute_exit_graph_ac`. -/
theorem exitJoint_passive_ae {p : Seed} (hp : p.good) {U V O : Window} {m : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hUniq : ExitUniquePremise p U m) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.passiveTo (x.1.exitTime V) := by
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q, hQ, F, hF, hJoin, _, hAbs, hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let S_src := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let I := absoluteSampler p F
  let S := S_src.map (fun x => ((I x).1.exitRay V, (I x).2))
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hVO.1 hKne hVO.2 hOU
  obtain ⟨J₀, hJ₀, hAC, _⟩ := forward_absolute_exit_graph_ac hh hu hV G hAbs hMarg
  have hJeq : J₀ = exitJoint p m V U := exitJoint_unique_of_premise hUniq hV hJ₀
  rw [← hJeq]
  -- Under `Q`, `(entranceJoin p x).1` is canonical a.e. because `Q.map (entranceJoin p) = entrance p`.
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hQ_can : ∀ᵐ x ∂Q, (entranceJoin p x).1.canonical := by
    have hmap := hJoin.symm ▸ hEnt.2.2.1
    exact ae_of_ae_map (measurable_entranceJoin p).aemeasurable hmap
  have hS_src_can : ∀ᵐ x ∂S_src, ∀ t, (I x).1.canonicalTo t := by
    have hprod : ∀ᵐ x ∂Q.prod (Measure.count : Measure ℤ), (entranceJoin p x.1).1.canonical :=
      Measure.quasiMeasurePreserving_fst.ae hQ_can
    refine Measure.smul_absolutelyContinuous.ae_le ?_
    filter_upwards [hprod] with x hx t
    have hbase := hx.2 t
    -- `(I x).1 = liftRay (entranceJoin p x.1).1 x.2 = ((entranceJoin p x.1).1).addIndex x.2`.
    change (liftRay (entranceJoin p x.1).1 x.2).canonicalTo t
    have hlift_eq : liftRay (entranceJoin p x.1).1 x.2 =
        ((entranceJoin p x.1).1).addIndex x.2 := by
      first
        | rfl
        | (unfold liftRay PlaneRay.addIndex fullTurn; congr 1)
    rw [hlift_eq]
    refine ⟨?_, passiveTo_addIndex hbase.2 x.2⟩
    -- `geometricTo` is preserved by `addIndex` since `U` only shifts by `2π j`.
    have hg := hbase.1
    refine ⟨hg.1, hg.2.1.add continuousOn_const, hg.2.2.1, fun s hs => ?_⟩
    have hgs := hg.2.2.2 s hs
    have htr : (((entranceJoin p x.1).1).addIndex x.2).trace s = (entranceJoin p x.1).1.trace s := rfl
    have hinv : (((entranceJoin p x.1).1).addIndex x.2).inv s = (entranceJoin p x.1).1.inv s := rfl
    have hw : (((entranceJoin p x.1).1).addIndex x.2).w s = (entranceJoin p x.1).1.w s := by
      unfold PlaneRay.w fracTurn PlaneRay.addIndex
      congr 2
      rw [N21_2.cis_add]
      have h1 : cis ((x.2 : ℝ) * fullTurn) = 1 := by
        unfold cis fullTurn
        rw [show (((x.2 : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (x.2 : ℂ) * (2 * π * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, mul_one]
    have hinw : (((entranceJoin p x.1).1).addIndex x.2).inward s = (entranceJoin p x.1).1.inward s := by
      have hu' : ∀ t : ℝ≥0, (((entranceJoin p x.1).1).addIndex x.2).w s -
          ((((entranceJoin p x.1).1).addIndex x.2).U (s + t) -
            (((entranceJoin p x.1).1).addIndex x.2).U s) =
          (entranceJoin p x.1).1.w s -
            ((entranceJoin p x.1).1.U (s + t) - (entranceJoin p x.1).1.U s) := by
        intro t
        rw [hw]
        show (entranceJoin p x.1).1.w s -
          (((entranceJoin p x.1).1.U (s + t) + x.2 * fullTurn) -
            ((entranceJoin p x.1).1.U s + x.2 * fullTurn)) = _
        ring
      unfold PlaneRay.inward
      simp only [hu']
      rfl
    refine ⟨hgs.1, ?_, ?_, ?_⟩
    · have h := hgs.2.1
      unfold PlaneRay.atTip at h ⊢
      rw [hw]
      exact h
    · rw [hinw]; exact hgs.2.2.1
    · intro r hr
      have h := hgs.2.2.2 r hr
      unfold PlaneRay.step at h ⊢
      rw [hinw]
      exact h
  -- Push `passiveTo` from `S_src` to `S.map Prod.fst`, then pull along `hAC`.
  have hI : Measurable I := measurable_absoluteSampler p hF
  have hR : Measurable (Prod.fst ∘ I) := measurable_fst.comp hI
  have hG : Measurable (Prod.snd ∘ I) := measurable_snd.comp hI
  have hc : ∀ᵐ x ∂S_src, (I x).1 ∈ planeCont :=
    ae_of_all _ fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hS_pass_src : ∀ᵐ x ∂S_src,
      ((I x).1.exitRay V).passiveTo (((I x).1.exitRay V).exitTime V) := by
    filter_upwards [hS_src_can, hc] with x hx hcx
    have hGe : (I x).1.generated := fun t => (hx t).1
    have hhit := generated_has_exit hGe hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT, _⟩ := exitRay_stopped_of_hit hV.1 hcx.1.2 (hGe 0).1 hhit
    rw [hT]
    exact passiveTo_absolute (hx ((I x).1.exitTime V)).2 le_rfl
  have hMap : AEMeasurable (fun x => ((I x).1.exitRay V, (I x).2)) S_src :=
    (aemeasurable_exitRay hR hc V).prodMk hG.aemeasurable
  have hS_fst_eq : S.map Prod.fst = S_src.map (fun x => (I x).1.exitRay V) := by
    change (S_src.map (fun x => ((I x).1.exitRay V, (I x).2))).map Prod.fst = _
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hMap
  have hS_pass_fst : ∀ᵐ e ∂S.map Prod.fst, e.passiveTo (e.exitTime V) := by
    rw [hS_fst_eq]
    have hRexit : AEMeasurable (fun x => (I x).1.exitRay V) S_src :=
      aemeasurable_exitRay hR hc V
    have hcont_exit : ∀ᵐ x ∂S_src, (I x).1.exitRay V ∈ planeCont := by
      filter_upwards [hc] with x hx
      let t := (I x).1.exitTime V
      have hm : Continuous (min t) := continuous_const.min continuous_id
      exact ⟨⟨hx.1.1.comp hm, hx.1.2.comp hm⟩, hx.2.comp hm⟩
    haveI : SigmaFinite S_src := by
      refine ⟨⟨⟨fun n => spanningSets (Q.prod (Measure.count : Measure ℤ)) n, fun _ => trivial,
        fun n => ?_, iUnion_spanningSets _⟩⟩⟩
      change (ENNReal.ofReal p.r • Q.prod (Measure.count : Measure ℤ)) _ < ⊤
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top _ _)
    exact ae_map_continuous_ray_sigmaFinite hRexit hcont_exit hS_pass_src
  exact ae_of_ae_map measurable_fst.aemeasurable (hAC.ae_le hS_pass_fst)

/-! ### `GeometricExit → exitStop` -/

theorem unmarked_eq_comp_absolute (s : ℝ) :
    (fun e : PlaneRay => e.unmarked s) =
      (fun e : PlaneRay => fun u => (cis (e.U u), e.η u)) ∘ (fun e : PlaneRay => e.absolute s) := by
  funext e u
  simp [PlaneRay.unmarked, PlaneRay.absolute, min_comm]

theorem measurable_unmarked_of_absolute :
    Measurable (fun e : PlaneRay => fun u : ℝ => (cis (e.U u), e.η u)) :=
  measurable_pi_iff.2 fun u =>
    (N21_2.continuous_cis.measurable.comp
      ((measurable_pi_apply u).comp N20_0.measurable_planeU)).prodMk
      ((measurable_pi_apply u).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp N20_0.measurable_planeTuple))))

/-- Every geometric exit stop (`RecordStop` of `unmarked`) is an `exitStop` (`RecordStop` of `absolute`). -/
theorem geometricExit_to_exitStop {U V : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    (hτ : GeometricExit V J τ) : exitStop V J τ := by
  refine ⟨⟨hτ.1.1, fun s => ?_⟩, hτ.2⟩
  obtain ⟨B, hB, hBE⟩ := hτ.1.2 s
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  refine ⟨(fun e => e.absolute s) ⁻¹' ((fun e : PlaneRay => fun u => (cis (e.U u), e.η u)) ⁻¹' C),
    MeasurableSpace.measurableSet_comap.2 ⟨_, measurable_unmarked_of_absolute hC, rfl⟩, ?_⟩
  filter_upwards [hBE] with e he
  simpa [unmarked_eq_comp_absolute s] using he

/-! ### Deterministic injectivity of `prefixTo` on generated passive rays -/

/-- Two `reciprocalDisk` uniformizations of the same hull `K` containing `0` must have the
same logarithmic capacity `s₁ = s₂`. -/
theorem reciprocalDisk_time_unique {K : Set ℂ} (h0K : (0 : ℂ) ∈ K) {s₁ s₂ : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s₁ f₁) (h₂ : reciprocalDisk K s₂ f₂) : s₁ = s₂ := by
  have hle : ∀ {a b : ℝ} {g₁ g₂ : SphereMap},
      reciprocalDisk K a g₁ → reciprocalDisk K b g₂ → b ≤ a := by
    intro a b g₁ g₂ ha hb
    obtain ⟨φ, hφd, hφD, hφ0, _, hch⟩ := exists_transition h0K ha hb
    have hmaps : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
      rw [hφ0]; exact fun z hz => ball_subset_closedBall (hφD hz)
    have hnorm := Complex.norm_deriv_le_div_of_mapsTo_ball hφd hmaps one_pos
    rw [div_one] at hnorm
    have h1 : deriv (localCoord (invert ∘ g₁)) 0 = (Real.exp (-a) : ℂ) := ha.2.2
    have h2 : deriv (localCoord (invert ∘ g₂)) 0 = (Real.exp (-b) : ℂ) := hb.2.2
    change deriv (localCoord (invert ∘ g₁)) 0 =
      deriv (localCoord (invert ∘ g₂)) 0 * deriv φ 0 at hch
    rw [h1, h2] at hch
    have hn : ‖(Real.exp (-a) : ℂ)‖ = ‖(Real.exp (-b) : ℂ)‖ * ‖deriv φ 0‖ := by
      rw [hch, norm_mul]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hn
    have hexp : Real.exp (-a) ≤ Real.exp (-b) := by
      nlinarith [Real.exp_pos (-b)]
    linarith [Real.exp_le_exp.1 hexp]
  exact le_antisymm (hle h₂ h₁) (hle h₁ h₂)

/-- From `matchCost p q = 0`, every initial segment `[0, t]` of `p` has the same image as some
initial segment `[0, s]` of `q`, with `p t = q s`. -/
theorem exists_match_prefix_image {p q : RawCurve} (hm : matchCost p q = 0) (t : unitInterval) :
    ∃ s : unitInterval, p t = q s ∧ p '' Iic t = q '' Iic s := by
  letI : PseudoMetricSpace Sph := sphMetric.toPseudoMetricSpace
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval,
      CurveBorel.mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    CurveBorel.exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  have hcost : ∀ k u, sdist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (CurveBorel.le_mc p q (e k) u).trans (he k).le
  obtain ⟨s, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun k => e k t)
    (fun _ => mem_univ _)
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hpt : p t = q s := by
    have hq : Tendsto (fun k => q (e (φ k) t)) atTop (𝓝 (q s)) :=
      (q.continuous.tendsto s).comp hlim
    have hp : Tendsto (fun k => q (e (φ k) t)) atTop (𝓝 (p t)) := by
      refine tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hε)
      rw [dist_comm]
      exact (CurveBorel.dist_le_sdist _ _).trans (hcost (φ k) t)
    exact tendsto_nhds_unique hp hq
  refine ⟨s, hpt, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, -, ψ, hψ, hlimv⟩ := isCompact_univ.tendsto_subseq (x := fun k => e (φ k) u)
      (fun _ => mem_univ _)
    have hvs : v ≤ s :=
      le_of_tendsto_of_tendsto hlimv (hlim.comp hψ.tendsto_atTop)
        (Eventually.of_forall fun k => (e (φ (ψ k))).monotone hu)
    have hpv : p u = q v := by
      have hq' : Tendsto (fun k => q (e (φ (ψ k)) u)) atTop (𝓝 (q v)) :=
        (q.continuous.tendsto v).comp hlimv
      have hp' : Tendsto (fun k => q (e (φ (ψ k)) u)) atTop (𝓝 (p u)) := by
        refine tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hε.comp hψ.tendsto_atTop))
        rw [dist_comm]
        exact (CurveBorel.dist_le_sdist _ _).trans (hcost (φ (ψ k)) u)
      exact tendsto_nhds_unique hp' hq'
    exact ⟨v, hvs, hpv.symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    rcases (show v ≤ s from hv).eq_or_lt with rfl | hvlt
    · exact ⟨t, self_mem_Iic, hpt⟩
    · have hev : ∀ᶠ k in atTop, v < e (φ k) t := hlim.eventually (Ioi_mem_nhds hvlt)
      obtain ⟨u, -, ψ, hψ, hlimu⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => (e (φ k)).symm v) (fun _ => mem_univ _)
      have hut : u ≤ t := by
        refine le_of_tendsto hlimu ?_
        filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
        exact ((e (φ (ψ k))).symm.monotone hk.le).trans (by rw [OrderIso.symm_apply_apply])
      have hqu : q v = p u := by
        have hp' : Tendsto (fun k => p ((e (φ (ψ k))).symm v)) atTop (𝓝 (p u)) :=
          (p.continuous.tendsto u).comp hlimu
        have hq' : Tendsto (fun k => p ((e (φ (ψ k))).symm v)) atTop (𝓝 (q v)) := by
          refine tendsto_iff_dist_tendsto_zero.2
            (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hε.comp hψ.tendsto_atTop))
          have h1 := hcost (φ (ψ k)) ((e (φ (ψ k))).symm v)
          rw [OrderIso.apply_symm_apply] at h1
          exact (CurveBorel.dist_le_sdist _ _).trans h1
        exact tendsto_nhds_unique hq' hp'
      exact ⟨u, hut, hqu.symm⟩

/-- Finite-horizon version of `N24_5J.cis_eq_of_radialInv`: if two radial maps agree on `D`
for all `0 ≤ t ≤ r₀` with `0 < r₀`, then `cis (-W 0) = cis (-W' 0)`. -/
theorem cis_eq_of_radialInv_le {W W' : Angle} {r₀ : ℝ≥0} (hr₀ : 0 < r₀)
    (hW : ∀ t ≤ r₀, diskGenerated W t) (hW' : ∀ t ≤ r₀, diskGenerated W' t)
    (h : ∀ t ≤ r₀, EqOn (radialInv W t) (radialInv W' t) D) :
    cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W r₀, z ≠ 0 := by
    have hinj := (hW r₀ le_rfl).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1 / 2 : ℂ) ∈ D := by
      show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W r₀ 0 = 0
    · refine ⟨radialInv W r₀ (1 / 2), (hW r₀ le_rfl).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W r₀ 0, (hW r₀ le_rfl).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  have hz' := (radialMap_eq_of_inv (hW r₀ le_rfl) (hW' r₀ le_rfl) (h r₀ le_rfl) ⟨y, hy⟩).1
  obtain ⟨y', hy'⟩ := hz'
  have hyy : EqOn y y' (Icc 0 (r₀ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ r₀ := by exact_mod_cast hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (radialMap_eq_of_inv (hW t ht) (hW' t ht) (h t ht)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (r₀ : ℝ) := ⟨le_rfl, r₀.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (r₀ : ℝ)) 0 :=
    uniqueDiffOn_Icc (show (0 : ℝ) < (r₀ : ℝ) from hr₀) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := mem_D_of_radialDomain (W := W) (t := r₀) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0 (radQ_inj (ne_one_of_mem_D hc1) (ne_one_of_mem_D hc2) hq)

theorem prefixTo_eq_ofRaw_of_geometricTo {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) :
    e.prefixTo T = Curve.ofRaw (prefixRaw e.η 0 T hgeo.2.2.1 hgeo.1) := by
  apply N17_2Chart.ofFun_eq
  intro u
  show pt (prefixParam e.η 0 T u) =
    (if (u : ℝ) ≤ 0 then pt 0 else pt (e.η (T + Real.log (u : ℝ))))
  unfold prefixParam
  split_ifs <;> rfl

theorem prefixTo_finiteTrace_eq {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) :
    (e.prefixTo T).finiteTrace = e.trace T := by
  unfold Curve.finiteTrace PlaneRay.trace
  rw [prefixTo_eq_ofRaw_of_geometricTo hgeo, N15_3G1Cut.trace_ofRaw, range_prefixRaw]
  exact OnePoint.coe_injective.preimage_image _

/-- **Injectivity of `prefixTo` on continuous generated passive rays.**
Equal prefix curves force equal capacities and equal `noLift` rays. -/
theorem prefixTo_inj_noLift {e₁ e₂ : PlaneRay} {s₁ s₂ : ℝ}
    (hc₁ : e₁ ∈ planeCont) (hc₂ : e₂ ∈ planeCont)
    (hg₁ : e₁.geometricTo s₁) (hg₂ : e₂.geometricTo s₂)
    (hp₁ : e₁.passiveTo s₁) (hp₂ : e₂.passiveTo s₂)
    (heq : e₁.prefixTo s₁ = e₂.prefixTo s₂) :
    s₁ = s₂ ∧ e₁.noLift s₁ = e₂.noLift s₂ := by
  -- Step 1: Equal finite traces give `s₁ = s₂`.
  have htrT : e₁.trace s₁ = e₂.trace s₂ := by
    rw [← prefixTo_finiteTrace_eq hg₁, ← prefixTo_finiteTrace_eq hg₂, heq]
  have hs : s₁ = s₂ := reciprocalDisk_time_unique (mem_insert 0 _)
    (hg₁.2.2.2 s₁ le_rfl).2.1.1 (htrT ▸ (hg₂.2.2.2 s₂ le_rfl).2.1.1)
  subst hs
  set T := s₁
  -- Step 2: Equal raw curves have `matchCost = 0`, so every earlier `u ≤ T` has equal trace & tip.
  let p₁ := prefixRaw e₁.η 0 T hg₁.2.2.1 hg₁.1
  let p₂ := prefixRaw e₂.η 0 T hg₂.2.2.1 hg₂.1
  have hmc : matchCost p₁ p₂ = 0 := by
    have hraw : Curve.ofRaw p₁ = Curve.ofRaw p₂ := by
      rw [← prefixTo_eq_ofRaw_of_geometricTo hg₁, ← prefixTo_eq_ofRaw_of_geometricTo hg₂, heq]
    rw [← CurveBorel.dist_ofRaw, hraw, dist_self]
  have hsub_img : ∀ (e : PlaneRay) (hg : e.geometricTo T) (u : ℝ) (hu : u ≤ T),
      let t : unitInterval := ⟨Real.exp (u - T), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩
      (prefixRaw e.η 0 T hg.2.2.1 hg.1) '' Iic t = pt '' e.trace u := by
    intro e hg u hu t
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hw0 : (w : ℝ) ≤ 0
      · exact ⟨0, mem_insert 0 _, by simp [prefixRaw, prefixParam, hw0]⟩
      · have hw_pos : 0 < (w : ℝ) := lt_of_not_ge hw0
        have hlog_le : Real.log (w : ℝ) ≤ u - T := by
          have : (w : ℝ) ≤ Real.exp (u - T) := hw
          exact (Real.log_le_iff_le_exp hw_pos).2 this
        refine ⟨e.η (T + Real.log (w : ℝ)), Or.inr ⟨T + Real.log (w : ℝ), mem_Iic.2 (by linarith), rfl⟩, ?_⟩
        simp [prefixRaw, prefixParam, hw0]
    · rintro ⟨_, (rfl | ⟨v, hv, rfl⟩), rfl⟩
      · exact ⟨0, t.2.1, by simp [prefixRaw, prefixParam]⟩
      · let w : unitInterval := ⟨Real.exp (v - T), (Real.exp_pos _).le,
          Real.exp_le_one_iff.2 (sub_nonpos.2 (hv.trans hu))⟩
        refine ⟨w, Real.exp_le_exp.2 (sub_le_sub_right (show v ≤ u from hv) T), ?_⟩
        change pt (prefixParam e.η 0 T (Real.exp (v - T))) = pt (e.η v)
        rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp]
        congr 2; ring
  have htr_all : ∀ u ≤ T, e₁.trace u = e₂.trace u ∧ e₁.η u = e₂.η u := by
    intro u hu
    let t : unitInterval := ⟨Real.exp (u - T), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩
    obtain ⟨s, hpt, himg⟩ := exists_match_prefix_image hmc t
    have hs_pos : 0 < (s : ℝ) := by
      rcases s.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : p₂ '' Iic s = {pt 0} := by
          ext q; constructor
          · rintro ⟨w, hw, rfl⟩
            have hw0 : (w : ℝ) ≤ 0 := by
              have : (w : ℝ) ≤ (s : ℝ) := hw
              linarith
            simp [p₂, prefixRaw, prefixParam, hw0]
          · rintro rfl
            exact ⟨0, s.2.1, by simp [p₂, prefixRaw, prefixParam]⟩
        rw [hsub_img e₁ hg₁ u hu, h0] at himg
        have htr0 : e₁.trace u ⊆ closedBall (0 : ℂ) (Real.exp (u - 1)) := by
          intro z hz
          have hmem : pt z ∈ ({pt 0} : Set Sph) := himg ▸ mem_image_of_mem pt hz
          have hz0 : z = 0 := OnePoint.coe_injective (mem_singleton_iff.1 hmem)
          subst hz0; exact mem_closedBall_self (Real.exp_pos _).le
        have hcap := N22_1.capacity_le_log_radius (Real.exp_pos (u - 1)) htr0
          (hg₁.2.2.2 u hu).2.1.1
        rw [Real.log_exp] at hcap
        linarith
    let v : ℝ := T + Real.log (s : ℝ)
    have hv : v ≤ T := by
      dsimp [v]; linarith [Real.log_nonpos s.2.1 s.2.2]
    have hs_eq : s = ⟨Real.exp (v - T), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 hv)⟩ := by
      ext; dsimp [v]; rw [add_sub_cancel_left, Real.exp_log hs_pos]
    rw [hsub_img e₁ hg₁ u hu, hs_eq, hsub_img e₂ hg₂ v hv] at himg
    have htr_uv : e₁.trace u = e₂.trace v := by
      ext z; constructor <;> intro hz
      · exact OnePoint.coe_injective.mem_set_image.1 (himg ▸ mem_image_of_mem pt hz)
      · exact OnePoint.coe_injective.mem_set_image.1 (himg.symm ▸ mem_image_of_mem pt hz)
    have huv : u = v := reciprocalDisk_time_unique (mem_insert 0 _)
      (hg₁.2.2.2 u hu).2.1.1 (htr_uv ▸ (hg₂.2.2.2 v hv).2.1.1)
    rw [← huv] at htr_uv
    refine ⟨htr_uv, ?_⟩
    have ht_eq : p₁ t = pt (e₁.η u) := by
      change pt (prefixParam e₁.η 0 T (Real.exp (u - T))) = _
      rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp]; congr 2; ring
    have hs_eq' : p₂ s = pt (e₂.η u) := by
      rw [hs_eq]
      change pt (prefixParam e₂.η 0 T (Real.exp (v - T))) = _
      rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp, huv]; congr 2; ring
    rw [ht_eq, hs_eq'] at hpt
    exact OnePoint.coe_injective hpt
  -- Step 3: Equal traces give equal exterior maps, hence equal `cis (U u)` for all `u ≤ T`.
  have hinv_all : ∀ u ≤ T, e₁.inv u = e₂.inv u := fun u hu => by
    unfold PlaneRay.inv; rw [(htr_all u hu).1]
  have hcis_lt : ∀ u < T, cis (e₁.U u) = cis (e₂.U u) := by
    intro u hu
    let r₀ : ℝ≥0 := ⟨T - u, sub_nonneg.2 hu.le⟩
    have hr₀ : 0 < r₀ := sub_pos.2 hu
    have hW1 : ∀ t ≤ r₀, diskGenerated (e₁.inward u).W t := fun t ht =>
      ((hg₁.2.2.2 u hu.le).2.2.2 t (by change u + (t : ℝ) ≤ T; linarith [show (t : ℝ) ≤ T - u from ht])).1
    have hW2 : ∀ t ≤ r₀, diskGenerated (e₂.inward u).W t := fun t ht =>
      ((hg₂.2.2.2 u hu.le).2.2.2 t (by change u + (t : ℝ) ≤ T; linarith [show (t : ℝ) ≤ T - u from ht])).1
    have hinv_rad : ∀ t ≤ r₀, EqOn (radialInv (e₁.inward u).W t) (radialInv (e₂.inward u).W t) D := by
      intro t ht z hz
      have hut : u + (t : ℝ) ≤ T := by linarith [show (t : ℝ) ≤ T - u from ht]
      have hs1 := ((hg₁.2.2.2 u hu.le).2.2.2 t hut).2.2 z (subset_closure hz)
      have hs2 := ((hg₂.2.2.2 u hu.le).2.2.2 t hut).2.2 z (subset_closure hz)
      rw [hinv_all (u + t) hut, hinv_all u hu.le] at hs1
      have hinj : InjOn (e₂.inv u) disc := (hg₂.2.2.2 u hu.le).2.1.1.1.1.2.2.1.injOn
      have hm1 : radialInv (e₁.inward u).W t z ∈ D :=
        mem_D_of_radialDomain ((hW1 t ht).2.2.1.mapsTo hz)
      have hm2 : radialInv (e₂.inward u).W t z ∈ D :=
        mem_D_of_radialDomain ((hW2 t ht).2.2.1.mapsTo hz)
      exact OnePoint.coe_injective (hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (hs1.symm.trans hs2))
    have hcis0 := cis_eq_of_radialInv_le hr₀ hW1 hW2 hinv_rad
    -- Note `(e.inward u).W 0 = e.w u = -fracTurn (e.U u)`, so `cis (-(e.inward u).W 0) = cis (e.U u)`.
    have hsimp : ∀ e : PlaneRay, cis (-(e.inward u).W 0) = cis (e.U u) := fun e => by
      simp only [PlaneRay.inward, NNReal.coe_zero, add_zero, sub_self, sub_zero, PlaneRay.w, neg_neg]
      unfold fracTurn
      have hne : cis (e.U u) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
      have hnorm : ‖cis (e.U u)‖ = 1 := norm_cis _
      have harg := Complex.norm_mul_exp_arg_mul_I (cis (e.U u))
      simp only [hnorm, Complex.ofReal_one, one_mul] at harg
      exact harg
    rwa [hsimp e₁, hsimp e₂] at hcis0
  have hcis_all : ∀ u ≤ T, cis (e₁.U u) = cis (e₂.U u) := by
    intro u hu
    rcases hu.lt_or_eq with h | rfl
    · exact hcis_lt u h
    · have h1 : Tendsto (fun v => cis (e₁.U v)) (𝓝[<] T) (𝓝 (cis (e₁.U T))) :=
        (N21_2.continuous_cis.comp hc₁.1.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun v => cis (e₂.U v)) (𝓝[<] T) (𝓝 (cis (e₂.U T))) :=
        (N21_2.continuous_cis.comp hc₂.1.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun v => cis (e₁.U v)) =ᶠ[𝓝[<] T] fun v => cis (e₂.U v) :=
        eventually_nhdsWithin_of_forall fun v hv => hcis_lt v hv
      exact tendsto_nhds_unique (h1.congr' hev) h2
  -- Step 4: Continuity on `Iic T` + equality at `T` gives `(e₁.noLift T).U = (e₂.noLift T).U`.
  have hcis_sub : ∀ a b : ℝ, cis (a - b) = cis a / cis b := fun a b => by
    unfold cis
    rw [show ((a - b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I - (b : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub]
  have hU_nl : (e₁.noLift T).U = (e₂.noLift T).U := by
    let f : ℝ → ℝ := fun u => ((e₁.noLift T).U u - (e₂.noLift T).U u) / fullTurn
    have hf_cont : Continuous f := by
      have hcU₁ : Continuous (e₁.noLift T).U :=
        continuous_const.add ((hc₁.1.1.comp (continuous_id.min continuous_const)).sub continuous_const)
      have hcU₂ : Continuous (e₂.noLift T).U :=
        continuous_const.add ((hc₂.1.1.comp (continuous_id.min continuous_const)).sub continuous_const)
      exact (hcU₁.sub hcU₂).div_const _
    have hf_int : ∀ u, ∃ n : ℤ, f u = n := by
      intro u
      have hmin : min u T ≤ T := min_le_right u T
      have hcis_nl : cis ((e₁.noLift T).U u) = cis ((e₂.noLift T).U u) := by
        have hstep : ∀ e : PlaneRay, cis ((e.noLift T).U u) = cis (e.U (min u T)) := fun e => by
          change cis (fracTurn (e.U T) + (e.U (min u T) - e.U T)) = _
          rw [N21_2.cis_add, hcis_sub]
          have hft : cis (fracTurn (e.U T)) = cis (e.U T) := by
            unfold fracTurn
            have := Complex.norm_mul_exp_arg_mul_I (cis (e.U T))
            simp only [norm_cis, Complex.ofReal_one, one_mul] at this
            exact this
          rw [hft, mul_div_cancel₀ _ (by unfold cis; exact Complex.exp_ne_zero _)]
        rw [hstep e₁, hstep e₂, hcis_all (min u T) hmin]
      have hdiv : Complex.exp (((e₁.noLift T).U u - (e₂.noLift T).U u : ℂ) * Complex.I) = 1 := by
        have : cis ((e₁.noLift T).U u - (e₂.noLift T).U u) = 1 := by
          rw [hcis_sub, hcis_nl, div_self (by unfold cis; exact Complex.exp_ne_zero _)]
        simpa [cis] using this
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hdiv
      refine ⟨n, ?_⟩
      have hre := congrArg (fun z : ℂ => (z / Complex.I).re) hn
      have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
      have hval : (e₁.noLift T).U u - (e₂.noLift T).U u = (n : ℝ) * fullTurn := by
        have h1 : (((e₁.noLift T).U u - (e₂.noLift T).U u : ℝ) : ℂ) * Complex.I =
            (((n : ℝ) * fullTurn : ℝ) : ℂ) * Complex.I := by
          rw [Complex.ofReal_sub, hn]
          push_cast [fullTurn]
          ring
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
      dsimp [f]; rw [hval, mul_div_cancel_right₀ _ hpi]
    have hfT : f T = 0 := by
      dsimp [f, PlaneRay.noLift]
      simp only [min_self, sub_self, add_zero]
      have hft : fracTurn (e₁.U T) = fracTurn (e₂.U T) := by
        unfold fracTurn; rw [hcis_all T le_rfl]
      rw [hft, sub_self, zero_div]
    -- A continuous integer-valued function on `ℝ` is constant.
    have hconst : ∀ u, f u = 0 := by
      intro u
      have hcl : IsClopen {v : ℝ | f v = 0} := by
        refine ⟨isClosed_eq hf_cont continuous_const, ?_⟩
        have heq_set : {v : ℝ | f v = 0} = f ⁻¹' Ioo (-1 / 2) (1 / 2) := by
          ext v; simp only [mem_setOf_eq, mem_preimage, mem_Ioo]
          constructor
          · intro h; rw [h]; norm_num
          · rintro ⟨h1, h2⟩
            obtain ⟨n, hn⟩ := hf_int v
            rw [hn] at h1 h2 ⊢
            have hn0 : n = 0 := by
              have : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
              have : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
              omega
            exact_mod_cast hn0
        rw [heq_set]
        exact isOpen_Ioo.preimage hf_cont
      have hmem : T ∈ {v : ℝ | f v = 0} := hfT
      have huniv : {v : ℝ | f v = 0} = univ :=
        isClopen_iff.1 hcl |>.resolve_left (Set.nonempty_iff_ne_empty.1 ⟨T, hmem⟩)
      have hu : u ∈ {v : ℝ | f v = 0} := by rw [huniv]; exact mem_univ u
      exact hu
    funext u
    have h0 := hconst u
    dsimp [f] at h0
    have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right hpi)
  -- Step 5: `passive_separator_unique_to` gives `e₁.X = e₂.X` on `Iic T`, hence `e₁.noLift T = e₂.noLift T`.
  have hX_eq : EqOn e₁.X e₂.X (Iic T) := by
    -- Shift `e₁` and `e₂` to have identical drivers on `Iic T` via `addIndex`.
    let n₁ := e₁.index T
    let n₂ := e₂.index T
    let f₁ := e₁.addIndex (-n₁)
    let f₂ := e₂.addIndex (-n₂)
    have hfU : EqOn f₁.U f₂.U (Iic T) := by
      intro u hu
      have hu1 := congrFun hU_nl u
      change fracTurn (e₁.U T) + (e₁.U (min u T) - e₁.U T) =
        fracTurn (e₂.U T) + (e₂.U (min u T) - e₂.U T) at hu1
      rw [min_eq_left hu] at hu1
      change e₁.U u + (-n₁ : ℤ) * fullTurn = e₂.U u + (-n₂ : ℤ) * fullTurn
      have hi₁ := N22_1.index_spec e₁ T
      have hi₂ := N22_1.index_spec e₂ T
      push_cast
      linarith
    have hsep := passive_separator_unique_to (e := f₁) (f := f₂) (T := T)
      (passiveTo_addIndex hp₁ (-n₁)) (passiveTo_addIndex hp₂ (-n₂))
      hfU (hc₁.1.1.add continuous_const) (hc₂.1.1.add continuous_const) hc₁.2 hc₂.2
      (fun u hu => (hg₁.2.2.2 u hu).1) (fun u hu => (hg₂.2.2.2 u hu).1)
    exact hsep
  refine ⟨rfl, ?_⟩
  have hX_nl : (e₁.noLift T).X = (e₂.noLift T).X := funext fun u => hX_eq (min_le_left T u)
  have hη_nl : (e₁.noLift T).η = (e₂.noLift T).η := funext fun u => (htr_all (min T u) (min_le_left T u)).2
  have ext3 : ∀ a b : PlaneRay, a.U = b.U → a.X = b.X → a.η = b.η → a = b := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3
    cases h1; cases h2; cases h3; rfl
  exact ext3 _ _ hU_nl hX_nl hη_nl

/-! ### Borel recovery of `(τ, noLift)` from `Z` and `readSigma` equality -/

theorem noLift_addIndex_eq_absolute (e : PlaneRay) (t : ℝ) :
    (e.noLift t).addIndex (e.index t) = e.absolute t := by
  unfold PlaneRay.noLift PlaneRay.addIndex PlaneRay.absolute
  congr 1
  funext s
  change fracTurn (e.U t) + (e.U (min s t) - e.U t) + (e.index t : ℝ) * fullTurn = e.U (min t s)
  rw [min_comm s t]
  have hi := N22_1.index_spec e t
  linarith

theorem noLift_eq_absolute_addIndex (e : PlaneRay) (t : ℝ) :
    e.noLift t = (e.absolute t).addIndex (-e.index t) := by
  unfold PlaneRay.noLift PlaneRay.addIndex PlaneRay.absolute
  congr 1
  funext s
  change fracTurn (e.U t) + (e.U (min s t) - e.U t) = e.U (min t s) + ((-e.index t : ℤ) : ℝ) * fullTurn
  rw [min_comm s t, Int.cast_neg]
  have hi := N22_1.index_spec e t
  linarith

theorem noLift_idem (e : PlaneRay) (t : ℝ) :
    (e.noLift t).noLift t = e.noLift t := by
  have hft : fracTurn (fracTurn (e.U t)) = fracTurn (e.U t) := by
    unfold fracTurn
    have h1 : cis (cis (e.U t)).arg = cis (e.U t) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (e.U t))
      rw [norm_cis, Complex.ofReal_one, one_mul] at this
      exact this
    rw [h1]
  unfold PlaneRay.noLift
  congr 1
  · funext s
    simp only [min_self, sub_self, add_zero, hft, min_assoc, min_self]
    ring
  · funext s; simp only [Function.comp_apply, ← min_assoc, min_self]
  · funext s; simp only [Function.comp_apply, ← min_assoc, min_self]

theorem w_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) : (e.addIndex j).w s = e.w s := by
  have h1 : cis ((e.addIndex j).U s) = cis (e.U s) := by
    show cis (e.U s + j * fullTurn) = cis (e.U s)
    rw [N21_2.cis_add]
    have h2 : cis ((j : ℝ) * fullTurn) = 1 := by
      unfold cis fullTurn
      rw [show (((j : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (j : ℂ) * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2, mul_one]
  unfold PlaneRay.w fracTurn
  rw [h1]

theorem inward_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) : (e.addIndex j).inward s = e.inward s := by
  have hu : ∀ t : ℝ≥0, (e.addIndex j).w s - ((e.addIndex j).U (s + t) - (e.addIndex j).U s) =
      e.w s - (e.U (s + t) - e.U s) := by
    intro t
    rw [w_addIndex]
    show e.w s - ((e.U (s + t) + j * fullTurn) - (e.U s + j * fullTurn)) = _
    ring
  unfold PlaneRay.inward
  simp only [hu]
  rfl

theorem geometricTo_addIndex {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) (j : ℤ) :
    (e.addIndex j).geometricTo T := by
  refine ⟨hg.1, hg.2.1.add continuousOn_const, hg.2.2.1, fun s hs => ?_⟩
  have hgs := hg.2.2.2 s hs
  have hw := w_addIndex e j s
  have hinw := inward_addIndex e j s
  refine ⟨hgs.1, ?_, ?_, ?_⟩
  · have h := hgs.2.1
    unfold PlaneRay.atTip at h ⊢
    rw [hw]
    exact h
  · rw [hinw]; exact hgs.2.2.1
  · intro r hr
    have h := hgs.2.2.2 r hr
    unfold PlaneRay.step at h ⊢
    rw [hinw]
    exact h

theorem geometricTo_absolute {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    (e.absolute T).geometricTo T := by
  refine ⟨hg.1.congr' (by filter_upwards [eventually_le_atBot T] with s hs; simp [PlaneRay.absolute, min_eq_right hs]),
    (hg.2.1.comp (continuous_const.min continuous_id).continuousOn (fun u _ => min_le_left T u)).mono (subset_univ _),
    (hg.2.2.1.comp (continuous_const.min continuous_id).continuousOn (fun u _ => min_le_left T u)).mono (subset_univ _),
    fun s hs => ?_⟩
  have hgs := hg.2.2.2 s hs
  have htr : (e.absolute T).trace s = e.trace s := by rw [trace_absolute, min_eq_right hs]
  have hinv : (e.absolute T).inv s = e.inv s := by unfold PlaneRay.inv; rw [htr]
  have hw : (e.absolute T).w s = e.w s := by
    show -fracTurn (e.U (min T s)) = -fracTurn (e.U s)
    rw [min_eq_right hs]
  have hW_eq : ∀ t : ℝ≥0, s + (t : ℝ) ≤ T → ((e.absolute T).inward s).W t = (e.inward s).W t := fun t ht => by
    show (e.absolute T).w s - ((e.absolute T).U (s + t) - (e.absolute T).U s) =
      e.w s - (e.U (s + t) - e.U s)
    rw [hw]
    show e.w s - (e.U (min T (s + t)) - e.U (min T s)) = _
    rw [min_eq_right hs, min_eq_right ht]
  have htip_eq : ∀ t : ℝ≥0, s + (t : ℝ) ≤ T →
      diskGenerated ((e.absolute T).inward s).W t ∧
      ((e.absolute T).inward s).tip t = (e.inward s).tip t ∧
      ∀ z ∈ closure D, ((e.absolute T).inward s).inv t z = (e.inward s).inv t z := by
    intro t ht
    have hpref : EqOn ((e.absolute T).inward s).W (e.inward s).W (Iic t) := fun u hu =>
      hW_eq u (by linarith [show (u : ℝ) ≤ t from hu])
    have hsol : ∀ z y, DiskSol ((e.absolute T).inward s).W t z y ↔ DiskSol (e.inward s).W t z y := by
      intro z y; unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun u hu => ?_⟩
      · have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
        rw [← hpref hu']; exact h3 u hu
      · have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
        rw [hpref hu']; exact h3 u hu
    have hdom : radialDomain ((e.absolute T).inward s).W t = radialDomain (e.inward s).W t := by
      ext z; simp [radialDomain, hsol]
    have hmap : radialMap ((e.absolute T).inward s).W t = radialMap (e.inward s).W t := by
      funext z
      have h : DiskSol ((e.absolute T).inward s).W t z = DiskSol (e.inward s).W t z :=
        funext fun y => propext (hsol z y)
      unfold radialMap; rw [h]
    have hinv_r : radialInv ((e.absolute T).inward s).W t = radialInv (e.inward s).W t := by
      funext v; simp [radialInv, hdom, hmap]
    have htip_le : ∀ u ≤ t, radialTip ((e.absolute T).inward s).W u = radialTip (e.inward s).W u := by
      intro u hu
      have hsolu : ∀ z y, DiskSol ((e.absolute T).inward s).W u z y ↔ DiskSol (e.inward s).W u z y := by
        intro z y; unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun w hw => ?_⟩
        · rw [← hpref ((Real.toNNReal_le_iff_le_coe.2 hw.2).trans hu)]; exact h3 w hw
        · rw [hpref ((Real.toNNReal_le_iff_le_coe.2 hw.2).trans hu)]; exact h3 w hw
      have hdomu : radialDomain ((e.absolute T).inward s).W u = radialDomain (e.inward s).W u := by
        ext z; simp [radialDomain, hsolu]
      have hmapu : radialMap ((e.absolute T).inward s).W u = radialMap (e.inward s).W u := by
        funext z
        have h : DiskSol ((e.absolute T).inward s).W u z = DiskSol (e.inward s).W u z :=
          funext fun y => propext (hsolu z y)
        unfold radialMap; rw [h]
      have hinvu : radialInv ((e.absolute T).inward s).W u = radialInv (e.inward s).W u := by
        funext v; simp [radialInv, hdomu, hmapu]
      unfold radialTip; rw [hinvu, hpref hu]
    have hgen_orig := (hgs.2.2.2 t ht).1
    refine ⟨?_, htip_le t le_rfl, fun z _ => congrFun hinv_r z⟩
    unfold diskGenerated at hgen_orig ⊢
    rw [hinv_r, hmap, hdom]
    have himg : radialTip ((e.absolute T).inward s).W '' Icc 0 t = radialTip (e.inward s).W '' Icc 0 t :=
      image_congr fun u hu => htip_le u hu.2
    rw [himg]
    exact hgen_orig
  have hX1 : (e.absolute T).X s ∈ Icc 0 fullTurn := by
    show e.X (min T s) ∈ Icc 0 fullTurn
    rw [min_eq_right hs]; exact hgs.1
  have hat : (e.absolute T).atTip s := by
    have hη : (e.absolute T).η s = e.η s := by
      show e.η (min T s) = e.η s
      rw [min_eq_right hs]
    unfold PlaneRay.atTip
    rw [htr, hinv, hw, hη]
    exact hgs.2.1
  refine ⟨hX1, hat,
    hgs.2.2.1.congr (fun t ht => (htip_eq t ht).2.1), fun t ht => ?_⟩
  have hstep_orig := hgs.2.2.2 t ht
  have htr_st : (e.absolute T).trace (s + t) = e.trace (s + t) := by rw [trace_absolute, min_eq_right ht]
  have hinv_st : (e.absolute T).inv (s + t) = e.inv (s + t) := by unfold PlaneRay.inv; rw [htr_st]
  refine ⟨(htip_eq t ht).1, ?_, fun z hz => ?_⟩
  · rw [hinv, (htip_eq t ht).2.1]
    have hη' : (e.absolute T).η (s + t) = e.η (s + t) := by
      show e.η (min T (s + t)) = e.η (s + t)
      rw [min_eq_right ht]
    rw [hη']
    exact hstep_orig.2.1
  · rw [hinv_st, hinv, (htip_eq t ht).2.2 z hz]
    exact hstep_orig.2.2 z hz

theorem geometricTo_noLift {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    (e.noLift T).geometricTo T := by
  rw [noLift_eq_absolute_addIndex]
  exact geometricTo_addIndex (geometricTo_absolute hg) _

theorem prefixTo_noLift {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    (e.noLift T).prefixTo T = e.prefixTo T := by
  have hgnl : (e.noLift T).geometricTo T := by
    rw [noLift_eq_absolute_addIndex]
    exact geometricTo_addIndex (geometricTo_absolute hg) _
  rw [prefixTo_eq_ofRaw_of_geometricTo hgnl, prefixTo_eq_ofRaw_of_geometricTo hg]
  congr 1; ext u
  change pt (prefixParam (e.noLift T).η 0 T u) = pt (prefixParam e.η 0 T u)
  unfold prefixParam
  split_ifs with hu
  · rfl
  · have hle : T + Real.log (u : ℝ) ≤ T := by linarith [Real.log_nonpos u.2.1 u.2.2]
    simp [PlaneRay.noLift, min_eq_right hle]

theorem measurable_addIndex : Measurable (fun p : PlaneRay × ℤ => p.1.addIndex p.2) := by
  refine N29_2Seq.measurable_planeRay_of (f := fun p : PlaneRay × ℤ => p.1.addIndex p.2)
    (fun t => (((measurable_pi_apply t).comp N20_0.measurable_planeU).comp measurable_fst).add
      (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp measurable_snd).mul_const fullTurn))
    (fun t => show Measurable (fun p : PlaneRay × ℤ => p.1.X t) from
      ((measurable_pi_apply t).comp N20_0.measurable_planeX).comp measurable_fst)
    (fun t => show Measurable (fun p : PlaneRay × ℤ => p.1.η t) from
      ((measurable_pi_apply t).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp N20_0.measurable_planeTuple)))).comp measurable_fst)
    ?_ ?_
  · have he : (fun p : PlaneRay × ℤ => decide (Continuous (p.1.addIndex p.2).U ∧ Continuous (p.1.addIndex p.2).η)) =
        fun p => decide (Continuous p.1.U ∧ Continuous p.1.η) := by
      funext ⟨e, j⟩
      congr 1; apply propext
      refine ⟨fun ⟨hU, hη⟩ => ⟨?_, hη⟩, fun ⟨hU, hη⟩ => ⟨hU.add continuous_const, hη⟩⟩
      have hsub : e.U = fun s => (e.U s + (j : ℝ) * fullTurn) - (j : ℝ) * fullTurn := by funext s; ring
      rw [hsub]; exact hU.sub continuous_const
    rw [he]
    have h := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp N20_0.measurable_planeTuple)))
    have h2 := h.comp (measurable_fst : Measurable (Prod.fst : PlaneRay × ℤ → PlaneRay))
    exact h2
  · have h := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp N20_0.measurable_planeTuple)))
    have h2 := h.comp (measurable_fst : Measurable (Prod.fst : PlaneRay × ℤ → PlaneRay))
    exact h2

/-- Under `ExitPrescription` + `passiveTo` a.e., `Z = e.prefixTo (τ e)` Borel-measurably
recovers `(τ e, e.noLift (τ e))` `J`-a.e., via `N22_1.recovers_of_conull_fiber_unique` on the
Standard Borel code space `PlaneCode × Fld U`. -/
theorem recovers_noLift_of_prefix {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hPass : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V))
    {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) :
    Recovers J (fun x => x.1.prefixTo (τ x.1)) (fun x => (τ x.1, x.1.noLift (τ x.1))) := by
  haveI := hJ.1.1
  have hc := exit_continuous hJ
  have hτm : AEMeasurable (fun x : ExitPair U => τ x.1) J :=
    hτ.1.1.comp_measurable measurable_fst
  let τ' : PlaneRay → ℝ := hτ.1.1.mk τ
  have hτ'm : Measurable τ' := hτ.1.1.measurable_mk
  have hτ'_ae : ∀ᵐ x ∂J, τ x.1 = τ' x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hτ.1.1.ae_eq_mk
  -- Push `J` to the Standard Borel space `Ω := PlaneCode × Fld U`.
  let enc : ExitPair U → PlaneCode × Fld U := fun x => (encodePlane x.1, x.2)
  let dec : PlaneCode × Fld U → ExitPair U := fun z => (decodePlane z.1, z.2)
  have henc : Measurable enc := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hdec : Measurable dec := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let P : Measure (PlaneCode × Fld U) := J.map enc
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hP_dec : P.map dec = J := by
    rw [Measure.map_map hdec henc]
    have hid : dec ∘ enc =ᵐ[J] id := hc.mono fun x hx => Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_congr hid, Measure.map_id]
  -- Define Borel `A : PlaneCode × Fld U → Curve` and `X : PlaneCode × Fld U → ℝ × PlaneCode`.
  let A : PlaneCode × Fld U → Curve := fun z => prefixRead (τ' (decodePlane z.1), decodePlane z.1)
  let X : PlaneCode × Fld U → ℝ × PlaneCode :=
    fun z => (τ' (decodePlane z.1), encodePlane ((decodePlane z.1).noLift (τ' (decodePlane z.1))))
  have hA : Measurable A :=
    measurable_prefixRead.comp
      ((hτ'm.comp (measurable_decodePlane.comp measurable_fst)).prodMk
        (measurable_decodePlane.comp measurable_fst))
  have hNL_dec : Measurable (fun z : PlaneCode × Fld U =>
      (decodePlane z.1).noLift (τ' (decodePlane z.1))) :=
    measurable_noLift_cont (measurable_decodePlane.comp measurable_fst)
      (fun z => decodePlane_cont z.1) (hτ'm.comp (measurable_decodePlane.comp measurable_fst))
  have hX : Measurable X :=
    (hτ'm.comp (measurable_decodePlane.comp measurable_fst)).prodMk (measurable_encodePlane.comp hNL_dec)
  -- Conull locus `E_good ⊆ PlaneCode × Fld U` on which `A` uniquely determines `X`.
  let E_good : Set (PlaneCode × Fld U) :=
    {z | let e := decodePlane z.1; let s := τ' e
         e ∈ planeCont ∧ e.geometricTo s ∧ e.passiveTo s}
  have hE : ∀ᵐ z ∂P, z ∈ E_good := by
    have hE_J : ∀ᵐ x ∂J, dec (enc x) ∈ {y : ExitPair U | y.1 ∈ planeCont ∧
        y.1.geometricTo (τ' y.1) ∧ y.1.passiveTo (τ' y.1)} := by
      filter_upwards [hc, hJ.2.1, hPass, hτ.2, hτ'_ae] with x hcx hgx hpx hle hteq
      change decodePlane (encodePlane x.1) ∈ planeCont ∧
        (decodePlane (encodePlane x.1)).geometricTo (τ' (decodePlane (encodePlane x.1))) ∧
        (decodePlane (encodePlane x.1)).passiveTo (τ' (decodePlane (encodePlane x.1)))
      rw [decodePlane_encode hcx, ← hteq]
      exact ⟨hcx, N30_1PastGeometry.geometricTo_mono hgx.2.1.1 hle,
        fun s t hst ht x₀ y₀ ho => hpx.1 s t hst (ht.trans hle) x₀ y₀ ho,
        fun s t hst ht => hpx.2 s t hst (ht.trans hle)⟩
    have hE_dec : ∀ᵐ x ∂P.map dec, x.1 ∈ planeCont ∧ x.1.geometricTo (τ' x.1) ∧ x.1.passiveTo (τ' x.1) := by
      rw [hP_dec]
      filter_upwards [hc, hJ.2.1, hPass, hτ.2, hτ'_ae] with x hcx hgx hpx hle hteq
      rw [← hteq]
      refine ⟨hcx, N30_1PastGeometry.geometricTo_mono hgx.2.1.1 hle,
        fun s t hst ht x₀ y₀ ho => hpx.1 s t hst (ht.trans hle) x₀ y₀ ho,
        fun s t hst ht => hpx.2 s t hst (ht.trans hle)⟩
    exact ae_of_ae_map hdec.aemeasurable hE_dec
  have hUnique : ∀ z₁ ∈ E_good, ∀ z₂ ∈ E_good, A z₁ = A z₂ → X z₁ = X z₂ := by
    intro z₁ hz₁ z₂ hz₂ hAeq
    dsimp only [E_good, mem_setOf_eq] at hz₁ hz₂
    have hr₁ : decodePlane z₁.1 ∈ PrefixRegular := prefixRegular_of_cont hz₁.1 hz₁.2.1.1
    have hr₂ : decodePlane z₂.1 ∈ PrefixRegular := prefixRegular_of_cont hz₂.1 hz₂.2.1.1
    dsimp only [A] at hAeq
    rw [prefixRead_eq hr₁, prefixRead_eq hr₂] at hAeq
    obtain ⟨hs, hnl⟩ := prefixTo_inj_noLift hz₁.1 hz₂.1 hz₁.2.1 hz₂.2.1 hz₁.2.2 hz₂.2.2 hAeq
    exact Prod.ext hs (congrArg encodePlane hnl)
  letI : StandardBorelSpace (PlaneCode × Fld U) := StandardBorelSpace.prod
  letI : StandardBorelSpace (ℝ × PlaneCode) := StandardBorelSpace.prod
  letI : Nonempty (PlaneCode × Fld U) := ⟨(default, 0)⟩
  letI : Nonempty (ℝ × PlaneCode) := ⟨(0, default)⟩
  haveI : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  obtain ⟨_, g, hgm, hg_ae⟩ := recovers_of_conull_fiber_unique hA hX hE hUnique
  let G : Curve → ℝ × PlaneRay := fun c => ((g c).1, decodePlane (g c).2)
  have hGm : Measurable G :=
    (measurable_fst.comp hgm).prodMk (measurable_decodePlane.comp (measurable_snd.comp hgm))
  have hZ_eq : (fun x : ExitPair U => x.1.prefixTo (τ x.1)) =ᵐ[J] A ∘ enc := by
    filter_upwards [hc, hJ.2.1, hτ.2, hτ'_ae] with x hcx hgx hle hteq
    have hreg : x.1 ∈ PrefixRegular := prefixRegular_of_cont hcx hgx.2.1.1.1
    change x.1.prefixTo (τ x.1) = prefixRead (τ' (decodePlane (encodePlane x.1)), decodePlane (encodePlane x.1))
    rw [decodePlane_encode hcx, ← hteq, prefixRead_eq hreg]
  refine ⟨(hA.comp henc).aemeasurable.congr hZ_eq.symm, G, hGm, ?_⟩
  have hg_J : ∀ᵐ x ∂J, g (A (enc x)) = X (enc x) :=
    ae_of_ae_map henc.aemeasurable hg_ae
  filter_upwards [hc, hτ'_ae, hZ_eq, hg_J] with x hcx hteq hZx hgx
  change G (x.1.prefixTo (τ x.1)) = (τ x.1, x.1.noLift (τ x.1))
  rw [show x.1.prefixTo (τ x.1) = A (enc x) from hZx]
  dsimp only [G]
  rw [hgx]
  dsimp only [X, enc]
  rw [decodePlane_encode hcx, ← hteq]
  have hnl_c : x.1.noLift (τ x.1) ∈ planeCont :=
    ⟨⟨continuous_const.add ((hcx.1.1.comp (continuous_id.min continuous_const)).sub continuous_const),
      hcx.1.2.comp (continuous_const.min continuous_id)⟩,
      hcx.2.comp (continuous_const.min continuous_id)⟩
  rw [decodePlane_encode hnl_c]

/-- Two observations that mutually factor Borel-measurably a.e. generate the same `readSigma`. -/
theorem readSigma_eq_of_mutual_factor {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    (φ : X → Y) (hφ : Measurable φ) (hFG : φ ∘ F =ᵐ[P] G)
    (ψ : Y → X) (hψ : Measurable ψ) (hGF : ψ ∘ G =ᵐ[P] F) :
    readSigma P F = readSigma P G := by
  have hle : ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
      {f : Ω → A} {g : Ω → B} (h : A → B), Measurable h → h ∘ f =ᵐ[P] g →
      readSigma P g ≤ readSigma P f := by
    intro A B _ _ f g h hm hfg
    refine MeasurableSpace.generateFrom_le fun S hS => ?_
    refine MeasurableSpace.measurableSet_generateFrom ⟨hS.1, ?_⟩
    obtain ⟨E, hE, hSE⟩ := hS.2
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hE
    refine ⟨f ⁻¹' (h ⁻¹' C), MeasurableSpace.measurableSet_comap.2 ⟨_, hm hC, rfl⟩, ?_⟩
    filter_upwards [hSE, hfg] with ω h1 h2
    change ω ∈ S ↔ h (f ω) ∈ C
    rw [show h (f ω) = g ω from h2]
    exact h1
  exact le_antisymm (hle ψ hψ hGF) (hle φ hφ hFG)

theorem readSigma_congr {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {F G : Ω → X} (h : F =ᵐ[P] G) :
    readSigma P F = readSigma P G :=
  readSigma_eq_of_mutual_factor id measurable_id h id measurable_id h.symm

/-- **Key `readSigma` equality for Stage 2:**
Under `ExitPrescription` + `passiveTo` a.e., `(Z, N) = (e.prefixTo (τ e), e.index (τ e))`
generates the exact same completed σ-field `readSigma` as `H = (τ e, e.absolute (τ e))`. -/
theorem readSigma_prefix_index_eq {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hPass : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V))
    {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) :
    readSigma J (fun x => (x.1.prefixTo (τ x.1), x.1.index (τ x.1))) =
      readSigma J (fun x => (τ x.1, x.1.absolute (τ x.1))) := by
  have hc := exit_continuous hJ
  obtain ⟨_, dec, hdecm, hdec_ae⟩ := recovers_noLift_of_prefix hJ hPass hτ
  -- Direction 1: `(Z, N) ↦ H` via `((dec c).1, (dec c).2.addIndex n)`.
  let φ : Curve × ℤ → ℝ × PlaneRay := fun y => ((dec y.1).1, (dec y.1).2.addIndex y.2)
  have hφ : Measurable φ :=
    (measurable_fst.comp (hdecm.comp measurable_fst)).prodMk
      (measurable_addIndex.comp ((measurable_snd.comp (hdecm.comp measurable_fst)).prodMk measurable_snd))
  have hφ_ae : φ ∘ (fun x : ExitPair U => (x.1.prefixTo (τ x.1), x.1.index (τ x.1))) =ᵐ[J]
      fun x => (τ x.1, x.1.absolute (τ x.1)) := by
    filter_upwards [hdec_ae] with x hx
    change ((dec (x.1.prefixTo (τ x.1))).1, (dec (x.1.prefixTo (τ x.1))).2.addIndex (x.1.index (τ x.1))) = _
    rw [hx, noLift_addIndex_eq_absolute]
  -- Direction 2: `H ↦ (Z, N)` via `(prefixRead (s, e), turnIndex ((planeContinuous e).U s))`.
  let ψ : ℝ × PlaneRay → Curve × ℤ :=
    fun y => (prefixRead y, turnIndex ((planeContinuous y.2).U y.1))
  have hψ : Measurable ψ :=
    measurable_prefixRead.prodMk
      (measurable_turnIndex.comp
        (measurable_planeEval (measurable_planeContinuous.comp measurable_snd)
          (fun _ => planeContinuous_cont _) measurable_fst).1)
  have hψ_ae : ψ ∘ (fun x : ExitPair U => (τ x.1, x.1.absolute (τ x.1))) =ᵐ[J]
      fun x => (x.1.prefixTo (τ x.1), x.1.index (τ x.1)) := by
    filter_upwards [hc, hJ.2.1, hτ.2] with x hcx hgx hle
    have hgeo := N30_1PastGeometry.geometricTo_mono hgx.2.1.1 hle
    have habs_c : x.1.absolute (τ x.1) ∈ planeCont :=
      ⟨⟨hcx.1.1.comp (continuous_const.min continuous_id),
        hcx.1.2.comp (continuous_const.min continuous_id)⟩,
        hcx.2.comp (continuous_const.min continuous_id)⟩
    have habs_g := geometricTo_absolute hgeo
    have habs_reg : x.1.absolute (τ x.1) ∈ PrefixRegular :=
      prefixRegular_of_cont habs_c habs_g.1
    change (prefixRead (τ x.1, x.1.absolute (τ x.1)),
      turnIndex ((planeContinuous (x.1.absolute (τ x.1))).U (τ x.1))) =
      (x.1.prefixTo (τ x.1), x.1.index (τ x.1))
    rw [prefixRead_eq habs_reg, show planeContinuous (x.1.absolute (τ x.1)) = x.1.absolute (τ x.1) from by
      simp [planeContinuous, habs_c]]
    refine Prod.ext ?_ ?_
    · rw [prefixTo_eq_ofRaw_of_geometricTo habs_g, prefixTo_eq_ofRaw_of_geometricTo hgeo]
      refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
      change pt (prefixParam (x.1.absolute (τ x.1)).η 0 (τ x.1) u) = pt (prefixParam x.1.η 0 (τ x.1) u)
      unfold prefixParam
      split_ifs with hu
      · rfl
      · have hlog : τ x.1 + Real.log (u : ℝ) ≤ τ x.1 := by linarith [Real.log_nonpos u.2.1 u.2.2]
        simp [PlaneRay.absolute, min_eq_right hlog]
    · rw [turnIndex_eq]
      simp [PlaneRay.absolute, min_self]
  exact readSigma_eq_of_mutual_factor φ hφ hφ_ae ψ hψ hψ_ae

end IGBlueprint.Lib.N26_1
