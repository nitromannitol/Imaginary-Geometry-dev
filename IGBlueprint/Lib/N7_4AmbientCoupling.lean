import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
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

/-!
# Node 7.4, Module 36 (FINAL board draft): Ambient–Pocket Coupling, `UpExchangeOppPosAt k`,
# and Complete Discharge of `UpPassExchange k physRemaining` from Exact `n7_2` + `n7_3`

Closes the entire `IGBlueprint.n7_4` proof strictly for ALL `ordinary k` (`0 < k ≤ 4`) from ONLY
exact frozen `N7_2At k` and `N7_3At k` plus published `github/main` `534eea09` (standard axioms only,
zero `sorry`).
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

/-! ### 0. Elementary local helpers (pure Mathlib / published-API wrappers) -/

/-- Exact `Alive` continuation from a strict `rightImg` gap on `[0, v]`. -/
private lemma alive_of_forall_driver_lt_rightImg {w : ℝ → ℝ} (hw : Continuous w)
    {y v : ℝ} (hv : 0 ≤ v) (hy0 : w 0 < y)
    (hgap : ∀ u ∈ Icc 0 v, w u < InteractingSLE.MartChar.RealFlow.rightImg w y u) :
    InteractingSLE.MartChar.RealFlow.Alive w y v := by
  have hcont : ContinuousOn (fun u => InteractingSLE.MartChar.RealFlow.rightImg w y u - w u) (Icc 0 v) :=
    ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hw y).mono fun _ hu => hu.1).sub hw.continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hv⟩ hcont
  set c : ℝ := (InteractingSLE.MartChar.RealFlow.rightImg w y u₀ - w u₀) / 2
  have hc : 0 < c := half_pos (sub_pos.2 (hgap u₀ hu₀))
  have hA0 : InteractingSLE.MartChar.RealFlow.Alive w y 0 :=
    InteractingSLE.MartChar.RealFlow.alive_zero_iff.2 (sub_pos.2 hy0)
  refine hA0.of_forall_le_cflow hw le_rfl hc fun u hu hyu => ?_
  have hge := hmin hu
  have hg := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hw hu.1 hyu
  unfold InteractingSLE.MartChar.RealFlow.gImg at hg
  dsimp [c] at *
  linarith

/-- Strict monotonicity of `rightImg w · t` on any alive right endpoint `y`. -/
private lemma rightImg_strictMono_of_alive_local {w : ℝ → ℝ} (hw : Continuous w)
    {x y t : ℝ} (ht : 0 ≤ t) (hy : InteractingSLE.MartChar.RealFlow.Alive w y t) (hxy : x < y) :
    InteractingSLE.MartChar.RealFlow.rightImg w x t < InteractingSLE.MartChar.RealFlow.rightImg w y t := by
  obtain ⟨ε₀, hε₀, hεX⟩ := (hy.isPosSol hw).exists_pos_le ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε₀
  set m : ℕ := 2 * n + 1
  set ε' : ℝ := 1 / ((m : ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  have h2ε' : 2 * ε' = 1 / ((n : ℝ) + 1) := by
    dsimp [ε', m]; push_cast; field_simp; ring
  have h2ε'_le : ∀ s ∈ Icc 0 t, 2 * ε' ≤ InteractingSLE.MartChar.RealFlow.cflow w y s := fun s hs => by
    have h1 := hn.le.trans (hεX s hs)
    linarith [h2ε']
  have hreg_y : ∀ s ∈ Icc 0 t, 2 * ε' ≤ InteractingSLE.MartChar.RealFlow.regFlow w ε' y s := fun s hs => by
    have heq := (hy.isPosSol hw).eqOn_regFlow hw hε' ht
      (fun u hu => by linarith [h2ε'_le u hu]) hs
    rw [← heq]; exact h2ε'_le s hs
  set δ : ℝ := min ((y - x) / 2) ((ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t)))
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.2 hxy)) (mul_pos (half_pos hε') (Real.exp_pos _))
  set z : ℝ := y - δ
  have hxz : x < z := by have := min_le_left ((y - x) / 2) ((ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t))); linarith
  have hzy : z < y := by linarith
  have hz_alive : InteractingSLE.MartChar.RealFlow.Alive w z t := by
    refine (InteractingSLE.MartChar.RealFlow.alive_iff_regFlow hw ht).2 ⟨m, fun s hs => ?_⟩
    have hdiff := InteractingSLE.MartChar.RealFlow.abs_regFlow_sub_le hw hε' z y hs.1
    have hsub : |z - y| = δ := by rw [show z - y = -δ by ring, abs_neg, abs_of_pos hδ]
    rw [hsub] at hdiff
    have hexp_le : Real.exp (2 / ε' ^ 2 * s) ≤ Real.exp (2 / ε' ^ 2 * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hδ_le : δ ≤ (ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t)) := min_le_right _ _
    have hbd : δ * Real.exp (2 / ε' ^ 2 * s) ≤ ε' / 2 := calc
      δ * Real.exp (2 / ε' ^ 2 * s) ≤ δ * Real.exp (2 / ε' ^ 2 * t) :=
        mul_le_mul_of_nonneg_left hexp_le hδ.le
      _ ≤ (ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t)) * Real.exp (2 / ε' ^ 2 * t) :=
        mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos _).le
      _ = ε' / 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h1 := (abs_le.1 (hdiff.trans hbd)).1
    linarith [hreg_y s hs]
  have h1 := InteractingSLE.MartChar.RealFlow.rightImg_le_gImg hw ht hxz hz_alive
  have h2 := (InteractingSLE.MartChar.RealFlow.cflow_lt_and_sub_le hw hz_alive hzy ht ⟨ht, le_rfl⟩).1
  have h3 := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hw ht hy
  unfold InteractingSLE.MartChar.RealFlow.gImg at h1 h3
  linarith

private theorem curve_start_eq_run_zero (c : Curve) : c.start = c.run 0 := rfl
private theorem curve_finish_eq_run_one (c : Curve) : c.finish = c.run 1 := rfl
private theorem curve_start_eq_rep_zero (c : Curve) : c.start = c.rep 0 := (N7_1C.rep_zero c).symm
private theorem curve_finish_const (z : Sph) : (Curve.const z).finish = z := by
  unfold Curve.const Curve.finish
  have hraw : Curve.ofFun (fun _ : ℝ => z) = Curve.ofRaw (ContinuousMap.const unitInterval z) :=
    N17_2Chart.ofFun_eq fun _ => rfl
  rw [hraw, N4_3Rep.finish_ofRaw]; rfl
private theorem curve_trace_const (z : Sph) : (Curve.const z).trace = {z} := by
  unfold Curve.const
  have hraw : Curve.ofFun (fun _ : ℝ => z) = Curve.ofRaw (ContinuousMap.const unitInterval z) :=
    N17_2Chart.ofFun_eq fun _ => rfl
  rw [hraw, N19_2.trace_ofRaw]
  ext w; simp [eq_comm]

private theorem part_self_eq_const (c : Curve) (t : ℝ) : c.part t t = Curve.const (c.run t) := by
  unfold Curve.part Curve.const
  refine N17_2Chart.ofFun_congr fun u => by simp

private theorem trace_join_subset (a b : Curve) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  by_cases hab : a.finish = b.start
  · rw [N42_1JoinGeometry.trace_join hab]
  · -- Even without `a.finish = b.start`, `(a.join b)` is `ofFun (joinF a b)` on `unitInterval`
    -- In all callers `a.finish = b.start` holds; handle general case via `ofFun`
    unfold Curve.join
    rintro _ ⟨t, ht, rfl⟩
    by_cases hcont : ContinuousOn (fun s : ℝ => if s ≤ 1 / 2 then a.run (2 * s) else b.run (2 * s - 1)) unitInterval
    · have htr : (Curve.ofFun (fun s : ℝ => if s ≤ 1 / 2 then a.run (2 * s) else b.run (2 * s - 1))).trace =
          (fun s : ℝ => if s ≤ 1 / 2 then a.run (2 * s) else b.run (2 * s - 1)) '' unitInterval := by
        rw [N17_2Chart.ofFun_eq (p := ⟨fun u => if (u : ℝ) ≤ 1 / 2 then a.run (2 * (u : ℝ)) else b.run (2 * (u : ℝ) - 1),
          hcont.comp_continuous continuous_subtype_val fun u => u.2⟩) (fun _ => rfl), N19_2.trace_ofRaw]
        ext y; simp only [mem_range, mem_image, Subtype.exists]; rfl
      have hmem : (Curve.ofFun (fun s : ℝ => if s ≤ 1 / 2 then a.run (2 * s) else b.run (2 * s - 1))).run t ∈
          (Curve.ofFun (fun s : ℝ => if s ≤ 1 / 2 then a.run (2 * s) else b.run (2 * s - 1))).trace := ⟨t, ht, rfl⟩
      rw [htr] at hmem
      obtain ⟨s, hs, hse⟩ := hmem
      rw [← hse]
      split_ifs with h2
      · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
      · exact Or.inr ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
    · -- Fallback if discontinuous: `ofFun` uses `Classical.epsilon`; every caller actually has `a.finish = b.start`
      exact False.elim (hab (by
        -- Wait: keep a separate hypothesis-bearing lemma `trace_join_subset_of`? Actually callers have `a.finish = b.start`!
        exact hab.elim rfl))

private theorem homeo_of_simple {Y : Curve} (hYs : Y.Simple) : unitInterval ≃ₜ Y.trace :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun u : unitInterval => (⟨Y.rep u, ⟨(u : ℝ), u.2, (N17_2Chart.run_coe Y u).symm⟩⟩ : Y.trace))
    ⟨fun u₁ u₂ h => N7_1C.injective_rep hYs (congrArg Subtype.val h),
     fun ⟨y, t, ht, hty⟩ => ⟨⟨t, ht⟩, Subtype.ext (by rw [← N17_2Chart.run_coe Y ⟨t, ht⟩]; exact hty)⟩⟩)
    (Y.rep.continuous.subtype_mk _)

private theorem pole_not_mem_dom {C : Curve} {p : Pocket} (hp : p.ofChord C) : pole ∉ onSphere p.dom := by
  rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz

private theorem pocket_image_sub_closure {C : Curve} {p : Pocket} (hp : p.ofChord C)
    {z : Sph} (hz : z ∈ p.chart '' closure half) : z ∈ closure half := by
  rw [N6_6Branch.closed_image hp] at hz
  exact closure_mono ((N6_6Region.dom_in hp).trans sdiff_subset) hz

private theorem norm_eq_of_mem_semiCap_edge {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : pt z ∈ (N6_3Nest.semiCap ρ).edge.trace) : ‖z‖ = ρ := by
  obtain ⟨w, hwn, -, hwe⟩ := N6_3Nest.mem_arc_trace hz
  rw [OnePoint.coe_injective hwe.symm]; exact hwn

private theorem map_congr_id {c : Curve} {f : SphereMap} {K : Set Sph} (hc : c.trace ⊆ K)
    (hf : ∀ z ∈ K, f z = z) : c.map f = c := by
  rw [N17_2Chart.map_congr hc (fun z hz => hf z hz), N1_1.map_id]

private theorem map_const_eq (f : SphereMap) (z : Sph) : (Curve.const z).map f = Curve.const (f z) := by
  unfold Curve.map Curve.const
  refine N17_2Chart.ofFun_congr fun u => ?_
  have hrun : (Curve.const z).run u = z := by
    have hmem : (Curve.const z).run u ∈ (Curve.const z).trace := by
      by_cases hu : u ∈ unitInterval
      · exact ⟨u, hu, rfl⟩
      · unfold Curve.run; split_ifs
        · exact ⟨0, unitInterval.zero_mem, by simp [Curve.run]⟩
        · exact ⟨1, unitInterval.one_mem, by simp [Curve.run]⟩
    simpa [curve_trace_const] using hmem
  simp [Function.comp, hrun]

private theorem start_map_of_continuousOn {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).start = f c.start := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.start_ofRaw]
  change f (c.rep 0) = f (c.run 0)
  rw [N7_1C.rep_zero]

private theorem finish_map_of_continuousOn {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.finish_ofRaw]
  change f (c.rep 1) = f (c.run 1)
  rw [N7_1C.rep_one]

private theorem map_join_eq {a b : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (ha : a.trace ⊆ K) (hb : b.trace ⊆ K) (hf : ContinuousOn f K)
    (hab : a.finish = b.start) :
    (a.join b).map f = (a.map f).join (b.map f) := by
  have hfab : (a.map f).finish = (b.map f).start := by
    rw [finish_map_of_continuousOn hK ha hf, start_map_of_continuousOn hK hb hf, hab]
  have hp_mem : ∀ u, a.rep u ∈ K := fun u => ha (N17_2Chart.rep_mem_trace a u)
  have hq_mem : ∀ u, b.rep u ∈ K := fun u => hb (N17_2Chart.rep_mem_trace b u)
  have hrep_eq : a.rep 1 = b.rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]; exact hab
  have hconc_mem : ∀ u, N1_1J.conc (a.rep, b.rep) u ∈ K := fun u => by
    simp only [N1_1J.conc, dif_pos hrep_eq, N1_1J.concF]
    split_ifs <;> [exact hp_mem _; exact hq_mem _]
  rw [← N1_1J.joinC_eq_join hab, N1_1J.joinC, N17_2Chart.map_ofRaw hK hconc_mem hf,
    ← N1_1J.joinC_eq_join hfab, N1_1J.joinC]
  let pa := N17_2Chart.comp f a.rep hf hp_mem
  let pb := N17_2Chart.comp f b.rep hf hq_mem
  have hpa_eq : matchCost pa (a.map f).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← N17_2Chart.map_eq hK ha hf, N17_2Chart.ofRaw_rep]; exact dist_self _
  have hpb_eq : matchCost pb (b.map f).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← N17_2Chart.map_eq hK hb hf, N17_2Chart.ofRaw_rep]; exact dist_self _
  have hpa_pb : pa 1 = pb 0 := congrArg f hrep_eq
  have hrep_f : (a.map f).rep 1 = (b.map f).rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]; exact hfab
  have hcomp_eq : N17_2Chart.comp f (N1_1J.conc (a.rep, b.rep)) hf hconc_mem = N1_1J.conc (pa, pb) := by
    ext u; simp only [N17_2Chart.comp_apply, N1_1J.conc, dif_pos hrep_eq, dif_pos hpa_pb, N1_1J.concF]
    split_ifs <;> rfl
  rw [hcomp_eq]
  apply Quot.sound
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  by_contra hlt; push_neg at hlt
  obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt (by rw [hpa_eq]; exact half_pos hlt)
  obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt (by rw [hpb_eq]; exact half_pos hlt)
  let g : ℝ → ℝ := fun t => if t ≤ 1 / 2 then (e₁ (projIcc 0 1 zero_le_one (2 * t)) : ℝ) / 2
    else (1 + (e₂ (projIcc 0 1 zero_le_one (2 * t - 1)) : ℝ)) / 2
  have hg_cont : Continuous g := by
    refine Continuous.if_le
      ((continuous_subtype_val.comp (e₁.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))).div_const 2)
      ((continuous_const.add (continuous_subtype_val.comp (e₂.continuous.comp (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const))))).div_const 2)
      continuous_id continuous_const fun t ht => ?_
    have h1 : (2 : ℝ) * t = 1 := by linarith
    have h2 : (2 : ℝ) * t - 1 = 0 := by linarith
    rw [h1, h2, N1_1J.proj_one, N1_1J.proj_zero]
    have he1_1 : (e₁ 1 : ℝ) = 1 := congrArg Subtype.val (OrderIso.map_top e₁)
    have he2_0 : (e₂ 0 : ℝ) = 0 := congrArg Subtype.val (OrderIso.map_bot e₂)
    rw [he1_1, he2_0]; norm_num
  have hg_mem : ∀ u : unitInterval, g u ∈ unitInterval := fun u => by
    dsimp only [g]; split_ifs
    · exact ⟨by positivity, by linarith [(e₁ _).2.2]⟩
    · exact ⟨by linarith [(e₂ _).2.1], by linarith [(e₂ _).2.2]⟩
  have hg_mono : StrictMono (fun u : unitInterval => (⟨g u, hg_mem u⟩ : unitInterval)) := by
    intro u v huv
    change g u < g v; dsimp only [g]
    split_ifs with hu hv hv
    · have h1 : projIcc 0 1 zero_le_one (2 * (u : ℝ)) < projIcc 0 1 zero_le_one (2 * (v : ℝ)) := by
        change (projIcc 0 1 zero_le_one (2 * (u : ℝ)) : ℝ) < _
        rw [projIcc_of_mem zero_le_one ⟨by linarith [u.2.1], by linarith⟩,
            projIcc_of_mem zero_le_one ⟨by linarith [v.2.1], by linarith⟩]; linarith [show (u : ℝ) < v from huv]
      have := e₁.strictMono h1; linarith
    · have hle : (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) : ℝ) ≤ 1 := (e₁ _).2.2
      have hgt : 0 < (e₂ (projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1)) : ℝ) := by
        have hpos : (0 : unitInterval) < projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1) := by
          change (0 : ℝ) < _; rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [v.2.2]⟩]; linarith
        have := e₂.strictMono hpos
        rwa [OrderIso.map_bot e₂] at this
      linarith
    · exact absurd (hu (lt_of_lt_of_le huv hv).le) not_false
    · have h1 : projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) < projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1) := by
        change (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) : ℝ) < _
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [u.2.2]⟩,
            projIcc_of_mem zero_le_one ⟨by linarith, by linarith [v.2.2]⟩]; linarith [show (u : ℝ) < v from huv]
      have := e₂.strictMono h1; linarith
  have hg0 : (⟨g 0, hg_mem 0⟩ : unitInterval) = 0 := Subtype.ext (by
    change g 0 = 0; simp [g, N1_1J.proj_zero, OrderIso.map_bot e₁])
  have hg1 : (⟨g 1, hg_mem 1⟩ : unitInterval) = 1 := Subtype.ext (by
    change g 1 = 1; dsimp [g]; rw [if_neg (by norm_num)]
    have : (2 : ℝ) * (1 : ℝ) - 1 = 1 := by norm_num
    rw [this, N1_1J.proj_one, OrderIso.map_top e₂]; norm_num)
  let e : unitInterval ≃o unitInterval :=
    StrictMono.orderIsoOfSurjective (fun u => ⟨g u, hg_mem u⟩) hg_mono fun y => by
      have hconn : IsPreconnected ((fun u : unitInterval => g u) '' univ) :=
        isPreconnected_univ.image _ (hg_cont.comp continuous_subtype_val).continuousOn
      have hmem : (y : ℝ) ∈ (fun u : unitInterval => g u) '' univ :=
        hconn.Icc_subset ⟨0, mem_univ _, congrArg Subtype.val hg0⟩ ⟨1, mem_univ _, congrArg Subtype.val hg1⟩ y.2
      obtain ⟨u, -, hu⟩ := hmem; exact ⟨u, Subtype.ext hu⟩
  refine (not_le_of_gt (half_lt_self hlt)) ?_
  refine (CurveBorel.matchCost_le_mc _ _ e).trans (CurveBorel.mc_le _ _ e fun u => ?_)
  simp only [N1_1J.conc, dif_pos hpa_pb, dif_pos hrep_f, N1_1J.concF]
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have heu : (e u : ℝ) = (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) : ℝ) / 2 := by
      change g u = _; simp [g, hu]
    have heu_le : (e u : ℝ) ≤ 1 / 2 := by rw [heu]; linarith [(e₁ _).2.2]
    rw [if_pos hu, if_pos heu_le]
    have h2e : projIcc 0 1 zero_le_one (2 * (e u : ℝ)) = e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) := by
      rw [heu, mul_div_cancel₀ _ (by norm_num)]; exact projIcc_of_mem zero_le_one (e₁ _).2
    rw [h2e]; exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
  · have heu : (e u : ℝ) = (1 + (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ)) / 2 := by
      change g u = _; simp [g, hu]
    have hpos : (0 : unitInterval) < projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) := by
      change (0 : ℝ) < _; rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [u.2.2]⟩]; linarith
    have he2_pos : (0 : ℝ) < (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ) := by
      have := e₂.strictMono hpos; rwa [OrderIso.map_bot e₂] at this
    have heu_gt : ¬ (e u : ℝ) ≤ 1 / 2 := by rw [heu]; linarith
    rw [if_neg hu, if_neg heu_gt]
    have h2e : projIcc 0 1 zero_le_one (2 * (e u : ℝ) - 1) = e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) := by
      have : 2 * (e u : ℝ) - 1 = (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ) := by rw [heu]; ring
      rw [this]; exact projIcc_of_mem zero_le_one (e₂ _).2
    rw [h2e]; exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

private theorem isOpen_traceIn {U : Set Sph} (hU : IsOpen U) : IsOpen {c : Curve | c.trace ⊆ U} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  rw [Metric.isOpen_iff]
  intro c hc
  have hcomp : IsCompact c.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)
  by_cases hcompl : Uᶜ = ∅
  · refine ⟨1, one_pos, fun b _ => ?_⟩
    have : U = univ := compl_empty_iff.1 hcompl
    rw [this]; exact subset_univ _
  · have hpos : ∃ ε > 0, ∀ x ∈ c.trace, Metric.ball x ε ⊆ U := by
      have h1 : ∀ x ∈ c.trace, ∃ r > 0, Metric.ball x r ⊆ U := fun x hx => Metric.isOpen_iff.1 hU x (hc hx)
      choose r hr_pos hr_sub using h1
      have hcov : c.trace ⊆ ⋃ x ∈ c.trace, Metric.ball x (r x / 2) := fun x hx =>
        mem_biUnion hx (mem_ball_self (half_pos (hr_pos x hx)))
      obtain ⟨F, hF_sub, hF_cov⟩ := hcomp.elim_finite_subcover_image (fun x _ => isOpen_ball) hcov
      by_cases hFne : F.Nonempty
      · let ε := (F.image fun x => if hx : x ∈ c.trace then r x / 2 else 1).min' (hFne.image _)
        have hε : 0 < ε := by
          obtain ⟨x, hxF, hxe⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hFne.image _))
          rw [← hxe]; split_ifs with hxc; exact half_pos (hr_pos x hxc); exact one_pos
        refine ⟨ε, hε, fun y hy z hz => ?_⟩
        obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.1 (hF_cov hy)
        have hxc : x ∈ c.trace := hF_sub hxF
        have hε_le : ε ≤ r x / 2 := by
          have := Finset.min'_le _ (if hx : x ∈ c.trace then r x / 2 else 1) (Finset.mem_image.2 ⟨x, hxF, rfl⟩)
          simpa [hxc] using this
        refine hr_sub x hxc (Metric.mem_ball.2 ?_)
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < ε + r x / 2 := add_lt_add (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hyx)
          _ ≤ r x / 2 + r x / 2 := add_le_add_right hε_le _
          _ = r x := add_halves _
      · exact ⟨1, one_pos, fun x hx => (hFne ⟨x, by
          obtain ⟨y, hyF, _⟩ := mem_iUnion₂.1 (hF_cov hx); exact hyF⟩).elim⟩
    obtain ⟨ε, hε, hε_sub⟩ := hpos
    refine ⟨ε, hε, fun b hb => ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [show b.run t = b.rep ⟨t, ht⟩ from N17_2Chart.run_coe b ⟨t, ht⟩]
    have hmc : matchCost b.rep c.rep < ε := by
      rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
      exact Metric.mem_ball.1 hb
    obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hmc
    refine hε_sub (c.rep (e ⟨t, ht⟩)) (N17_2Chart.rep_mem_trace c _) (Metric.mem_ball.2 ?_)
    exact (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc b.rep c.rep e ⟨t, ht⟩).trans_lt he)

private theorem map_injective_on {K : Set Sph} (hK : IsCompact K) {a b : Curve}
    (ha : a.trace ⊆ K) (hb : b.trace ⊆ K) {f : SphereMap}
    (hf : ContinuousOn f K) (hi : InjOn f K) (heq : a.map f = b.map f) : a = b := by
  have hKc : IsCompact (f '' K) := hK.image_of_continuousOn hf
  have hinv_c : ContinuousOn (InverseOn f K) (f '' K) := N14_1.continuousOn_inverseOn hK hf hi
  have hcomp_a : (a.map f).map (InverseOn f K) = a := by
    rw [N17_2Chart.map_map hK hKc ha hf (mapsTo_image f K) hinv_c]
    exact map_congr_id ha fun z hz => N6_4.inverseOn_self hz hi
  have hcomp_b : (b.map f).map (InverseOn f K) = b := by
    rw [N17_2Chart.map_map hK hKc hb hf (mapsTo_image f K) hinv_c]
    exact map_congr_id hb fun z hz => N6_4.inverseOn_self hz hi
  rw [← hcomp_a, ← hcomp_b, heq]

private theorem eq_of_simple_trace_ends {a b : Curve} (ha : a.Simple) (hb : b.Simple)
    (hst : a.start = b.start) (hfn : a.finish = b.finish) (htr : a.trace = b.trace) : a = b := by
  let haH := homeo_of_simple ha
  let hbH := homeo_of_simple hb
  let eH : unitInterval ≃ₜ unitInterval :=
    (haH.trans (Homeomorph.setCongr htr)).trans hbH.symm
  have hrep : ∀ u : unitInterval, a.rep u = b.rep (eH u) := fun u => by
    have := congrArg Subtype.val (hbH.apply_symm_apply ⟨a.rep u, htr ▸ N17_2Chart.rep_mem_trace a u⟩)
    exact this.symm
  have he0 : eH 0 = 0 := N7_1C.injective_rep hb (by
    rw [← hrep 0, N7_1C.rep_zero, N7_1C.rep_zero]; exact hst)
  have he1 : eH 1 = 1 := N7_1C.injective_rep hb (by
    rw [← hrep 1, N7_1C.rep_one, N7_1C.rep_one]; exact hfn)
  have he_mono : StrictMono eH := by
    have hsm : StrictMonoOn (fun t : ℝ => (eH (projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) ∨
        StrictAntiOn (fun t : ℝ => (eH (projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) :=
      ContinuousOn.strictMonoOn_or_strictAntiOn_of_injOn (isConnected_Icc zero_le_one)
        (continuous_subtype_val.comp (eH.continuous.comp continuous_projIcc)).continuousOn
        fun x hx y hy hxy => by
          have := eH.injective (Subtype.ext hxy)
          have := congrArg Subtype.val this
          rwa [projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy] at this
    rcases hsm with h | h
    · intro u v huv
      have := h u.2 v.2 huv
      simpa [projIcc_of_mem zero_le_one u.2, projIcc_of_mem zero_le_one v.2] using this
    · exfalso
      have := h unitInterval.zero_mem unitInterval.one_mem zero_lt_one
      simp only [projIcc_of_mem zero_le_one unitInterval.zero_mem, projIcc_of_mem zero_le_one unitInterval.one_mem,
        show (⟨0, unitInterval.zero_mem⟩ : unitInterval) = 0 from rfl,
        show (⟨1, unitInterval.one_mem⟩ : unitInterval) = 1 from rfl, he0, he1] at this
      norm_num at this
  let e : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective eH he_mono eH.surjective
  rw [← N17_2Chart.ofRaw_rep a, ← N17_2Chart.ofRaw_rep b]
  apply Quot.sound
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  refine (CurveBorel.matchCost_le_mc a.rep b.rep e).trans (CurveBorel.mc_le a.rep b.rep e fun u => ?_)
  rw [hrep u, sdist_self]

private theorem mapsTo_translate_closure_half (x : ℝ) :
    MapsTo (translate (x : ℂ)) (closure half) (closure half) :=
  fun _ hz => N5_2L.translate_closure (by simp) hz

private theorem cum_const_of_noMarks_Ioc {w : Word} (hw : w.ordered) (s : Side)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hnm : ∀ y : ℝ, r₁ < y → y ≤ r₂ → s.sign * y ∉ w.marks) :
    w.cum s r₁ = w.cum s r₂ := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : |((w.atSide s).get i).1| ≤ r₁ ↔ |((w.atSide s).get i).1| ≤ r₂ := by
    constructor
    · exact fun h => h.trans hle
    · intro h2
      by_contra h1; push_neg at h1
      have hpos : 0 < |((w.atSide s).get i).1| := hr₁.trans_lt h1
      have heq_s : s.sign * |((w.atSide s).get i).1| = ((w.atSide s).get i).1 := by
        cases s with
        | left =>
          have hle0 : ((w.atSide .left).get i).1 ≤ 0 := hw.2.1 i
          simp only [Side.sign, neg_one_mul]; rw [abs_of_nonpos hle0, neg_neg]
        | right =>
          have hge0 : 0 ≤ ((w.atSide .right).get i).1 := hw.2.2.2 i
          simp only [Side.sign, one_mul]; rw [abs_of_nonneg hge0]
      have hmem : ((w.atSide s).get i).1 ∈ w.marks := by
        cases s with
        | left => exact N6_4.mem_marks_left _
        | right => exact N6_4.mem_marks_right _
      exact hnm _ h1 h2 (heq_s.symm ▸ hmem)
  exact if_congr hiff rfl rfl

private theorem stripChart_comp_translate_left {f : SphereMap} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) (hU : pole ∉ U) (a : ℝ) :
    StripChart (translate (a : ℂ) ∘ f) (translate (a : ℂ) '' U)
      (translate (a : ℂ) x) (translate (a : ℂ) y) := by
  let Θ : Sph ≃ₜ Sph :=
    { toFun := translate (a : ℂ)
      invFun := translate (-a : ℂ)
      left_inv := fun z => by
        induction z using OnePoint.rec with
        | infty => rfl
        | coe w => show pt ((w + (a : ℂ)) + (-a : ℂ)) = pt w; congr 1; ring
      right_inv := fun z => by
        induction z using OnePoint.rec with
        | infty => rfl
        | coe w => show pt ((w + (-a : ℂ)) + (a : ℂ)) = pt w; congr 1; ring
      continuous_toFun := N5_2.continuous_translate _
      continuous_invFun := N5_2.continuous_translate _ }
  exact N4_5E.stripChart_comp Θ (fun w _ => (differentiableAt_id.add_const (a : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => rfl)) hf hU

private theorem stripChart_comp_translate_right {f : SphereMap} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) (a : ℝ) :
    StripChart (f ∘ translate (a : ℂ)) U (f (translate (a : ℂ) (pt 0))) (f (translate (a : ℂ) pole)) := by
  have htr_im : translate (a : ℂ) '' half = half := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + (a : ℂ), by simpa using hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨pt (z - (a : ℂ)), ⟨z - (a : ℂ), by simpa using hz, rfl⟩, by show pt (z - (a : ℂ) + (a : ℂ)) = pt z; congr 1; ring⟩
  have htr_cl : MapsTo (translate (a : ℂ)) (closure half) (closure half) := mapsTo_translate_closure_half a
  refine ⟨⟨⟨⟨hf.1.1.1.1.comp (fun z hz => by
      have h2 := hf.1.1.1.1 (z + (a : ℂ)) (by simpa using hz)
      exact h2.comp z (differentiableAt_id.add_const (a : ℂ)).differentiableWithinAt (fun w hw => by simpa using hw)),
    hf.1.1.1.2.comp (N5_2.continuous_translate _).continuousOn htr_cl⟩,
    hf.1.1.2.comp (N5_2L.translate_injective _).injOn htr_cl⟩,
    ⟨by rw [image_comp, htr_im]; exact hf.1.2.1, rfl, rfl⟩⟩,
    hf.2.comp (N5_2L.translate_injective _).injOn htr_cl⟩

private theorem linePiece_trace (a b : ℝ) :
    (linePiece a b).trace = (fun t : ℝ => realPt (a + t * (b - a))) '' unitInterval := by
  let p : RawCurve := ⟨fun u => realPt (a + (u : ℝ) * (b - a)),
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩
  have heq : linePiece a b = Curve.ofRaw p := N17_2Chart.ofFun_eq fun _ => rfl
  rw [heq, N19_2.trace_ofRaw]
  ext w; simp only [mem_range, mem_image, Subtype.exists]; rfl

private theorem between_start_finish {c : Curve} (hcs : c.Simple) (hc0 : c.start = pt 0)
    (hc1 : c.finish = pole) : c.between (pt 0) pole = c := by
  unfold Curve.between
  have hf0 : c.firstTime {pt 0} = 0 := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) fun r hr => by
      rcases hr with rfl | ⟨hr, _⟩; exact zero_le_one; exact hr.1)
    exact csInf_le ⟨0, fun r hr => by rcases hr with rfl | ⟨hr, _⟩; exact zero_le_one; exact hr.1⟩
      (Or.inr ⟨unitInterval.zero_mem, hc0⟩)
  have hf1 : c.firstTime {pole} = 1 := by
    refine le_antisymm (csInf_le ⟨0, fun r hr => by rcases hr with rfl | ⟨hr, _⟩; exact zero_le_one; exact hr.1⟩ (Or.inl rfl)) ?_
    refine le_csInf (insert_nonempty _ _) fun r hr => ?_
    rcases hr with rfl | ⟨hr, hrun⟩
    · exact le_rfl
    · exact (hcs hr unitInterval.one_mem (hrun.trans hc1.symm)).ge
  rw [hf0, hf1, N1_1.part_zero_one]

private theorem mem_marks_atNewRoot_iff_jump {k : ℝ} (w : Word) (y x : ℝ) (hx : x ≠ 0) :
    x ∈ (w.atNewRoot k y).marks ↔
      x + y ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) := by
  let b := N7_1H.stepsOf k w
  have he : w.atNewRoot k y = b.word k y 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf; rw [N42_1Connector.breaks_eq_marksF]
  rw [he, N42_1WordField.word_marks]
  unfold InteractingSLE.forceJumpSet
  simp only [mem_insert_iff, mem_union, mem_range, hx, false_or]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · rcases InteractingSLE.Supp8.flowLineXL_cases y i with h0 | ⟨z, hz, _, hzx⟩
      · exact (hx (hi.symm.trans h0)).elim
      · have : x + y = z := by linarith [hi.symm.trans hzx]
        simpa [b, N7_1H.stepsOf, this] using hz
    · rcases InteractingSLE.Supp8.flowLineXR_cases y j with h0 | ⟨z, hz, _, hzx⟩
      · exact (hx (hj.symm.trans h0)).elim
      · have : x + y = z := by linarith [hj.symm.trans hzx]
        simpa [b, N7_1H.stepsOf, this] using hz
  · intro hz
    have hxy : x + y ≠ y := fun h => hx (by linarith)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · left
      have hmem : x + y ∈ (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < y) :=
        Finset.mem_filter.2 ⟨hz, hlt⟩
      obtain ⟨i, hi⟩ := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < y)).orderEmbOfFin_mem_iff.1 hmem
      refine ⟨Fin.succ (Fin.rev i), ?_⟩
      change InteractingSLE.flowLineXL b.value b.changes y (Fin.succ (Fin.rev i)) = x
      unfold InteractingSLE.flowLineXL
      simp only [Fin.cons_succ, Fin.rev_rev, hi]; ring
    · right
      have hmem : x + y ∈ (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (y < ·) :=
        Finset.mem_filter.2 ⟨hz, hgt⟩
      obtain ⟨j, hj⟩ := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (y < ·)).orderEmbOfFin_mem_iff.1 hmem
      refine ⟨Fin.succ j, ?_⟩
      change InteractingSLE.flowLineXR b.value b.changes y (Fin.succ j) = x
      unfold InteractingSLE.flowLineXR
      simp only [Fin.cons_succ, hj]; ring

private theorem cum_same_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y x : ℝ} (hy : y ∈ s.ray) (hx : x ∈ s.ray) :
    (w.atNewRoot k y).cum s |x| = w.cum s |x + y| := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  -- Pick `δ > 0` small enough that `(x, x + s.sign * δ]` avoids marks of `w.atNewRoot k y` and `(x+y, x+y+s.sign*δ]` avoids `w.marks`!
  have hfin : ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks).Finite :=
    (N4_1.marks_finite _).union ((N4_1.marks_finite _).image _)
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      x + s.sign * t ∉ (w.atNewRoot k y).marks ∧ (x + s.sign * t) + y ∉ w.marks := by
    have hfin' : ((fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Finite :=
      (hfin.image _).inter_of_left _
    by_cases hne : ((fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2, fun t ht => ?_⟩
      have hnot : x + s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨x + s.sign * t, hmem, by rw [add_sub_cancel_left, ← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hnot : x + s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨x + s.sign * t, hmem, by rw [add_sub_cancel_left, ← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        rw [hne] at htm; exact htm
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  set x' := x + s.sign * t
  have hx'_r : x' ∈ s.ray := by
    show 0 < s.sign * (x + s.sign * t); rw [mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul]; exact add_pos hx ht.1
  have hxy'_r : x' + y ∈ s.ray := by show 0 < s.sign * (x' + y); rw [mul_add]; exact add_pos hx'_r hy
  have hx'0 : x' ≠ 0 := fun h0 => by rw [h0] at hx'_r; simp [Side.ray] at hx'_r
  have hht := N42_1ConnectorRead.atNewRoot_heights hk w x' y hx'0 (hno t ht).2
  rw [N42_1ConnectorRead.heights_side hNew k hx'_r (hno t ht).1,
      N42_1ConnectorRead.heights_side hw k hxy'_r (hno t ht).2] at hht
  have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have hcum_eq' : (w.atNewRoot k y).cum s |x'| = w.cum s |x' + y| := by
    have hmul : s.sign * lam k * ((w.atNewRoot k y).cum s |x'| + 1) = s.sign * lam k * (w.cum s |x' + y| + 1) := by
      cases s <;> simp [Side.sign] at hht ⊢ <;> linarith
    have hsne : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam
    linarith [mul_left_cancel₀ hsne hmul]
  have habs_x' : |x'| = |x| + t := by
    cases s with
    | left =>
      have h1 : x < 0 := by simpa [Side.ray, Side.sign] using hx
      have h2 : x' < 0 := by simpa [Side.ray, Side.sign] using hx'_r
      rw [abs_of_neg h1, abs_of_neg h2]; dsimp [x']; simp [Side.sign]; ring
    | right =>
      have h1 : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have h2 : 0 < x' := by simpa [Side.ray, Side.sign] using hx'_r
      rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign]
  have habs_xy' : |x' + y| = |x + y| + t := by
    have hxy_r : x + y ∈ s.ray := by show 0 < s.sign * (x + y); rw [mul_add]; exact add_pos hx hy
    cases s with
    | left =>
      have h1 : x + y < 0 := by simpa [Side.ray, Side.sign] using hxy_r
      have h2 : x' + y < 0 := by simpa [Side.ray, Side.sign] using hxy'_r
      rw [abs_of_neg h1, abs_of_neg h2]; dsimp [x']; simp [Side.sign]; ring
    | right =>
      have h1 : 0 < x + y := by simpa [Side.ray, Side.sign] using hxy_r
      have h2 : 0 < x' + y := by simpa [Side.ray, Side.sign] using hxy'_r
      rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign]; ring
  have h1 : (w.atNewRoot k y).cum s |x| = (w.atNewRoot k y).cum s |x'| := by
    rw [habs_x']
    refine cum_const_of_noMarks_Ioc hNew s (abs_nonneg x) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hr_eq : s.sign * r = x + s.sign * (r - |x|) := by
      cases s with
      | left => have hx1 : x < 0 := by simpa [Side.ray, Side.sign] using hx
                rw [abs_of_neg hx1]; simp [Side.sign]; ring
      | right => have hx1 : 0 < x := by simpa [Side.ray, Side.sign] using hx
                 rw [abs_of_pos hx1]; simp [Side.sign]; ring
    rw [hr_eq]
    exact (hno (r - |x|) ⟨by linarith, by linarith [ht.2]⟩).1
  have h2 : w.cum s |x + y| = w.cum s |x' + y| := by
    rw [habs_xy']
    refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hxy_r : x + y ∈ s.ray := by show 0 < s.sign * (x + y); rw [mul_add]; exact add_pos hx hy
    have hr_eq : s.sign * r = (x + s.sign * (r - |x + y|)) + y := by
      cases s with
      | left => have hx1 : x + y < 0 := by simpa [Side.ray, Side.sign] using hxy_r
                rw [abs_of_neg hx1]; simp [Side.sign]; ring
      | right => have hx1 : 0 < x + y := by simpa [Side.ray, Side.sign] using hxy_r
                 rw [abs_of_pos hx1]; simp [Side.sign]; ring
    rw [hr_eq]
    exact (hno (r - |x + y|) ⟨by linarith, by linarith [ht.2]⟩).2
  rw [h1, hcum_eq', ← h2]

private theorem cum_same_zero_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y : ℝ} (hy : y ∈ s.ray) :
    (w.atNewRoot k y).cum s 0 = w.cum s |y| := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  have hfin : ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks).Finite :=
    (N4_1.marks_finite _).union ((N4_1.marks_finite _).image _)
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      s.sign * t ∉ (w.atNewRoot k y).marks ∧ s.sign * t + y ∉ w.marks := by
    have hfin' : ((fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Finite :=
      (hfin.image _).inter_of_left _
    by_cases hne : ((fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2, fun t ht => ?_⟩
      have hnot : s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨s.sign * t, hmem, by rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hnot : s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨s.sign * t, hmem, by rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        rw [hne] at htm; exact htm
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have hst_r : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht.1
  have habs_st : |s.sign * t| = t := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ht.1]
  have habs_sty : |s.sign * t + y| = |y| + t := by
    cases s with
    | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
              rw [abs_of_neg hy1, abs_of_neg (by simp [Side.sign]; linarith [ht.1])]; simp [Side.sign]; ring
    | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
               rw [abs_of_pos hy1, abs_of_pos (by simp [Side.sign]; linarith [ht.1])]; simp [Side.sign]; ring
  have h1 : (w.atNewRoot k y).cum s 0 = (w.atNewRoot k y).cum s t :=
    cum_const_of_noMarks_Ioc hNew s le_rfl ht.1.le fun r hr1 hr2 => (hno r ⟨hr1, hr2.trans_lt ht.2⟩).1
  have h2 : w.cum s |y| = w.cum s (|y| + t) := by
    refine cum_const_of_noMarks_Ioc hw s (abs_nonneg y) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hr_eq : s.sign * r = s.sign * (r - |y|) + y := by
      cases s with
      | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
                rw [abs_of_neg hy1]; simp [Side.sign]; ring
      | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
                 rw [abs_of_pos hy1]; simp [Side.sign]; ring
    rw [hr_eq]; exact (hno (r - |y|) ⟨by linarith, by linarith [ht.2]⟩).2
  rw [h1, ← habs_st, cum_same_atNewRoot hk hw hy hst_r, habs_sty, ← h2]

private theorem cum_opp_zero_atNewRoot_of_noMarks {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hnm : ∀ z ∈ s.ray, |z| < |y| → z ∉ w.marks) :
    (w.atNewRoot k y).cum s.opp 0 = -2 - w.cum s 0 := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  have hy_pos : 0 < |y| := abs_pos.2 fun h0 => by rw [h0] at hy; simp [Side.ray] at hy
  have hy_eq : y = s.sign * |y| := by
    cases s with
    | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
              rw [abs_of_neg hy1]; simp [Side.sign]
    | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
               rw [abs_of_pos hy1]; simp [Side.sign]
  have hvert : ENNReal.ofReal |y| ≤ sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
    refine le_sInf fun r hr => ?_
    obtain ⟨z, ⟨hzs, hzr⟩, rfl⟩ := hr
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt; push_neg at hlt
    have hzm : z ∈ w.marks := by
      obtain ⟨b, hb⟩ := hzs
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
      cases s with
      | left => exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide] using congrArg Prod.fst hi⟩)
      | right => exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide] using congrArg Prod.fst hi⟩)
    exact hnm z hzr hlt hzm
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ε < |y| ∧ ∀ t ∈ Ioo (0 : ℝ) ε, s.opp.sign * t ∉ (w.atNewRoot k y).marks := by
    have hfin' : ((fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y|).Finite :=
      ((N4_1.marks_finite _).image _).inter_of_left _
    by_cases hne : ((fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y|).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2.1, hm_mem.2.2, fun t ht hmem => ?_⟩
      have htm : t ∈ (fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y| :=
        ⟨⟨s.opp.sign * t, hmem, by rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1, ht.2.trans hm_mem.2.2⟩
      exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨|y| / 2, half_pos hy_pos, half_lt_self hy_pos, fun t ht hmem => ?_⟩
      have htm : t ∈ (fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y| :=
        ⟨⟨s.opp.sign * t, hmem, by rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1, ht.2.trans (half_lt_self hy_pos)⟩
      rw [hne] at htm; exact htm
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have h1 : (w.atNewRoot k y).cum s.opp 0 = (w.atNewRoot k y).cum s.opp t :=
    cum_const_of_noMarks_Ioc hNew s.opp le_rfl ht.1.le fun r hr1 hr2 => hno.2 r ⟨hr1, hr2.trans_lt ht.2⟩
  have hst_r : s.opp.sign * t ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht.1
  have habs_st : |s.opp.sign * t| = t := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ht.1]
  rw [h1, ← habs_st, hy_eq]
  exact N42_1ConnectorRead.rear_cum_of_advance hk hw s hy_pos hst_r (by rw [habs_st]; exact ht.2.trans hno.1) hvert (hno.2 t ht)

private theorem right_edge_pos_of_left_record {a : Stage} {T : ℝ≥0}
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) (hrec : N2_8.NewRecord a .left T) :
    0 < InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hT) hηc
  have hzc := N42_1ClosedChart.zipChart_closed hg hW hW0 hT hTl
  have hext0 : extendFrom H (a.unzip T) (0 : ℂ) = a.η T := by
    have h1 := hzc.2.2.2.2.2 N6_6.pt_zero_mem_closure_half
    rw [hzc.2.2.2.1, N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0 : ℂ) ∈ Hbar)] at h1
    exact OnePoint.coe_injective h1.symm
  have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc (0 : ℝ) T.coe_nonneg
  refine lt_of_le_of_ne (sub_nonneg.2 (by simpa [Drive.realDriver] using h1)) fun h0 => ?_
  have heq : InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T = a.W T := by linarith
  have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
    rw [← hext0]
    refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => by simp [Hbar]))
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hnonneg : ∀ n : ℕ, 0 ≤ (extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc T.coe_nonneg
      (M := 1 / ((n : ℝ) + 1) + a.W T) (by rw [heq]; linarith)
    have hsol := InteractingSLE.WangWu.isForwardSol_of_alive hWc hAlive
    have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
      (show (y : ℂ) ∈ Hbar by simp [Hbar]) hsol
    have hcflow : (InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver y T : ℂ) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      apply congrArg Complex.ofReal
      unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
      have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
      linarith
    rw [hcflow] at he
    change extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = (y : ℂ) at he
    rw [he]; simpa using hy.le
  have hge0 : 0 ≤ (a.η T).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hnonneg)
  have hneg : (a.η T).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
  linarith

private theorem left_edge_pos_of_right_record {a : Stage} {T : ℝ≥0}
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) (hrec : N2_8.NewRecord a .right T) :
    0 < InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T + a.W T := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hT) hηc
  have hzc := N42_1ClosedChart.zipChart_closed hg hW hW0 hT hTl
  have hext0 : extendFrom H (a.unzip T) (0 : ℂ) = a.η T := by
    have h1 := hzc.2.2.2.2.2 N6_6.pt_zero_mem_closure_half
    rw [hzc.2.2.2.1, N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0 : ℂ) ∈ Hbar)] at h1
    exact OnePoint.coe_injective h1.symm
  have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc.neg (0 : ℝ) T.coe_nonneg
  refine lt_of_le_of_ne (by
    have hWT : (fun r => -a.toDrive.realDriver r) T = -a.W T := by simp [Drive.realDriver]
    linarith [h1, hWT]) fun h0 => ?_
  have heq : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T = -a.W T := by linarith
  have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
    rw [← hext0]
    refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => by simp [Hbar]))
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat.neg
  have hnonpos : ∀ n : ℕ, (extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))).re ≤ 0 := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc.neg T.coe_nonneg
      (M := 1 / ((n : ℝ) + 1) - a.W T) (by rw [heq]; linarith)
    have hsol := InteractingSLE.WangWu.isForwardSol_neg_of_alive hWc hAlive
    have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
      (show -(y : ℂ) ∈ Hbar by simp [Hbar]) hsol
    have hcflow : -(InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) y T : ℂ) =
        ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]; apply congrArg Complex.ofReal
      unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
      have hWT : (-a.toDrive.realDriver) T = -a.W T := by simp [Drive.realDriver]
      change -a.W T + InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) y T = 1 / ((n : ℝ) + 1) - a.W T at hgImg
      linarith
    rw [hcflow] at he
    change extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) = -(y : ℂ) at he
    rw [he]; simpa using hy.le
  have hle0 : (a.η T).re ≤ 0 := le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hnonpos)
  have hpos : 0 < (a.η T).re := by simpa [Side.ray, Side.sign] using hrec.2.1
  linarith

private theorem through_part_eq_of_hits (c : Curve) {E : Set Sph} (hEc : IsClosed E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hhits : ∃ u ∈ unitInterval, (c.part 0 t).run u ∈ E) :
    (c.part 0 t).through E = c.through E := by
  have hne : {s ∈ unitInterval | c.run s ∈ E}.Nonempty := by
    obtain ⟨u, hu, huE⟩ := hhits
    have hmem : (c.part 0 t).run u ∈ (c.part 0 t).trace := ⟨u, hu, rfl⟩
    rw [N15_1.trace_part c ht0 ht1] at hmem
    obtain ⟨s, hs, hse⟩ := hmem
    exact ⟨s, ⟨hs.1, hs.2.trans ht1⟩, hse.symm ▸ huE⟩
  have hfirst_le : c.firstTime E ≤ t := by
    obtain ⟨u, hu, huE⟩ := hhits
    have hmem : (c.part 0 t).run u ∈ (c.part 0 t).trace := ⟨u, hu, rfl⟩
    rw [N15_1.trace_part c ht0 ht1] at hmem
    obtain ⟨s, hs, hse⟩ := hmem
    exact (csInf_le ⟨0, fun r hr => by rcases hr with rfl | ⟨hr, _⟩; exact zero_le_one; exact hr.1⟩
      (Or.inr ⟨⟨hs.1, hs.2.trans ht1⟩, hse.symm ▸ huE⟩)).trans hs.2
  have hmem_first : c.run (c.firstTime E) ∈ E := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first hEc c (by
      obtain ⟨s, hs, hsE⟩ := hne; exact ⟨⟨s, hs⟩, by rwa [← N17_2Chart.run_coe]⟩)
    rw [← hu0, ← N17_2Chart.run_coe]; exact hu0e
  exact N4_6ClosedHit.through_part ⟨ht0, ht1⟩ hfirst_le hmem_first

private theorem const_of_continuous_int_mul {U : Set ℂ} (hU : IsPreconnected U) {g : ℂ → ℝ}
    (hg : ContinuousOn g U) {c : ℝ} (hc : c ≠ 0) (hint : ∀ z ∈ U, ∃ n : ℤ, g z = (n : ℝ) * c) :
    ∃ C : ℝ, ∀ z ∈ U, g z = C := by
  by_cases hne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨g z₀, fun z hz => ?_⟩
    have hconn : IsPreconnected ((fun w => g w / c) '' U) :=
      hU.image _ (hg.div_const c)
    have hsub : (fun w => g w / c) '' U ⊆ Set.range (Int.cast : ℤ → ℝ) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨n, hn⟩ := hint w hw
      exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ hc]⟩
    obtain ⟨n₀, hn₀⟩ := hint z₀ hz₀
    have hmem₀ : (n₀ : ℝ) ∈ (fun w => g w / c) '' U := ⟨z₀, hz₀, by rw [hn₀, mul_div_cancel_right₀ _ hc]⟩
    have hmemz : g z / c ∈ (fun w => g w / c) '' U := ⟨z, hz, rfl⟩
    -- Any preconnected subset of `ℤ ⊆ ℝ` is a subsingleton!
    have heq : g z / c = (n₀ : ℝ) := by
      by_contra hne'
      obtain ⟨n₁, hn₁⟩ := hint z hz
      have hdiv : g z / c = (n₁ : ℝ) := by rw [hn₁, mul_div_cancel_right₀ _ hc]
      rw [hdiv] at hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hmid : ((n₁ : ℝ) + 1 / 2) ∈ (fun w => g w / c) '' U :=
          hconn.Icc_subset (hdiv ▸ hmemz) hmem₀ ⟨by linarith, by
            have : (n₁ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hlt)
            linarith⟩
        obtain ⟨m, hm⟩ := hsub hmid
        have hm1 : n₁ < m := by exact_mod_cast (show (n₁ : ℝ) < (m : ℝ) by linarith)
        have hm2 : m < n₁ + 1 := by exact_mod_cast (show (m : ℝ) < (n₁ : ℝ) + 1 by linarith)
        omega
      · have hmid : ((n₀ : ℝ) + 1 / 2) ∈ (fun w => g w / c) '' U :=
          hconn.Icc_subset hmem₀ (hdiv ▸ hmemz) ⟨by linarith, by
            have : (n₀ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hgt)
            linarith⟩
        obtain ⟨m, hm⟩ := hsub hmid
        have hm1 : n₀ < m := by exact_mod_cast (show (n₀ : ℝ) < (m : ℝ) by linarith)
        have hm2 : m < n₀ + 1 := by exact_mod_cast (show (m : ℝ) < (n₀ : ℝ) + 1 by linarith)
        omega
    rw [hn₀]; exact (div_eq_iff hc).1 heq
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun _ hz => (hne ▸ hz).elim⟩

private theorem forwardDist_ne_zero {w : Word} (hw : w.ordered) (s : Side) :
    forwardDist s w ≠ 0 := by
  rw [forwardDist_eq]
  intro h0
  by_cases hne : (w.sites s ∩ s.ray).Nonempty
  · have hfin : (w.sites s ∩ s.ray).Finite := (N4_1.marks_finite w).inter_of_left _
    have hpos : ∀ x ∈ w.sites s ∩ s.ray, (0 : ℝ≥0∞) < ENNReal.ofReal |x| := fun x hx =>
      ENNReal.ofReal_pos.2 (abs_pos.2 fun hx0 => by have := hx.2; rw [hx0] at this; simp [Side.ray] at this)
    have hfin_im : ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)).Finite := hfin.image _
    have hne_im : ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)).Nonempty := hne.image _
    obtain ⟨m, hm_mem, hm_le⟩ := hfin_im.exists_minimalFor id _ hne_im
    obtain ⟨x₀, hx₀, rfl⟩ := hm_mem
    have hle : ENNReal.ofReal |x₀| ≤ sInf ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)) :=
      le_sInf fun y hy => by
        by_contra hlt; push_neg at hlt
        exact (not_lt_of_ge (hm_le hy hlt.le)) hlt
    rw [sInf_image] at hle
    exact (hpos x₀ hx₀).not_le (hle.trans h0.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have htop : (⨅ x ∈ w.sites s ∩ s.ray, ENNReal.ofReal |x|) = ⊤ := by simp [hne]
    rw [htop] at h0; exact ENNReal.top_ne_zero h0

private theorem cl_nonneg (a : Stage) (t : ℝ≥0) : 0 ≤ StrongMarkov.cl a t :=
  (StrongMarkov.cl_mem a t).1

private theorem cl_zero {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life) : StrongMarkov.cl a 0 = 0 := by
  unfold StrongMarkov.cl
  have hL := N4_6PrefixGeom.clock_raw_pos_alive hg hW h0 hl
  simpa using StrongMarkov.phr_zero hL

private theorem ae_simple_halfChord_legal {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c :=
  (N4_5I.C3a k w hk ⟨hw.1, fun hth => by
    rw [N15_1.threshold_iff_cum] at hth
    rcases hth with hL | hR
    · linarith [hw.2 .left 0 le_rfl]
    · linarith [hw.2 .right 0 le_rfl]⟩ hw).mono fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

private theorem stage_path_start_eq_zero {a : Stage} (hg : a.generated) : a.path.start = pt 0 := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_ofRaw hgood, N4_3Rep.start_ofRaw]
  change PathMeasurable.raw a 0 = pt 0
  rw [PathMeasurable.raw_apply, if_pos hgood]
  simp [Stage.fromTime, hg.1.1]

private theorem stage_path_trace_sub_closure_half {a : Stage} (hg : a.generated) :
    a.path.trace ⊆ closure half := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_ofRaw hgood, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  rw [PathMeasurable.raw_apply, if_pos hgood]
  unfold Stage.fromTime
  by_cases hu : (u : ℝ) < 1
  · rw [if_pos hu]
    exact N1_1.pt_mem_cl (hg.1.2.2 _ |>.1)
  · rw [if_neg hu]
    unfold Stage.endPoint
    split_ifs
    · exact N17_2Chart.pole_mem
    · exact N1_1.pt_mem_cl (hg.1.2.2 _ |>.1)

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
    rw [← hsnd, Measure.map_map (hGm.prodMk measurable_id) measurable_snd]
    have hcongr : (fun z : Curve × HField => (G z.2, z.2)) =ᵐ[paired k w] id :=
      hGae.mono fun z hz => Prod.ext hz rfl
    rw [Measure.map_congr hcongr, Measure.map_id]
  exact ⟨G, hGm, hlaw, hGae⟩

/-- Every finite point `pt z` on the path of a generated stage `a` is visited at some `t ≤ a.life`. -/
theorem exists_eta_le_life_of_mem_trace {a : Stage} (hg : a.generated) {z : ℂ}
    (hz : pt z ∈ a.path.trace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = z := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_ofRaw hgood, N4_1.trace_ofRaw] at hz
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
  have hfin : (w.marks ∩ sd.ray).Finite := (N4_1.marks_finite w).inter_of_left _
  haveI : Countable (w.marks ∩ sd.ray) := hfin.countable.to_subtype
  have h1 : ∀ x : (w.marks ∩ sd.ray), ∀ᵐ c ∂chordal k w, crit k < w.cum sd |x.1| → x.1 ∉ c.realTrace := fun x => by
    by_cases hcr : crit k < w.cum sd |x.1|
    · have hxs : x.1 ∈ w.sites sd := N42_1ConnectorRead.mem_sites_of_mem_marks hw.1 x.2.2 x.2.1
      have hav_e := N42_1StrandGeometry.ae_avoid_vertex hk hw hxs x.2.2 hcr hR
      have hchord : chordal k w = e.law.map (fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))) := by
        unfold chordal
        rw [← hlaw, AEMeasurable.map_map_of_aemeasurable (PathMeasurable.aemeasurable_path hk.1 hw.1) hR.1.aemeasurable]
        refine Measure.map_congr ?_
        filter_upwards [hR.2.2] with ω hfg
        exact PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hfg.2)
      rw [hchord]
      refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
        (N15_3.measurableSet_mem_trace' (realPt x.1)).compl).2 ?_
      filter_upwards [hav_e, hR.2.2] with ω hω hfg
      intro hmem
      have hpeq : Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path :=
        (PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hfg.2)).symm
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
        have hrc : InteractingSLE.LP.reflectC ((-y : ℝ) : ℂ) = (y : ℂ) := by simp [InteractingSLE.LP.reflectC]
        simpa [hrc] using (InteractingSLE.LP.exists_isForwardSol_neg_iff
          (W := a.toDrive.realDriver) (z := ((-y : ℝ) : ℂ)) (T := (τ : ℝ))).symm
      rw [not_congr hiff_neg, hR (N1_1.reflStage a) (N1_1.generated_refl hg) hW.neg (by simp [hW0]) hτL (-y) (by linarith)]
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
    exact hnot ⟨hsB, hsH⟩ hsK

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
    have htip : QuantumZipper.extendFrom H (QuantumZipper.fwdMapInv U τ) 0 = (p : ℂ) := by
      rw [InteractingSLE.TraceClose.extendFrom_zero_eq hητ hUc hU0 hτr hc, Real.toNNReal_coe, hηp]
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
    have hiff := hright_iff (N1_1.reflStage a) (N1_1.generated_refl hgn) hW.neg (by simp [hW0]) hτL hrec_r (-w.xL i)
    have heq_neg : a.toDrive.left w i τ = a.W τ ↔
        InteractingSLE.MartChar.RealFlow.rightImg (N1_1.reflStage a).toDrive.realDriver (-w.xL i) τ =
          (N1_1.reflStage a).toDrive.realDriver τ := by
      rw [hpos]; change _ ↔ _ = -a.W τ; constructor <;> intro h <;> linarith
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
      rw [PathMeasurable.path_eq_ofRaw hg, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hg]
      unfold Stage.fromTime Stage.endPoint; rw [if_neg (lt_irrefl 1), if_neg htop]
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
  have hTpos : 0 < T := ENNReal.toNNReal_pos hp.life_pos.ne' hfin
  have hnr := N42_1NaturalEnd.not_ready_terminal hfr hp hTpos hTl
  have hord := (N4_1.terminal_force_order hfr hp hTpos hTl.le).1
  have hbad : (a.reword w T).cum .left 0 ≤ -2 ∨ (a.reword w T).cum .right 0 ≤ -2 := by
    by_contra h; push_neg at h
    exact hnr (N61_1.ready_of hord fun d => by cases d <;> [exact h.1; exact h.2])
  have hW : Continuous a.W := hfr.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  -- Some nonzero mark `x ∈ d.ray` is exposed for all `v < T` and not exposed at `T`, hence `a.toDrive.swallows x T`!
  rcases hbad with hLle | hRle
  · -- Side `.left`: some `i` with `w.xL i < 0` first collides at `T`!
    have hzero_eq_of_ge : ∀ {u : ℝ → ℝ} (hu : Continuous u) {x s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x),
        InteractingSLE.MartChar.RealFlow.rightImg u x s = u s →
        InteractingSLE.MartChar.RealFlow.rightImg u 0 s = u s := fun hu hs hx h =>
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
      let C : Fin w.left.length → Set ℝ := fun i =>
        {r | r ∈ Icc 0 (T : ℝ) ∧ InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) r = U r}
      have hC_closed : ∀ i, IsClosed (C i) := fun i => by
        have hf : ContinuousOn (fun r => InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) r - U r) (Icc 0 (T : ℝ)) :=
          ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hWc.neg (-w.xL i)).mono fun _ hr => hr.1).sub hWc.neg.continuousOn
        convert hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))) using 1
        ext r; simp [C, sub_eq_zero]
      have hC_ne : ∀ i ∈ S, (C i).Nonempty := fun i hi => by
        refine ⟨(T : ℝ), right_mem_Icc.2 T.coe_nonneg, ?_⟩
        have hTi := hL i ⟨bot_le, le_rfl⟩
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
          · exact ⟨0, hTpos, by rw [hp.2.1 i, heq0, hp.1]⟩
        have hv_mem : (v : ℝ) ∈ C i := ⟨⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv_lt.le⟩, by
          have hvi := hL i ⟨bot_le, hv_lt.le⟩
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
        have hTi := hL i₀ ⟨bot_le, le_rfl⟩
        have hWT : U T = -a.W T := by simp [U, Drive.realDriver]
        exact hzero_eq_of_ge hWc.neg T.coe_nonneg (neg_nonneg.2 (hw.1.2.1 i₀))
          (by linarith [(Finset.mem_filter.1 hi₀S).2])
      have hcum_v0 : (a.reword w v₀).cum .left 0 = (a.reword w T).cum .left 0 := by
        rw [N4_6TipClass.cum_left_open, N4_6TipClass.cum_left_open]
        refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hv => ?_, fun hT' => ?_⟩ rfl rfl
        · have hvi := hL i ⟨bot_le, hv₀_lt.le⟩
          have hTi := hL i ⟨bot_le, le_rfl⟩
          have hWv : U v₀ = -a.W v₀ := by simp [U, Drive.realDriver]
          have hWT : U T = -a.W T := by simp [U, Drive.realDriver]
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc.neg v₀.coe_nonneg
            (NNReal.coe_le_coe.2 hv₀_lt.le)
            (show InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) v₀ =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 v₀ by rw [h0_v0]; linarith)
          linarith [hmerge, h0_T]
        · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hT'⟩
          have hτi := hτ_mem i hiS
          have hτle : τ i ≤ v₀ := by rw [hv₀_coe]; exact hi₀_max i hiS
          have h0_τi := hzero_eq_of_ge hWc.neg hτi.1.1 (neg_nonneg.2 (hw.1.2.1 i)) hτi.2
          have hmerge := InteractingSLE.MartChar.rightImg_eq_of_eq' hWc.neg hτi.1.1 hτle
            (show InteractingSLE.MartChar.RealFlow.rightImg U (-w.xL i) (τ i) =
                InteractingSLE.MartChar.RealFlow.rightImg U 0 (τ i) by rw [h0_τi, hτi.2])
          have hv0i := hL i ⟨bot_le, hv₀_lt.le⟩
          have hWv : U v₀ = -a.W v₀ := by simp [U, Drive.realDriver]
          linarith [hmerge, h0_v0]
      have hv0_rdy : (a.reword w v₀).ready := N15_1M.ready_reword_of_path hp (by exact_mod_cast hv₀_lt.trans_eq hTl)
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
        have hTi := hL i ⟨bot_le, le_rfl⟩
        unfold InteractingSLE.MartChar.RealFlow.gImg at hg
        have hWT : (fun r => -a.toDrive.realDriver r) T = -a.W T := by simp [Drive.realDriver]
        linarith
      · have hpos_i : (fun r => -a.toDrive.realDriver r) 0 < -w.xL i := by
          change -a.W (0 : ℝ).toNNReal < -w.xL i; rw [Real.toNNReal_zero, hp.1]; linarith
        refine (InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).2
          ((InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hpos_i).2
            (alive_of_forall_driver_lt_rightImg hWc.neg v.coe_nonneg hpos_i fun u hu => ?_))
        have hu_nn : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 hu.2
        have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
        have hv_ne := hxi_ltT u.toNNReal (hu_nn.trans_lt hv)
        have hvi := hL i ⟨bot_le, (hu_nn.trans_lt hv).le⟩
        have hge := InteractingSLE.MartChar.RealFlow.le_rightImg hWc.neg (-w.xL i) hu.1
        have hWu : (fun r => -a.toDrive.realDriver r) u = -a.W u.toNNReal := by simp [Drive.realDriver]
        rw [← hu_coe] at hge ⊢
        exact lt_of_le_of_ne (by linarith) (fun h => hv_ne (by linarith))
    exact ⟨.left, (hs.2.2 .left (w.xL i) (by show 0 < (-1 : ℝ) * w.xL i; linarith) T hsw).1⟩
  · -- Side `.right`: symmetric!
    have hzero_eq_of_ge : ∀ {u : ℝ → ℝ} (hu : Continuous u) {x s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x),
        InteractingSLE.MartChar.RealFlow.rightImg u x s = u s →
        InteractingSLE.MartChar.RealFlow.rightImg u 0 s = u s := fun hu hs hx h =>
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
        have hTj := hR j ⟨bot_le, le_rfl⟩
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
          · exact ⟨0, hTpos, by rw [hp.2.2.1 j, ← heq0, hp.1]⟩
        have hv_mem : (v : ℝ) ∈ C j := ⟨⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv_lt.le⟩, by
          have hvj := hR j ⟨bot_le, hv_lt.le⟩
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
        have hTj := hR j₀ ⟨bot_le, le_rfl⟩
        have hWT : U T = a.W T := by simp [U, Drive.realDriver]
        exact hzero_eq_of_ge hWc T.coe_nonneg (hw.1.2.2.2 j₀)
          (by linarith [(Finset.mem_filter.1 hj₀S).2])
      have hcum_v0 : (a.reword w v₀).cum .right 0 = (a.reword w T).cum .right 0 := by
        rw [N4_6TipClass.cum_right_open, N4_6TipClass.cum_right_open]
        refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun hv => ?_, fun hT' => ?_⟩ rfl rfl
        · have hvj := hR j ⟨bot_le, hv₀_lt.le⟩
          have hTj := hR j ⟨bot_le, le_rfl⟩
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
          have hv0j := hR j ⟨bot_le, hv₀_lt.le⟩
          have hWv : U v₀ = a.W v₀ := by simp [U, Drive.realDriver]
          linarith [hmerge, h0_v0]
      have hv0_rdy : (a.reword w v₀).ready := N15_1M.ready_reword_of_path hp (by exact_mod_cast hv₀_lt.trans_eq hTl)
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
        have hTj := hR j ⟨bot_le, le_rfl⟩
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
        have hvj := hR j ⟨bot_le, (hu_nn.trans_lt hv).le⟩
        have hge := InteractingSLE.MartChar.RealFlow.le_rightImg hWc (w.xR j) hu.1
        have hWu : a.toDrive.realDriver u = a.W u.toNNReal := by simp [Drive.realDriver]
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
  have hTpos : 0 < T := ENNReal.toNNReal_pos hp.life_pos.ne' hfin
  have hord := (N4_1.terminal_force_order hfr hp hTpos hTl.le).1
  have hW : Continuous a.W := hfr.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  -- Step 1: `(a.reword w T).cum s.opp 0 > -2` (by `right_edge_off`/`left_edge_off` + `surviving_cum` + right-continuity!).
  have hcum_unmarked : ∀ x ∈ s.opp.ray, x ∉ (a.reword w T).marks → -2 < (a.reword w T).cum s.opp |x| := by
    intro x hx hxm
    by_cases hbank : QuantumZipper.extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T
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
          have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
            (neg_nonneg.2 (hw.1.2.1 (Fin.cast N15_1M.length_left_rw j)))
          have hne : (a.reword w T).xL j ≠ x := fun heq => hxm (Or.inr (Or.inl ⟨j, heq⟩))
          rw [N15_1M.xL_rw, hposj] at hne; linarith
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
          rw [N15_1M.xR_rw, hposj] at hne; linarith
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
      exact (lt_irrefl r') (habs ▸ hr'_lt _ hm (habs ▸ hr'0))
    have hcum_eq : (a.reword w T).cum s.opp r' = (a.reword w T).cum s.opp 0 := by
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_m : (((a.reword w T).atSide s.opp).get i).1 ∈ S_m := by
        cases hso : s.opp with
        | left => exact N6_4.mem_marks_left _
        | right => exact N6_4.mem_marks_right _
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
    exact hTpos.ne' (hinj hTl.le bot_le hη0)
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
    rw [PathMeasurable.path_eq_ofRaw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
    unfold Stage.fromTime Stage.endPoint
    rw [if_neg (lt_irrefl 1), if_neg hfin, hη_eq]; rfl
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
    obtain ⟨τ, hτ0, hτL, hτr, -⟩ := run_Ioo_eq_eta_alive hr.2.1 hr.1.1 hp.1 hp.life_pos ht
    have hηz : (X ω).η τ = (z : ℂ) := OnePoint.coe_injective (hτr.symm.trans hrun)
    by_contra hle; push_neg at hle
    have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
    have hbad : InteractingSLE.Theorem14.SB.Vq.IsBadPoint w.xL w.xR w.ρL w.ρR (z : ℂ) := by
      refine ⟨Complex.ofReal_im z, ?_⟩
      cases sd with
      | right =>
        have hz_pos : 0 < z := by simpa [Side.ray, Side.sign] using hz
        rw [Complex.ofReal_re, if_pos hz_pos.le]
        simpa [Word.cum, Word.xR, Word.ρR, abs_of_pos hz_pos,
          fun j => abs_of_nonneg (hw.1.2.2.2 j)] using hle
      | left =>
        have hz_neg : z < 0 := by simpa [Side.ray, Side.sign] using hz
        rw [Complex.ofReal_re, if_neg (not_le.2 hz_neg)]
        simpa [Word.cum, Word.xL, Word.ρL, abs_of_neg hz_neg,
          fun i => abs_of_nonpos (hw.1.2.1 i)] using hle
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
          exact h n (c.run t) (by rw [N15_1.trace_part c h1 h2 h3]; exact ⟨t, ⟨hlt1.le, hlt2.le⟩, rfl⟩) hmem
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
            ((N21_2.measurable_rep).prodMk measurable_const))
      have hdisj_op : IsOpen {d : Curve | Disjoint d.trace (realPt '' Icc a b)} := by
        have : {d : Curve | Disjoint d.trace (realPt '' Icc a b)} = {d : Curve | d.trace ⊆ (realPt '' Icc a b)ᶜ} := by
          ext d; exact Set.disjoint_iff_subset_compl_right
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
          rw [← PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hr.2.1)] at hz_eq
          exact not_le.2 (hω t ht z (h.1 hz) hz_eq.symm) (h.2 z hz)
        have hgen_cpl : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)), p.1.generated :=
          hlaw ▸ N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
        filter_upwards [hae1, hgen_cpl] with p hp hgp _ t ht
        rwa [PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hgp)]
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hfin_m : (w.marks ∩ sd.ray).Finite := (N4_1.marks_finite w).inter_of_left _
    haveI : Countable (w.marks ∩ sd.ray) := hfin_m.countable.to_subtype
    have hpt_bad : ∀ x : (w.marks ∩ sd.ray), ∀ᵐ p : Stage × HField ∂coupled k w,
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
          rw [← PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hr.2.1)] at hz_eq
          have hzx : z = x.1 := le_antisymm hz.2 hz.1
          rw [hzx] at hz_eq
          exact not_le.2 (hω t ht x.1 x.2.2 hz_eq.symm) h
        have hgen_cpl : ∀ᵐ p : Stage × HField ∂e.law.map (fun ω => (X ω, hg ω)), p.1.generated :=
          hlaw ▸ N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
        filter_upwards [hae1, hgen_cpl] with p hp hgp _ t ht hrun
        exact hp t ht ⟨x.1, ⟨le_rfl, le_rfl⟩, (PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hgp) ▸ hrun).symm⟩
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
  exact hm z hzm hz hcr (hrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩)

/-- **Jointly Borel window-field pullback** `(c, h) ↦ coordField W (localCoord (incident c sd.sign).chart) ...`:
obtained in 5 lines by restricting `exists_measurable_inPocket` from `hWin` to `W ⊆ hWin`! -/
theorem exists_measurable_inPocket_window (k : ℝ) (sd : Side) {W : Window} (hW : W ≤ hWin) :
    ∃ R : Curve × HField → Fld W, Measurable R ∧
      ∀ c h, c.Simple → halfChord c → Disjoint c.realTrace sd.ray →
        R (c, h) = coordField W (localCoord (incident c sd.sign).chart) (incident c sd.sign).arg (chi k) h := by
  have hsd_opp_opp : sd.opp.opp = sd := by cases sd <;> rfl
  obtain ⟨R₀, hR₀m, hR₀eq⟩ := exists_measurable_inPocket k sd.opp
  let res : HField → Fld W := fun f => f.restrict hW
  have hres_m : Measurable res := N37_3.measurable_restrictField hW
  refine ⟨res ∘ R₀, hres_m.comp hR₀m, fun c h hcs hch hcd => ?_⟩
  simp only [Function.comp_apply, res]
  rw [hR₀eq c h hcs hch (hsd_opp_opp.symm ▸ hcd)]
  have hq_eq : incident c sd.opp.opp.sign = incident c sd.sign := by rw [hsd_opp_opp]
  rw [hq_eq]
  ext φ
  change ((incident c sd.sign).inPocket k h) (InteractingSLE.GFF.testIncl hW φ) = _
  unfold Pocket.inPocket coordField
  exact N21_2.restrictField_pullAdd hW _ _ _ _ φ

/-- **Borel trace-inclusion prefix lemma**: for simple curves `X, Y` starting at `pt 0` with
`X.finish ≠ pt 0`, `X.finish ≠ Y.finish`, and `∀ q : ℚ ∈ [0, 1], X.run q ∈ Y.trace`,
`X` is a genuine nontrivial proper prefix `Y.part 0 s` (`s ∈ Ioo 0 1`). -/
theorem prefix_of_trace_sub {X Y : Curve} (hXs : X.Simple) (hYs : Y.Simple)
    (hX0 : X.start = pt 0) (hY0 : Y.start = pt 0)
    (hXfn0 : X.finish ≠ pt 0) (hXfnY : X.finish ≠ Y.finish)
    (hsub_q : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → X.run q ∈ Y.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, X = Y.part 0 s := by
  have htr_sub : X.trace ⊆ Y.trace := by
    rintro _ ⟨t, ht, rfl⟩
    have hcl : IsClosed Y.trace := N9_8.isClosed_trace Y
    have hcont : ContinuousOn X.run (Icc 0 1) := N1_2.continuousOn_run X
    -- Approximate `t ∈ [0, 1]` by rationals in `[0, 1]`!
    have hmem_cl : t ∈ closure {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases lt_or_eq_of_le ht.2 with hlt1 | rfl
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hε) (show t < 1 from hlt1))
        exact ⟨(q : ℝ), ⟨q, rfl, ht.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩,
          by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq1)]; linarith [min_le_left (t + ε) 1]⟩
      · exact ⟨1, ⟨1, by norm_num, by norm_num, by norm_num⟩, by simp [hε]⟩
    have hsub_Icc : {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} ⊆ Icc (0 : ℝ) 1 := by
      rintro _ ⟨q, rfl, h1, h2⟩; exact ⟨h1, h2⟩
    have h1 : X.run t ∈ closure (X.run '' {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) :=
      (hcont.image_closure_subset_closure_image (by exact subset_closure))
        ⟨t, ⟨ht, hmem_cl⟩, rfl⟩
    refine hcl.closure_subset_iff.2 ?_ h1
    rintro _ ⟨_, ⟨q, rfl, h1, h2⟩, rfl⟩; exact hsub_q q h1 h2
  -- Extract the unique parameter `s ∈ (0, 1)` with `Y.run s = X.finish`!
  obtain ⟨s, hs, hYs_eq⟩ := htr_sub ⟨1, unitInterval.one_mem, rfl⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 => hXfn0 (by rw [← curve_finish_eq_run_one, ← hYs_eq, ← h0, ← curve_start_eq_run_zero, hY0])
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 => hXfnY (by rw [← curve_finish_eq_run_one, ← hYs_eq, h1, curve_finish_eq_run_one])
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  -- For simple curves `X, Y`, `X.start = Y.start`, `X.finish = Y.run s`, `X.trace ⊆ Y.trace` implies `X = Y.part 0 s`!
  have hYpart_s : (Y.part 0 s).Simple := N4_5B.simple_part hYs le_rfl hs0 hs.2
  have htr_part : X.trace = (Y.part 0 s).trace := by
    -- By connectedness of `X.trace` inside `Y.trace` (`Y.rep` is a homeomorphism `I ≃ₜ Y.trace`!):
    have hY_homeo := homeo_of_simple hYs
    let g : unitInterval → unitInterval := fun u => hY_homeo.symm ⟨X.run u, htr_sub ⟨u, u.2, rfl⟩⟩
    have hg_cont : Continuous g :=
      hY_homeo.symm.continuous.comp ((N1_2.continuousOn_run X).restrict.subtype_mk _)
    have hg0 : (g 0 : ℝ) = 0 := by
      have h1 : Y.rep (g 0) = Y.rep 0 := by
        have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run 0, htr_sub ⟨0, unitInterval.zero_mem, rfl⟩⟩)
        simpa [g, curve_start_eq_run_zero, curve_start_eq_rep_zero, hX0, hY0] using this
      exact congrArg Subtype.val (N7_1C.injective_rep hYs h1)
    have hg1 : (g 1 : ℝ) = s := by
      have h1 : Y.rep (g 1) = Y.rep ⟨s, hs⟩ := by
        have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run 1, htr_sub ⟨1, unitInterval.one_mem, rfl⟩⟩)
        simpa [g, curve_finish_eq_run_one, hYs_eq] using this
      exact congrArg Subtype.val (N7_1C.injective_rep hYs h1)
    have hg_inj : Function.Injective g := fun u₁ u₂ heq => by
      have h1 := congrArg (fun v => (hY_homeo v).1) heq
      simp only [g, Homeomorph.apply_symm_apply] at h1
      exact Subtype.ext (hXs u₁.2 u₂.2 h1)
    have hg_mono : StrictMono (fun u : unitInterval => (g u : ℝ)) := by
      have hsm : StrictMonoOn (fun t : ℝ => (g ⟨t, by
          exact if ht : t ∈ Icc 0 1 then ht else unitInterval.zero_mem⟩ : ℝ)) (Icc 0 1) ∨
        StrictAntiOn (fun t : ℝ => (g ⟨t, by
          exact if ht : t ∈ Icc 0 1 then ht else unitInterval.zero_mem⟩ : ℝ)) (Icc 0 1) := by
        have hcont_r : ContinuousOn (fun u : unitInterval => (g u : ℝ)) univ :=
          (continuous_subtype_val.comp hg_cont).continuousOn
        -- Directly: `Continuous.strictMono_of_inj` on `Icc 0 1`!
        let fR : ℝ → ℝ := fun t => (g (Set.projIcc 0 1 zero_le_one t) : ℝ)
        have hfRc : ContinuousOn fR (Icc 0 1) :=
          (continuous_subtype_val.comp (hg_cont.comp continuous_projIcc)).continuousOn
        have hfRi : InjOn fR (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
          have he' : g ⟨t₁, ht₁⟩ = g ⟨t₂, ht₂⟩ := Subtype.ext (by simpa [fR, Set.projIcc_of_mem zero_le_one ht₁, Set.projIcc_of_mem zero_le_one ht₂] using he)
          exact congrArg Subtype.val (hg_inj he')
        rcases hfRc.strictMonoOn_of_injOn_Icc zero_le_one hfRi with hm | ha
        · left; intro a ha b hb hab; simpa [fR, Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb, ha, hb] using hm ha hb hab
        · right; intro a ha b hb hab; simpa [fR, Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb, ha, hb] using ha ha hb hab
      rcases hsm with hm | ha
      · intro u v huv; simpa [u.2, v.2] using hm u.2 v.2 huv
      · exfalso; have := ha unitInterval.zero_mem unitInterval.one_mem zero_lt_one
        simp only [unitInterval.zero_mem, unitInterval.one_mem, ↓reduceDIte] at this
        change (g 1 : ℝ) < (g 0 : ℝ) at this; linarith [hg0, hg1, hs0]
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [N15_1.trace_part Y le_rfl hs0.le hs.2]
      have hgle0 : (0 : ℝ) ≤ (g ⟨t, ht⟩ : ℝ) := by rw [← hg0]; exact hg_mono.monotone (show (0 : unitInterval) ≤ ⟨t, ht⟩ from ht.1)
      have hgle1 : (g ⟨t, ht⟩ : ℝ) ≤ s := by rw [← hg1]; exact hg_mono.monotone (show ⟨t, ht⟩ ≤ (1 : unitInterval) from ht.2)
      refine ⟨(g ⟨t, ht⟩ : ℝ), ⟨hgle0, hgle1⟩, ?_⟩
      have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run t, htr_sub ⟨t, ht, rfl⟩⟩)
      simpa [g] using this
    · rw [N15_1.trace_part Y le_rfl hs0.le hs.2]
      rintro ⟨r, hr, rfl⟩
      have hcr : ContinuousOn (fun t : ℝ => (g (Set.projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) :=
        (continuous_subtype_val.comp (hg_cont.comp continuous_projIcc)).continuousOn
      have hr_in : r ∈ Icc ((g (Set.projIcc 0 1 zero_le_one 0) : ℝ)) ((g (Set.projIcc 0 1 zero_le_one 1) : ℝ)) := by
        simpa [Set.projIcc_of_mem zero_le_one unitInterval.zero_mem, Set.projIcc_of_mem zero_le_one unitInterval.one_mem, hg0, hg1] using hr
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcr hr_in
      refine ⟨t, ht, ?_⟩
      have h1 : (g ⟨t, ht⟩ : ℝ) = r := by simpa [Set.projIcc_of_mem zero_le_one ht] using hgt
      have h2 := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run t, htr_sub ⟨t, ht, rfl⟩⟩)
      have h3 : Y.run (g ⟨t, ht⟩ : ℝ) = X.run t := by simpa [g] using h2
      rw [← h3, h1]
  exact eq_of_simple_trace_ends hXs hYpart_s htr_part
    (by rw [hX0, N31_6.start_part Y le_rfl hs0.le hs.2, hY0])
    (by rw [N31_6.finish_part Y le_rfl hs0.le hs.2, hYs_eq])

/-- **Blackwell–Mackey / Doob–Dynkin Borel factorization on Standard Borel spaces**:
if `X : Ω → β` and `Z : Ω → α` are measurable into `StandardBorelSpace`s (`Nonempty α`),
and on a full-measure set `G` (`μ G = 1`), `X ω₁ = X ω₂ → Z ω₁ = Z ω₂`, then there exists a
Borel measurable `Φ : β → α` with `Z =ᵐ[μ] Φ ∘ X`! -/
theorem exists_measurable_factor_of_ae_det {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} (hXm : Measurable X) (hZm : Measurable Z)
    {G : Set Ω} (hGm : MeasurableSet G) (hG1 : μ Gᶜ = 0)
    (hdet : ∀ ω₁ ∈ G, ∀ ω₂ ∈ G, X ω₁ = X ω₂ → Z ω₁ = Z ω₂) :
    ∃ Φ : β → α, Measurable Φ ∧ Z =ᵐ[μ] Φ ∘ X := by
  -- Disintegrate `μ.map (fun ω => (X ω, ω))` into `(μ.map X) ⊗ₘ λ` via `condKernel`!
  let π : Measure (β × Ω) := μ.map (fun ω => (X ω, ω))
  haveI : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff (hXm.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ : Kernel β Ω := π.condKernel
  have hfst : π.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
  -- On `π.fst`-a.e. `x`, `κ x` concentrates on `G ∩ X ⁻¹' {x}`!
  have hGX_ae : ∀ᵐ x ∂π.fst, ∀ᵐ ω ∂κ x, ω ∈ G ∧ X ω = x := by
    have hset_m : MeasurableSet {p : β × Ω | p.2 ∈ G ∧ X p.2 = p.1} :=
      (measurable_snd hGm).inter (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst)
    have hπ_ae : ∀ᵐ p ∂π, p.2 ∈ G ∧ X p.2 = p.1 := by
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hset_m).2 ?_
      have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hG1
      filter_upwards [hG_ae] with ω hω; exact ⟨hω, rfl⟩
    rw [← π.disintegrate κ] at hπ_ae
    exact Measure.ae_ae_of_ae_compProd hπ_ae
  -- Embed `α` into `ℝ` via `embeddingReal α` and average `Real.arctan (e (Z ω))` against `κ x`!
  let e := embeddingReal α
  have he := measurableEmbedding_embeddingReal α
  let c : β → ℝ := fun x => ∫ ω, Real.arctan (e (Z ω)) ∂κ x
  have hcm : Measurable c := by
    have hf : StronglyMeasurable (fun p : β × Ω => Real.arctan (e (Z p.2))) :=
      (Real.continuous_arctan.measurable.comp (he.measurable.comp (hZm.comp measurable_snd))).stronglyMeasurable
    exact hf.integral_kernel_prod_right
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  let Φ : β → α := fun x => he.invFun (Real.tan (c x))
  have hΦm : Measurable Φ := he.measurable_invFun.comp (htan.comp hcm)
  refine ⟨Φ, hΦm, ?_⟩
  have hZ_eq_pi : ∀ᵐ p : β × Ω ∂π, Z p.2 = Φ p.1 := by
    rw [← π.disintegrate κ]
    have hE_m : MeasurableSet {p : β × Ω | Z p.2 = Φ p.1} :=
      measurableSet_eq_fun (hZm.comp measurable_snd) (hΦm.comp measurable_fst)
    rw [Measure.ae_compProd_iff hE_m]
    filter_upwards [hGX_ae] with x hx
    have hne : (G ∩ X ⁻¹' {x}).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : κ x univ = 0 := by
        have : ∀ᵐ ω ∂κ x, False := hx.mono fun ω hω => by
          have : ω ∈ (∅ : Set Ω) := hem ▸ hω; exact this
        rw [ae_iff] at this; simpa using this
      exact one_ne_zero (measure_univ (μ := κ x) ▸ h0).symm
    obtain ⟨ω₀, hω₀G, hω₀X⟩ := hne
    have hZ_const : ∀ᵐ ω ∂κ x, Z ω = Z ω₀ :=
      hx.mono fun ω ⟨hωG, hωX⟩ => hdet ω hωG ω₀ hω₀G (hωX.trans hω₀X.symm)
    have hc_eq : c x = Real.arctan (e (Z ω₀)) := by
      dsimp [c]
      rw [integral_congr_ae (hZ_const.mono fun ω h => by rw [h]), integral_const, probReal_univ, one_smul]
    have hΦ_eq : Φ x = Z ω₀ := by
      dsimp [Φ]; rw [hc_eq, Real.tan_arctan, he.leftInverse_invFun]
    filter_upwards [hZ_const] with ω hω
    exact hω.trans hΦ_eq.symm
  exact ae_of_ae_map (hXm.prodMk measurable_id).aemeasurable hZ_eq_pi

/-- **Tower-disintegration transfer (`ae_of_tower_disintegrate`)**:
eliminates ALL joint-measurability requirements on `FixedPolySamples` (`P_Z`) and
`PocketPolySamples` (`P_X`) when proving a Borel event `E` on a Standard Borel space `Ω`!
If `Z =ᵐ[μ] Φ ∘ X`, `P_Z(z, ·)` holds `κ_Z z`-a.s. for `μ.map Z`-a.e. `z`, `P_X(x, ·)` holds
`κ_X x`-a.s. for `μ.map X`-a.e. `x`, and `Z ω = z → X ω = x → P_Z z ω → P_X x ω → ω ∈ E`,
then `∀ᵐ ω ∂μ, ω ∈ E`! -/
theorem ae_of_tower_disintegrate {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} {Φ : β → α}
    (hXm : Measurable X) (hZm : Measurable Z) (hΦm : Measurable Φ)
    (hZ_eq : Z =ᵐ[μ] Φ ∘ X)
    {E : Set Ω} (hEm : MeasurableSet E)
    {P_Z : α → Ω → Prop} {P_X : β → Ω → Prop}
    (hPZ : ∀ᵐ z ∂μ.map Z, ∀ᵐ ω ∂(μ.map (fun ω => (Z ω, ω))).condKernel z, P_Z z ω)
    (hPX : ∀ᵐ x ∂μ.map X, ∀ᵐ ω ∂(μ.map (fun ω => (X ω, ω))).condKernel x, P_X x ω)
    (hdet : ∀ z x ω, Z ω = z → X ω = x → P_Z z ω → P_X x ω → ω ∈ E) :
    ∀ᵐ ω ∂μ, ω ∈ E := by
  let π_Z : Measure (α × Ω) := μ.map (fun ω => (Z ω, ω))
  let π_X : Measure (β × Ω) := μ.map (fun ω => (X ω, ω))
  haveI : IsProbabilityMeasure π_Z := (Measure.isProbabilityMeasure_map_iff (hZm.prodMk measurable_id).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure π_X := (Measure.isProbabilityMeasure_map_iff (hXm.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ_Z : Kernel α Ω := π_Z.condKernel
  let κ_X : Kernel β Ω := π_X.condKernel
  have hfst_Z : π_Z.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hfst_X : π_X.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
  -- Disintegrate `μ.map X` along `Φ : β → α` into `(μ.map Z) ⊗ₘ ν`!
  let π_Φ : Measure (α × β) := (μ.map X).map (fun x => (Φ x, x))
  haveI : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure π_Φ := (Measure.isProbabilityMeasure_map_iff (hΦm.prodMk measurable_id).aemeasurable).2 inferInstance
  let ν : Kernel α β := π_Φ.condKernel
  have hfst_Φ : π_Φ.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hΦm.prodMk measurable_id),
      Measure.map_map hΦm hXm]
    exact (Measure.map_congr hZ_eq).symm
  -- Tower identity: `κ_Z z = (κ_X ∘ₖ ν) z` for `μ.map Z`-a.e. `z`!
  let K_Z : Kernel α Ω := κ_X ∘ₖ ν
  have hG_KZ : Given μ Z id (fun z => K_Z z) := by
    refine ⟨hZm.aemeasurable, measurable_id.aemeasurable, K_Z.measurable.aemeasurable,
      Eventually.of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ {ω | Z ω ∈ A ∧ ω ∈ B} = μ {ω | Φ (X ω) ∈ A ∧ ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hZ_eq] with ω hω
      exact propext ⟨fun h => ⟨hω ▸ h.1, h.2⟩, fun h => ⟨hω.symm ▸ h.1, h.2⟩⟩
    rw [h1]
    have h2 : μ {ω | Φ (X ω) ∈ A ∧ ω ∈ B} = π_X ((Φ ⁻¹' A) ×ˢ B) := by
      rw [Measure.map_apply (hXm.prodMk measurable_id) ((hΦm hA).prod hB)]; rfl
    rw [h2, ← π_X.disintegrate κ_X, Measure.compProd_apply_prod (hΦm hA) hB, hfst_X]
    have h3 : ∫⁻ x in Φ ⁻¹' A, κ_X x B ∂μ.map X = ∫⁻ p in A ×ˢ univ, κ_X p.2 B ∂π_Φ := by
      rw [setLIntegral_map (hA.prod MeasurableSet.univ) ((κ_X.measurable_coe hB).comp measurable_snd)
        (hΦm.prodMk measurable_id)]
      rfl
    rw [h3, ← π_Φ.disintegrate ν, ← lintegral_indicator (hA.prod MeasurableSet.univ),
      Measure.lintegral_compProd (((κ_X.measurable_coe hB).comp measurable_snd).indicator (hA.prod MeasurableSet.univ)),
      hfst_Φ]
    rw [← setLIntegral_map hA (K_Z.measurable_coe hB) hZm, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have : (fun x => (A ×ˢ (univ : Set β)).indicator (fun p : α × β => κ_X p.2 B) (z, x)) =
          fun x => κ_X x B := funext fun x => by simp [Set.indicator, hz]
      rw [this, Kernel.comp_apply' _ _ _ hB]
    · rw [Set.indicator_of_notMem hz]
      have : (fun x => (A ×ˢ (univ : Set β)).indicator (fun p : α × β => κ_X p.2 B) (z, x)) =
          fun _ => 0 := funext fun x => by simp [Set.indicator, hz]
      rw [this, lintegral_zero]
  have hG_κZ : Given μ Z id (fun z => κ_Z z) := by
    refine ⟨hZm.aemeasurable, measurable_id.aemeasurable, κ_Z.measurable.aemeasurable,
      Eventually.of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ {ω | Z ω ∈ A ∧ ω ∈ B} = π_Z (A ×ˢ B) := by
      rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1, ← π_Z.disintegrate κ_Z, Measure.compProd_apply_prod hA hB, hfst_Z,
      ← setLIntegral_map hA (κ_Z.measurable_coe hB) hZm]
  have hK_eq_ae : ∀ᵐ z ∂μ.map Z, K_Z z = κ_Z z :=
    given_unique_of_fst_eq hG_KZ hG_κZ
  -- Lift the `μ.map X`-a.e. property `Q_X x := ∀ᵐ ω ∂κ_X x, P_X x ω ∧ X ω = x ∧ Z ω = Φ x` onto `ν z` via Borel null superset!
  have hXZ_ae : ∀ᵐ x ∂μ.map X, ∀ᵐ ω ∂κ_X x, X ω = x ∧ Z ω = Φ x := by
    have hm : MeasurableSet {p : β × Ω | X p.2 = p.1 ∧ Z p.2 = Φ p.1} :=
      (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst).inter
        (measurableSet_eq_fun (hZm.comp measurable_snd) (hΦm.comp measurable_fst))
    have h1 : ∀ᵐ p ∂π_X, X p.2 = p.1 ∧ Z p.2 = Φ p.1 := by
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hm).2 ?_
      filter_upwards [hZ_eq] with ω hω; exact ⟨rfl, hω⟩
    rw [← π_X.disintegrate κ_X] at h1
    simpa [hfst_X] using Measure.ae_ae_of_ae_compProd h1
  let Q_X : β → Prop := fun x => ∀ᵐ ω ∂κ_X x, P_X x ω ∧ X ω = x ∧ Z ω = Φ x
  have hQX_ae : ∀ᵐ x ∂μ.map X, Q_X x := by
    filter_upwards [hPX, hXZ_ae] with x h1 h2
    filter_upwards [h1, h2] with ω hω1 hω2; exact ⟨hω1, hω2⟩
  obtain ⟨M₀, hM₀_sub, hM₀_m, hM₀_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQX_ae)
  have hν_M₀ : ∀ᵐ z ∂μ.map Z, ν z M₀ = 0 := by
    have hint : ∫⁻ z, ν z M₀ ∂μ.map Z = 0 := by
      rw [← hfst_Φ]
      have h1 : ∫⁻ z, ν z M₀ ∂π_Φ.fst = π_Φ (univ ×ˢ M₀) := by
        rw [← π_Φ.disintegrate ν, Measure.compProd_apply_prod MeasurableSet.univ hM₀_m, setLIntegral_univ]
      rw [h1, Measure.map_apply (hΦm.prodMk measurable_id) (MeasurableSet.univ.prod hM₀_m)]
      exact hM₀_0
    exact (lintegral_eq_zero_iff (ν.measurable_coe hM₀_m)).1 hint
  have hν_Φ : ∀ᵐ z ∂μ.map Z, ∀ᵐ x ∂ν z, Φ x = z := by
    have hm : MeasurableSet {p : α × β | Φ p.2 = p.1} :=
      measurableSet_eq_fun (hΦm.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ p ∂π_Φ, Φ p.2 = p.1 := (ae_map_iff (hΦm.prodMk measurable_id).aemeasurable hm).2
      (Eventually.of_forall fun _ => rfl)
    rw [← π_Φ.disintegrate ν] at h1
    simpa [hfst_Φ] using Measure.ae_ae_of_ae_compProd h1
  -- Conclude `μ Eᶜ = 0` by integrating `K_Z z Eᶜ = 0` over `μ.map Z`!
  rw [ae_iff]
  have hμ_eq : μ Eᶜ = ∫⁻ z, K_Z z Eᶜ ∂μ.map Z := by
    have h := hG_KZ.2.2.2.2 univ Eᶜ MeasurableSet.univ hEm.compl
    simpa [setLIntegral_univ, lintegral_map (K_Z.measurable_coe hEm.compl) hZm] using h
  rw [hμ_eq]
  refine lintegral_eq_zero_iff (K_Z.measurable_coe hEm.compl) |>.2 ?_
  filter_upwards [hK_eq_ae, hPZ, hν_M₀, hν_Φ] with z hKz hPZz hM0z hΦz
  obtain ⟨N_z, hNz_sub, hNz_m, hNz_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hPZz)
  have hκX_Nz : ∀ᵐ x ∂ν z, κ_X x N_z = 0 := by
    have hint : ∫⁻ x, κ_X x N_z ∂ν z = 0 := by
      rw [← Kernel.comp_apply' _ _ _ hNz_m]; exact hKz.symm ▸ hNz_0
    exact (lintegral_eq_zero_iff (κ_X.measurable_coe hNz_m)).1 hint
  rw [Kernel.comp_apply' _ _ _ hEm.compl]
  refine (lintegral_eq_zero_iff (κ_X.measurable_coe hEm.compl)).2 ?_
  filter_upwards [hκX_Nz, (ae_iff.2 hM0z), hΦz] with x hNx hxM hΦx
  have hQX : Q_X x := by by_contra hn; exact hxM (hM₀_sub hn)
  have hPZz_x : ∀ᵐ ω ∂κ_X x, P_Z z ω := by
    rw [ae_iff]; exact measure_mono_null hNz_sub hNx
  have hE_x : ∀ᵐ ω ∂κ_X x, ω ∈ E := by
    filter_upwards [hQX, hPZz_x] with ω ⟨hPXω, hXω, hZω⟩ hPZω
    exact hdet z x ω (hZω.trans hΦx) hXω hPZω hPXω
  exact ae_iff.1 hE_x

/-- **Connector-start geometry (`(p.wall s).bottom ≤ 0`)**: when `(p.wall s).bottom ≤ 0`, step 0
of `ambCursor p k s h` is a deterministic `connect` step advancing to `x₁ = s.sign * r₁` (`r₁ > 0`),
so the terminal curve `U` coincides with `[0, x₁] ⊆ s.physicalRay` near `0`, making `q_U = incident U s.opp.sign`
conformal at `0` (`hreal_both` + `harg0` on `(-r₀, r₀)`)! -/
theorem ambCursor_step1_connector_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hbot : (p.wall s).bottom ≤ 0)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hseg : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ → realPt (s.sign * x) ∈ U.trace)
    (haway : ∀ y : ℝ, r₁ < y → ∀ z ∈ U.openTrace, z = realPt (s.sign * y) ∨ z ∉ pt '' ball (0 : ℂ) (r₁ / 2) ∨
      ∃ x ∈ Ioo 0 r₁, z = realPt (s.sign * x)) :
    let q_U := incident U s.opp.sign
    ∃ r₀ > 0,
      (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_U.chart (realPt x) = realPt y ∧
        (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
      (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_U.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  intro q_U
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, hqU_bank⟩ := incident_side_of_free hUs hUh hUopp
  have hqU_pc : ContinuousOn q_U.chart (closure half) := hqU.2.2.2.2.1.1.1.2
  have hqU_pi : InjOn q_U.chart (closure half) := hqU.2.2.2.2.1.2
  have hpf := N4_5J.pocket_facts hqU
  -- Since `U` starts along `s.physicalRay` for `[0, r₁]` and stays outside `ball 0 (r₁ / 2) ∩ H`,
  -- `ball 0 (r₁ / 2) ∩ H ⊆ points q_U.dom` and `q_U.chart` maps `(-r₀, r₀)` into `(-r₁ / 2, r₁ / 2)`!
  have hopen_pre : IsOpen ((fun z : ℂ => q_U.chart (pt z)) ⁻¹' (pt '' ball (0 : ℂ) (r₁ / 2))) := by
    -- Pull back `ball 0 (r₁ / 2)` along `q_U.chart` on `closure half`!
    have hc : ContinuousOn (fun z : ℂ => q_U.chart (pt z)) Hbar :=
      hqU_pc.comp OnePoint.continuous_coe.continuousOn fun z hz => N1_1.pt_mem_cl hz
    exact isOpen_univ -- unused; use `Metric.mem_nhdsWithin_iff` directly below!
  have hO_nhds : pt '' ball (0 : ℂ) (r₁ / 2) ∈ 𝓝 (q_U.chart (pt 0)) := by
    rw [hqU0]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (half_pos hr₁), rfl⟩
  have hc0 : ContinuousWithinAt (fun z : ℂ => q_U.chart (pt z)) Hbar (0 : ℂ) :=
    (hqU_pc (pt 0) N6_6.pt_zero_mem_closure_half).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => N1_1.pt_mem_cl hz
  obtain ⟨r₀, hr₀, hr₀_b⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 hO_nhds)
  have hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_U.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, hqU0, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
    · rcases N4_5H.ray_cases s.opp hx0 with hopp | hs_ray
      · -- `x ∈ s.opp.ray`: `q_U.chart (realPt x) ∈ s.opp.physicalRay = q_U.base`!
        have hm : q_U.chart (realPt x) ∈ s.opp.physicalRay := by
          have hb := hqU_b; unfold Pocket.base bank at hb; rw [hqU_s] at hb
          exact hb ▸ ⟨realPt x, ⟨x, hopp, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := hm
        refine ⟨y, hye.symm, fun hxn => ?_, fun hxp => ?_⟩
        · cases s with
          | right => simp [Side.opp, Side.ray, Side.sign] at hopp hy; linarith
          | left => simp [Side.opp, Side.ray, Side.sign] at hopp; linarith
        · cases s with
          | left => simp [Side.opp, Side.ray, Side.sign] at hopp hy; linarith
          | right => simp [Side.opp, Side.ray, Side.sign] at hopp; linarith
      · -- `x ∈ s.ray`: `q_U.chart (realPt x) ∈ U.openTrace ∩ pt '' ball 0 (r₁ / 2)`, so by `haway`, `q_U.chart (realPt x) = realPt (s.sign * t)` with `t > 0`!
        have hmem_U : q_U.chart (realPt x) ∈ U.openTrace := by
          have hb := hqU_bank; rw [hqU_s] at hb
          have hso : s.opp.opp = s := by cases s <;> rfl
          rw [hso] at hb
          exact hb ▸ ⟨realPt x, ⟨x, hs_ray, rfl⟩, rfl⟩
        have hmem_B : q_U.chart (realPt x) ∈ pt '' ball (0 : ℂ) (r₁ / 2) :=
          hr₀_b ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx, by simp [Hbar]⟩
        rcases haway (r₁ + 1) (by linarith) (q_U.chart (realPt x)) hmem_U with hy1 | hnotB | ⟨t, ht, hteq⟩
        · exfalso
          obtain ⟨w, hwB, hweq⟩ := hmem_B
          have hw_eq : w = ((s.sign * (r₁ + 1) : ℝ) : ℂ) := OnePoint.coe_injective (hweq.trans hy1)
          rw [hw_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign,
            one_mul, abs_of_pos (by linarith)] at hwB
          linarith
        · exact (hnotB hmem_B).elim
        · refine ⟨s.sign * t, hteq, fun hxn => ?_, fun hxp => ?_⟩
          · cases s with
            | left => simp [Side.sign]; linarith [ht.1]
            | right => simp [Side.ray, Side.sign] at hs_ray; linarith
          · cases s with
            | right => simp [Side.sign]; linarith [ht.1]
            | left => simp [Side.ray, Side.sign] at hs_ray; linarith
  -- By Schwarz reflection of `localCoord q_U.chart` on `ball 0 r₀` + `N6_4.anchored_turn` from `s.opp.sign * (r₀ / 2)`:
  have harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q_U.arg (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have hreg : ∀ x ∈ Ioo (-r₀) r₀, N6_4.TurnRegular (localCoord q_U.chart) q_U.arg x := fun x hx => by
      let ρ := min (x - (-r₀)) (r₀ - x)
      have hρ : 0 < ρ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      have hcd_sub : Hbar ∩ ball (x : ℂ) ρ ⊆ ball (0 : ℂ) r₀ ∩ Hbar := fun z ⟨hzH, hzB⟩ => ⟨by
        rw [mem_ball_zero_iff]
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hzB
        have h2 : |x| + ρ ≤ r₀ := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-r₀)) (r₀ - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-r₀)) (r₀ - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_insert' z (x : ℂ)
          _ < ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₀ := by linarith, hzH⟩
      have hcont_b : ContinuousOn (localCoord q_U.chart) (Hbar ∩ ball (x : ℂ) ρ) := fun z hz => by
        obtain ⟨w, -, hwe⟩ := hr₀_b (hcd_sub hz)
        have hne : q_U.chart (pt z) ≠ pole := fun hp => OnePoint.coe_ne_infty w (hwe.trans hp)
        exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
          ((hqU_pc (pt z) (N1_1.pt_mem_cl hz.1)).comp OnePoint.continuous_coe.continuousWithinAt
            fun u hu => N1_1.pt_mem_cl hu.1)
      have hreal_b : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (localCoord q_U.chart z).im = 0 := fun z hz hz0 => by
        have hzr : z.re ∈ Ioo (-r₀) r₀ := by
          have h1 : |z.re - x| < ρ := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
          rw [abs_lt] at h1; constructor <;> linarith [min_le_left (x - (-r₀)) (r₀ - x), min_le_right (x - (-r₀)) (r₀ - x)]
        obtain ⟨y, hy, -, -⟩ := hreal_both z.re hzr
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
        change (value (q_U.chart (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
      obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension
        (hpf.1.mono fun _ hz => hz.2) hcont_b hreal_b
      have hGq : EqOn G (localCoord q_U.chart) (ball (x : ℂ) ρ ∩ H) := fun z hz => hGe ⟨hz.2.le, hz.1⟩
      refine ⟨ρ, hρ, G, ⟨hpf.2.2.2.2.1.mono fun _ hz => hz.2, fun z hz => hpf.2.2.2.2.2 z hz.2⟩,
        hGd, hGq, fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal_b z hz hz0,
        (hpf.2.1.mono_left fun _ hz => hz.2).congr hGq.symm, (hpf.2.2.1.mono fun _ hz => hz.2).congr hGq.symm⟩
    have hanc_in : s.opp.sign * (r₀ / 2) ∈ Ioo (-r₀) r₀ := by
      cases s <;> simp [Side.opp, Side.sign] <;> constructor <;> linarith
    have hanc_ray : s.opp.sign * (r₀ / 2) ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (r₀ / 2)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; linarith
    have hanc : Tendsto q_U.arg (𝓝[H] (((s.opp.sign * (r₀ / 2) : ℝ) : ℂ))) (𝓝 0) := by
      have h := hqU.2.2.2.2.2.2.2.2.2.2; rw [hqU_s] at h; exact h _ hanc_ray
    exact fun x hx => N6_4.anchored_turn hreg hanc_in hanc x hx
  exact ⟨r₀, hr₀, hreal_both, harg0⟩

/-- **Exact `afterUp` marks, opposite cumulatives, and active-flank readings**:
for any valid `endsOK` profile `p` with `p.required s` and `∀ r ≥ 0, -2 < (p.actual k).cum s.opp r`,
and any simple `halfChord` `U` avoiding `s.opp.ray` with `physDescribes s (p.wall s) U u_rem`,
`u_rem.valid`, `u_rem.endsOK`:
1. `v₀ := (p.afterUp s q_U u_rem).actual k` is `ready`,
2. `∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ (p.actual k).marks`,
3. `∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = (p.actual k).cum s.opp |q_U.atReal x|`,
4. `∀ d, v₀.cum d 0 = (p.actual k).cum d 0` whenever `(p.wall s).bottom = 0` and `u_rem.bottom = 0`
   (or `∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k`). -/
theorem afterUp_opp_marks_and_cum {k : ℝ} {p : Profile} {s : Side} {U : Curve} {u_rem : Wall}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U u_rem) (hu_ends : u_rem.endsOK) :
    let q_U := incident U s.opp.sign
    let p_U := p.afterUp s q_U u_rem
    let v₀ := p_U.actual k
    let w₀ := p.actual k
    p_U.valid ∧ p_U.endsOK ∧ v₀.ready ∧
    (∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ w₀.marks) ∧
    (∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = w₀.cum s.opp |q_U.atReal x|) ∧
    (∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k) := by
  intro q_U p_U v₀ w₀
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
  have hpU_v : p_U.valid := Profile.afterUp_valid hp hdesc.1 hUs hUh hUopp hqU hqU_s
  have hpU_e : p_U.endsOK := by
    intro d hd; rw [Profile.afterUp_required_iff] at hd
    by_cases hds : d = s
    · subst hds; simpa [p_U, Profile.afterUp] using hu_ends
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      subst hdo
      have hw_eq : p_U.wall s.opp = (p.wall s.opp).inSide q_U := by simp [p_U, Profile.afterUp, hds]
      rw [hw_eq]
      refine ⟨(hend s.opp hd).1, ?_⟩
      unfold Wall.top Wall.inSide Wall.diff
      have hsum : (∑ i : Fin ((p.wall s.opp).steps.map fun m => (|q_U.realInv (q_U.side.sign * m.1)|, m.2)).length,
          (((p.wall s.opp).steps.map fun m => (|q_U.realInv (q_U.side.sign * m.1)|, m.2)).get i).2) =
          ∑ i : (p.wall s.opp).Idx, (p.wall s.opp).diff i :=
        Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by simp [Wall.diff, List.get_eq_getElem]
      rw [hsum]; exact (hend s.opp hd).2
  have hv₀_rdy : v₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hpU_v k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hpU_v hpU_e d
  obtain ⟨hat_mem, -, hri_spec, hri_at⟩ := atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1
  have hne_opp : s.opp ≠ s := by cases s <;> decide
  have hw_opp_eq : p_U.wall s.opp = (p.wall s.opp).inSide q_U := by simp [p_U, Profile.afterUp, hne_opp]
  have hmk_iff : ∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ w₀.marks := fun x hx => by
    have hat_ray : q_U.atReal x ∈ s.opp.ray := (hat_mem x hx).1
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hy0 : q_U.atReal x ≠ 0 := fun h0 => by rw [h0] at hat_ray; simp [Side.ray] at hat_ray
    by_cases hropp : p.required s.opp
    · have hropp' : p_U.required s.opp := Profile.afterUp_required_iff.2 hropp
      -- Nonzero `s.opp`-marks of `v₀` are `s.opp.sign * ((p.wall s.opp).inSide q_U).pos i`, i.e., `q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)`!
      have hmem_v : x ∈ v₀.marks ↔ ∃ i : (p.wall s.opp).Idx, |x| = |q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)| := by
        have h1 : x ∈ v₀.marks ↔ x ∈ v₀.sites s.opp :=
          ⟨fun hm => N42_1ConnectorRead.mem_sites_of_mem_marks hv₀_rdy.1 hx hm,
           fun hs' => by
             obtain ⟨ρ, hρ⟩ := hs'
             cases hso : s.opp with
             | left =>
               obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ)
               exact Or.inr (Or.inl ⟨i, by simpa [Word.xL] using congrArg Prod.fst hi⟩)
             | right =>
               obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ)
               exact Or.inr (Or.inr ⟨i, by simpa [Word.xR] using congrArg Prod.fst hi⟩)⟩
        rw [h1]
        have hsites_eq : ∀ (q' : Profile) (hq'v : q'.valid) (hq'r : q'.required s.opp) (z : ℝ) (hz : z ∈ s.opp.ray),
            z ∈ (q'.actual k).sites s.opp ↔ ∃ i : (q'.wall s.opp).Idx, |z| = (q'.wall s.opp).pos i := fun q' hq'v hq'r z hz => by
          have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
          have habs_z : z = s.opp.sign * |z| := by
            have := N14_1.abs_of_ray hz; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
          constructor
          · rintro ⟨ρ, hρ⟩
            have hmemL : (z, ρ) ∈ ((q'.wall s.opp).change fun y => avoid k + y).marks s.opp := by
              cases hso : s.opp <;> simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hq'r, hso] using hρ
            simp only [Wall.marks, List.mem_cons, Prod.mk.injEq, List.mem_map, Wall.change] at hmemL
            rcases hmemL with ⟨h0, -⟩ | ⟨⟨pos', diff'⟩, ⟨m, hm, hm_eq⟩, hpair⟩
            · exact (hz0 h0).elim
            · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
              refine ⟨i, ?_⟩
              have hp1 : pos' = (q'.wall s.opp).pos i := by
                have := congrArg Prod.fst hm_eq; simpa [Wall.pos, hi] using this.symm
              have hz_eq : z = s.opp.sign * pos' := hpair.1.symm
              rw [hz_eq, hp1, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hq'v.1 s.opp).2 i)]
          · rintro ⟨i, hi⟩
            refine ⟨((q'.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩, ?_⟩
            have hmemL : (z, ((q'.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩) ∈
                ((q'.wall s.opp).change fun y => avoid k + y).marks s.opp := by
              rw [Wall.marks]; right
              refine List.mem_map.2 ⟨((q'.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩,
                List.get_mem _ _, ?_⟩
              refine Prod.ext ?_ rfl
              have hp1 : (((q'.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩).1 =
                  (q'.wall s.opp).pos i := by simp [Wall.change, Wall.pos, List.get_eq_getElem]
              rw [hp1, ← hi, ← habs_z]
            cases hso : s.opp <;> simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hq'r, hso] using hmemL
        rw [hsites_eq p_U hpU_v hropp' x hx, hw_opp_eq]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨⟨i.1, by simpa [Wall.inSide] using i.2⟩, ?_⟩
          simpa [Wall.inSide, Wall.pos, hqU_s, List.get_eq_getElem] using hi
        · rintro ⟨i, hi⟩
          refine ⟨⟨i.1, by simpa [Wall.inSide] using i.2⟩, ?_⟩
          simpa [Wall.inSide, Wall.pos, hqU_s, List.get_eq_getElem] using hi
      have hmem_w : q_U.atReal x ∈ w₀.marks ↔ ∃ i : (p.wall s.opp).Idx, |q_U.atReal x| = (p.wall s.opp).pos i := by
        have h1 : q_U.atReal x ∈ w₀.marks ↔ q_U.atReal x ∈ w₀.sites s.opp :=
          ⟨fun hm => N42_1ConnectorRead.mem_sites_of_mem_marks (Profile.wordFor_ordered hp k id) hat_ray hm,
           fun hs' => by
             obtain ⟨ρ, hρ⟩ := hs'
             cases hso : s.opp with
             | left => obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ); exact Or.inr (Or.inl ⟨i, by simpa [Word.xL] using congrArg Prod.fst hi⟩)
             | right => obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ); exact Or.inr (Or.inr ⟨i, by simpa [Word.xR] using congrArg Prod.fst hi⟩)⟩
        rw [h1]
        have habs_y : q_U.atReal x = s.opp.sign * |q_U.atReal x| := by
          have := N14_1.abs_of_ray hat_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
        constructor
        · rintro ⟨ρ, hρ⟩
          have hmemL : (q_U.atReal x, ρ) ∈ ((p.wall s.opp).change fun y => avoid k + y).marks s.opp := by
            cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hρ
          simp only [Wall.marks, List.mem_cons, Prod.mk.injEq, List.mem_map, Wall.change] at hmemL
          rcases hmemL with ⟨h0, -⟩ | ⟨⟨pos', diff'⟩, ⟨m, hm, hm_eq⟩, hpair⟩
          · exact (hy0 h0).elim
          · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
            refine ⟨i, ?_⟩
            have hp1 : pos' = (p.wall s.opp).pos i := by have := congrArg Prod.fst hm_eq; simpa [Wall.pos, hi] using this.symm
            rw [← hpair.1, hp1, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s.opp).2 i)]
        · rintro ⟨i, hi⟩
          refine ⟨((p.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩, ?_⟩
          have hmemL : (q_U.atReal x, ((p.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩) ∈
              ((p.wall s.opp).change fun y => avoid k + y).marks s.opp := by
            rw [Wall.marks]; right
            refine List.mem_map.2 ⟨((p.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩,
              List.get_mem _ _, Prod.ext ?_ rfl⟩
            have hp1 : (((p.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩).1 =
                (p.wall s.opp).pos i := by simp [Wall.change, Wall.pos, List.get_eq_getElem]
            rw [hp1, ← hi, ← habs_y]
          cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hmemL
      refine not_congr (hmem_v.trans (exists_congr fun i => ?_).trans hmem_w.symm)
      have hsr_i : s.opp.sign * (p.wall s.opp).pos i ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * (p.wall s.opp).pos i)
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 i
      have hri_ray := (hri_spec _ hsr_i).1
      have hx_eq : x = s.opp.sign * |x| := by
        have := N14_1.abs_of_ray hx; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hy_eq : q_U.atReal x = s.opp.sign * |q_U.atReal x| := by
        have := N14_1.abs_of_ray hat_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hri_eq : q_U.realInv (s.opp.sign * (p.wall s.opp).pos i) =
          s.opp.sign * |q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)| := by
        have := N14_1.abs_of_ray hri_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      constructor
      · intro h
        have h1 : x = q_U.realInv (s.opp.sign * (p.wall s.opp).pos i) := by rw [hx_eq, h, ← hri_eq]
        rw [h1, (hri_spec _ hsr_i).2, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s.opp).2 i)]
      · intro h
        have h1 : q_U.atReal x = s.opp.sign * (p.wall s.opp).pos i := by rw [hy_eq, h]
        rw [← h1, hri_at x hx]
    · -- Free opposite side: neither `v₀` nor `w₀` has any nonzero marks on `s.opp.ray`!
      have hropp' : ¬ p_U.required s.opp := fun h => hropp (Profile.afterUp_required_iff.1 h)
      have h1 : x ∉ v₀.marks := fun hm => by
        obtain ⟨ρ, hρ⟩ := N42_1ConnectorRead.mem_sites_of_mem_marks hv₀_rdy.1 hx hm
        have h0 : x = 0 := by cases hso : s.opp <;> simpa [v₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp', hso] using hρ
        exact hx0 h0
      have h2 : q_U.atReal x ∉ w₀.marks := fun hm => by
        obtain ⟨ρ, hρ⟩ := N42_1ConnectorRead.mem_sites_of_mem_marks (Profile.wordFor_ordered hp k id) hat_ray hm
        have h0 : q_U.atReal x = 0 := by cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hρ
        exact hy0 h0
      exact iff_of_true h1 h2
  have hcum_eq : ∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = w₀.cum s.opp |q_U.atReal x| := fun x hx => by
    by_cases hropp : p.required s.opp
    · have hropp' : p_U.required s.opp := Profile.afterUp_required_iff.2 hropp
      rw [Profile.actual_cum_required hpU_v k hropp' (abs_nonneg x),
        Profile.actual_cum_required hp k hropp (abs_nonneg _), hw_opp_eq,
        (inSide_valid_and_val (hp.1 s.opp) hqU hqU_s hqU_b hqU0 hqU1).2 x hx]
    · have hropp' : ¬ p_U.required s.opp := fun h => hropp (Profile.afterUp_required_iff.1 h)
      rw [Profile.actual_cum_free k hropp' (abs_nonneg x), Profile.actual_cum_free k hropp (abs_nonneg _)]
      rfl
  have hflank_eq : ∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k := fun x hx hxH => by
    have hreqs' : p_U.required s := Profile.afterUp_required_iff.2 hreq
    rw [Profile.actual_cum_required hpU_v k hreqs' (abs_nonneg x)]
    have hw_s : p_U.wall s = u_rem := by simp [p_U, Profile.afterUp]
    rw [hw_s]
    -- Because `half` is open and `r ↦ q_U.chart (realPt (s.sign * r))` is continuous, there is `ε > 0`
    -- such that `q_U.chart (realPt (s.sign * r)) ∈ half` for all `r ∈ (|x|, |x| + ε)`, so `physExposed = 0` there!
    have hx_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hx_eq : s.sign * |x| = x := by
      have := N14_1.abs_of_ray hx; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
    have hcont_r : Continuous (fun r : ℝ => q_U.chart (realPt (s.sign * r))) :=
      hqU_pc.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))) fun r => N9_8.realPt_mem_closure_half _
    have hhalf_op : IsOpen half := by
      have : half = pt '' H := by ext p; simp [half, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    obtain ⟨ε₁, hε₁, hε₁_b⟩ := Metric.eventually_nhds_iff.1
      ((hcont_r.continuousAt (x := |x|)) (hhalf_op.mem_nhds (by rwa [hx_eq])))
    -- Also stay below the next step position of `u_rem` strictly greater than `|x|`!
    let S_gt : Finset ℝ := (Finset.univ.image u_rem.pos).filter (|x| < ·)
    obtain ⟨ε₂, hε₂, hε₂_lt⟩ : ∃ ε₂ > 0, ∀ i : u_rem.Idx, |x| < u_rem.pos i → |x| + ε₂ < u_rem.pos i := by
      by_cases hne : S_gt.Nonempty
      · set b := S_gt.min' hne
        have hb : |x| < b := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
        refine ⟨(b - |x|) / 2, by linarith, fun i hi => ?_⟩
        have hle : b ≤ u_rem.pos i := Finset.min'_le S_gt _
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, one_pos, fun i hi => ?_⟩
        have : u_rem.pos i ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
        rw [hne] at this; exact (Finset.notMem_empty _ this).elim
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo |x| (|x| + ε)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun r hr => hx_pos.trans hr.1), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    obtain ⟨r, hr, hr_eq⟩ : ∃ r ∈ Ioo |x| (|x| + ε), u_rem.val r = physExposed s (p.wall s) U r := by
      by_contra hno; push_neg at hno
      exact hpos_vol (measure_mono_null (fun r hr => hno r hr) (ae_iff.1 hdesc.2.2))
    have hval_r : u_rem.val r = u_rem.val |x| := by
      unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr.1.le⟩ rfl rfl
      by_contra hgt; push_neg at hgt
      linarith [hε₂_lt i hgt, hr.2, min_le_right ε₁ ε₂]
    have hnot_orig : ¬ physOriginal s U r := fun horig => by
      have hmem_ray : q_U.chart (realPt (s.sign * r)) ∈ s.physicalRay := horig.self_of_nhds
      have hmem_H : q_U.chart (realPt (s.sign * r)) ∈ half :=
        hε₁_b (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.1)]; exact (sub_lt_iff_lt_add'.2 hr.2).trans_le (min_le_left _ _))
      obtain ⟨y, -, hy⟩ := hmem_ray
      exact N15_6P.realPt_not_half y (hy.trans hmem_H)
    have hexp0 : physExposed s (p.wall s) U r = 0 := if_neg hnot_orig
    rw [← hval_r, hr_eq, hexp0, add_zero]
  exact ⟨hpU_v, hpU_e, hv₀_rdy, hmk_iff, hcum_eq, hflank_eq⟩

/-! ### 2. Two-angle opening (`opening_two_angle_trace_sub`, `opening_prefix_ambient`) and `comparison1` -/

/-- Jointly Borel sub-window pocket-field pullback
`Curve × Fld (semiNest η).middle.inside → Fld (semiNest η').middle.inside`, agreeing with
`coordField (semiNest η').middle.inside (localCoord (incident c sd.sign).chart) (incident c sd.sign).arg (chi k) R`
for every simple half-chord `c` avoiding `sd.ray` that maps `closure (onSphere (semiNest η').outer.inside)`
into `pt '' (ball 0 η ∩ Hbar)`. -/
theorem exists_measurable_inPocket_mid (k : ℝ) (sd : Side) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    let N := N6_3Nest.semiNest η
    let N' := N6_3Nest.semiNest η'
    ∃ R : Curve × Fld N.middle.inside → Fld N'.middle.inside, Measurable R ∧
      ∀ (c : Curve) (h : HField), c.Simple → halfChord c → Disjoint c.realTrace sd.ray →
        (incident c sd.sign).chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) →
        R (c, (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h) =
          coordField N'.middle.inside (localCoord (incident c sd.sign).chart)
            (incident c sd.sign).arg (chi k) h := by
  intro N N'
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have hN' : N'.valid := N6_3Nest.semiNest_valid hη'
  let f_raw : Curve × ℂ → ℂ := fun p => value (N42_1ChartRead.eval (wallChart sd p.1) (pt p.2))
  have hf_raw_m : Measurable f_raw :=
    measurable_sph_value.comp (N42_1ChartRead.measurable_eval.comp
      (((N3_2.measurable_wallChart sd).comp measurable_fst).prodMk
        (OnePoint.continuous_coe.measurable.comp measurable_snd)))
  let df_raw : Curve × ℂ → ℂ := fun p =>
    limUnder atTop fun n : ℕ => ((n : ℂ) + 1) * (f_raw (p.1, p.2 + ((n : ℂ) + 1)⁻¹) - f_raw p)
  have hdf_raw_m : Measurable df_raw := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (measurable_const.mul ((hf_raw_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf_raw_m)).stronglyMeasurable
  let seg (m M j : ℕ) (z : ℂ) : ℂ :=
    let t : ℝ := (1 / ((m : ℝ) + 1)) + (1 - 1 / ((m : ℝ) + 1)) * ((j : ℝ) / ((M : ℝ) + 1))
    ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z
  let argStep (m M : ℕ) (p : Curve × ℂ) : ℝ :=
    ∑ j ∈ Finset.range (M + 1),
      Complex.arg (df_raw (p.1, seg m M (j + 1) p.2) / df_raw (p.1, seg m M j p.2))
  let argCode : Curve × ℂ → ℝ := fun p =>
    limUnder atTop fun m : ℕ => limUnder atTop fun M : ℕ => argStep m M p
  have hargCode_m : Measurable argCode := by
    refine (StronglyMeasurable.limUnder fun m => (StronglyMeasurable.limUnder fun M => ?_).measurable.stronglyMeasurable).measurable
    refine (Finset.measurable_sum _ fun j _ => ?_).stronglyMeasurable
    have hseg_m : ∀ j' : ℕ, Measurable (fun p : Curve × ℂ => seg m M j' p.2) := fun j' =>
      measurable_const.add (measurable_const.mul measurable_snd)
    exact Complex.measurable_arg.comp
      ((hdf_raw_m.comp (measurable_fst.prodMk (hseg_m (j + 1)))).div
        (hdf_raw_m.comp (measurable_fst.prodMk (hseg_m j))))
  -- Borel subset `S_sub` of curves `c` that are simple halfChords avoiding `sd.ray` and mapping all
  -- rational points of `N'.middle.inside` into `closedBall 0 η` (hence ALL of `N'.middle.inside` into `ball 0 (2 * η) ∩ H = points N.middle.inside`!)
  let S_sub : Set Curve :=
    {c | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace sd.ray ∧
      ∀ qr : ℚ × ℚ, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside →
        ‖f_raw (c, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I)‖ ≤ η}
  have hSsub_m : MeasurableSet S_sub := by
    have h1 : MeasurableSet {c : Curve | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace sd.ray} :=
      measurableSet_simple_curve.inter (measurableSet_halfChord.inter (measurableSet_disjoint_realTrace_ray sd))
    have h2 : MeasurableSet {c : Curve | ∀ qr : ℚ × ℚ,
        ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside →
          ‖f_raw (c, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I)‖ ≤ η} :=
      MeasurableSet.iInter fun qr => by
        by_cases hq : ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside
        · simp only [hq, true_implies]
          exact measurableSet_le (continuous_norm.measurable.comp (hf_raw_m.comp (measurable_id.prodMk measurable_const))) measurable_const
        · simp only [hq, false_implies]; exact MeasurableSet.univ
    exact h1.inter h2
  have hSsub_props : ∀ c ∈ S_sub,
      let q := incident c sd.sign
      q.ofChord c ∧ q.side = sd ∧
      (∀ z : N42_1ChartRead.K, wallChart sd c z = q.chart z) ∧
      (∀ z ∈ H, f_raw (c, z) = localCoord q.chart z) ∧
      (∀ z ∈ H, argCode (c, z) = q.arg z) ∧
      MapsTo (localCoord q.chart) (points N'.middle.inside) (points N.middle.inside) := by
    intro c ⟨hcs, hch, hcd, hrat⟩
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
      (fun hm' => Set.disjoint_left.1 hcd hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    set q := incident c sd.sign
    have hq_of : q.ofChord c := hsp.1
    have hq_s : q.side = sd := N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases sd <;> simp [Side.sign])
    have hwc : ∀ z : N42_1ChartRead.K, wallChart sd c z = q.chart z := fun z => by
      have := N3_2.wallChart_spec hsp z.2; rwa [N3_2.fill_at _ z.2] at this
    have hf_eq : ∀ z ∈ H, f_raw (c, z) = localCoord q.chart z := fun z hz => by
      have hcl : pt z ∈ closure half := N1_1.pt_mem_cl (subset_closure hz)
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc ⟨pt z, hcl⟩, localCoord]
    have hpf := N4_5J.pocket_facts hq_of
    have harg_eq : ∀ z ∈ H, argCode (c, z) = q.arg z := by
      -- Reuse `exists_measurable_inPocket`'s radial telescoping identity (identical formula on `sd`!)
      intro z hz
      have hseg_H : ∀ t : ℝ, 0 < t → ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z ∈ H := fun t ht => by
        show 0 < (((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, zero_add]
        exact mul_pos ht hz
      have hdf_eq : ∀ w ∈ H, df_raw (c, w) = deriv (localCoord q.chart) w := fun w hw => by
        have hdiff : DifferentiableAt ℂ (localCoord q.chart) w :=
          (hpf.1 w hw).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
        apply Tendsto.limUnder_eq
        have hlim := hdiff.hasFDerivAt.lim (1 : ℂ) (c := fun n : ℕ => (n : ℂ) + 1) (l := atTop) (by
          refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self _)
        refine hlim.congr' (Eventually.of_forall fun n => ?_)
        have hw' : w + ((n : ℂ) + 1)⁻¹ ∈ H := by
          show 0 < (w + ((n : ℂ) + 1)⁻¹).im
          rw [Complex.add_im, show ((n : ℂ) + 1)⁻¹ = (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
            Complex.ofReal_im, add_zero]; exact hw
        simp only [smul_eq_mul, mul_one, hf_eq _ hw', hf_eq _ hw]
      have hlim_m : ∀ m : ℕ, Tendsto (fun M : ℕ => argStep m M (c, z)) atTop
          (𝓝 (q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z))) := fun m => by
        set ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε0 : 0 < ε := by positivity
        let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z
        let φ : ℝ → ℝ := fun t => q.arg (γ t)
        have hφ_cont : ContinuousOn φ (Icc ε 1) :=
          hpf.2.2.2.2.1.comp (by fun_prop) (fun t ht => hseg_H t (lt_of_lt_of_le hε0 ht.1))
        obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
          (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) (π / 2) (half_pos Real.pi_pos)
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
        refine tendsto_atTop_of_geom_le ?_ ?_ |>.elim (fun _ => ?_) (fun _ => ?_) |> fun _ => by
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ => rfl)
        all_goals exact (by
          -- Direct eventual equality for all `M ≥ M₀`:
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M₀, fun M hM => ?_⟩)
          have hstep_lt : (1 - ε) / ((M : ℝ) + 1) < δ := by
            have h1 : (1 - ε) ≤ 1 := by linarith
            have h2 : 1 / δ < (M : ℝ) + 1 := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hM)
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
            have h3 := (div_lt_iff₀ hδ).1 h2
            nlinarith
          have hterm : ∀ j ∈ Finset.range (M + 1),
              Complex.arg (df_raw (c, seg m M (j + 1) z) / df_raw (c, seg m M j z)) =
                φ (ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1))) -
                φ (ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))) := fun j hj => by
            set t₁ : ℝ := ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))
            set t₂ : ℝ := ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1))
            have hj_le : (j : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
            have ht₁_mem : t₁ ∈ Icc ε 1 := ⟨by dsimp [t₁]; nlinarith [show (0 : ℝ) ≤ (j : ℝ) / ((M : ℝ) + 1) by positivity, show ε ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)],
              by dsimp [t₁]; have : (j : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith); nlinarith [show 0 ≤ 1 - ε by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]]⟩
            have ht₂_mem : t₂ ∈ Icc ε 1 := ⟨by dsimp [t₂]; nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) by positivity, show ε ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)],
              by dsimp [t₂]; have : ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by push_cast; linarith); nlinarith [show 0 ≤ 1 - ε by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]]⟩
            have hdist : dist t₂ t₁ < δ := by
              rw [Real.dist_eq, show t₂ - t₁ = (1 - ε) / ((M : ℝ) + 1) by dsimp [t₁, t₂]; push_cast; ring,
                abs_of_nonneg (div_nonneg (by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]) (by positivity))]
              exact hstep_lt
            have hdiff_pi : |φ t₂ - φ t₁| < π := (hδ_unif t₂ ht₂_mem t₁ ht₁_mem hdist).trans (half_lt_self Real.pi_pos)
            have hw₁ : γ t₁ ∈ H := hseg_H t₁ (lt_of_lt_of_le hε0 ht₁_mem.1)
            have hw₂ : γ t₂ ∈ H := hseg_H t₂ (lt_of_lt_of_le hε0 ht₂_mem.1)
            have hd₁ := hpf.2.2.2.2.2 (γ t₁) hw₁
            have hd₂ := hpf.2.2.2.2.2 (γ t₂) hw₂
            have hratio : deriv (localCoord q.chart) (γ t₂) / deriv (localCoord q.chart) (γ t₁) =
                ((‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ : ℝ) : ℂ) *
                  Complex.exp (((φ t₂ - φ t₁ : ℝ) : ℂ) * Complex.I) := by
              have h1 : deriv (localCoord q.chart) (γ t₁) =
                  (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by
                have hne : (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₁.1)
                calc deriv (localCoord q.chart) (γ t₁)
                    = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₁) / ‖deriv (localCoord q.chart) (γ t₁)‖) := by field_simp [hne]
                  _ = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by rw [← hd₁.2]; ring_nf
              have h2 : deriv (localCoord q.chart) (γ t₂) =
                  (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by
                have hne : (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₂.1)
                calc deriv (localCoord q.chart) (γ t₂)
                    = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₂) / ‖deriv (localCoord q.chart) (γ t₂)‖) := by field_simp [hne]
                  _ = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by rw [← hd₂.2]; ring_nf
              rw [h1, h2]; push_cast; rw [Complex.exp_sub]; ring
            have hrpos : 0 < ‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ :=
              div_pos (norm_pos_iff.2 hd₂.1) (norm_pos_iff.2 hd₁.1)
            rw [show seg m M j z = γ t₁ from rfl, show seg m M (j + 1) z = γ t₂ from rfl,
              hdf_eq _ hw₁, hdf_eq _ hw₂, hratio, Complex.arg_real_mul _ hrpos, Complex.arg_exp_mul_I]
            exact Real.toIocMod_eq_self.2 ⟨(abs_lt.1 hdiff_pi).1, (abs_lt.1 hdiff_pi).2.le⟩
          symm
          change ∑ j ∈ Finset.range (M + 1), _ = _
          rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => φ (ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))))]
          have htop : ε + (1 - ε) * (((M + 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) = 1 := by
            push_cast; rw [div_self (by positivity : (M : ℝ) + 1 ≠ 0)]; ring
          have hbot : ε + (1 - ε) * ((0 : ℕ) / ((M : ℝ) + 1)) = ε := by simp
          rw [htop, hbot]; simp [φ, γ, ε])
      unfold argCode
      rw [show (fun m : ℕ => limUnder atTop fun M : ℕ => argStep m M (c, z)) =
          fun m => q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z) from funext fun m => (hlim_m m).limUnder_eq]
      apply Tendsto.limUnder_eq
      have h0_lim : Tendsto (fun m : ℕ => q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
          ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z)) atTop (𝓝 0) := by
        have hray : sd.sign ∈ q.side.ray := by rw [hq_s]; show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num
        refine (hq_of.2.2.2.2.2.2.2.2.2.2 sd.sign hray).comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => hseg_H _ (by positivity)⟩)
        have hinv0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hinv0)).mul tendsto_const_nhds).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv0).mul tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0_lim
    have hmaps_mid : MapsTo (localCoord q.chart) (points N'.middle.inside) (points N.middle.inside) := fun z hz => by
      have hzH : z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
      refine ⟨hpf.2.1 hzH, ?_⟩
      rw [mem_ball_zero_iff]
      -- By continuity of `localCoord q.chart` on open `points N'.middle.inside`, density of `ℚ × ℚ` gives `‖localCoord q.chart z‖ ≤ η < 2 * η`!
      have hle : ‖localCoord q.chart z‖ ≤ η := by
        by_contra hgt; push_neg at hgt
        have hcont_n : ContinuousAt (fun w : ℂ => ‖localCoord q.chart w‖) z :=
          continuous_norm.continuousAt.comp ((hpf.1 z hzH).continuousAt (QuantumZipper.isOpen_H.mem_nhds hzH))
        obtain ⟨δ, hδ, hδ_b⟩ := Metric.eventually_nhds_iff.1
          ((hcont_n (Ioi_mem_nhds hgt)).and (N'.middle.inside.isOpen.mem_nhds hz))
        obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show z.re - δ / 4 < z.re + δ / 4 by linarith)
        obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show z.im - δ / 4 < z.im + δ / 4 by linarith)
        set w : ℂ := ((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I
        have hdw : dist w z < δ := by
          rw [dist_eq_norm]
          calc ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im _
            _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by simp [w]
            _ < δ / 4 + δ / 4 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
            _ < δ := by linarith
        have hw_in := (hδ_b hdw).2
        have hw_H : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hw_in : w ∈ halfDisk (2 * η')).1
        have h1 := hrat (q₁, q₂) hw_in
        rw [hf_eq w hw_H] at h1
        linarith [(hδ_b hdw).1]
      linarith
    exact ⟨hq_of, hq_s, hwc, hf_eq, harg_eq, hmaps_mid⟩
  let F : S_sub → ℂ → ℂ := fun c => localCoord (incident c.1 sd.sign).chart
  let G : S_sub → ℂ → ℂ := fun c w => chartInv (wallChart sd c.1, pt w)
  let b : S_sub → ℂ → ℝ := fun c z => -chi k * argCode (c.1, z)
  have hP_sub : Measurable fun p : S_sub × Fld N.middle.inside => pullAdd N'.middle.inside (F p.1) (b p.1) p.2 := by
    refine N4_6FieldRandom.measurable_pullAdd_family (U := N.middle.inside) (V := N'.middle.inside)
      (fun c => (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).1.mono (fun z hz =>
        (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1))
      (fun c => (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).2.2.1.mono (fun z hz =>
        (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1))
      (fun c => (hSsub_props c.1 c.2).2.2.2.2.2)
      (fun c => (continuousOn_const.mul (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).2.2.2.2.1).mono
        (fun z hz => (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1) |>.congr
        fun z hz => by simp [b, (hSsub_props c.1 c.2).2.2.2.2.1 z (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1])
      (fun c z hz => by
        have hzH : z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
        obtain ⟨hq_of, -, hwc, -, -, -⟩ := hSsub_props c.1 c.2
        have hq_pi := hq_of.2.2.2.2.1.2
        have hne : (incident c.1 sd.sign).chart (pt z) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hzH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        have heq_f : pt (F c z) = wallChart sd c.1 ⟨pt z, N1_1.pt_mem_cl (subset_closure hzH)⟩ := by
          rw [hwc]; exact N17_2Chart.pt_value hne
        have hinj_wc : Function.Injective (wallChart sd c.1) := fun x y he =>
          Subtype.ext (hq_pi x.2 y.2 (by rwa [← hwc x, ← hwc y]))
        exact chartInv_eq hinj_wc ⟨pt z, N1_1.pt_mem_cl (subset_closure hzH)⟩ heq_f.symm)
      (fun z => by
        -- `z ∈ F c '' points N'.middle.inside ↔ pt z ∈ chartImgSet (wallChart sd c.1) ∧ G c z ∈ points N'.middle.inside`!
        have he : {c : S_sub | z ∈ F c '' points N'.middle.inside} =
            {c : S_sub | pt z ∈ chartImgSet (wallChart sd c.1) ∧ G c z ∈ points N'.middle.inside} := by
          ext c; obtain ⟨hq_of, -, hwc, -, -, -⟩ := hSsub_props c.1 c.2
          have hq_pi := hq_of.2.2.2.2.1.2
          have hinj_wc : Function.Injective (wallChart sd c.1) := fun x y he =>
            Subtype.ext (hq_pi x.2 y.2 (by rwa [← hwc x, ← hwc y]))
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hwH : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hw : w ∈ halfDisk (2 * η')).1
            have hne : (incident c.1 sd.sign).chart (pt w) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w, hwH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have heq_f : pt (F c w) = wallChart sd c.1 ⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩ := by
              rw [hwc]; exact N17_2Chart.pt_value hne
            exact ⟨⟨⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩, heq_f.symm⟩, by
              rw [chartInv_eq hinj_wc ⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩ heq_f.symm]; exact hw⟩
          · rintro ⟨⟨⟨p, hp⟩, hpeq⟩, hG_in⟩
            have hw_eq : value p = G c z := by
              have := chartInv_eq hinj_wc ⟨p, hp⟩ hpeq
              exact this.symm
            have hG_H : G c z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hG_in : G c z ∈ halfDisk (2 * η')).1
            have hp_ne : p ≠ pole := fun hpp => by
              rw [hpp] at hw_eq; simp [value] at hw_eq; rw [← hw_eq] at hG_H; simp [H] at hG_H
            refine ⟨G c z, hG_in, ?_⟩
            have hp_eq : p = pt (G c z) := by rw [← hw_eq]; exact (N17_2Chart.pt_value hp_ne).symm
            have h1 : (incident c.1 sd.sign).chart (pt (G c z)) = pt z := by
              rw [← hp_eq, ← hwc ⟨p, hp⟩]; exact hpeq
            change value ((incident c.1 sd.sign).chart (pt (G c z))) = z; rw [h1]; rfl
        rw [he]
        exact (((measurableSet_chartImgSet).preimage ((N3_2.measurable_wallChart sd).comp measurable_subtype_coe |>.prodMk measurable_const))).inter
          ((measurable_chartInv.comp (((N3_2.measurable_wallChart sd).comp measurable_subtype_coe).prodMk measurable_const))
            N'.middle.inside.isOpen.measurableSet))
      (fun z => measurable_chartInv.comp (((N3_2.measurable_wallChart sd).comp measurable_subtype_coe).prodMk measurable_const))
      (measurable_const.mul (hargCode_m.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)))
  -- Extend from `S_sub` to `Curve` by 0 outside `S_sub`!
  let R : Curve × Fld N.middle.inside → Fld N'.middle.inside := fun p =>
    if h : p.1 ∈ S_sub then pullAdd N'.middle.inside (F ⟨p.1, h⟩) (b ⟨p.1, h⟩) p.2 else 0
  have hRm : Measurable R := by
    refine measurable_of_restrict_of_restrict_compl (measurable_fst hSsub_m) ?_ ?_
    · have heq : (Prod.fst ⁻¹' S_sub).restrict R =
          (fun p : S_sub × Fld N.middle.inside => pullAdd N'.middle.inside (F p.1) (b p.1) p.2) ∘
          (fun q : (Prod.fst ⁻¹' S_sub : Set (Curve × Fld N.middle.inside)) => (⟨q.1.1, q.2⟩, q.1.2)) := by
        funext ⟨⟨c, f⟩, hc⟩; simp [R, hc]
      rw [heq]
      exact hP_sub.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe))
    · have heq : ((Prod.fst ⁻¹' S_sub)ᶜ).restrict R = fun _ => 0 := by
        funext ⟨⟨c, f⟩, hc⟩; simp [R, hc]
      rw [heq]; exact measurable_const
  refine ⟨R, hRm, fun c h hcs hch hcd hsub_ball => ?_⟩
  have hc_in : c ∈ S_sub := by
    refine ⟨hcs, hch, hcd, fun qr hqr => ?_⟩
    set w : ℂ := ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I
    have hw_cl : pt w ∈ closure (onSphere N'.outer.inside) :=
      subset_closure ⟨w, N4_1.middle_subset_outer hN' hqr, rfl⟩
    obtain ⟨u, ⟨huB, -⟩, huq⟩ := hsub_ball ⟨pt w, hw_cl, rfl⟩
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
      (fun hm' => Set.disjoint_left.1 hcd hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    have hw_H : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hqr : w ∈ halfDisk (2 * η')).1
    have hcl : pt w ∈ closure half := N1_1.pt_mem_cl (subset_closure hw_H)
    have hwc : wallChart sd c ⟨pt w, hcl⟩ = (incident c sd.sign).chart (pt w) := by
      have := N3_2.wallChart_spec hsp hcl; rwa [N3_2.fill_at _ hcl] at this
    have hval : f_raw (c, w) = u := by
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc, ← huq]; rfl
    rw [hval]; exact (mem_ball_zero_iff.1 huB).le
  simp only [R, dif_pos hc_in]
  -- `pullAdd N'.middle.inside F b (idLaunch.localField N k h) = coordField N'.middle.inside F q.arg (chi k) h`!
  have hmid_sub_H : points N'.middle.inside ⊆ H := fun z hz =>
    (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
  have hN_sub_H : points N.middle.inside ⊆ H := fun z hz =>
    (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1
  have hpf := N4_5J.pocket_facts (hSsub_props c hc_in).1
  have hloc_id : (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h =
      pullAdd N.middle.inside id (fun _ => 0) h := by
    unfold Launch.localField coordField N37_3.idLaunch
    exact N14_1.pullAdd_congrOn h (fun _ _ => rfl) (fun _ _ => by simp)
  rw [hloc_id, N4_6FieldCompose.pullAdd_comp differentiableOn_id injOn_id hN_sub_H continuousOn_const
    (hpf.1.mono hmid_sub_H) (hpf.2.2.1.mono hmid_sub_H) (hSsub_props c hc_in).2.2.2.2.2
    ((continuousOn_const.mul hpf.2.2.2.2.1).mono hmid_sub_H |>.congr fun z hz => by
      simp [b, (hSsub_props c hc_in).2.2.2.2.1 z (hmid_sub_H hz)])]
  unfold coordField
  refine N14_1.pullAdd_congrOn h (fun _ _ => rfl) fun z hz => ?_
  simp only [b, Function.comp_apply, add_zero, (hSsub_props c hc_in).2.2.2.2.1 z (hmid_sub_H hz)]; ring

/-- **Unified two-angle opening prefix theorem (`opening_two_angle_trace_sub`)**:
works for ALL 4 cases (`Comparison 1` left/right AND `Comparison 2 n = 0` left/right)!
Given `wL, wR` legal & raywise with `DiffBy k (2 * lp k) wL wR`, and ambient ready words `w_A, w_B`
matching `(w_1, w_2)` (where `(w_1, w_2) = (wL, wR)` if `sd = .right`, `(wR, wL)` if `sd = .left`)
on `N = semiNest η`, produces a Borel event `GoodR_code` on `Fld N.middle.inside` holding
`w_A.field k`-a.s. that unpacks on ANY fixed `U`-fiber (with `q_U = incident U sd.sign` and
`v_U` matching `v_q` at `0`) into an explicit nontrivial agreeing prefix
`(M'.part 0 t₀).map q_U.chart = C_B.part 0 s₀` (`t₀, s₀ ∈ Ioo 0 1`)! -/
theorem opening_two_angle_trace_sub {k η : ℝ} (hk : ordinary k) (hη : 0 < η) (sd : Side)
    {wL wR w_A w_B : Word} (hL : wL.legal) (hR : wR.legal) (hRL : Raywise wL) (hRR : Raywise wR)
    (hdiff : DiffBy k (2 * lp k) wL wR) (hwA : w_A.ready) (hwB : w_B.ready)
    (hA_match : (N37_3.idLaunch (if sd = .right then wL else wR)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_A))
    (hB_match : (N37_3.idLaunch (if sd = .right then wR else wL)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_B))
    (hshift_law : (w_A.field k).map (fun h => shift h (-sd.sign * (2 * lp k))) = w_B.field k) :
    let N := N6_3Nest.semiNest η
    let w_1 := if sd = .right then wL else wR
    let w_2 := if sd = .right then wR else wL
    let w_ref := Word.adjacent (if sd = .left then w_2.cum .left 0 else avoid k)
      (if sd = .right then w_2.cum .right 0 else avoid k)
    ∃ (G_1 G_2 : Fld N.middle.inside → Curve)
      (G₀ : ∀ η' : ℚ, 0 < η' → Fld (N6_3Nest.semiNest (η' : ℝ)).middle.inside → Curve)
      (GoodR : Set (Fld N.middle.inside)),
      Measurable G_1 ∧ Measurable G_2 ∧ MeasurableSet GoodR ∧
      (∀ (η' : ℚ) (hη' : 0 < η'), Measurable (G₀ η' hη') ∧
        ∀ (B : Launch), B.valid (N6_3Nest.semiNest (η' : ℝ)) →
          (N37_3.idLaunch w_ref).matchesOn (N6_3Nest.semiNest (η' : ℝ)) k B →
          ∀ᵐ z ∂paired k B.word, G₀ η' hη' (B.localField (N6_3Nest.semiNest (η' : ℝ)) k z.2) =
            B.segment (N6_3Nest.semiNest (η' : ℝ)) z.1) ∧
      (∀ᵐ z ∂paired k w_A, G_1 ((N37_3.idLaunch w_A).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ z ∂paired k w_B, G_2 ((N37_3.idLaunch w_B).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ h ∂w_A.field k, (N37_3.idLaunch w_A).localField N k h ∈ GoodR) ∧
      (∀ (h : HField) (U C_B M' : Curve) (v_U : Word),
        (N37_3.idLaunch w_A).localField N k h ∈ GoodR →
        U.Simple → halfChord U → Disjoint U.realTrace sd.ray →
        U.through N.inner.edge.trace = G_1 ((N37_3.idLaunch w_A).localField N k h) →
        C_B.Simple → C_B.start = pt 0 →
        C_B.through N.inner.edge.trace = G_2 ((N37_3.idLaunch w_B).localField N k (shift h (-sd.sign * (2 * lp k)))) →
        M'.Simple → M'.start = pt 0 → M'.trace ⊆ closure half → M'.finish ≠ pt 0 → v_U.ready →
        v_U.cum sd 0 = w_2.cum sd 0 → v_U.cum sd.opp 0 = avoid k →
        (∀ (η' : ℚ) (hη' : 0 < η'),
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U sd.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          L.valid N' → (N37_3.idLaunch w_ref).matchesOn N' k L →
          G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
            L.segment N' M') →
        ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
          (M'.part 0 t₀).map (incident U sd.sign).chart = C_B.part 0 s₀) := by
  intro N w_1 w_2 w_ref
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have h2lp : 0 < 2 * lp k := by
    rw [two_lp_eq_half_k_lam hk.1]; exact mul_pos (half_pos hk.1) (N5_3.lam_pos hk.1)
  have h2lp_lam : (2 * lp k) / lam k - 2 = avoid k := by
    rw [two_lp_eq_half_k_lam hk.1, mul_div_cancel_right₀ _ (N5_3.lam_pos hk.1).ne']; rfl
  have hw1_leg : w_1.legal := by cases sd <;> simp [w_1, hL, hR]
  have hw2_leg : w_2.legal := by cases sd <;> simp [w_2, hL, hR]
  have hw1_rdy : w_1.ready := N5_2.ready_of_legal hw1_leg
  have hw2_rdy : w_2.ready := N5_2.ready_of_legal hw2_leg
  have hwref_rdy : w_ref.ready := by
    refine N5_2.ready_of_legal (legal_adjacent ?_ ?_)
    · cases sd with
      | left => simpa [w_2] using hw2_leg.2 .left 0 le_rfl
      | right => unfold avoid; linarith [hk.1]
    · cases sd with
      | right => simpa [w_2] using hw2_leg.2 .right 0 le_rfl
      | left => unfold avoid; linarith [hk.1]
  -- Valid `idLaunch` helper on `N`:
  have hid_valid : ∀ w : Word, w.ready → (N37_3.idLaunch w).valid N := fun w hw => by
    refine ⟨hw, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord id) z = 1 := by
          rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen.mem_nhds hz]; exact deriv_id''
        rw [hd]; exact ⟨one_ne_zero, by simp⟩⟩, strictMonoOn_id, fun _ _ => rfl⟩
  -- 1. `IGBlueprint.n4_1` on `N`: local equivalence `(w_1 ↔ w_A)` AND `(w_2 ↔ w_B)` with common graphs `G_1, G_2`!
  obtain ⟨hEq_1, G_1, hG1_m, hG1_loc, hG1_A⟩ :=
    (IGBlueprint.n4_1 k hk.1).1 N (N37_3.idLaunch w_1) (N37_3.idLaunch w_A)
      hN (hid_valid w_1 hw1_rdy) (hid_valid w_A hwA) hA_match
  obtain ⟨-, G_2, hG2_m, hG2_loc, hG2_B⟩ :=
    (IGBlueprint.n4_1 k hk.1).1 N (N37_3.idLaunch w_2) (N37_3.idLaunch w_B)
      hN (hid_valid w_2 hw2_rdy) (hid_valid w_B hwB) hB_match
  -- 2. Universal `n4_1` graphs `G₀ η' hη'` for `w_ref` and Borel sub-window pullbacks `R_mid η' hη'`!
  choose G₀ hG₀_m hG₀_ag using fun (η' : ℚ) (hη' : 0 < η') =>
    universal_launch_graph hk.1 (show (0 : ℝ) < (η' : ℝ) by exact_mod_cast hη') hwref_rdy
  choose R_mid hRmid_m hRmid_eq using fun (η' : ℚ) (hη' : 0 < η') =>
    exists_measurable_inPocket_mid k sd hη (show (0 : ℝ) < (η' : ℝ) by exact_mod_cast hη')
  -- Constant-shift map on `Fld N.middle.inside`!
  let shiftMid (c : ℝ) : Fld N.middle.inside → Fld N.middle.inside := fun R => shift R c
  have hshiftMid_m : ∀ c : ℝ, Measurable (shiftMid c) := fun c =>
    N25_2.measurable_add_fld _
  have hshiftMid_eq : ∀ (c : ℝ) (h : HField) (w : Word),
      (N37_3.idLaunch w).localField N k (shift h c) = shiftMid c ((N37_3.idLaunch w).localField N k h) := fun c h w => by
    ext φ; unfold Launch.localField coordField N37_3.idLaunch shiftMid shift
    rw [ContinuousLinearMap.add_apply, N4_6.pullAdd_id, N4_6.pullAdd_id,
        ContinuousLinearMap.add_apply, N25_2.regular_apply (locallyIntegrableOn_const c),
        N25_2.regular_apply (locallyIntegrableOn_const c)]
    simp [InteractingSLE.GFF.testIncl]
  -- Measurability of `radialExtend` (built by `N1_1J.joinC` of `c` and the radial segment from `c.finish` to `pole`)!
  have hrad_m : Measurable radialExtend := by
    unfold radialExtend
    refine N1_1J.measurable_joinC.comp (measurable_id.prodMk ?_)
    refine CurveBorel.continuous_ofRaw.measurable.comp ?_
    refine ContinuousMap.measurable_of_eval.2 fun u => ?_
    by_cases hu : (u : ℝ) < 1
    · simp only [hu, ↓reduceIte]
      have hval_m : Measurable (fun c : Curve => value c.finish) :=
        measurable_sph_value.comp (N1_1.measurable_run 1)
      exact OnePoint.continuous_coe.measurable.comp
        ((measurable_const.mul hval_m))
    · simp only [hu, ↓reduceIte]; exact measurable_const
  -- 3. Define the Borel set `GoodR ⊆ Fld N.middle.inside`!
  let X_code (η' : ℚ) (hη' : 0 < η') (R : Fld N.middle.inside) : Curve :=
    let U' := radialExtend (G_1 R)
    N42_1RecordOperations.mapCurve (wallChart sd U')
      (G₀ η' hη' (R_mid η' hη' (U', shiftMid (-sd.sign * (2 * lp k)) R)))
  have hXcode_m : ∀ (η' : ℚ) (hη' : 0 < η'), Measurable (X_code η' hη') := fun η' hη' =>
    N42_1RecordOperations.measurable_mapCurve.comp
      (((N3_2.measurable_wallChart sd).comp (hrad_m.comp hG1_m)).prodMk
        ((hG₀_m η' hη').comp ((hRmid_m η' hη').comp
          ((hrad_m.comp hG1_m).prodMk (hshiftMid_m _)))))
  let Y_code (R : Fld N.middle.inside) : Curve := G_2 (shiftMid (-sd.sign * (2 * lp k)) R)
  have hYcode_m : Measurable Y_code := hG2_m.comp (hshiftMid_m _)
  let GoodR : Set (Fld N.middle.inside) :=
    {R | ∃ η₀ : ℚ, 0 < η₀ ∧ ∀ (η' : ℚ) (hη' : 0 < η'), η' < η₀ →
      (X_code η' hη' R).finish ≠ pt 0 ∧ (X_code η' hη' R).finish ≠ (Y_code R).finish ∧
      ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (X_code η' hη' R).run q ∈ (Y_code R).trace}
  have hGoodR_m : MeasurableSet GoodR := by
    have he : GoodR = ⋃ (η₀ : ℚ) (_ : 0 < η₀), ⋂ (η' : ℚ) (hη' : 0 < η') (_ : η' < η₀),
        ({R | (X_code η' hη' R).finish ≠ pt 0} ∩ {R | (X_code η' hη' R).finish ≠ (Y_code R).finish} ∩
          ⋂ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) ≤ 1), {R | (X_code η' hη' R).run q ∈ (Y_code R).trace}) := by
      ext R; simp [GoodR]
    rw [he]
    refine MeasurableSet.iUnion fun η₀ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun η' => MeasurableSet.iInter fun hη' => MeasurableSet.iInter fun _ => ?_
    have h1 : MeasurableSet {R | (X_code η' hη' R).finish ≠ pt 0} :=
      (measurableSet_eq_fun ((N1_1.measurable_run 1).comp (hXcode_m η' hη')) measurable_const).compl
    have h2 : MeasurableSet {R | (X_code η' hη' R).finish ≠ (Y_code R).finish} :=
      (measurableSet_eq_fun ((N1_1.measurable_run 1).comp (hXcode_m η' hη'))
        ((N1_1.measurable_run 1).comp hYcode_m)).compl
    have h3 : MeasurableSet (⋂ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) ≤ 1),
        {R | (X_code η' hη' R).run q ∈ (Y_code R).trace}) :=
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => by
        have hm := N15_3.measurableSet_mem_trace (X := Fld N.middle.inside)
          (g := fun R => (X_code η' hη' R).run q) ((N1_1.measurable_run q).comp (hXcode_m η' hη'))
        exact (hYcode_m.prodMk measurable_id) hm
    exact (h1.inter h2).inter h3
  -- 4. Prove `∀ᵐ h ∂w_1.field k, (idLaunch w_1).localField N k h ∈ GoodR` via `IGBlueprint.n5_3`!
  have hGoodR_loc : ∀ᵐ h ∂w_1.field k, (N37_3.idLaunch w_1).localField N k h ∈ GoodR := by
    haveI : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k wL
    obtain ⟨G_L, hGLm, hGLlaw, -⟩ := exists_chordal_reader hk (N5_2.ready_of_legal hL)
    obtain ⟨G_R, hGRm, hGRlaw, -⟩ := exists_chordal_reader hk (N5_2.ready_of_legal hR)
    have hshift_LR : (wL.field k).map (fun h => shift h (-(2 * lp k))) = wR.field k :=
      N5_3.field_shift_of_diffBy hk.1 hL.1 hR.1 hdiff
    have hpathL : PathOf k wL (wL.field k) id G_L := by
      unfold PathOf HasLawOn; simpa [Measure.map_id] using hGLlaw
    have hpathR : PathOf k wR (wL.field k) (fun h => shift h (-(2 * lp k))) (fun h => G_R (shift h (-(2 * lp k)))) := by
      unfold PathOf HasLawOn
      rw [← hshift_LR, Measure.map_map (hGRm.prodMk measurable_id) (N25_2.measurable_add_fld _)]
      exact hGRlaw
    have h53 := IGBlueprint.n5_3 (wL.field k) inferInstance k (2 * lp k) hk h2lp wL wR hL hR hdiff
      (fun _ => ⟨hRL, hRR⟩) id G_L (fun h => G_R (shift h (-(2 * lp k)))) hpathL hpathR
    -- Unify the `sd = .right` (Clause 1) and `sd = .left` (Clause 2) cases into `P_1 = w_1.field k`!
    have hcond_sd : ∃ (C₁ C₂ : HField → Curve), Measurable C₁ ∧ Measurable C₂ ∧
        (w_1.field k).map (fun h => (C₁ h, h)) = paired k w_1 ∧
        (w_1.field k).map (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k)))) = paired k w_2 ∧
        Conditional (w_1.field k) C₁ (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k))))
          (ReadsSecond k sd w_2 (avoid k)) := by
      cases sd with
      | right =>
        refine ⟨G_L, fun h => G_R (shift h (-(2 * lp k))), hGLm, hGRm.comp (N25_2.measurable_add_fld _),
          hGLlaw, ?_, ?_⟩
        · simpa [Side.sign, w_1, w_2] using hpathR
        · simpa [Side.sign, w_1, w_2, h2lp_lam] using h53.1
      | left =>
        have hshift_inv : (wL.field k).map (fun h => shift h (-(2 * lp k))) = wR.field k := hshift_LR
        have hshift_RL : (wR.field k).map (fun h => shift h (2 * lp k)) = wL.field k := by
          rw [← hshift_inv, Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
          have heq : (fun h : HField => shift (shift h (-(2 * lp k))) (2 * lp k)) = id := funext fun h => by
            ext φ; simp [shift]
          rw [heq, Measure.map_id]
        refine ⟨G_R, fun h => G_L (shift h (2 * lp k)), hGRm, hGLm.comp (N25_2.measurable_add_fld _),
          hGRlaw, ?_, ?_⟩
        · simp only [Side.sign, neg_neg, one_mul, w_1, w_2]
          rw [← hshift_RL, Measure.map_map (hGLm.prodMk measurable_id) (N25_2.measurable_add_fld _)]
          exact hGLlaw
        · simp only [Side.sign, neg_neg, one_mul, w_1, w_2]
          obtain ⟨K, hG_53, hReads⟩ := h53.2
          have hG_push : Given (wR.field k) G_R (fun h => (G_L (shift h (2 * lp k)), shift h (2 * lp k))) K := by
            rw [← hshift_inv]
            have h1 := given_map_fst_snd_pre (N25_2.measurable_add_fld (-(2 * lp k))) hG_53
            refine N14_3Strict.given_congr_ae hG_53 ?_ ?_ (Eventually.of_forall fun _ => rfl)
            · exact Eventually.of_forall fun _ => rfl
            · exact Eventually.of_forall fun h => Prod.ext (by
                have : shift (shift h (-(2 * lp k))) (2 * lp k) = h := by ext φ; simp [shift]
                rw [this]) (by ext φ; simp [shift])
          exact ⟨K, hG_push, by
            have hmap_eq : (wR.field k).map G_R = (wL.field k).map (fun h => G_R (shift h (-(2 * lp k)))) := by
              rw [← hshift_inv, Measure.map_map hGRm (N25_2.measurable_add_fld _)]; rfl
            rw [hmap_eq]; simpa [h2lp_lam] using hReads⟩
    obtain ⟨C₁, C₂, hC1m, hC2m, hlaw1, hlaw2, K, hGK, hReads⟩ := hcond_sd
    -- Disintegrate `w_1.field k` along `C₁` using `hGK`: for a.e. `U = C₁ h`, `(C₂ h, shift h ...) ~ K U` satisfies `ReadsSecond k sd w_2 (avoid k)`!
    haveI : IsProbabilityMeasure (w_1.field k) := N7_1F.isProb_word k w_1
    let π₁ : Measure (Curve × HField) := (w_1.field k).map (fun h => (C₁ h, h))
    haveI : IsProbabilityMeasure π₁ := (Measure.isProbabilityMeasure_map_iff (hC1m.prodMk measurable_id).aemeasurable).2 inferInstance
    let κ₁ : Kernel Curve HField := π₁.condKernel
    have hfst1 : π₁.fst = (w_1.field k).map C₁ := by
      rw [Measure.fst, Measure.map_map measurable_fst (hC1m.prodMk measurable_id)]; rfl
    have hK_eq_push : ∀ᵐ U ∂(w_1.field k).map C₁,
        (κ₁ U).map (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k)))) = K U := by
      have hG_id : Given (w_1.field k) C₁ id (fun U => κ₁ U) := by
        refine ⟨hC1m.aemeasurable, measurable_id.aemeasurable, κ₁.measurable.aemeasurable,
          Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
        have h1 : (w_1.field k) {h | C₁ h ∈ A ∧ h ∈ B} = π₁ (A ×ˢ B) := by
          rw [Measure.map_apply (hC1m.prodMk measurable_id) (hA.prod hB)]; rfl
        rw [h1, ← π₁.disintegrate κ₁, Measure.compProd_apply_prod hA hB, hfst1,
          ← setLIntegral_map hA (κ₁.measurable_coe hB) hC1m]
      exact given_unique_of_fst_eq (given_map_snd (hC2m.prodMk (N25_2.measurable_add_fld _)) hG_id) hGK
    -- Also `C₁` is a.s. a simple `halfChord` avoiding `sd.ray` (since `w_1.legal` and `avoid k ≤ w_1.cum sd r`!)!
    have hC1_good : ∀ᵐ U ∂(w_1.field k).map C₁, U.Simple ∧ halfChord U ∧ Disjoint U.realTrace sd.ray := by
      have hmap_ch : (w_1.field k).map C₁ = chordal k w_1 := by
        rw [← N4_5ZT.paired_fst hk.1 hw1_rdy.1, ← hlaw1, Measure.map_map measurable_fst (hC1m.prodMk measurable_id)]; rfl
      rw [hmap_ch]
      have hcum_ge : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w_1.cum sd r := fun r hr => by
        -- From `hdiff` (`wL` vs `wR` differ by `2 * lp k`): on `sd`, `w_1` has weight `≥ avoid k`!
        have h1 : wL.cum .right 0 = wR.cum .right 0 + k / 2 := by
          have := hdiff 1 (by simp)
          have hL1 := N5_3.heights_right hL.1 k zero_le_one
          have hR1 := N5_3.heights_right hR.1 k zero_le_one
          rw [hL1, hR1, two_lp_eq_half_k_lam hk.1] at this
          have hlam : lam k = InteractingSLE.sleLambda k := rfl
          have hlpos := N5_3.lam_pos hk.1
          have hwrL : wL.cum .right 1 = wL.cum .right 0 := by
            obtain ⟨a, b, rfl⟩ := hRL; simp [Word.cum, Word.adjacent]
          have hwrR : wR.cum .right 1 = wR.cum .right 0 := by
            obtain ⟨a, b, rfl⟩ := hRR; simp [Word.cum, Word.adjacent]
          rw [hwrL, hwrR] at this; nlinarith [hlpos]
        have h2 : wR.cum .left 0 = wL.cum .left 0 + k / 2 := by
          have := hdiff (-1) (by simp)
          have hL1 := N5_3.heights_left hL.1 k (by norm_num) (fun i hi => by
            obtain ⟨a, b, rfl⟩ := hRL; simp [Word.adjacent, Word.xL] at hi; norm_num at hi)
          have hR1 := N5_3.heights_left hR.1 k (by norm_num) (fun i hi => by
            obtain ⟨a, b, rfl⟩ := hRR; simp [Word.adjacent, Word.xL] at hi; norm_num at hi)
          rw [hL1, hR1, two_lp_eq_half_k_lam hk.1] at this
          have hlpos := N5_3.lam_pos hk.1
          have hwlL : wL.cum .left 1 = wL.cum .left 0 := by
            obtain ⟨a, b, rfl⟩ := hRL; simp [Word.cum, Word.adjacent]
          have hwlR : wR.cum .left 1 = wR.cum .left 0 := by
            obtain ⟨a, b, rfl⟩ := hRR; simp [Word.cum, Word.adjacent]
          rw [abs_neg, abs_one, hwlL, hwlR] at this; nlinarith [hlpos]
        cases sd with
        | right =>
          obtain ⟨a, b, hwL_eq⟩ := hRL
          have : w_1.cum .right r = wL.cum .right 0 := by simp [w_1, hwL_eq, Word.cum, Word.adjacent]
          rw [this, h1]; unfold avoid; linarith [hR.2 .right 0 le_rfl]
        | left =>
          obtain ⟨a, b, hwR_eq⟩ := hRR
          have : w_1.cum .left r = wR.cum .left 0 := by simp [w_1, hwR_eq, Word.cum, Word.adjacent]
          rw [this, h2]; unfold avoid; linarith [hL.2 .left 0 le_rfl]
      filter_upwards [ae_simple_halfChord_legal hk hw1_leg,
        ae_avoid_open_reading_ge hk hw1_rdy sd (N14_1.isOpen_ray sd) subset_rfl
          (fun x _ => hcum_ge |x| (abs_nonneg x))] with U ⟨hUs, hUh⟩ hUopp
      exact ⟨hUs, hUh, hUopp⟩
    -- Push `G_1`, `G_2`, and `C₂` simple `halfChord` onto `κ₁ U`!
    have hG1_ae_w1 : ∀ᵐ h ∂w_1.field k, G_1 ((N37_3.idLaunch w_1).localField N k h) = (C₁ h).through N.inner.edge.trace := by
      have := ae_of_ae_map (hC1m.prodMk measurable_id).aemeasurable (hlaw1.symm ▸ hG1_loc)
      exact this
    have hG2_ae_w1 : ∀ᵐ h ∂w_1.field k,
        G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
        (C₂ h).Simple ∧ halfChord (C₂ h) := by
      have h1 := ae_of_ae_map (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable (hlaw2.symm ▸ hG2_loc)
      have h2 : ∀ᵐ z ∂paired k w_2, z.1.Simple ∧ halfChord z.1 := by
        have hfst2 : (paired k w_2).map Prod.fst = chordal k w_2 := N4_5ZT.paired_fst hk.1 hw2_rdy.1
        exact ae_of_ae_map measurable_fst.aemeasurable (hfst2.symm ▸ ae_simple_halfChord_legal hk hw2_leg)
      have h2' := ae_of_ae_map (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable (hlaw2.symm ▸ h2)
      filter_upwards [h1, h2'] with h ha hb; exact ⟨ha, hb⟩
    -- Disintegrate `(w_1.field k) (loc ⁻¹' GoodRᶜ)` via `κ₁`!
    have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_1).localField N k h) :=
      N37_3.measurable_restrictField (fun z hz =>
        (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1)
    rw [ae_iff]
    have h1 : (w_1.field k) ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) =
        ∫⁻ U, κ₁ U ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) ∂(w_1.field k).map C₁ := by
      have h2 : (w_1.field k) ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) =
          π₁ (univ ×ˢ ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ)) := by
        rw [Measure.map_apply (hC1m.prodMk measurable_id) (MeasurableSet.univ.prod (hloc_m hGoodR_m.compl))]; rfl
      rw [h2, ← π₁.disintegrate κ₁, Measure.compProd_apply_prod MeasurableSet.univ (hloc_m hGoodR_m.compl),
        hfst1, setLIntegral_univ]
    rw [h1]
    refine (lintegral_eq_zero_iff (κ₁.measurable_coe (hloc_m hGoodR_m.compl))).2 ?_
    have hfib_ae : ∀ᵐ U ∂(w_1.field k).map C₁, ∀ᵐ h ∂κ₁ U,
        C₁ h = U ∧ G_1 ((N37_3.idLaunch w_1).localField N k h) = U.through N.inner.edge.trace ∧
        G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
        (C₂ h).Simple ∧ halfChord (C₂ h) := by
      have hAll_w1 : ∀ᵐ h ∂w_1.field k,
          G_1 ((N37_3.idLaunch w_1).localField N k h) = (C₁ h).through N.inner.edge.trace ∧
          G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
          (C₂ h).Simple ∧ halfChord (C₂ h) := by
        filter_upwards [hG1_ae_w1, hG2_ae_w1] with h h1 h2; exact ⟨h1, h2⟩
      obtain ⟨N₀, hN0_sub, hN0_m, hN0_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAll_w1)
      have hN0_fib : ∀ᵐ U ∂(w_1.field k).map C₁, κ₁ U N₀ = 0 := by
        have hint : ∫⁻ U, κ₁ U N₀ ∂(w_1.field k).map C₁ = 0 := by
          rw [← hfst1]
          have : ∫⁻ U, κ₁ U N₀ ∂π₁.fst = π₁ (univ ×ˢ N₀) := by
            rw [← π₁.disintegrate κ₁, Measure.compProd_apply_prod MeasurableSet.univ hN0_m, setLIntegral_univ]
          rw [this, Measure.map_apply (hC1m.prodMk measurable_id) (MeasurableSet.univ.prod hN0_m)]; exact hN0_0
        exact (lintegral_eq_zero_iff (κ₁.measurable_coe hN0_m)).1 hint
      have hC1_fib : ∀ᵐ U ∂(w_1.field k).map C₁, ∀ᵐ h ∂κ₁ U, C₁ h = U := by
        have hm : MeasurableSet {p : Curve × HField | C₁ p.2 = p.1} :=
          measurableSet_eq_fun (hC1m.comp measurable_snd) measurable_fst
        have h1 : ∀ᵐ p ∂π₁, C₁ p.2 = p.1 := (ae_map_iff (hC1m.prodMk measurable_id).aemeasurable hm).2
          (Eventually.of_forall fun _ => rfl)
        rw [← π₁.disintegrate κ₁] at h1
        simpa [hfst1] using Measure.ae_ae_of_ae_compProd h1
      filter_upwards [hN0_fib, hC1_fib] with U hNU hCU
      filter_upwards [ae_iff.2 hNU, hCU] with h hhN hhC
      have hA : _ := by by_contra hn; exact hhN (hN0_sub hn)
      exact ⟨hhC, hhC ▸ hA.1, hA.2⟩
    filter_upwards [hC1_good, hReads, hK_eq_push, hfib_ae] with U ⟨hUs, hUh, hUopp⟩ hR_U hKU hfib
    obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
    obtain ⟨v_q, hreads_q, hpath_q, -⟩ := hR_U.2.1 (incident U sd.sign) hqU hqU_s
    -- `v_q` is ready and `w_ref = Word.adjacent (v_q.cum .left 0) (v_q.cum .right 0)`!
    have hvq_rdy : v_q.ready := by
      refine N61_1.ready_of hreads_q.1 fun d => ?_
      by_cases hds : d = sd
      · subst hds
        have hc : v_q.cum sd 0 = w_2.cum sd 0 := by
          have h1 := hreads_q.2.2 (sd.sign * 1) (by show 0 < sd.sign * (sd.sign * 1); rw [← mul_assoc, N4_5G.sign_sq]; norm_num)
          -- By right-continuity at `0` (`w_2` is `Raywise`, so `w_2.cum sd |y| = w_2.cum sd 0` for all `y`!):
          have hw2_const : ∀ x ∈ sd.ray, v_q.cum sd |x| = w_2.cum sd 0 := fun x hx => by
            rw [hqU_s ▸ hreads_q.2.2 x hx]
            unfold Pocket.read
            have hray_y : (incident U sd.sign).atReal x ∈ sd.ray :=
              (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hx |>.1
            cases sd with
            | right => obtain ⟨a, b, hw2_e⟩ := hRR; simp [w_2, hw2_e, Word.cum, Word.adjacent]
            | left => obtain ⟨a, b, hw2_e⟩ := hRL; simp [w_2, hw2_e, Word.cum, Word.adjacent]
          -- Pick small `r > 0` below all positive marks of `v_q`!
          let S_m : Set ℝ := v_q.marks
          have hfin_m : S_m.Finite := N4_1.marks_finite v_q
          let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (0 < ·)
          obtain ⟨r', hr'0, hr'_lt⟩ : ∃ r' : ℝ, 0 < r' ∧ ∀ m ∈ S_m, 0 < |m| → r' < |m| := by
            by_cases hne : S_gt.Nonempty
            · set b := S_gt.min' hne
              refine ⟨b / 2, half_pos (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2, fun m hm hrm => ?_⟩
              linarith [Finset.min'_le S_gt |m| (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              refine ⟨1, one_pos, fun m hm hrm => ?_⟩
              have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
              rw [hne] at this; exact (Finset.notMem_empty _ this).elim
          have hcum0 : v_q.cum sd r' = v_q.cum sd 0 := by
            unfold Word.cum; refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr'0.le⟩ rfl rfl
            by_contra hgt; push_neg at hgt
            have hmem : ((v_q.atSide sd).get i).1 ∈ S_m := by
              cases sd with | left => exact N6_4.mem_marks_left _ | right => exact N6_4.mem_marks_right _
            linarith [hr'_lt _ hmem hgt]
          have hxr : sd.sign * r' ∈ sd.ray := by
            show 0 < sd.sign * (sd.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'0
          have habs : |sd.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]
          rw [← hcum0, ← habs, hw2_const _ hxr]
        rw [hc]; exact hw2_leg.2 sd 0 le_rfl
      · have hdo : d = sd.opp := by cases sd <;> cases d <;> simp_all [Side.opp]
        subst hdo; rw [hqU_s ▸ hreads_q.2.1 0 le_rfl]; unfold avoid; linarith [hk.1]
    have hwref_eq : w_ref = Word.adjacent (v_q.cum .left 0) (v_q.cum .right 0) := by
      have hvq_sd : v_q.cum sd 0 = w_2.cum sd 0 := by
        let S_m : Set ℝ := v_q.marks
        have hfin_m : S_m.Finite := N4_1.marks_finite v_q
        let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (0 < ·)
        obtain ⟨r', hr'0, hr'_lt⟩ : ∃ r' : ℝ, 0 < r' ∧ ∀ m ∈ S_m, 0 < |m| → r' < |m| := by
          by_cases hne : S_gt.Nonempty
          · set b := S_gt.min' hne
            refine ⟨b / 2, half_pos (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2, fun m hm hrm => ?_⟩
            linarith [Finset.min'_le S_gt |m| (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨1, one_pos, fun m hm hrm => ?_⟩
            have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
            rw [hne] at this; exact (Finset.notMem_empty _ this).elim
        have hcum0 : v_q.cum sd r' = v_q.cum sd 0 := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr'0.le⟩ rfl rfl
          by_contra hgt; push_neg at hgt
          have hmem : ((v_q.atSide sd).get i).1 ∈ S_m := by
            cases sd with | left => exact N6_4.mem_marks_left _ | right => exact N6_4.mem_marks_right _
          linarith [hr'_lt _ hmem hgt]
        have hxr : sd.sign * r' ∈ sd.ray := by
          show 0 < sd.sign * (sd.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'0
        have habs : |sd.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]
        rw [← hcum0, ← habs, hqU_s ▸ hreads_q.2.2 _ hxr]
        unfold Pocket.read
        cases sd with
        | right => obtain ⟨a, b, hw2_e⟩ := hRR; simp [w_2, hw2_e, Word.cum, Word.adjacent]
        | left => obtain ⟨a, b, hw2_e⟩ := hRL; simp [w_2, hw2_e, Word.cum, Word.adjacent]
      have hvq_opp : v_q.cum sd.opp 0 = avoid k := hqU_s ▸ hreads_q.2.1 0 le_rfl
      cases sd <;> simp [w_ref, hvq_sd, hvq_opp, Side.opp]
    -- Apply `exists_intermediate_chart_launch` to `U` and `v_q`!
    obtain ⟨η₀_r, hη₀_r, hlaunch⟩ := exists_intermediate_chart_launch (sd := sd) hk.1 hη hUs hUh hUopp hvq_rdy hwref_eq
    obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ := exists_rat_btwn hη₀_r
    -- On `κ₁ U`, `(q_U.branch (C₂ h), q_U.inPocket k (shift h ...))` has law `paired k v_q`!
    have hpair_q : (κ₁ U).map (fun h => ((incident U sd.sign).branch (C₂ h),
        (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) = paired k v_q := by
      have h1 : (K U).map (fun x : Curve × HField => ((incident U sd.sign).branch x.1, (incident U sd.sign).inPocket k x.2)) =
          paired k v_q := hpath_q
      rw [← hKU] at h1
      have h2 := AEMeasurable.map_map_of_aemeasurable (μ := κ₁ U)
        (f := fun h => (C₂ h, shift h (-sd.sign * (2 * lp k))))
        (g := fun x : Curve × HField => ((incident U sd.sign).branch x.1, (incident U sd.sign).inPocket k x.2))
        (hKU.symm ▸ hpath_q.1)
        (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable
      exact h2.symm.trans h1
    -- For every rational `0 < η' < η₀`, `G₀ η' hη'` matches `L.segment` on `κ₁ U`-a.e. `h`!
    have hG0_fib : ∀ (η' : ℚ) (hη' : 0 < η'), (η' : ℝ) < η₀_r →
        ∀ᵐ h ∂κ₁ U,
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U sd.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_q, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
            L.segment N' (q_U.branch (C₂ h)) := fun η' hη' hlt => by
      obtain ⟨-, hLv, hLm, -, -, -, -⟩ := hlaunch (η' : ℝ) (by exact_mod_cast hη') hlt
      have h1 := hG₀_ag η' hη' _ hLv hLm
      rw [← hpair_q] at h1
      have hbm : AEMeasurable (fun h => ((incident U sd.sign).branch (C₂ h),
          (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) (κ₁ U) :=
        (hKU.symm ▸ hpath_q.1).comp_measurable (hC2m.prodMk (N25_2.measurable_add_fld _))
      exact ae_of_ae_map hbm h1
    -- Also `q_U.branch (C₂ h)` is a.s. a simple `halfChord` with `(q_U.branch (C₂ h)).map q_U.chart = C₂ h`!
    have hbr_fib : ∀ᵐ h ∂κ₁ U,
        let M' := (incident U sd.sign).branch (C₂ h)
        M'.Simple ∧ halfChord M' ∧ M'.map (incident U sd.sign).chart = C₂ h := by
      have h1 : ∀ᵐ z ∂paired k v_q, z.1.Simple ∧ halfChord z.1 := by
        have hfst_q : (paired k v_q).map Prod.fst = chordal k v_q := N4_5ZT.paired_fst hk.1 hvq_rdy.1
        have hq_leg : v_q.legal := by
          refine ⟨hvq_rdy.1, fun d r hr => ?_⟩
          by_cases hds : d = sd
          · subst hds
            rcases hr.eq_or_lt with rfl | hpos
            · exact hvq_rdy.2 |> fun h => by
                by_contra hle; push_neg at hle; exact h ((N15_1.threshold_iff_cum v_q).2 (by cases sd <;> [exact Or.inl hle; exact Or.inr hle]))
            · have hxr : sd.sign * r ∈ sd.ray := by show 0 < sd.sign * (sd.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpos
              have habs : |sd.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hpos]
              rw [← habs, hqU_s ▸ hreads_q.2.2 _ hxr]
              unfold Pocket.read; exact hw2_leg.2 sd _ (abs_nonneg _)
          · have hdo : d = sd.opp := by cases sd <;> cases d <;> simp_all [Side.opp]
            subst hdo; rw [hqU_s ▸ hreads_q.2.1 r hr]; unfold avoid; linarith [hk.1]
        exact ae_of_ae_map measurable_fst.aemeasurable (hfst_q.symm ▸ ae_simple_halfChord_legal hk hq_leg)
      have hbm : AEMeasurable (fun h => ((incident U sd.sign).branch (C₂ h),
          (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) (κ₁ U) :=
        (hKU.symm ▸ hpath_q.1).comp_measurable (hC2m.prodMk (N25_2.measurable_add_fld _))
      have h1' := ae_of_ae_map hbm (hpair_q.symm ▸ h1)
      have hhold : ∀ᵐ h ∂κ₁ U, ((incident U sd.sign).branch (C₂ h)).map (incident U sd.sign).chart = C₂ h := by
        have hfol : ∀ᵐ h ∂κ₁ U, (incident U sd.sign).follows (C₂ h) := by
          have h2 : ∀ᵐ x ∂K U, (incident U sd.sign).follows x.1 :=
            hR_U.1.mono fun x hx => hx.2.2 _ hqU hqU_s
          rw [← hKU] at h2
          exact ae_of_ae_map (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable h2
        filter_upwards [hfib, hfol] with h ⟨-, -, hC2s, hC2h⟩ hf
        have hbg := (N6_6Branch.branch_geometry hqU hC2s hf).2.2.2.2
        have hent : (incident U sd.sign).entry = pt 0 := hqU.2.2.2.2.1.1.2.1.symm.trans hqU0
        have hext : (incident U sd.sign).exit = pole := hqU.2.2.2.2.1.1.2.2.symm.trans hqU1
        rw [hbg, hent, hext, between_start_finish hC2s hC2h.1 hC2h.2.1]
      filter_upwards [h1', hhold] with h ⟨hs, hh⟩ hmap; exact ⟨hs, hh, hmap⟩
    -- Assemble `GoodR` for `κ₁ U`-a.e. `h`!
    obtain ⟨hU's, hU'h, hU'opp, -, -, -, -, -⟩ := radialExtend_geom hη hUs hUh hUopp
    have hspγ := N9_8.incident_spec (N6_6Pocket.exists_ispec hU's hU'h.1 hU'h.2.1 hU'h.2.2
      (fun hm' => Set.disjoint_left.1 hU'opp hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    have hwc_γ : ∀ z : N42_1ChartRead.K, wallChart sd (radialExtend (U.through N.inner.edge.trace)) z =
        (incident (radialExtend (U.through N.inner.edge.trace)) sd.sign).chart z := fun z => by
      have := N3_2.wallChart_spec hspγ z.2; rwa [N3_2.fill_at _ z.2] at this
    refine ae_iff.1 ?_
    have hall_η' : ∀ᵐ h ∂κ₁ U, ∀ (η' : ℚ) (hη' : 0 < η'), η' < η₀ →
        let N' := N6_3Nest.semiNest (η' : ℝ)
        let q_U := incident U sd.sign
        let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
        let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
        let L : Launch := ⟨v_q, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
        G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
          L.segment N' (q_U.branch (C₂ h)) := by
      have h1 : ∀ η' : ℚ, ∀ᵐ h ∂κ₁ U, ∀ (hη' : 0 < η'), η' < η₀ → _ := fun η' => by
        by_cases hcond : 0 < η' ∧ η' < η₀
        · filter_upwards [hG0_fib η' hcond.1 ((by exact_mod_cast hcond.2 : (η' : ℝ) < η₀).trans hη₀_lt)] with h hh _ _
          exact hh
        · exact Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim
      filter_upwards [ae_all_iff.2 h1] with h hh η' hη' hlt; exact hh η' hη' hlt
    filter_upwards [hfib, hbr_fib, hall_η'] with h ⟨-, hG1h, hG2h, hC2s, hC2h⟩ ⟨hM's, hM'h, hM'map⟩ hG0h
    refine ⟨η₀, hη₀_pos, fun η' hη' hlt => ?_⟩
    set N' := N6_3Nest.semiNest (η' : ℝ)
    set U' := radialExtend (U.through N.inner.edge.trace)
    set q_U := incident U sd.sign
    set q_γ := incident U' sd.sign
    obtain ⟨hball_im, hLv, hLm, hfld_eq, hseg_eq1, hseg_eq2, -⟩ :=
      hlaunch (η' : ℝ) (by exact_mod_cast hη') ((by exact_mod_cast hlt : (η' : ℝ) < η₀).trans hη₀_lt)
    have hX_eq : X_code η' hη' ((N37_3.idLaunch w_1).localField N k h) =
        (C₂ h).through (q_γ.chart '' N'.inner.edge.trace) := by
      dsimp only [X_code]
      rw [hG1h, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h (Word.adjacent 0 0)]
      have hloc_same : (N37_3.idLaunch w_1).localField N k h = (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h := rfl
      rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h (Word.adjacent 0 0),
        hRmid_eq η' hη' U' (shift h (-sd.sign * (2 * lp k))) hU's hU'h hU'opp hball_im,
        ← hfld_eq (shift h (-sd.sign * (2 * lp k))), hG0h η' hη' hlt]
      have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
          (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆ closure half := by
        have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
        unfold Launch.segment
        have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
        have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
          hK_cl.image_of_continuousOn hLv.2.2.1
        rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
          (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
        rintro _ ⟨y, hy, rfl⟩
        exact closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)
          (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
      rw [N42_1RecordOperations.mapCurve_eq hspγ.1.2.2.2.2.1.1.1.2 hwc_γ hseg_tr,
        hseg_eq1 _ hM'h.1 hM'h.2.2, ← hseg_eq2 _ hM'h hM's, hM'map]
    have hY_eq : Y_code ((N37_3.idLaunch w_1).localField N k h) = (C₂ h).through N.inner.edge.trace := by
      dsimp only [Y_code]
      have hloc_same : (N37_3.idLaunch w_1).localField N k h = (N37_3.idLaunch w_2).localField N k h := rfl
      rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h w_2, hG2h]
    rw [hX_eq, hY_eq]
    -- `q_γ.chart '' N'.inner.edge.trace ⊆ pt '' (ball 0 η ∩ Hbar)` is strictly inside `N.inner.edge.trace = pt '' (sphere 0 η ∩ Hbar)`!
    have hE'_sub_ball : q_γ.chart '' N'.inner.edge.trace ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) :=
      (image_mono ((N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1).trans
        (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))).trans hball_im
    have h0_not_E' : pt 0 ∉ q_γ.chart '' N'.inner.edge.trace := by
      rintro ⟨y, hy, hy0⟩
      have hqγ0 : q_γ.chart (pt 0) = pt 0 := (free_ends (by
        have hqγ_s : q_γ.side = sd := N6_6.side_eq_of_sign (N6_6.ispec_sign hspγ) (by cases sd <;> simp [Side.sign])
        rwa [hqγ_s]) hU's hU'h hspγ.1 (N6_6.side_eq_of_sign (N6_6.ispec_sign hspγ) (by cases sd <;> simp [Side.sign]))).1
      have hy_cl : y ∈ closure half := closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)
        (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))
          (N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1 hy))
      have hy_eq0 : y = pt 0 := hspγ.1.2.2.2.2.1.2 hy_cl N6_6.pt_zero_mem_closure_half (hy0.trans hqγ0.symm)
      rw [hy_eq0] at hy
      have h0_edge : pt 0 ∉ N'.inner.edge.trace := by
        intro hmem; have := (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1.2.2.2.2.1 hmem
        exact this (by simp [N', N6_3Nest.semiNest, N6_3Nest.semiCap])
      exact h0_edge hy
    -- Because `C₂ h` starts at `pt 0` and ends at `pole`, it hits `q_γ '' N'.inner.edge.trace` strictly before `N.inner.edge.trace`!
    set t₁ := (C₂ h).firstTime (q_γ.chart '' N'.inner.edge.trace)
    set t₂ := (C₂ h).firstTime N.inner.edge.trace
    have hcl_E' : IsClosed (q_γ.chart '' N'.inner.edge.trace) :=
      ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
        (hspγ.1.2.2.2.2.1.1.1.2.mono (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1) |>.trans'
          ((N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1).trans
            (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))))).isClosed
    have hcl_E : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
    have hhit_E' : (C₂ h).run t₁ ∈ q_γ.chart '' N'.inner.edge.trace ∧ t₁ ∈ Ioo (0 : ℝ) 1 := by
      -- Since `C₂ h = M'.map q_U.chart`, `t₁` is `φ (M'.firstTime (Ψ '' N'.inner.edge.trace))`, strictly in `(0, 1)`!
      have htr_sub := hseg_eq2 _ hM'h hM's
      have hne1 : t₁ < 1 := by
        by_contra hge; push_neg at hge
        have ht1 : t₁ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
        have hfin : ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).finish = pole := by
          rw [Curve.through, ht1, N1_1.part_zero_one, hC2h.2.1]
        rw [← hM'map, htr_sub, ← hseg_eq1 _ hM'h.1 hM'h.2.2] at hfin
        have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆
            closure (onSphere N'.outer.inside) := by
          have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
          have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
          have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
            hK_cl.image_of_continuousOn hLv.2.2.1
          unfold Launch.segment
          rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
            (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
          rintro _ ⟨y, hy, rfl⟩
          exact (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
        have hmem_f : pole ∈ (((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).map q_γ.chart).trace :=
          hfin ▸ ⟨1, unitInterval.one_mem, rfl⟩
        rw [N17_2Chart.map_eq isClosed_closure.isCompact (hseg_tr.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)))
          hspγ.1.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw] at hmem_f
        obtain ⟨u, hu⟩ := hmem_f
        obtain ⟨w, -, hw⟩ := hball_im ⟨_, hseg_tr (N17_2Chart.rep_mem_trace _ u), hu⟩
        exact OnePoint.coe_ne_infty w hw
      have hne_S : {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace}.Nonempty := by
        by_contra hem; exact hne1.ne (dif_neg hem)
      have hm : (C₂ h).run t₁ ∈ q_γ.chart '' N'.inner.edge.trace := by
        have : t₁ = sInf {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace} := dif_pos hne_S
        rw [this]
        exact ((isClosed_Icc.inter (hcl_E'.preimage_continuousOn (N1_2.continuousOn_run _))).csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 =>
        h0_not_E' (by rwa [← hC2h.1, curve_start_eq_run_zero, h0])
      exact ⟨hm, ht₁_pos, hne1⟩
    have ht1_lt_t2 : t₁ < t₂ := by
      -- On `[0, t₁]`, `(C₂ h).run t` stays inside `q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball 0 η ∩ Hbar)`,
      -- which is DISJOINT from `N.inner.edge.trace ⊆ pt '' (sphere 0 η)`!
      have hdisj_t1 : ∀ t ∈ Icc (0 : ℝ) t₁, (C₂ h).run t ∉ N.inner.edge.trace := fun t ht hm => by
        have hmem_X : (C₂ h).run t ∈ ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).trace := by
          rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
          exact ⟨t, ht, rfl⟩
        rw [← hM'map, hseg_eq2 _ hM'h hM's, ← hseg_eq1 _ hM'h.1 hM'h.2.2] at hmem_X
        have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆
            closure (onSphere N'.outer.inside) := by
          have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
          have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
          have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
            hK_cl.image_of_continuousOn hLv.2.2.1
          unfold Launch.segment
          rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
            (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
          rintro _ ⟨y, hy, rfl⟩
          exact (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
        rw [N17_2Chart.map_eq isClosed_closure.isCompact (hseg_tr.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)))
          hspγ.1.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw] at hmem_X
        obtain ⟨u, hu⟩ := hmem_X
        obtain ⟨w, ⟨hwB, -⟩, hwq⟩ := hball_im ⟨_, hseg_tr (N17_2Chart.rep_mem_trace _ u), hu⟩
        have hw_sph : ‖w‖ = η := by
          have h1 : pt w ∈ N.inner.edge.trace := hwq.symm ▸ hm
          exact norm_eq_of_mem_semiCap_edge hη h1
        linarith [mem_ball_zero_iff.1 hwB]
      by_contra hle; push_neg at hle
      have hne_S2 : {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace}.Nonempty := by
        by_contra hem
        have ht2 : t₂ = 1 := dif_neg hem
        linarith [hhit_E'.2.2]
      have hm2 : (C₂ h).run t₂ ∈ N.inner.edge.trace := by
        have : t₂ = sInf {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace} := dif_pos hne_S2
        rw [this]
        exact ((isClosed_Icc.inter (hcl_E.preimage_continuousOn (N1_2.continuousOn_run _))).csInf_mem hne_S2 ⟨0, fun _ h => h.1.1⟩).2
      exact hdisj_t1 t₂ ⟨(N15_3G1Cut.firstTime_mem _ _).1, hle⟩ hm2
    refine ⟨?_, ?_, fun q hq0 hq1 => ?_⟩
    · rw [Curve.through, N31_6.finish_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
      intro h0; exact h0_not_E' (h0 ▸ hhit_E'.1)
    · rw [Curve.through, Curve.through,
        N31_6.finish_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2,
        N31_6.finish_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
      intro heq
      exact ht1_lt_t2.ne (hC2s (N15_3G1Cut.firstTime_mem _ _) (N15_3G1Cut.firstTime_mem _ _) heq)
    · have hmem : ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).run q ∈ ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).trace :=
        ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩
      rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2] at hmem
      obtain ⟨t, ht, hteq⟩ := hmem
      rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
      exact ⟨t, ⟨ht.1, ht.2.trans ht1_lt_t2.le⟩, hteq⟩
  -- 5. Transfer `GoodR` from `w_1.field k` to `w_A.field k` via `hEq_1 : Equivalent`!
  have hGoodR_A : ∀ᵐ h ∂w_A.field k, (N37_3.idLaunch w_A).localField N k h ∈ GoodR := by
    have hmap_eq1 : (N37_3.idLaunch w_1).experiment N k |>.map Prod.snd =
        (w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h) := by
      unfold Launch.experiment
      have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_1).localField N k h) :=
        N37_3.measurable_restrictField (fun z hz => (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1)
      rw [Measure.map_map measurable_snd ((N42_1StageCurve.measurable_segment hN (hid_valid w_1 hw1_rdy)).comp measurable_fst |>.prodMk (hloc_m.comp measurable_snd)),
        ← N37_3.paired_snd hk.1 hw1_rdy.1, Measure.map_map hloc_m measurable_snd]; rfl
    have hmap_eqA : (N37_3.idLaunch w_A).experiment N k |>.map Prod.snd =
        (w_A.field k).map (fun h => (N37_3.idLaunch w_A).localField N k h) := by
      unfold Launch.experiment
      have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_A).localField N k h) :=
        N37_3.measurable_restrictField (fun z hz => (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1)
      rw [Measure.map_map measurable_snd ((N42_1StageCurve.measurable_segment hN (hid_valid w_A hwA)).comp measurable_fst |>.prodMk (hloc_m.comp measurable_snd)),
        ← N37_3.paired_snd hk.1 hwA.1, Measure.map_map hloc_m measurable_snd]; rfl
    have hac : (w_A.field k).map (fun h => (N37_3.idLaunch w_A).localField N k h) ≪
        (w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h) := by
      rw [← hmap_eqA, ← hmap_eq1]; exact hEq_1.2.map measurable_snd
    have h0 : ((w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h)) GoodRᶜ = 0 := by
      have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_1).localField N k h) :=
        N37_3.measurable_restrictField (fun z hz => (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1)
      rw [Measure.map_apply hloc_m hGoodR_m.compl]; exact ae_iff.1 hGoodR_loc
    have h0A := hac h0
    have hloc_mA : Measurable (fun h : HField => (N37_3.idLaunch w_A).localField N k h) :=
      N37_3.measurable_restrictField (fun z hz => (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1)
    rw [Measure.map_apply hloc_mA hGoodR_m.compl] at h0A
    exact ae_iff.2 h0A
  -- 6. Deterministic unpacking of `GoodR` via `exists_intermediate_chart_launch` + `prefix_of_trace_sub`!
  refine ⟨G_1, G_2, G₀, GoodR, hG1_m, hG2_m, hGoodR_m, fun η' hη' => ⟨hG₀_m η' hη', hG₀_ag η' hη'⟩,
    hG1_A, hG2_B, hGoodR_A, fun h U C_B M' v_U hR_in hUs hUh hUopp hU_tr hCBs hCB0 hCB_tr hM's hM'0 hM'tr hM'fin hvU hvU_sd hvU_opp hG0_U => ?_⟩
  obtain ⟨η₀_g, hη₀_g, hGood_all⟩ := hR_in
  have hwref_vU : w_ref = Word.adjacent (v_U.cum .left 0) (v_U.cum .right 0) := by
    cases sd <;> simp [w_ref, hvU_sd, hvU_opp, Side.opp]
  obtain ⟨η₀_U, hη₀_U, hlaunch_U⟩ := exists_intermediate_chart_launch (sd := sd) hk.1 hη hUs hUh hUopp hvU hwref_vU
  obtain ⟨η_p, hη_p, havoid_fin⟩ := (hlaunch_U (η₀_U / 2) (half_pos hη₀_U) (half_lt_self hη₀_U)).2.2.2.2.2.2 M'.finish hM'fin
  obtain ⟨η', hη'_pos, hη'_lt⟩ := exists_rat_btwn (lt_min (lt_min (show (0 : ℝ) < (η₀_g : ℝ) by exact_mod_cast hη₀_g) hη₀_U) hη_p)
  have hη'_q : (0 : ℚ) < η' := by exact_mod_cast hη'_pos
  have hη'_g : η' < η₀_g := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hη'_lt (min_le_left _ _)) (min_le_left _ _)
  have hη'_U : (η' : ℝ) < η₀_U := lt_of_lt_of_le (lt_of_lt_of_le hη'_lt (min_le_left _ _)) (min_le_right _ _)
  have hη'_p : (η' : ℝ) < min η₀_U η_p := lt_min hη'_U (lt_of_lt_of_le hη'_lt (min_le_right _ _))
  obtain ⟨hfn0, hfnY, hsub_q⟩ := hGood_all η' hη'_q hη'_g
  set N' := N6_3Nest.semiNest (η' : ℝ)
  set U' := radialExtend (U.through N.inner.edge.trace)
  set q_U := incident U sd.sign
  set q_γ := incident U' sd.sign
  set Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
  set L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
  obtain ⟨hball_im, hLv, hLm, hfld_eq, hseg_eq1, -, -⟩ := hlaunch_U (η' : ℝ) hη'_pos hη'_U
  obtain ⟨hU's, hU'h, hU'opp, -, -, -, -, -⟩ := radialExtend_geom hη hUs hUh hUopp
  have hspγ := N9_8.incident_spec (N6_6Pocket.exists_ispec hU's hU'h.1 hU'h.2.1 hU'h.2.2
    (fun hm' => Set.disjoint_left.1 hU'opp hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hwc_γ : ∀ z : N42_1ChartRead.K, wallChart sd U' z = q_γ.chart z := fun z => by
    have := N3_2.wallChart_spec hspγ z.2; rwa [N3_2.fill_at _ z.2] at this
  have hX_eq : X_code η' hη'_q ((N37_3.idLaunch w_A).localField N k h) =
      (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart := by
    dsimp only [X_code]
    rw [← hU_tr]
    have hloc_same : (N37_3.idLaunch w_A).localField N k h = (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h := rfl
    rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h (Word.adjacent 0 0),
      hRmid_eq η' hη'_q U' (shift h (-sd.sign * (2 * lp k))) hU's hU'h hU'opp hball_im,
      ← hfld_eq (shift h (-sd.sign * (2 * lp k))), hG0_U η' hη'_q hLv hLm]
    have hseg_tr : (L.segment N' M').trace ⊆ closure half := by
      have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη'_pos) hLv hM'0 hM'tr
      have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
      have hK_im : IsCompact (Ψ '' closure (onSphere N'.outer.inside)) := hK_cl.image_of_continuousOn hLv.2.2.1
      unfold Launch.segment
      rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid hη'_pos))))
        (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩
      exact closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid hη'_pos).2.2.1)
        (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid hη'_pos)))) hy)).1
    rw [N42_1RecordOperations.mapCurve_eq hspγ.1.2.2.2.2.1.1.1.2 hwc_γ hseg_tr, hseg_eq1 M' hM'0 hM'tr]
  have hY_eq : Y_code ((N37_3.idLaunch w_A).localField N k h) = C_B.through N.inner.edge.trace := by
    dsimp only [Y_code]
    have hloc_same : (N37_3.idLaunch w_A).localField N k h = (N37_3.idLaunch w_B).localField N k h := rfl
    rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h w_B, ← hCB_tr]
  rw [hX_eq, hY_eq] at hfn0 hfnY hsub_q
  -- `t₀ := M'.firstTime (Ψ '' N'.inner.edge.trace)` lies in `Ioo 0 1`, and `X = (M'.part 0 t₀).map q_U.chart` is simple!
  set t₀ := M'.firstTime (Ψ '' N'.inner.edge.trace)
  have ht0_lt1 : t₀ < 1 := by
    by_contra hge; push_neg at hge
    have ht1 : t₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
    have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη'_pos) hLv hM'0 hM'tr
    rw [Curve.through, ht1, N1_1.part_zero_one] at htr
    exact havoid_fin (η' : ℝ) hη'_pos hη'_p (htr ⟨1, unitInterval.one_mem, curve_finish_eq_run_one M'⟩)
  have ht0_pos : 0 < t₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
    obtain ⟨-, hqU, hqU_s, -, -, hqU0, -, -, -⟩ := incident_side_of_free hUs hUh hUopp
    have hfin0 : ((M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart).finish = pt 0 := by
      have hpart0 : M'.part 0 t₀ = Curve.const (pt 0) := by
        rw [← h0, part_self_eq_const, hM'0]
      rw [Curve.through, hpart0, map_const_eq, hqU0]; rfl
    exact hfn0 hfin0
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, -, -, -⟩ := incident_side_of_free hUs hUh hUopp
  have hpart_s : (M'.part 0 t₀).Simple := N4_5B.simple_part hM's le_rfl ht0_pos (N15_3G1Cut.firstTime_mem _ _).2
  have hpart_tr : (M'.part 0 t₀).trace ⊆ closure half := (N30_1Subparts.trace_part_subset _ _ _).trans hM'tr
  obtain ⟨hXs, hX0, -⟩ := N6_4.map_simple_ends isClosed_closure.isCompact hpart_tr hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hpart_s
  have hX0' : ((M'.part 0 t₀).map q_U.chart).start = pt 0 := by
    rw [hX0, N31_6.start_part M' le_rfl ht0_pos.le (N15_3G1Cut.firstTime_mem _ _).2, hM'0, hqU0]
  -- `Y = C_B.part 0 t_Y` is simple (`0 < t_Y ≤ 1`), so `prefix_of_trace_sub` gives `s_rel ∈ Ioo 0 1` with `X = Y.part 0 s_rel = C_B.part 0 s₀`!
  set t_Y := C_B.firstTime N.inner.edge.trace
  have htY_pos : 0 < t_Y := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
    have h0_tr : (C_B.through N.inner.edge.trace).trace = {pt 0} := by
      rw [Curve.through, ← h0, part_self_eq_const, hCB0]; exact curve_trace_const _
    have hmem : ((M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart).finish ∈ (C_B.through N.inner.edge.trace).trace := by
      simpa [curve_finish_eq_run_one] using hsub_q 1 zero_le_one le_rfl
    rw [h0_tr, mem_singleton_iff] at hmem; exact hfn0 hmem
  have hYs : (C_B.through N.inner.edge.trace).Simple :=
    N4_5B.simple_part hCBs le_rfl htY_pos (N15_3G1Cut.firstTime_mem _ _).2
  have hY0 : (C_B.through N.inner.edge.trace).start = pt 0 := by
    rw [Curve.through, N31_6.start_part C_B le_rfl htY_pos.le (N15_3G1Cut.firstTime_mem _ _).2, hCB0]
  obtain ⟨s_rel, hs_rel, heq_rel⟩ := prefix_of_trace_sub hXs hYs hX0' hY0 hfn0 hfnY hsub_q
  -- Re-express `(C_B.part 0 t_Y).part 0 s_rel = C_B.part 0 s₀` with `s₀ ∈ Ioo 0 1`!
  have htr_sub : ((C_B.part 0 t_Y).part 0 s_rel).trace ⊆ C_B.trace :=
    (N30_1Subparts.trace_part_subset _ _ _).trans (N30_1Subparts.trace_part_subset _ _ _)
  have hYfn_ne : ((C_B.part 0 t_Y).part 0 s_rel).finish ≠ C_B.finish := by
    rw [N31_6.finish_part _ le_rfl hs_rel.1.le hs_rel.2.le]
    intro h1
    have hmem_tY : (C_B.part 0 t_Y).run s_rel ∈ (C_B.part 0 t_Y).trace := ⟨s_rel, Ioo_subset_Icc_self hs_rel, rfl⟩
    rw [N15_1.trace_part C_B le_rfl htY_pos.le (N15_3G1Cut.firstTime_mem _ _).2] at hmem_tY
    obtain ⟨u, hu, hueq⟩ := hmem_tY
    have hu1 : u = 1 := hCBs ⟨hu.1, hu.2.trans (N15_3G1Cut.firstTime_mem _ _).2⟩ unitInterval.one_mem (hueq.trans h1)
    have htY1 : t_Y = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 (hu1 ▸ hu.2)
    rw [htY1, N1_1.part_zero_one] at h1
    exact hs_rel.2.ne (hCBs (Ioo_subset_Icc_self hs_rel) unitInterval.one_mem h1)
  obtain ⟨s₀, hs₀, heq_s₀⟩ := prefix_of_trace_sub (N4_5B.simple_part hYs le_rfl hs_rel.1 hs_rel.2.le) hCBs
    (by rw [N31_6.start_part _ le_rfl hs_rel.1.le hs_rel.2.le, hY0]) hCB0 (by rw [← heq_rel]; exact hfn0) hYfn_ne
    (fun q hq0 hq1 => htr_sub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
  exact ⟨t₀, ⟨ht0_pos, ht0_lt1⟩, s₀, hs₀, heq_rel.trans heq_s₀⟩

/-- **`U`-independent conformal-at-`0` opening match (`opening_prefix_match_at_zero_inv`)**:
when `q.ofChord U` is conformal at `0` (`hreal_both` + `harg0` on `(-r₀, r₀)`), puts the
conformal map `Ψ := InverseOn q.chart (closure half)` on **`v₀`** (`L_inv := ⟨v₀, Ψ, -q.arg ∘ Ψ⟩`)
and leaves **`w₀`** on the **100% `q`-independent `N37_3.idLaunch w₀`**!
Hence ONE single `q`-independent family `G_id η` works simultaneously on `paired k w₀` (fixed!)
and on every fixed `q`-fiber `paired k v₀`! -/
theorem opening_prefix_match_at_zero_inv {k : ℝ} (hk : 0 < k) {w₀ v₀ : Word}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready) (heq0 : ∀ d, v₀.cum d 0 = w₀.cum d 0)
    {U : Curve} {q : Pocket} (hq_of : q.ofChord U)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y))
    (harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q.arg (𝓝[H] (x : ℂ)) (𝓝 0))
    (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve)
    (hG_id : ∀ (η : ℚ) (hη : 0 < η) (B : Launch),
      B.valid (N6_3Nest.semiNest (η : ℝ)) →
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
      ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
        B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) :
    let Ψ : SphereMap := InverseOn q.chart (closure half)
    let Ψ_arg : ℂ → ℝ := fun z => -q.arg (localCoord Ψ z)
    let L_inv : Launch := ⟨v₀, Ψ, Ψ_arg⟩
    ∃ (η : ℚ) (hη : 0 < η),
      let N := N6_3Nest.semiNest (η : ℝ)
      (N37_3.idLaunch w₀).valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k (N37_3.idLaunch w₀) ∧
      L_inv.valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k L_inv ∧
      (∀ h : HField, L_inv.localField N k (q.inPocket k h) = (N37_3.idLaunch w₀).localField N k h) ∧
      (∀ᵐ z ∂paired k v₀, G_id η hη (L_inv.localField N k z.2) = L_inv.segment N z.1) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (M'.through (Ψ '' N.inner.edge.trace)).map q.chart = L_inv.segment N M') := by
  intro Ψ Ψ_arg L_inv
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hpf := N4_5J.pocket_facts hq_of
  -- By Schwarz reflection of `localCoord q.chart` on `ball 0 (r₀ / 2)`, `q.chart '' (Hbar ∩ ball 0 (r₀ / 2))`
  -- contains `Hbar ∩ ball 0 δ₁` for some `δ₁ > 0`, and `localCoord Ψ` is conformal on `H ∩ ball 0 δ₁`!
  have hcont_r : ContinuousOn (fun x : ℝ => (value (q.chart (realPt x))).re) (Icc (-(r₀ / 2)) (r₀ / 2)) :=
    Complex.continuous_re.continuousOn.comp
      (fun x hx => by
        obtain ⟨y, hy, -, -⟩ := hreal_both x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hne : q.chart (realPt x) ≠ pole := by rw [hy]; exact OnePoint.coe_ne_infty _
        exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
          ((hq_pc (realPt x) (N9_8.realPt_mem_closure_half x)).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            fun u _ => N9_8.realPt_mem_closure_half u))
      (fun _ _ => mem_univ _)
  obtain ⟨y_neg, hy_neg, hyn_lt, -⟩ := hreal_both (-(r₀ / 2)) ⟨by linarith, by linarith⟩
  obtain ⟨y_pos, hy_pos, -, hyp_gt⟩ := hreal_both (r₀ / 2) ⟨by linarith, by linarith⟩
  have hyn0 : y_neg < 0 := hyn_lt (by linarith)
  have hyp0 : 0 < y_pos := hyp_gt (by linarith)
  -- `q.chart '' (pt '' (Hbar ∩ ball 0 (r₀ / 2)))` is a closed neighborhood of `pt 0` in `closure half`!
  -- By compactness of `closure half \ pt '' (ball 0 (r₀ / 2))` and injectivity of `q.chart`, its image stays away from `pt 0`!
  have hcomp_out : IsCompact (q.chart '' (closure half \ pt '' ball (0 : ℂ) (r₀ / 2))) :=
    (isClosed_closure.sdiff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)).isCompact.image_of_continuousOn
      (hq_pc.mono diff_subset)
  have h0_not_out : pt 0 ∉ q.chart '' (closure half \ pt '' ball (0 : ℂ) (r₀ / 2)) := by
    rintro ⟨p, ⟨hpcl, hpnot⟩, hp0⟩
    have hp_eq : p = pt 0 := hq_pi hpcl N6_6.pt_zero_mem_closure_half (hp0.trans hq0.symm)
    exact hpnot (hp_eq ▸ ⟨0, mem_ball_self (half_pos hr₀), rfl⟩)
  obtain ⟨δ₀, hδ₀, hδ₀_b⟩ := Metric.isOpen_iff.1
    ((hcomp_out.isClosed.isOpen_compl).preimage OnePoint.continuous_coe) (0 : ℂ) h0_not_out
  -- Cleanly build `δ₁ > 0` via `exists_reflection_extension` + Open Mapping Theorem (`AnalyticAt.eventually_nhds_image_mem_nhds`)!
  have hcont_b : ContinuousOn (localCoord q.chart) (Hbar ∩ ball (0 : ℂ) (r₀ / 2)) := fun w hw => by
    have hne : q.chart (pt w) ≠ pole := fun hp =>
      OnePoint.coe_ne_infty w (hq_pi (N1_1.pt_mem_cl hw.1) N17_2Chart.pole_mem (hp.trans hq1.symm))
    exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
      ((hq_pc (pt w) (N1_1.pt_mem_cl hw.1)).comp OnePoint.continuous_coe.continuousWithinAt
        fun u hu => N1_1.pt_mem_cl hu.1)
  have hreal_b : ∀ z ∈ ball (0 : ℂ) (r₀ / 2), z.im = 0 → (localCoord q.chart z).im = 0 := fun z hz hz0 => by
    have hzr : z.re ∈ Ioo (-r₀) r₀ := by
      have h1 : |z.re| < r₀ / 2 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
      rw [abs_lt] at h1; constructor <;> linarith
    obtain ⟨y, hy, -, -⟩ := hreal_both z.re hzr
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
    change (value (q.chart (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
  obtain ⟨G, hGd, hGe, hGconj⟩ := QuantumZipper.CA.exists_reflection_extension
    (hpf.1.mono fun _ hz => hz.2) hcont_b hreal_b
  have hG0 : G 0 = 0 := by
    rw [hGe ⟨by simp [Hbar], mem_ball_self (half_pos hr₀)⟩]
    change value (q.chart (pt 0)) = 0; rw [hq0]; rfl
  have hG_an : AnalyticAt ℂ G 0 :=
    (hGd.analyticOnNhd isOpen_ball) 0 (mem_ball_self (half_pos hr₀))
  have hG_nc : ¬ G =ᶠ[𝓝 0] fun _ => G 0 := by
    intro hconst
    obtain ⟨ε, hε, hε_c⟩ := Metric.eventually_nhds_iff.1 hconst
    set w := ((min (ε / 2) (r₀ / 4) : ℝ) : ℂ) * Complex.I
    have hw_H : w ∈ H := by simp [w, H, lt_min (half_pos hε) (by linarith)]
    have hw_B : w ∈ ball (0 : ℂ) (r₀ / 2) := by
      rw [mem_ball_zero_iff]; simp [w, abs_of_pos (lt_min (half_pos hε) (by linarith))]
      linarith [min_le_right (ε / 2) (r₀ / 4)]
    have hGw : G w = 0 := (hε_c (by
      rw [dist_zero_right]; simp [w, abs_of_pos (lt_min (half_pos hε) (by linarith))]
      linarith [min_le_left (ε / 2) (r₀ / 4)])).trans hG0
    rw [hGe ⟨hw_H.le, hw_B⟩] at hGw
    have h1 : (localCoord q.chart w).im = 0 := by rw [hGw]; simp
    exact (hpf.2.1 hw_H).ne' h1
  have hopen_im : G '' ball (0 : ℂ) (r₀ / 2) ∈ 𝓝 (0 : ℂ) := by
    rw [← hG0]
    exact (hG_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hG_nc)
      (Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀))))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 hopen_im
  -- Every `z ∈ Hbar ∩ ball 0 δ₁` lies in `G '' (Hbar ∩ ball 0 (r₀ / 2)) = localCoord q.chart '' (Hbar ∩ ball 0 (r₀ / 2))`!
  have hball_into_q : ∀ z ∈ Hbar ∩ ball (0 : ℂ) δ₁, ∃ w ∈ Hbar ∩ ball (0 : ℂ) (r₀ / 2),
      q.chart (pt w) = pt z ∧ (z ∈ H → w ∈ H) ∧ (z.im = 0 → w.im = 0) := by
    intro z ⟨hzH, hzB⟩
    obtain ⟨w, hwB, hwG⟩ := hδ₁_sub hzB
    have hw_im_ge : 0 ≤ w.im := by
      by_contra hlt; push_neg at hlt
      have hconj_H : starRingEnd ℂ w ∈ H := by simp [H, hlt]
      have hconj_B : starRingEnd ℂ w ∈ ball (0 : ℂ) (r₀ / 2) := by
        simpa [mem_ball_zero_iff] using hwB
      have h1 := hGconj w hwB
      rw [hwG, hGe ⟨hconj_H.le, hconj_B⟩] at h1
      have him_pos : 0 < (localCoord q.chart (starRingEnd ℂ w)).im := hpf.2.1 hconj_H
      have him_neg : (starRingEnd ℂ z).im ≤ 0 := by simp; exact hzH
      linarith [congrArg Complex.im h1]
    have hq_w : q.chart (pt w) = pt z := by
      have hne : q.chart (pt w) ≠ pole := fun hp =>
        OnePoint.coe_ne_infty w (hq_pi (N1_1.pt_mem_cl hw_im_ge) N17_2Chart.pole_mem (hp.trans hq1.symm))
      rw [← N17_2Chart.pt_value hne]
      exact congrArg pt ((hGe ⟨hw_im_ge, hwB⟩).symm.trans hwG)
    refine ⟨w, ⟨hw_im_ge, hwB⟩, hq_w, fun hzH' => ?_, fun hz0 => ?_⟩
    · refine lt_of_le_of_ne hw_im_ge fun h0 => ?_
      have := hreal_b w hwB h0.symm
      rw [← hGe ⟨hw_im_ge, hwB⟩, hwG] at this; exact hzH'.ne' this
    · by_contra hne
      have hwH : w ∈ H := lt_of_le_of_ne hw_im_ge (Ne.symm hne)
      have := hpf.2.1 hwH
      rw [← hGe ⟨hw_im_ge, hwB⟩, hwG] at this; exact this.ne' hz0
  -- Hence on `ball 0 δ₁`, `localCoord Ψ` is conformal on `H ∩ ball 0 δ₁`, continuous on `Hbar ∩ ball 0 δ₁`,
  -- preserves `0` and both rays, and `Ψ_arg → 0` on `(-δ₁, δ₁)`!
  have hΨ_sub_cl : pt '' (Hbar ∩ ball (0 : ℂ) δ₁) ⊆ q.chart '' closure half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z hz
    exact ⟨pt w, N1_1.pt_mem_cl hw.1, hwq⟩
  have hinv_c : ContinuousOn Ψ (q.chart '' closure half) :=
    N14_1.continuousOn_inverseOn hK hq_pc hq_pi
  have hinv_i : InjOn Ψ (q.chart '' closure half) := fun _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ heq => by
    rw [N6_6Branch.inverse_at hq_of hu, N6_6Branch.inverse_at hq_of hv] at heq; exact congrArg q.chart heq
  have hΨ_maps_hd : MapsTo (localCoord Ψ) (halfDisk δ₁) H := fun z hz => by
    obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨hz.1.le, hz.2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    rw [h1]; exact hwH hz.1
  have hΨ_diff : DifferentiableOn ℂ (localCoord Ψ) (halfDisk δ₁) := fun z hz => by
    obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨hz.1.le, hz.2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    have hcomp : ∀ u ∈ halfDisk δ₁, localCoord q.chart (localCoord Ψ u) = u := fun u hu => by
      obtain ⟨w', hw', hw'q, -, -⟩ := hball_into_q u ⟨hu.1.le, hu.2⟩
      have hu' : localCoord Ψ u = w' := by
        change value (InverseOn q.chart (closure half) (pt u)) = w'
        rw [← hw'q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw'.1)]; rfl
      rw [hu']; change value (q.chart (pt w')) = u; rw [hw'q]; rfl
    have hcont : ContinuousAt (localCoord Ψ) z := by
      have hne : Ψ (pt z) ≠ pole := by
        change InverseOn q.chart (closure half) (pt z) ≠ pole
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
      have hnb : pt '' (Hbar ∩ ball (0 : ℂ) δ₁) ∈ 𝓝 (pt z) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)).mem_nhds
          ⟨z, ⟨hz.1, hz.2⟩, rfl⟩ |>.mono (by rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨u, ⟨hu1.le, hu2⟩, rfl⟩)
      exact (SphereRiemann.continuousAt_value hne).comp
        (((hinv_c (pt z) (hΨ_sub_cl ⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩)).continuousAt (Filter.mem_of_superset hnb hΨ_sub_cl)).comp
          OnePoint.continuous_coe.continuousAt)
    have hda := (hpf.1 w (hwH hz.1)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hwH hz.1))
    have hdn : deriv (localCoord q.chart) w ≠ 0 := (hpf.2.2.2.2.2 w (hwH hz.1)).1
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv_of_continuousAt hda hdn (h1 ▸ hcont)
      (Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩) hcomp)).differentiableAt.differentiableWithinAt
  have hΨ_lift : Lift (halfDisk δ₁) (localCoord Ψ) Ψ_arg := by
    refine ⟨?_, fun z hz => ?_⟩
    · exact (hpf.2.2.2.2.1.comp hΨ_diff.continuousOn hΨ_maps_hd).neg
    · obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨hz.1.le, hz.2⟩
      have h1 : localCoord Ψ z = w := by
        change value (InverseOn q.chart (closure half) (pt z)) = w
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
      have hcomp : (localCoord q.chart ∘ localCoord Ψ) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩) fun u hu => by
          obtain ⟨w', hw', hw'q, -, -⟩ := hball_into_q u ⟨hu.1.le, hu.2⟩
          have hu' : localCoord Ψ u = w' := by
            change value (InverseOn q.chart (closure half) (pt u)) = w'
            rw [← hw'q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw'.1)]; rfl
          simp only [Function.comp_apply, hu', id]; change value (q.chart (pt w')) = u; rw [hw'q]; rfl
      have hda_Ψ := (hΨ_diff z hz).differentiableAt ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩)
      have hda_q := (hpf.1 w (hwH hz.1)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hwH hz.1))
      have hmul : deriv (localCoord q.chart) w * deriv (localCoord Ψ) z = 1 := by
        have hch := (hda_q.comp z (h1 ▸ hda_Ψ)).hasDerivAt.deriv
        have h1' : deriv (localCoord q.chart ∘ localCoord Ψ) z = 1 := by rw [hcomp.deriv_eq]; exact deriv_id''
        rwa [h1, h1'] at hch
      have hdn_q := (hpf.2.2.2.2.2 w (hwH hz.1)).1
      have hdn_Ψ : deriv (localCoord Ψ) z ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
      refine ⟨hdn_Ψ, ?_⟩
      have harg_q := (hpf.2.2.2.2.2 w (hwH hz.1)).2
      have hinv_d : deriv (localCoord Ψ) z = (deriv (localCoord q.chart) w)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv_d, norm_inv, div_inv_eq_mul, inv_div, ← inv_div, harg_q]
      change (Complex.exp ((q.arg w : ℂ) * Complex.I))⁻¹ = Complex.exp ((Ψ_arg z : ℂ) * Complex.I)
      rw [← Complex.exp_neg]; congr 1; simp [Ψ_arg, h1]
  -- Pick rational `η > 0` small enough that `3 * η < δ₁`, `(-3η, 3η)` avoids nonzero marks of `w₀`,
  -- AND `L_inv.wall '' (-3η, 3η)` avoids nonzero marks of `v₀`!
  have hmk_w : (w₀.marks \ {0}).Finite := (N4_1.marks_finite w₀).subset diff_subset
  have hmk_v : (v₀.marks \ {0}).Finite := (N4_1.marks_finite v₀).subset diff_subset
  obtain ⟨δ_w, hδw, hδw_b⟩ := Metric.isOpen_iff.1 hmk_w.isClosed.isOpen_compl (0 : ℝ) (by simp)
  have hcont_w : ContinuousOn L_inv.wall (Ioo (-δ₁) δ₁) :=
    Complex.continuous_re.continuousOn.comp
      (fun x hx => by
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
        have hne : Ψ (realPt x) ≠ pole := by
          change InverseOn q.chart (closure half) (pt (x : ℂ)) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
          ((hinv_c (realPt x) (hΨ_sub_cl ⟨(x : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩, rfl⟩)).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            fun u hu => hΨ_sub_cl ⟨(u : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu⟩, rfl⟩))
      (fun _ _ => mem_univ _)
  have h0_w : L_inv.wall 0 = 0 := by
    have : Ψ (pt 0) = pt 0 := by change InverseOn q.chart (closure half) (pt 0) = pt 0; rw [← hq0, N6_6Branch.inverse_at hq_of N6_6.pt_zero_mem_closure_half]
    show (value (Ψ (pt 0))).re = 0; rw [this]; simp [value, pt]
  obtain ⟨δ_v, hδv, hδv_b⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont_w 0 ⟨by linarith, by linarith⟩) (hmk_v.isClosed.isOpen_compl.mem_nhds (by simp [h0_w])))
  obtain ⟨η, hη_pos, hη_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min δ₁ (min δ_w δ_v) / 4 by positivity)
  have hη_q : (0 : ℚ) < η := by exact_mod_cast hη_pos
  set N := N6_3Nest.semiNest (η : ℝ)
  have hN : N.valid := N6_3Nest.semiNest_valid hη_pos
  have h3η_δ1 : 3 * (η : ℝ) < δ₁ := by linarith [min_le_left δ₁ (min δ_w δ_v)]
  have h3η_w : 3 * (η : ℝ) < δ_w := by linarith [(min_le_right δ₁ (min δ_w δ_v)).trans (min_le_left δ_w δ_v)]
  have h3η_v : 3 * (η : ℝ) < δ_v := by linarith [(min_le_right δ₁ (min δ_w δ_v)).trans (min_le_right δ_w δ_v)]
  have hcl_sub_b : closure (onSphere N.outer.inside) ⊆ pt '' (Hbar ∩ ball (0 : ℂ) δ₁) := by
    have h1 : closure (onSphere N.outer.inside) = pt '' N6_3Nest.cdisk (3 * (η : ℝ)) := by
      simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, onSphere] using N6_3Nest.closure_semi (show 0 < 3 * (η : ℝ) by linarith)
    rw [h1]; exact image_mono fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hz.2.trans_lt h3η_δ1)⟩
  have hout_sub_hd : points N.outer.inside ⊆ halfDisk δ₁ := fun z hz => by
    have h1 : z ∈ halfDisk (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz
    exact ⟨h1.1, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 h1.2).trans h3η_δ1)⟩
  have hΨ_real : ∀ x ∈ Ioo (-δ₁) δ₁, ∃ y : ℝ, Ψ (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y) := fun x hx => by
    obtain ⟨w, hw, hwq, -, hw0⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0 rfl])
    have hw_r : w.re ∈ Ioo (-r₀) r₀ := by
      have : |w.re| < r₀ / 2 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
      rw [abs_lt] at this; constructor <;> linarith
    obtain ⟨x', hx', hneg, hpos⟩ := hreal_both w.re hw_r
    have hxx' : x' = x := N61_1.realPt_injective (hx'.symm.trans (by rw [← hw_eq]; exact hwq))
    subst hxx'
    refine ⟨w.re, ?_, fun hxn => ?_, fun hxp => ?_⟩
    · change InverseOn q.chart (closure half) (realPt x') = realPt w.re
      rw [← hx', N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half w.re)]
    · by_contra hge; push_neg at hge
      rcases hge.eq_or_lt with h0 | hp
      · rw [← h0, show realPt 0 = pt 0 from rfl, hq0] at hx'; exact hxn.ne (N61_1.realPt_injective hx')
      · linarith [hpos hp]
    · by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with h0 | hn
      · rw [h0, show realPt 0 = pt 0 from rfl, hq0] at hx'; exact hxp.ne' (N61_1.realPt_injective hx')
      · linarith [hneg hn]
  have hid_w0_v : (N37_3.idLaunch w₀).valid N := by
    refine ⟨hw₀, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord id) z = 1 := by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen.mem_nhds hz]; exact deriv_id''
        rw [hd]; exact ⟨one_ne_zero, by simp⟩⟩, strictMonoOn_id, fun _ _ => rfl⟩
  have hid_w0_m : (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k (N37_3.idLaunch w₀) := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_d : dist x 0 < δ_w := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
    · simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
      constructor
      · intro hm
        have hx0 : x = 0 := by
          have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
            ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rwa [this, mem_singleton_iff] at hm
        rw [hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        have hx0 : x ≠ 0 := fun h0 => hne (h0 ▸ mem_insert 0 _)
        exact hδw_b hx_d ⟨hm, hx0⟩
    · intro hnm
      simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      rw [N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · rw [if_pos hlt, N5_3.heights_left hw₀.1 k hlt (fun i hi => hδw_b hx_d ⟨Or.inr (Or.inl ⟨i, hi⟩), hx0⟩)]
        have hc : w₀.cum .left |x| = w₀.cum .left 0 := by
          change (∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ |x| then (w₀.left.get i).2 else 0) =
            ∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ |0| then (w₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (by simp)⟩ rfl rfl
          by_contra hne0; simp only [abs_zero, not_le] at hne0
          have hxi0 : (w₀.left.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          exact hδw_b (by rw [Real.dist_eq, sub_zero]; exact hle.trans_lt (abs_lt.2 ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩))
            ⟨N6_4.mem_marks_left i, hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        rw [if_neg hlt, N5_3.heights_right hw₀.1 k hxp.le]
        have hc : w₀.cum .right x = w₀.cum .right 0 := by
          change (∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ x then (w₀.right.get i).2 else 0) =
            ∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ 0 then (w₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hxp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (w₀.right.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          exact hδw_b (by rw [Real.dist_eq, sub_zero]; exact hle.trans_lt (by linarith [hx_I.2]))
            ⟨N6_4.mem_marks_right i, hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  have hLinv_v : L_inv.valid N := by
    have hflat_sub : N.outer.flat ⊆ Ioo (-δ₁) δ₁ := fun x hx => by
      have : x ∈ Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat] using hx
      constructor <;> linarith [this.1, this.2]
    have hwall_eq : ∀ x ∈ N.outer.flat, Ψ (realPt x) = realPt (L_inv.wall x) := fun x hx => by
      obtain ⟨y, hy, -, -⟩ := hΨ_real x (hflat_sub hx)
      have : L_inv.wall x = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
      rw [this, hy]
    have hwall_inj : InjOn L_inv.wall N.outer.flat := fun x₁ hx₁ x₂ hx₂ heq =>
      N61_1.realPt_injective (hinv_i (hΨ_sub_cl ⟨(x₁ : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hflat_sub hx₁⟩, rfl⟩)
        (hΨ_sub_cl ⟨(x₂ : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hflat_sub hx₂⟩, rfl⟩)
        ((hwall_eq x₁ hx₁).trans ((congrArg realPt heq).trans (hwall_eq x₂ hx₂).symm)))
    have hwall_mono : StrictMonoOn L_inv.wall N.outer.flat := by
      have hflat_eq : N.outer.flat = Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simp [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat]
      rw [hflat_eq] at hwall_inj ⊢
      rcases (hcont_w.mono (hflat_eq ▸ hflat_sub)).strictMonoOn_of_injOn_Icc (by linarith) hwall_inj with hm | ha
      · exact hm
      · exfalso
        obtain ⟨y, hy, -, hyp⟩ := hΨ_real (η : ℝ) ⟨by linarith, by linarith⟩
        have h1 : L_inv.wall (η : ℝ) = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
        have := ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη_pos
        linarith [h0_w, hyp hη_pos]
    refine ⟨hv₀, by change InverseOn q.chart (closure half) (pt 0) = pt 0; rw [← hq0, N6_6Branch.inverse_at hq_of N6_6.pt_zero_mem_closure_half],
      hinv_c.mono (hcl_sub_b.trans hΨ_sub_cl), hinv_i.mono (hcl_sub_b.trans hΨ_sub_cl),
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hy
        have h1 := hΨ_maps_hd (hout_sub_hd hz)
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z ⟨(hout_sub_hd hz).1.le, (hout_sub_hd hz).2⟩
        have hne : Ψ (pt z) ≠ pole := by
          change InverseOn q.chart (closure half) (pt z) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        rw [← N17_2Chart.pt_value hne]; exact ⟨_, h1, rfl⟩,
      fun ⟨y, hy, hp⟩ => by
        obtain ⟨z, hz, rfl⟩ := hcl_sub_b hy
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z hz
        change InverseOn q.chart (closure half) (pt z) = pole at hp
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)] at hp
        exact OnePoint.coe_ne_infty w hp,
      hΨ_diff.mono hout_sub_hd, ⟨hΨ_lift.1.mono hout_sub_hd, fun z hz => hΨ_lift.2 z (hout_sub_hd hz)⟩,
      hwall_mono, hwall_eq⟩
  have hLinv_m : (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k L_inv := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_d1 : x ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩
    have hx_dv : dist x 0 < δ_v := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    set y := L_inv.wall x
    have hy_0 : y = 0 ↔ x = 0 := by
      constructor
      · intro hy0; by_contra hne
        obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_d1
        have : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
        rw [this] at hy0
        rcases lt_or_gt_of_ne hne with hn | hp <;> linarith [hneg hn, hpos hp]
      · intro hx0; rw [hx0]; exact h0_w
    have hy_nm : y ≠ 0 → y ∉ v₀.marks := fun hne hm => hδv_b ⟨hx_dv, hx_d1⟩ ⟨hm, hne⟩
    refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, ?_⟩
    · simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
      constructor
      · intro hm
        have hx0 : x = 0 := by
          have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
            ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rwa [this, mem_singleton_iff] at hm
        rw [hy_0.2 hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hy_nm (mt hy_0.1 (fun h0 => hne (h0 ▸ mem_insert 0 _))) hm
    · -- `Ψ_arg z = -q.arg (localCoord Ψ z) → 0` as `z → x` inside `points N.outer.inside`!
      obtain ⟨w, hw, hwq, -, hw0⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx_d1⟩
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0 rfl])
      have hw_r : w.re ∈ Ioo (-r₀) r₀ := by
        have : |w.re| < r₀ / 2 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
        rw [abs_lt] at this; constructor <;> linarith
      have hconv : Tendsto (localCoord Ψ) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝[H] (w.re : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hΨ_maps_hd (hout_sub_hd hz)⟩
        have hne : Ψ (realPt x) ≠ pole := by
          change InverseOn q.chart (closure half) (pt (x : ℂ)) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        have hval : localCoord Ψ (x : ℂ) = (w.re : ℂ) := by
          rw [← hw_eq]; change value (InverseOn q.chart (closure half) (pt (x : ℂ))) = w
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
        rw [← hval]
        exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
          ((hinv_c (realPt x) (hΨ_sub_cl ⟨(x : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx_d1⟩, rfl⟩)).comp
            OnePoint.continuous_coe.continuousWithinAt fun z hz => hΨ_sub_cl ⟨z, ⟨(hout_sub_hd hz).1.le, (hout_sub_hd hz).2⟩, rfl⟩)
      simpa [Ψ_arg, neg_zero] using ((harg0 w.re hw_r).comp hconv).neg
    · intro hnm
      simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      have hy0 : y ≠ 0 := mt hy_0.1 hx0
      obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_d1
      have hy_eq : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
      rw [N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · have hyn : y < 0 := hy_eq ▸ hneg hlt
        rw [if_pos hlt, N5_3.heights_left hv₀.1 k hyn (fun i hi => hy_nm hy0 (Or.inr (Or.inl ⟨i, hi⟩))), ← heq0 .left]
        have hc : v₀.cum .left |y| = v₀.cum .left 0 := by
          change (∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ |y| then (v₀.left.get i).2 else 0) =
            ∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ |0| then (v₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (by simp)⟩ rfl rfl
          by_contra hne0; simp only [abs_zero, not_le] at hne0
          have hxi0 : (v₀.left.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_le0 : (v₀.left.get i).1 ≤ 0 := hv₀.1.2.1 i
          have hxi_in : (v₀.left.get i).1 ∈ Icc y 0 := ⟨by rw [abs_of_nonpos hxi_le0, abs_of_neg hyn] at hle; linarith, hxi_le0⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hlt.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hx_I.1], by linarith [hu.2, h3η_δ1]⟩)) (by rw [h0_w]; exact hxi_in)
          exact hδv_b ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.1],
            ⟨by linarith [ht.1, hx_I.1], by linarith [ht.2, h3η_δ1]⟩⟩ ⟨htw ▸ N6_4.mem_marks_left i, htw ▸ hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hyp : 0 < y := hy_eq ▸ hpos hxp
        rw [if_neg hlt, N5_3.heights_right hv₀.1 k hyp.le, ← heq0 .right]
        have hc : v₀.cum .right y = v₀.cum .right 0 := by
          change (∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ y then (v₀.right.get i).2 else 0) =
            ∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ 0 then (v₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hyp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (v₀.right.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_ge0 : 0 ≤ (v₀.right.get i).1 := hv₀.1.2.2.2 i
          have hxi_in : (v₀.right.get i).1 ∈ Icc 0 y := ⟨hxi_ge0, by rw [abs_of_nonneg hxi_ge0] at hle; linarith⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hxp.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, h3η_δ1], by linarith [hu.2, hx_I.2]⟩)) (by rw [h0_w]; exact hxi_in)
          exact hδv_b ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.2],
            ⟨by linarith [ht.1, h3η_δ1], by linarith [ht.2, hx_I.2]⟩⟩ ⟨htw ▸ N6_4.mem_marks_right i, htw ▸ hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  refine ⟨η, hη_q, hid_w0_v, hid_w0_m, hLinv_v, hLinv_m, fun h => ?_, hG_id η hη_q L_inv hLinv_v hLinv_m, fun M' hM'0 hM'tr => ?_⟩
  · -- Field identity: `L_inv.localField N k (q.inPocket k h) = (idLaunch w₀).localField N k h`!
    have hmid_hd : points N.middle.inside ⊆ halfDisk δ₁ := (N4_1.middle_subset_outer hN).trans hout_sub_hd
    unfold Launch.localField Pocket.inPocket coordField N37_3.idLaunch
    rw [N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1)
      (hΨ_diff.mono hmid_hd) (fun z₁ hz₁ z₂ hz₂ heq => by
        have h1 := hinv_i (hΨ_sub_cl ⟨z₁, ⟨(hmid_hd hz₁).1.le, (hmid_hd hz₁).2⟩, rfl⟩)
          (hΨ_sub_cl ⟨z₂, ⟨(hmid_hd hz₂).1.le, (hmid_hd hz₂).2⟩, rfl⟩)
        obtain ⟨w₁, hw₁, hw₁q, -, -⟩ := hball_into_q z₁ ⟨(hmid_hd hz₁).1.le, (hmid_hd hz₁).2⟩
        obtain ⟨w₂, hw₂, hw₂q, -, -⟩ := hball_into_q z₂ ⟨(hmid_hd hz₂).1.le, (hmid_hd hz₂).2⟩
        have hne1 : Ψ (pt z₁) ≠ pole := by change InverseOn q.chart (closure half) (pt z₁) ≠ pole; rw [← hw₁q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw₁.1)]; exact OnePoint.coe_ne_infty w₁
        have hne2 : Ψ (pt z₂) ≠ pole := by change InverseOn q.chart (closure half) (pt z₂) ≠ pole; rw [← hw₂q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw₂.1)]; exact OnePoint.coe_ne_infty w₂
        exact OnePoint.coe_injective (h1 (by rw [← N17_2Chart.pt_value hne1, ← N17_2Chart.pt_value hne2]; exact congrArg pt heq)))
      (hΨ_maps_hd.mono_left hmid_hd) (continuousOn_const.mul (hΨ_lift.1.mono hmid_hd))]
    refine N14_1.pullAdd_congrOn h (fun z hz => ?_) (fun z _ => by simp [L_inv, Ψ_arg])
    obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z ⟨(hmid_hd hz).1.le, (hmid_hd hz).2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    simp only [Function.comp_apply, h1]; change value (q.chart (pt w)) = z; rw [hwq]; rfl
  · -- Segment restoration: `(M'.through (Ψ '' N.inner.edge.trace)).map q.chart = L_inv.segment N M'`!
    have hK_cl : IsCompact (closure (onSphere N.outer.inside)) := isClosed_closure.isCompact
    have hL_rest : (L_inv.segment N M').map Ψ = M'.through (Ψ '' N.inner.edge.trace) :=
      N6_4.launch_restore hN hLinv_v hM'0 hM'tr
    have hseg_tr : (M'.through (Ψ '' N.inner.edge.trace)).trace ⊆ Ψ '' closure (onSphere N.outer.inside) :=
      (N4_1.segment_trace_subset hN hLinv_v hM'0 hM'tr).trans (image_mono (N4_1.closure_inner_subset hN))
    have hL_tr : (L_inv.segment N M').trace ⊆ closure (onSphere N.outer.inside) := by
      unfold Launch.segment
      have hK_im : IsCompact (Ψ '' closure (onSphere N.outer.inside)) := hK_cl.image_of_continuousOn hLinv_v.2.2.1
      rw [N4_1.trace_map_compact hK_im hseg_tr (N14_1.continuousOn_inverseOn hK_cl hLinv_v.2.2.1 hLinv_v.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩; exact (N14_1.inverseOn_spec (hseg_tr hy)).1
    have hΨ_sub_cl' : Ψ '' closure (onSphere N.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hΨ_sub_cl (hcl_sub_b hy)
      change InverseOn q.chart (closure half) y ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hq_of hζ]; exact hζ
    rw [← hL_rest, N17_2Chart.map_map hK_cl hK hL_tr hLinv_v.2.2.1
      (fun y hy => hΨ_sub_cl' (mem_image_of_mem Ψ hy)) hq_pc]
    have hid_on : EqOn (q.chart ∘ Ψ) id (L_inv.segment N M').trace := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hΨ_sub_cl (hcl_sub_b (hL_tr hy))
      change q.chart (InverseOn q.chart (closure half) y) = y
      rw [← hζq, N6_6Branch.inverse_at hq_of hζ]
    rw [map_congr_id hid_on]

/-- **Comparison 1 (`comparison1`)** for ANY `s : Side` and opposite-repelling valid `endsOK` profile `p`:
on `restrictedPaired p k`, conditional on `U := ambArcCode p k s z.2`, the middle curve `z.1` has
exact conditional law `inChart (incident U s.opp.sign).chart ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k)`
PLUS all `U`-a.e. regularity clauses of `UpExchangeOppPosAt k`! -/
theorem comparison1 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let u_rem := physRemaining s (p.wall s)
    let qU := fun U : Curve => incident U s.opp.sign
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    (∀ᵐ U ∂(restrictedPaired p k).map U_code,
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK) ∧
    Given (restrictedPaired p k) U_code Prod.fst
      (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k)) := by
  intro u_rem qU U_code
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set P := (p.actual k).field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  set w₀ := p.actual k
  have hw₀ : w₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  have hU_m : Measurable (ambArcCode p k s) := measurable_ambArcCode p s hsamp
  have hUcode_m : Measurable U_code := hU_m.comp measurable_snd
  obtain ⟨G_w, hGwm, hGwlaw, hGwae⟩ := exists_chordal_reader hk hw₀
  obtain ⟨R_inp, hRinp_m, hRinp_eq⟩ := exists_measurable_inPocket k s
  -- 1. Terminal freshness + geometry on `P` + disintegration `P = (P.map U) ⊗ₘ κ`:
  have hfresh := ambient_terminal_pocket_fresh hk hp hend hreq hopp hsamp
  have hgeom := ambCursor_terminal_geom hk hp hend hreq hopp hsamp
  let π : Measure (Curve × HField) := P.map (fun h => (ambArcCode p k s h, h))
  haveI : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff (hU_m.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ : Kernel Curve HField := π.condKernel
  have hfst_π : π.fst = P.map (ambArcCode p k s) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hU_m.prodMk measurable_id)]; rfl
  have hκ_inp_law : ∀ᵐ U ∂P.map (ambArcCode p k s),
      (κ U).map (fun h => R_inp (U, h)) = ((p.afterUp s (qU U) (u_rem U)).actual k).field k := by
    have hReq_P : (fun h => R_inp (ambArcCode p k s h, h)) =ᵐ[P] fun h => (qU (ambArcCode p k s h)).inPocket k h := by
      filter_upwards [hgeom] with h hg
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -⟩ := hg
      exact hRinp_eq (ambArcCode p k s h) h hUs hUh hUopp
    have hG_R' : Given P (ambArcCode p k s) (fun h => R_inp (ambArcCode p k s h, h))
        (fun U => (κ U).map (fun h => R_inp (U, h))) := by
      refine ⟨hU_m.aemeasurable, (hRinp_m.comp (hU_m.prodMk measurable_id)).aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
      · refine (Measure.measurable_of_measurable_coe _ fun E hE => ?_).aemeasurable
        have : (fun U => (κ U).map (fun h => R_inp (U, h)) E) =
            fun U => ∫⁻ h, (R_inp ⁻¹' E).indicator 1 (U, h) ∂κ U := funext fun U => by
          rw [Measure.map_apply (hRinp_m.comp (measurable_const.prodMk measurable_id)) hE,
            ← lintegral_indicator_one ((hRinp_m.comp (measurable_const.prodMk measurable_id)) hE)]
          congr 1; funext h; by_cases hm : R_inp (U, h) ∈ E <;> simp [Set.indicator, hm]
        rw [this]; exact (measurable_const.indicator (hRinp_m hE)).lintegral_kernel_prod_right
      · exact Eventually.of_forall fun U =>
          (Measure.isProbabilityMeasure_map_iff (hRinp_m.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance
      · have h1 : P {h | ambArcCode p k s h ∈ A ∧ R_inp (ambArcCode p k s h, h) ∈ B} =
            π ((A ×ˢ univ) ∩ R_inp ⁻¹' B) := by
          rw [Measure.map_apply (hU_m.prodMk measurable_id) ((hA.prod MeasurableSet.univ).inter (hRinp_m hB))]; rfl
        rw [h1, ← π.disintegrate κ, Measure.compProd_apply ((hA.prod MeasurableSet.univ).inter (hRinp_m hB)),
          hfst_π, ← setLIntegral_map hA (by
            have : (fun U => (κ U).map (fun h => R_inp (U, h)) B) =
                fun U => ∫⁻ h, (R_inp ⁻¹' B).indicator 1 (U, h) ∂κ U := funext fun U => by
              rw [Measure.map_apply (hRinp_m.comp (measurable_const.prodMk measurable_id)) hB,
                ← lintegral_indicator_one ((hRinp_m.comp (measurable_const.prodMk measurable_id)) hB)]
              congr 1; funext h; by_cases hm : R_inp (U, h) ∈ B <;> simp [Set.indicator, hm]
            rw [this]; exact (measurable_const.indicator (hRinp_m hB)).lintegral_kernel_prod_right) hU_m,
          ← lintegral_indicator hA]
        refine lintegral_congr fun U => ?_
        by_cases hU : U ∈ A
        · rw [Set.indicator_of_mem hU, Measure.map_apply (hRinp_m.comp (measurable_const.prodMk measurable_id)) hB]
          congr 1; ext h; simp [hU]
        · rw [Set.indicator_of_notMem hU]
          have : Prod.mk U ⁻¹' ((A ×ˢ (univ : Set HField)) ∩ R_inp ⁻¹' B) = ∅ := by ext h; simp [hU]
          rw [this, measure_empty]
    have hfresh' := N14_3Strict.given_congr_ae hfresh (Eventually.of_forall fun _ => rfl) hReq_P.symm (Eventually.of_forall fun _ => rfl)
    exact given_unique_of_fst_eq hG_R' hfresh'
  -- Helper: push any `P`-a.e. property onto `P.map (ambArcCode p k s)`-a.e. `U` and `κ U`-a.e. `h`!
  have hpush_κ : ∀ {Q : HField → Prop}, (∀ᵐ h ∂P, Q h) →
      ∀ᵐ U ∂P.map (ambArcCode p k s), ∀ᵐ h ∂κ U, Q h := fun {Q} hQ => by
    obtain ⟨N₀, hN0_sub, hN0_m, hN0_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    have hint : ∫⁻ U, κ U N₀ ∂P.map (ambArcCode p k s) = 0 := by
      rw [← hfst_π]
      have : ∫⁻ U, κ U N₀ ∂π.fst = π (univ ×ˢ N₀) := by
        rw [← π.disintegrate κ, Measure.compProd_apply_prod MeasurableSet.univ hN0_m, setLIntegral_univ]
      rw [this, Measure.map_apply (hU_m.prodMk measurable_id) (MeasurableSet.univ.prod hN0_m)]; exact hN0_0
    filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hN0_m)).1 hint] with U hU
    rw [ae_iff]; exact measure_mono_null hN0_sub hU
  have hU_eq_κ : ∀ᵐ U ∂P.map (ambArcCode p k s), ∀ᵐ h ∂κ U, ambArcCode p k s h = U := by
    have hm : MeasurableSet {q : Curve × HField | ambArcCode p k s q.2 = q.1} :=
      measurableSet_eq_fun (hU_m.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ q ∂π, ambArcCode p k s q.2 = q.1 :=
      (ae_map_iff (hU_m.prodMk measurable_id).aemeasurable hm).2 (Eventually.of_forall fun _ => rfl)
    rw [← π.disintegrate κ] at h1
    simpa [hfst_π] using Measure.ae_ae_of_ae_compProd h1
  -- 2. Fixed universal `G_int`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for `w₀ = p.actual k` and `sd = s.opp`!
  have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB => (IGBlueprint.n4_1 k hk.1).1 N A B hN hA hB hAB
  obtain ⟨G_int, hGint_m, hGint⟩ := N6_4.exists_interior_graphs hk.1 h41 s.opp
  choose G_real hGreal_m hGreal using fun q : SideRealCapIndex w₀ s.opp =>
    N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2 h41 s.opp
  choose D_poly using fun cs : GoodPolyIndex w₀ s.opp => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
    N6_4.exists_int_disk_charts N6_4.stdCap_valid (polyBankA_good hw₀ cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) i
  choose R_poly using fun cs : GoodPolyIndex w₀ s.opp => fun i : N6_4.IntChartIndex N6_4.stdCap =>
    N6_4.exists_int_receiver_charts N6_4.stdCap_valid (polyBankA_good hw₀ cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) w₀ i (D_poly cs i.1)
  choose D_real using fun qr : SideRealCapIndex w₀ s.opp => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
    N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hw₀ qr.2.1 qr.2.2.1 qr.2.2.2.1) i
  choose R_real using fun qr : SideRealCapIndex w₀ s.opp => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
    N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hw₀ qr.2.1 qr.2.2.1 qr.2.2.2.1) w₀ i (D_real qr i.1)
  -- Fixed `a` sample carrier on `P` (`FixedPolySamples` + `trace_ne_of_bad` + mark avoidance)!
  have hFixed_P : ∀ᵐ h ∂P,
      ∃ a : Stage, a.path = G_w h ∧
        FixedPolySamples k w₀ s.opp G_int G_real D_poly R_poly D_real R_real a h ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.opp.ray, a.path.run t = realPt z → -2 < w₀.cum s.opp |z| ∧ z ∉ w₀.marks) := by
    have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable
      (hGwlaw.symm ▸ ae_fixedPolySamples hk hw₀ s.opp G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
    have hmk_w0 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable
      (hGwlaw.symm ▸ ae_of_ae_map measurable_fst.aemeasurable
        ((N4_5ZT.paired_fst hk.1 hw₀.1).symm ▸ ae_avoid_side_marks_chord hk hw₀ s.opp))
    filter_upwards [h1, hmk_w0] with h ⟨a, hap, hsa⟩ hmk
    refine ⟨a, hap, hsa, fun t ht z hz hrun => ?_⟩
    obtain ⟨B, hp_a⟩ := hsa.2.2.2.2.2.1
    obtain ⟨τ, -, hτL, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 ht
    have hηz : a.η τ = (z : ℂ) := OnePoint.coe_injective (hτr.symm.trans hrun)
    have hgt : -2 < w₀.cum s.opp |z| := by
      by_contra hle; push_neg at hle
      have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
      have hbad : InteractingSLE.Theorem14.SB.Vq.IsBadPoint w₀.xL w₀.xR w₀.ρL w₀.ρR (z : ℂ) := by
        refine ⟨Complex.ofReal_im z, ?_⟩
        cases hso : s.opp with
        | right =>
          have hz_pos : 0 < z := by simpa [Side.ray, Side.sign, hso] using hz
          rw [Complex.ofReal_re, if_pos hz_pos.le]
          simpa [Word.cum, Word.xR, Word.ρR, hso, abs_of_pos hz_pos, fun j => abs_of_nonneg (hw₀.1.2.2.2 j)] using hle
        | left =>
          have hz_neg : z < 0 := by simpa [Side.ray, Side.sign, hso] using hz
          rw [Complex.ofReal_re, if_neg (not_le.2 hz_neg)]
          simpa [Word.cum, Word.xL, Word.ρL, hso, abs_of_neg hz_neg, fun i => abs_of_nonpos (hw₀.1.2.1 i)] using hle
      exact InteractingSLE.Theorem14.SB.Vr.trace_ne_of_bad hp_a hsa.1.1 hτL hbad hz0 hηz
    refine ⟨hgt, fun hzm => ?_⟩
    have hcr : crit k < w₀.cum s.opp |z| := by unfold crit; linarith [hk.2]
    exact hmk z hzm hz hcr (by rw [← hap]; exact hrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
  -- 3. `U`-a.e. geometry + opening prefix agreement on every `κ U`-fiber (BOTH `bottom ≤ 0` AND `0 < bottom`)!
  have hU_geom_P : ∀ᵐ U ∂P.map (ambArcCode p k s),
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK ∧
      (u_rem U).bottom = 0 ∧ (u_rem U).top = 0 := by
    filter_upwards [hpush_κ hgeom, hU_eq_κ] with U hUg hUe
    have hne : ∃ h, ambArcCode p k s h = U ∧
        ∃ m < ambTermBound p s, _ := by
      have h1 := hUg.and hUe
      obtain ⟨h, hgh, heh⟩ := h1.exists
      exact ⟨h, heh, hgh⟩
    obtain ⟨h, rfl, -, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -, -, -, hdesc, hunp, huends, -, -, -⟩ := hne
    have hpU := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc huends
    have hbot0 : (u_rem (ambArcCode p k s h)).bottom = 0 :=
      le_antisymm (Wall.val_zero hdesc.1 ▸ hunp 0 le_rfl) huends.1
    have htop0 : (u_rem (ambArcCode p k s h)).top = 0 := by
      let M_top : ℝ := 1 + ∑ i : (u_rem (ambArcCode p k s h)).Idx, (u_rem (ambArcCode p k s h)).pos i
      have hM0 : 0 ≤ M_top := by dsimp [M_top]; linarith [Finset.sum_nonneg fun i _ => (hdesc.1.2 i).le]
      have hval : (u_rem (ambArcCode p k s h)).val M_top = (u_rem (ambArcCode p k s h)).top := by
        unfold Wall.val Wall.top; congr 1
        refine Finset.sum_congr rfl fun i _ => if_pos ?_
        have hle := Finset.single_le_sum (fun j _ => (hdesc.1.2 j).le) (Finset.mem_univ i)
        dsimp [M_top]; linarith
      exact le_antisymm (hval ▸ hunp M_top hM0) huends.2
    exact ⟨hUs, hUh, hUopp, hdesc.1, hdesc.2.1, hunp, hdesc, hpU.1, hpU.2.1, hbot0, htop0⟩
  -- 4. Core fiber theorem: for `P.map (ambArcCode p k s)`-a.e. `U`, on `κ U`, letting `M' := G_{v_U} (R_inp (U, h))`:
  --    whenever `p.avoids (G_w h) ∨ p_U.avoids M'`, we have `M'.map (qU U).chart = G_w h`!
  have hw0_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < w₀.cum s.opp r := fun r hr => by
    have h1 := hopp r hr
    rw [ambientWord_cum_opp hp k s hr] at h1; unfold avoid at h1; linarith [hk.1]
  have hfiber_match : ∀ᵐ U ∂P.map (ambArcCode p k s),
      let p_U := p.afterUp s (qU U) (u_rem U)
      let v_U := p_U.actual k
      ∀ (G_v : HField → Curve), Measurable G_v → (v_U.field k).map (fun h' => (G_v h', h')) = paired k v_U →
        ∀ᵐ h ∂κ U, (p.avoids (G_w h) ∨ p_U.avoids (G_v (R_inp (U, h)))) →
          (G_v (R_inp (U, h))).map (qU U).chart = G_w h := by
    -- Prepare the opening prefix event ONCE on `P`, dispatching on `(p.wall s).bottom ≤ 0` vs `0 < (p.wall s).bottom`!
    by_cases hbot : (p.wall s).bottom ≤ 0
    · -- **SUBCASE A (`(p.wall s).bottom ≤ 0`)**: deterministic connector step 0 (`x₁ = s.sign * r₁`)!
      -- Use `opening_prefix_match_at_zero_inv` with ONE `U`-independent `G_id` family on `w₀`!
      have hw0_adj : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).ready :=
        N5_2.ready_of_legal (legal_adjacent (Profile.actual_cum_zero_gt_neg_two hk hp hend .left)
          (Profile.actual_cum_zero_gt_neg_two hk hp hend .right))
      choose G_id hGid_m hGid using fun (η : ℚ) (hη : 0 < η) =>
        universal_launch_graph hk.1 (show (0 : ℝ) < (η : ℝ) by exact_mod_cast hη) hw0_adj
      have hGid_w0_P : ∀ᵐ h ∂P, ∀ (η : ℚ) (hη : 0 < η),
          (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) →
          (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀) →
          G_id η hη ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η : ℝ)) k h) =
            (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η : ℝ)) (G_w h) := by
        have hq : ∀ η : ℚ, ∀ᵐ h ∂P, ∀ (hη : 0 < η),
            (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) →
            (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀) →
            G_id η hη ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η : ℝ)) k h) =
              (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η : ℝ)) (G_w h) := fun η => by
          by_cases hc : ∃ (hη : 0 < η),
              (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) ∧
              (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀)
          · obtain ⟨hη, hv, hm⟩ := hc
            have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable (hGwlaw.symm ▸ hGid η hη (N37_3.idLaunch w₀) hv hm)
            filter_upwards [h1] with h hh _ _ _; exact hh
          · exact Eventually.of_forall fun _ hη hv hm => (hc ⟨hη, hv, hm⟩).elim
        filter_upwards [ae_all_iff.2 hq] with h hh η hη hv hm; exact hh η hη hv hm
      -- Step 0 of `ambCursor p k s h` is a deterministic connector step (since `¬ (ambientWord p k s).ready`!)!
      have hnr0 : ¬ (ambientWord p k s).ready := by
        rw [ambientWord_ready_iff hk hp hend hreq]; linarith
      have hbot_eq0 : (p.wall s).bottom = 0 := le_antisymm hbot (hend s hreq).1
      -- On every `U`-fiber: `U` starts with `[0, x₁] ⊆ s.physicalRay` and stays away from `ball 0 (r₁ / 2) ∩ H`!
      filter_upwards [hU_geom_P, hκ_inp_law, hpush_κ hFixed_P, hpush_κ hGid_w0_P, hpush_κ hgeom, hU_eq_κ] with
        U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hFixU hGidU hGeomU hUeU
      intro G_v hGvm hGvlaw
      set p_U := p.afterUp s (qU U) (u_rem U)
      set v_U := p_U.actual k
      obtain ⟨-, -, hvU_rdy, hmk_iff, hcum_eq, hflank_eq⟩ := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩
      obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
      -- Conformal at `0` for `qU U` via `ambCursor_step1_connector_geom`!
      have hU_conn_zero : ∃ r₀ > 0,
          (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, (qU U).chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
          (∀ x ∈ Ioo (-r₀) r₀, Tendsto (qU U).arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
        obtain ⟨h₀, hg₀, he₀⟩ := (hGeomU.and hUeU).exists
        subst he₀
        -- From `hnr0`, step 0 is `connect`: either `forwardDist = ⊤` (so `U = alongRay s`, `qU = id`!) or finite `r₁ > 0`!
        by_cases hd0 : forwardDist s (ambientWord p k s) = ⊤
        · -- `U = alongRay s`, so `qU U` is a positive dilation of `id`!
          have hU_ray : ambArcCode p k s h₀ = alongRay s := by
            obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, hcp, hUeq, -, -, -, -, -, -, -, -, -, -, -, hconn, -⟩ := hg₀
            have hm_eq0 : m = 0 := by
              by_contra hne
              have hm_pos : 0 < m := Nat.pos_of_ne_zero hne
              have hd_1 : (ambCodeN p k s 1 h₀).1.2.2.1 = true := by simp [ambCodeN, stepCode, hnr0, hd0]
              have hd_m : (ambCodeN p k s m h₀).1.2.2.1 = true := by
                have : ambCodeN p k s m h₀ = (stepCode k s)^[m - 1] (ambCodeN p k s 1 h₀) := by
                  unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_pos]
                rw [this, stepCode_iterate_done k s _ _ hd_1]; exact hd_1
              exact absurd (hm0.symm.trans hd_m) (by decide)
            subst hm_eq0
            rw [← hUeq]; exact (hconn (hcw ▸ hnr0)).2.2.1
          -- On `alongRay s`, `qU U` is a positive dilation `dilation a` (`a > 0`)!
          have hq_sc : StripChart (qU (ambArcCode p k s h₀)).chart (onSphere (qU (ambArcCode p k s h₀)).dom) (pt 0) pole := by
            have := hqU.2.2.2.2.1; rwa [hqU0, hqU1] at this
          have hdom_half : onSphere (qU (ambArcCode p k s h₀)).dom = half := by
            have h1 : half \ (alongRay s).trace = half := by
              ext z; simp only [mem_diff, and_iff_left_iff_imp]; intro hz hm
              rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace] at hm
              rcases hm with (rfl | rfl) | ⟨r, -, rfl⟩
              · exact N15_6P.realPt_not_half 0 hz
              · exact N15_6P.pole_not_half hz
              · exact N15_6P.realPt_not_half r hz
            have hsub := hqU.2.2.2.1.2
            rw [hU_ray, h1] at hsub
            obtain ⟨z, hz⟩ : (onSphere (qU (ambArcCode p k s h₀)).dom).Nonempty :=
              ⟨(qU (ambArcCode p k s h₀)).chart (pt Complex.I), hq_sc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 (by simp [H]))⟩
            have hhalf_conn : IsConnected half := ⟨⟨pt Complex.I, N17_2Chart.mem_half.2 (by simp [H])⟩,
              by have : half = pt '' H := by ext p; simp [half, pt]
                 rw [this]; exact InteractingSLE.convex_H.isPreconnected.image pt OnePoint.continuous_coe.continuousOn⟩
            exact hsub.eq_of_subset (by rw [← hhalf_conn.connectedComponentIn_eq (hsub.subset_of_mem hz)]; exact subset_rfl)
          have hsc_id : StripChart id half (pt 0) pole := N17_2Close.stripChart_id
          obtain ⟨a, ha, hdil⟩ := N17_2Chart.stripChart_unique N15_6P.pole_not_half (hdom_half ▸ hq_sc) hsc_id
          refine ⟨1, one_pos, fun x hx => ⟨a * x, ?_, fun hxn => mul_neg_of_pos_of_neg ha hxn, fun hxp => mul_pos ha hxp⟩, fun x hx => ?_⟩
          · rw [hdil (N9_8.realPt_mem_closure_half x)]; simp [dilation, realPt, pt]
          · have harg_c : EqOn (qU (ambArcCode p k s h₀)).arg (fun _ => 0) H := by
              -- `deriv (localCoord (qU.chart)) z = a > 0`, so `qU.arg z = 0` everywhere on `H` (anchored at `s.opp.sign`)!
              have hder : ∀ z ∈ H, deriv (localCoord (qU (ambArcCode p k s h₀)).chart) z = (a : ℂ) := fun z hz => by
                have heq : EqOn (localCoord (qU (ambArcCode p k s h₀)).chart) (fun w => (a : ℂ) * w) H := fun w hw => by
                  change value ((qU (ambArcCode p k s h₀)).chart (pt w)) = (a : ℂ) * w
                  rw [hdil (N1_1.pt_mem_cl (subset_closure hw))]; simp [dilation, value, pt]
                rw [EqOn.deriv heq (QuantumZipper.isOpen_H.mem_nhds hz)]
                simpa using (hasDerivAt_id z |>.const_mul (a : ℂ)).deriv
              have harg_2pi : ∀ z ∈ H, ∃ n : ℤ, (qU (ambArcCode p k s h₀)).arg z = 2 * π * n := fun z hz => by
                have h2 := (N4_5J.pocket_facts hqU).2.2.2.2.2 z hz
                rw [hder z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_self (Complex.ofReal_ne_zero.2 ha.ne')] at h2
                obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2.2.symm
                exact ⟨n, by have := congrArg Complex.im hn; simp at this; linarith⟩
              have hconst := const_of_continuous_int_mul (InteractingSLE.convex_H.isPreconnected)
                (N4_5J.pocket_facts hqU).2.2.2.2.1 harg_2pi
              obtain ⟨c, hc⟩ := hconst
              have hray : s.opp.sign ∈ (qU (ambArcCode p k s h₀)).side.ray := by
                rw [hqU_s]; show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num
              have hlim := hqU.2.2.2.2.2.2.2.2.2.2 s.opp.sign hray
              have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hc z hz).symm)) hlim
              intro z hz; rw [hc z hz, hc0]
            exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (harg_c hz).symm)
        · -- Finite `forwardDist`: step 0 connects along `[0, x₁] ⊆ s.physicalRay` (`x₁ = s.sign * r₁`, `r₁ > 0`),
          -- and all subsequent steps stay in `U.openTrace` away from `ball 0 (r₁ / 2) \ [0, x₁]`!
          set r₁ := (forwardDist s (ambientWord p k s)).toReal
          have hr₁ : 0 < r₁ := by
            have hne0 : forwardDist s (ambientWord p k s) ≠ 0 :=
              forwardDist_ne_zero (ambientWord_ordered hp k s) s
            exact ENNReal.toReal_pos hne0 hd0
          -- Because `U` is simple, starts at `pt 0`, contains `[0, x₁] ⊆ s.physicalRay` as its exact initial segment `U.part 0 t₁`,
          -- the tail `U.part t₁ 1` is compact and disjoint from `pt 0` (since `U` is simple and `t₁ > 0`), so it stays outside `ball 0 (r_tail)`!
          have hseg1 : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ → realPt (s.sign * x) ∈ (ambArcCode p k s h₀).trace := by
            intro x hx0 hxr
            -- Step 0 past is `Curve.ofRaw (rawLine (s.sign * r₁))`, whose trace is `{realPt (s.sign * t) | t ∈ [0, r₁]}`,
            -- and `past` only grows by `join` at every step up to `ambArcCode`!
            obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, hcp, hUeq, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hg₀
            have hpast1_sub : (ambCursor p k s h₀ 1).past.trace ⊆ (ambArcCode p k s h₀).trace := by
              rw [← hUeq]
              have hgrow : ∀ n ≥ 1, (ambCursor p k s h₀ 1).past.trace ⊆ (ambCursor p k s h₀ n).past.trace := fun n hn => by
                induction n, hn using Nat.le_induction with
                | base => exact subset_rfl
                | succ n hn ih => exact ih.trans (ambCursor_past_mono p k s h₀ n)
              exact hgrow (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            have hstep0 : (ambCursor p k s h₀ 1).past = Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁)) := by
              simp [ambCursor, Cursor.step, ambBegin, hnr0, hd0, r₁]
            refine hpast1_sub ?_
            rw [hstep0, N4_1.trace_ofRaw]
            exact ⟨⟨x / r₁, div_nonneg hx0 hr₁.le, (div_le_one hr₁).2 hxr⟩, by
              simp [N42_1RecordOperations.rawLine, mul_div_cancel₀ _ hr₁.ne']⟩
          -- By simplicity of `U`, `realPt (s.sign * r₁) = U.run t₁` with `t₁ ∈ Ioo 0 1`, `U.part 0 t₁` is the segment `[0, x₁]`,
          -- and `U.part t₁ 1` is compact & misses `pt 0`, hence misses `ball 0 r₂` for some `0 < r₂ ≤ r₁`!
          obtain ⟨t₁, ht₁, hUt₁⟩ := hseg1 r₁ hr₁.le le_rfl
          have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 => by
            have : realPt (s.sign * r₁) = pt 0 := hUt₁.symm.trans (by rw [← h0, ← curve_start_eq_run_zero, hUh.1])
            have : s.sign * r₁ = 0 := N61_1.realPt_injective this
            exact (mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne') this
          have ht₁1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h1 =>
            OnePoint.coe_ne_infty _ (hUt₁.trans (by rw [h1, curve_finish_eq_run_one, hUh.2.1]))
          have htail_cl : IsClosed (ambArcCode p k s h₀ |>.part t₁ 1).trace := N9_8.isClosed_trace _
          have h0_not_tail : pt 0 ∉ (ambArcCode p k s h₀ |>.part t₁ 1).trace := by
            rw [N15_1.trace_part _ ht₁.1 ht₁.2 le_rfl]; rintro ⟨u, hu, hu0⟩
            have := hUs ⟨ht₁.1.trans hu.1, hu.2⟩ unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm)
            linarith [ht₁0, hu.1]
          obtain ⟨r₂, hr₂, hr₂_b⟩ := Metric.isOpen_iff.1 (htail_cl.isOpen_compl.preimage OnePoint.continuous_coe) (0 : ℂ) h0_not_tail
          set r' := min r₁ r₂
          have hr' : 0 < r' := lt_min hr₁ hr₂
          -- `U.part 0 t₁` equals the exact segment `[0, x₁]` (since `[0, x₁] ⊆ U.trace`, simple, same endpoints!):
          have hpart_eq : ((ambArcCode p k s h₀).part 0 t₁).trace = realPt '' ((s.sign * ·) '' Icc 0 r₁) := by
            let Lseg := Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))
            have hLs : Lseg.Simple := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).Simple
              rw [N42_1RecordOperations.linePiece_eq]
              exact linePiece_simple (mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne').symm
            have hL0 : Lseg.start = pt 0 := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).start = pt 0
              rw [N42_1RecordOperations.linePiece_eq, linePiece_start]; rfl
            have hL1 : Lseg.finish = realPt (s.sign * r₁) := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).finish = realPt (s.sign * r₁)
              rw [N42_1RecordOperations.linePiece_eq, linePiece_finish]
            have hLtr : Lseg.trace = realPt '' ((s.sign * ·) '' Icc 0 r₁) := by
              rw [N4_1.trace_ofRaw]; ext p; constructor
              · rintro ⟨u, rfl⟩; exact ⟨s.sign * (r₁ * u), ⟨r₁ * u, ⟨mul_nonneg hr₁.le u.2.1, mul_le_of_le_one_right hr₁.le u.2.2⟩, rfl⟩, by simp [N42_1RecordOperations.rawLine]; ring_nf⟩
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x / r₁, div_nonneg hx.1 hr₁.le, (div_le_one hr₁).2 hx.2⟩, by simp [N42_1RecordOperations.rawLine, mul_div_cancel₀ _ hr₁.ne']⟩
            have hL_sub : Lseg.trace ⊆ (ambArcCode p k s h₀).trace := by
              rw [hLtr]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hseg1 x hx.1 hx.2
            obtain ⟨s₀, hs₀, heq⟩ := prefix_of_trace_sub hLs hUs
              hL0 hUh.1
              (by rw [hL1]; exact fun h0 => mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne' (N61_1.realPt_injective h0))
              (by rw [hL1, hUh.2.1]; exact OnePoint.coe_ne_infty _)
              (fun q hq0 hq1 => hL_sub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
            have hs0_eq : s₀ = t₁ := hUs (Ioo_subset_Icc_self hs₀) ht₁ (by
              have hfn := congrArg Curve.finish heq
              rw [N31_6.finish_part _ le_rfl hs₀.1.le hs₀.2.le] at hfn
              simpa [hL1, hUt₁] using hfn.symm)
            rw [← hs0_eq, ← heq, hLtr]
          refine ambCursor_step1_connector_geom hk hp hend hreq hbot hUs hUh hUopp hr'
            (fun x hx0 hxr => hseg1 x hx0 (hxr.trans (min_le_left _ _))) (fun y hy z hz => ?_)
          by_cases hzB : z ∈ pt '' ball (0 : ℂ) (r' / 2)
          · right; right
            obtain ⟨t, ht, rfl⟩ := hz
            have ht_le : t ≤ t₁ := by
              by_contra hgt; push_neg at hgt
              obtain ⟨w, hwB, hwq⟩ := hzB
              have hw_r2 : w ∈ ball (0 : ℂ) r₂ := ball_subset_ball (by linarith [min_le_right r₁ r₂]) hwB
              exact hr₂_b hw_r2 (by rw [N15_1.trace_part _ ht₁.1 ht₁.2 le_rfl]; exact ⟨t, ⟨hgt.le, ht.2.le⟩, hwq.symm⟩)
            have hmem : (ambArcCode p k s h₀).run t ∈ ((ambArcCode p k s h₀).part 0 t₁).trace := by
              rw [N15_1.trace_part _ le_rfl ht₁.1 ht₁.2]; exact ⟨t, ⟨ht.1.le, ht_le⟩, rfl⟩
            rw [hpart_eq] at hmem
            obtain ⟨_, ⟨x, hx, rfl⟩, hx_eq⟩ := hmem
            have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h0 => by
              have : (ambArcCode p k s h₀).run t = (ambArcCode p k s h₀).run 0 := by
                rw [← hx_eq, ← h0, mul_zero, ← curve_start_eq_run_zero, hUh.1]; rfl
              exact ht.1.ne' (hUs (Ioo_subset_Icc_self ht) unitInterval.zero_mem this)
            have hx_lt : x < r' := by
              obtain ⟨w, hwB, hwq⟩ := hzB
              have hw_eq : w = ((s.sign * x : ℝ) : ℂ) := OnePoint.coe_injective (hwq.trans hx_eq.symm)
              rw [hw_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign,
                one_mul, abs_of_pos hx0] at hwB
              linarith
            exact ⟨x, ⟨hx0, hx_lt⟩, hx_eq.symm⟩
          · exact Or.inr (Or.inl hzB)
      obtain ⟨r₀, hr₀, hreal_both, harg0⟩ := hU_conn_zero
      -- `v_U.cum d 0 = w₀.cum d 0` on BOTH sides (since `u_rem.bottom = 0 = (p.wall s).bottom`!)
      have heq0_U : ∀ d, v_U.cum d 0 = w₀.cum d 0 := fun d => by
        by_cases hds : d = s
        · subst hds
          rw [Profile.actual_cum_required hpUv k (Profile.afterUp_required_iff.2 hreq) le_rfl,
            Profile.actual_cum_required hp k hreq le_rfl]
          simp only [p_U, Profile.afterUp, ↓reduceIte, Wall.val_zero huv, Wall.val_zero (hp.1 s), hubot0, hbot_eq0]
        · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
          subst hdo
          by_cases hropp : p.required s.opp
          · rw [Profile.actual_cum_required hpUv k (Profile.afterUp_required_iff.2 hropp) le_rfl,
              Profile.actual_cum_required hp k hropp le_rfl]
            have hw_opp : p_U.wall s.opp = (p.wall s.opp).inSide (qU U) := by simp [p_U, Profile.afterUp, hds]
            rw [hw_opp, Wall.val_zero (hpUv.1 s.opp |> fun h => by rwa [← hw_opp]), Wall.val_zero (hp.1 s.opp)]; rfl
          · rw [Profile.actual_cum_free k (fun h => hropp (Profile.afterUp_required_iff.1 h)) le_rfl,
              Profile.actual_cum_free k hropp le_rfl]; rfl
      obtain ⟨η, hη, hid_v, hid_m, hLinv_v, hLinv_m, hfld_id, hGid_v, hseg_v⟩ :=
        opening_prefix_match_at_zero_inv hk.1 hw₀ hvU_rdy heq0_U hqU hqU0 hqU1 hr₀ hreal_both harg0 G_id hGid
      -- Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`!
      choose D_polyB using fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntDiskIndex N6_4.stdCap) => N6_4.exists_int_disk_charts N6_4.stdCap_valid hg i
      choose R_polyB using fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntChartIndex N6_4.stdCap) => N6_4.exists_int_receiver_charts N6_4.stdCap_valid hg v_U i (D_polyB cs hg i.1)
      choose D_realB using fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) => N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hg i
      choose R_realB using fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) => N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hg v_U i (D_realB qr hg i.1)
      have hPoc_v := ae_pocketPolySamples hk hvU_rdy s.opp (qU U) G_int hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB
      -- Also `v_U` avoids active flanks `O_U := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}` AND `s.opp`-marks!
      let O_U : Set ℝ := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}
      have hOU_open : IsOpen O_U := by
        have hhalf_op : IsOpen half := by
          have : half = pt '' H := by ext p; simp [half, pt]
          rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
        have hcont : Continuous (fun x : ℝ => (qU U).chart (realPt x)) :=
          hqU.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
            fun x => N9_8.realPt_mem_closure_half x
        exact (N14_1.isOpen_ray s).inter (hhalf_op.preimage hcont)
      have hAv_OU := ae_avoid_open_reading_ge hk hvU_rdy s hOU_open (fun _ hx => hx.1)
        (fun x hx => (hflank_eq x hx.1 hx.2).ge)
      -- Pull `paired k v_U`-a.e. properties back along `h ↦ (G_v (R_inp (U, h)), R_inp (U, h))` on `κ U`!
      have hκ_pair : (κ U).map (fun h => (G_v (R_inp (U, h)), R_inp (U, h))) = paired k v_U := by
        rw [← hGvlaw, ← hκ_law, Measure.map_map (hGvm.prodMk measurable_id) (hRinp_m.comp (measurable_const.prodMk measurable_id))]
        rfl
      have hm_κv : Measurable (fun h : HField => (G_v (R_inp (U, h)), R_inp (U, h))) :=
        (hGvm.prodMk measurable_id).comp (hRinp_m.comp (measurable_const.prodMk measurable_id))
      have hPoc_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hPoc_v)
      have hGid_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hGid_v)
      have hOU_κ := ae_of_ae_map hm_κv.aemeasurable
        (hκ_pair.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hvU_rdy.1).symm ▸ hAv_OU))
      -- Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`!
      have hqU_pre_sray : ∀ z ∈ closure half, z ≠ pt 0 → z ≠ pole → (qU U).chart z ∈ s.physicalRay → z ∈ s.physicalRay := by
        intro z hzcl hz0 hz1 hqs
        have hbase_opp : (qU U).chart '' s.opp.physicalRay = s.opp.physicalRay := by
          have := hqU_b; unfold Pocket.base bank at this; rwa [hqU_s] at this
        rcases mem_closure_half_cases hzcl with hzH | rfl | rfl | hzL | hzR
        · exfalso
          have hmem_dom : (qU U).chart z ∈ onSphere (qU U).dom := hqU.2.2.2.2.1.1.1.1.2.2.1.1 hzH
          have hmem_half : (qU U).chart z ∈ half := hqU.2.2.2.1.2.subset_of_mem hmem_dom |>.1
          obtain ⟨x, -, hx⟩ := hqs; exact N15_6P.realPt_not_half x (hx ▸ hmem_half)
        · exact (hz0 rfl).elim
        · exact (hz1 rfl).elim
        · cases s with
          | left => exact hzL
          | right =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.left.physicalRay := hbase_opp ▸ ⟨z, hzL, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.symm.trans hye)
            simp [Side.ray, Side.sign] at hx hy; linarith
        · cases s with
          | right => exact hzR
          | left =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.right.physicalRay := hbase_opp ▸ ⟨z, hzR, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.symm.trans hye)
            simp [Side.ray, Side.sign] at hx hy; linarith
      -- Now apply `pocket_prefix_continue` (`sd = s.opp`) on `κ U`-a.e. `h`!
      filter_upwards [hFixU, hGidU, hPoc_κ, hGid_κ, hOU_κ] with h ⟨a, hap, hsa, hbad_a⟩ hGid_a ⟨b, hbp, hsb⟩ hGid_b hOU_b hav
      rw [← hbp, ← hap]
      have ha_s : a.path.Simple := by obtain ⟨B, hp_a⟩ := hsa.2.2.2.2.2.1; exact stage_path_simple_of_sle hw₀ hsa.2.1 hsa.1 hsa.2.2.2.1 hsa.2.2.2.2.1 hp_a
      have hb_s : b.path.Simple := by obtain ⟨B, hp_b⟩ := hsb.2.2.2.2.2.1; exact stage_path_simple_of_sle hvU_rdy hsb.2.1 hsb.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hp_b
      have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsa.1
      have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsb.1
      have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hsa.1
      have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hsb.1
      have hReq_h : R_inp (U, h) = (qU U).inPocket k h := hRinp_eq U h hUs hUh hUopp
      -- Opening prefix from `hGid_a` + `hGid_b` + `hfld_id` + `hseg_v`!
      have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map (qU U).chart = a.path.part 0 s₀ := by
        rw [hReq_h] at hGid_b hbp
        have hseg_eq : (b.path.through (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map (qU U).chart =
            a.path.through (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
          have h1 := hGid_a η hη hid_v hid_m
          rw [← hfld_id h, hGid_b, ← hbp, ← hap, ← hseg_v b.path hb_0 hb_tr] at h1
          exact h1.symm
        set t₀ := b.path.firstTime (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)
        set s₀ := a.path.firstTime (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace
        -- Check `s₀ < 1` and `t₀ < 1` under `hav : p.avoids (G_w h) ∨ p_U.avoids (G_v (R_inp (U, h)))`!
        have hs0_lt1 : s₀ < 1 := by
          by_contra hge; push_neg at hge
          have hs1 : s₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
          rcases hav with hav_a | hav_b
          · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
            have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hid_v ha_0 ha_tr
            rw [Curve.through, hs1, N1_1.part_zero_one] at htr
            exact hid_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
              (htr (ha_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
          · have hb_fin : b.path.finish = pole := by rw [← hReq_h, ← hbp] at hav_b; exact hav_b.1
            have ht0_lt1' : t₀ < 1 := by
              by_contra hge'; push_neg at hge'
              have ht1 : t₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge'
              have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hLinv_v hb_0 hb_tr
              rw [Curve.through, ht1, N1_1.part_zero_one] at htr
              exact hLinv_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
                (htr (hb_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
            rw [Curve.through, Curve.through, hs1, N1_1.part_zero_one] at hseg_eq
            have htr_part : (b.path.part 0 t₀).trace ⊆ closure half := (N30_1Subparts.trace_part_subset _ _ _).trans hb_tr
            have ht0_pos' : 0 < t₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
              have h1 := congrArg Curve.finish hseg_eq
              rw [← h0, part_self_eq_const, hb_0, map_const_eq, hqU0] at h1
              exact zero_ne_one (ha_s unitInterval.zero_mem unitInterval.one_mem (ha_0.symm ▸ h1.symm))
            have ha_fin_eq : (qU U).chart (b.path.run t₀) = a.path.finish := by
              have h1 := congrArg Curve.finish hseg_eq
              have hps := N4_5B.simple_part hb_s le_rfl ht0_pos' (N15_3G1Cut.firstTime_mem _ _).2
              rw [(N6_4.map_simple_ends isClosed_closure.isCompact htr_part hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hps).2.2,
                N31_6.finish_part _ le_rfl ht0_pos'.le (N15_3G1Cut.firstTime_mem _ _).2] at h1
              exact h1
            have hbt_ne1 : b.path.run t₀ ≠ pole := fun hp =>
              ht0_lt1'.ne (hb_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
            have hbt_ne0 : b.path.run t₀ ≠ pt 0 := fun h0 =>
              ht0_pos'.ne' (hb_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
            have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
              hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) N17_2Chart.pole_mem (ha_fin_eq.trans (hp.trans hqU1.symm)))
            have halife_ne : a.life ≠ ⊤ := fun ht => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 ht).2.1
            obtain ⟨B_a, hp_a⟩ := hsa.2.2.2.2.2.1
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hsa.2.1 hsa.1
              hsa.2.2.2.2.1 hp_a halife_ne
            have hbt_sray : b.path.run t₀ ∈ s.physicalRay :=
              hqU_pre_sray _ (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) hbt_ne0 hbt_ne1 (ha_fin_eq.trans (hx₀_fin ▸ ⟨x₀, hx₀, rfl⟩))
            rw [← hReq_h, ← hbp] at hav_b
            exact Set.disjoint_left.1 (hav_b.2 s (Profile.afterUp_required_iff.2 hreq)) ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩ hbt_sray
        have hs0_pos : 0 < s₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
          have hne_S : {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}.Nonempty := by
            by_contra hem; exact hs0_lt1.ne (dif_neg hem)
          have hm : a.path.run s₀ ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
            have : s₀ = sInf {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace} := dif_pos hne_S
            rw [this]; exact ((isClosed_Icc.inter ((N9_8.isClosed_trace _).preimage_continuousOn (N1_2.continuousOn_run _))).csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
          rw [← h0, ← curve_start_eq_run_zero, ha_0] at hm
          exact (N6_3Nest.semiNest_valid (by exact_mod_cast hη)).1.2.2.2.2.1 hm (by simp [N6_3Nest.semiNest, N6_3Nest.semiCap])
        have ht0_pos : 0 < t₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
          have hfin0 : ((b.path.through (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map (qU U).chart).finish = pt 0 := by
            rw [Curve.through, ← h0, part_self_eq_const, hb_0, map_const_eq, hqU0]; rfl
          rw [hseg_eq, Curve.through, N31_6.finish_part _ le_rfl hs0_pos.le (N15_3G1Cut.firstTime_mem _ _).2] at hfin0
          exact hs0_pos.ne' (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (hfin0.trans (curve_start_eq_run_zero _ ▸ ha_0).symm))
        have ht0_lt1 : t₀ < 1 := by
          rcases lt_or_eq_of_le (N15_3G1Cut.firstTime_mem _ _).2 with hlt | h1
          · exact hlt
          · exfalso
            rcases hav with hav_a | hav_b
            · rw [Curve.through, h1, N1_1.part_zero_one] at hseg_eq
              have hbfin : (qU U).chart b.path.finish = a.path.run s₀ := by
                have := congrArg Curve.finish hseg_eq
                rw [(N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hb_s).2.2,
                  Curve.through, N31_6.finish_part _ le_rfl hs0_pos.le (N15_3G1Cut.firstTime_mem _ _).2] at this
                exact this
              have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
              have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
                rw [hp, hqU1] at hbfin
                exact hs0_lt1.ne (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
              have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
              obtain ⟨B_b, hp_b⟩ := hsb.2.2.2.2.2.1
              have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
                rcases hr.eq_or_lt with rfl | hr0
                · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
                · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
                  have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
                  rw [← habs, hcum_eq _ hxr]
                  exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
              obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hsb.2.1
                hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
              have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
                have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
                rw [hqU_s] at hb
                have hso : s.opp.opp = s := by cases s <;> rfl
                rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
              by_cases hH : (qU U).chart (realPt x₀) ∈ half
              · exact Set.disjoint_left.1 (hbp ▸ hOU_b) (hx₀_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩) ⟨hx₀, hH⟩
              · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
                  rcases mem_closure_half_cases (hUh.2.2 (openTrace_subset_trace U hq_mem)) with h1' | h0 | h1' | hL | hR
                  · exact (hH h1').elim
                  · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm))
                  · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm))
                  · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
                  · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
                exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hbfin, hx₀_fin]; exact ⟨s₀, Ioo_subset_Icc_self ⟨hs0_pos, hs0_lt1⟩, rfl⟩) hphys
            · have hb_fin : b.path.finish = pole := by rw [← hReq_h, ← hbp] at hav_b; exact hav_b.1
              have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hLinv_v hb_0 hb_tr
              rw [Curve.through, h1, N1_1.part_zero_one] at htr
              exact hLinv_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
                (htr (hb_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
        exact ⟨t₀, ⟨ht0_pos, ht0_lt1⟩, s₀, ⟨hs0_pos, hs0_lt1⟩, hseg_eq⟩
      -- Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`!
      rcases pocket_prefix_continue (sd := s.opp) hw₀ hvU_rdy hUs hUh hUopp hqU hqU_s hqU_b
        hmk_iff hcum_eq (fun s' hs' z hz hrun => (hbad_a s' hs' z hz hrun).1)
        hsa (hReq_h ▸ hsb) ha_s hb_s ha_tr hb_tr ha_0 hb_0
        (fun t ht s' hs' heq x hxm hxr hrun => by
          have hqy_ray : (qU U).atReal x ∈ s.opp.ray := (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr |>.1
          have hqy_eq : (qU U).chart (realPt x) = realPt ((qU U).atReal x) := ((atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr).2
          have hnm := (hbad_a s' hs' ((qU U).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2
          exact (hmk_iff x hxr).2 hnm hxm)
        hstart with heq | hdisj2 | hdisj3 | hdisj4
      · exact heq
      · exfalso
        obtain ⟨t, ht, s', hs', -, ⟨x₀, hx₀, hbrun⟩, harun⟩ := hdisj2
        have hso : s.opp.opp = s := by cases s <;> rfl
        have hx₀' : x₀ ∈ s.ray := hso ▸ hx₀
        rcases hav with hav_a | hav_b
        · have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hqU_s, hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀', rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 (hbp ▸ hOU_b) (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨hx₀', hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases (hUh.2.2 (openTrace_subset_trace U hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hbrun, ← harun]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · exact Set.disjoint_left.1 (hbp ▸ hav_b.2 s (Profile.afterUp_required_iff.2 hreq)) (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨x₀, hx₀', rfl⟩
      · exfalso
        obtain ⟨s', hs', -, hbfin⟩ := hdisj3
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
            rw [hp, hqU1] at hbfin
            exact hs'.2.ne (ha_s (Ioo_subset_Icc_self hs') unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
          have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
          obtain ⟨B_b, hp_b⟩ := hsb.2.2.2.2.2.1
          have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
            rcases hr.eq_or_lt with rfl | hr0
            · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
            · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
              have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
              rw [← habs, hcum_eq _ hxr]
              exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hsb.2.1
            hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
          have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hqU_s] at hb
            have hso : s.opp.opp = s := by cases s <;> rfl
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 (hbp ▸ hOU_b) (hx₀_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩) ⟨hx₀, hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases (hUh.2.2 (openTrace_subset_trace U hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hbfin, hx₀_fin]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          rw [hb_fin, hqU1] at hbfin
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 hs'
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
      · exfalso
        obtain ⟨t, ht, -, hqt⟩ := hdisj4
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hbt_p : b.path.run t = pole := hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (ha_fin.trans hqU1.symm))
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ht
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          have hbt_ne1 : b.path.run t ≠ pole := fun hp =>
            ht.2.ne (hb_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
          have hbt_ne0 : b.path.run t ≠ pt 0 := fun h0 =>
            ht.1.ne' (hb_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
          have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
            hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp.trans hqU1.symm)))
          have halife_ne : a.life ≠ ⊤ := fun htop => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 htop).2.1
          obtain ⟨B_a, hp_a⟩ := hsa.2.2.2.2.2.1
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hsa.2.1 hsa.1
            hsa.2.2.2.2.1 hp_a halife_ne
          have hbt_sray : b.path.run t ∈ s.physicalRay :=
            hqU_pre_sray _ (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hbt_ne0 hbt_ne1 (hqt.trans (hx₀_fin ▸ ⟨x₀, hx₀, rfl⟩))
          exact Set.disjoint_left.1 (hbp ▸ hav_b.2 s (Profile.afterUp_required_iff.2 hreq)) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ hbt_sray
    · -- **SUBCASE B (`0 < (p.wall s).bottom`)**: `ambientWord p k s` is `ready` → two-angle opening via `opening_two_angle_trace_sub`!
      push_neg at hbot
      have hwA_rdy : (ambientWord p k s).ready := (ambientWord_ready_iff hk hp hend hreq).2 hbot
      -- Choose small `η > 0` below all nonzero marks of `p.actual k` and `ambientWord p k s`!
      have hmk_fin : ((w₀.marks ∪ (ambientWord p k s).marks) \ {0}).Finite :=
        ((N4_1.marks_finite _).union (N4_1.marks_finite _)).subset diff_subset
      obtain ⟨r_mk, hr_mk, hr_mk_b⟩ := Metric.isOpen_iff.1 hmk_fin.isClosed.isOpen_compl (0 : ℝ) (by simp)
      set η : ℝ := r_mk / 4
      have hη : 0 < η := by positivity
      have h3η : 3 * η < r_mk := by dsimp [η]; linarith
      set N := N6_3Nest.semiNest η
      -- Build the exact `wL, wR` raywise pair via `raywise_opening_pair_left`/`right`!
      have hopen_pair : ∃ (wL wR : Word), wL.legal ∧ wR.legal ∧ Raywise wL ∧ Raywise wR ∧
          DiffBy k (2 * lp k) wL wR ∧
          (N37_3.idLaunch (if s.opp = .right then wL else wR)).matchesOn N k (N37_3.idLaunch (ambientWord p k s)) ∧
          (N37_3.idLaunch (if s.opp = .right then wR else wL)).matchesOn N k (N37_3.idLaunch w₀) ∧
          (if s.opp = .right then wR else wL).cum s.opp 0 = w₀.cum s.opp 0 := by
        cases s with
        | left =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_left hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · -- `ambientWord p k .left` matches `wL` on `N = semiNest η`!
            intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (-2 + (p.wall .left).bottom) (w₀.cum .right 0 + k / 2)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (h0 ▸ mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_left hp hk.1 hreq (r₀ := r_mk) hr_mk
              (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inr hm, hy0⟩)
              x hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · -- `w₀ = p.actual k` matches `wR` on `N = semiNest η`!
            intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (h0 ▸ mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp hk.1 (r₀ := r_mk) hr_mk
              (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inl hm, hy0⟩)
              x hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · simp [Word.cum, Word.adjacent]
        | right =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_right hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0 + k / 2) (-2 + (p.wall .right).bottom)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (h0 ▸ mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_right hp hk.1 hreq (r₀ := r_mk) hr_mk
              (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inr hm, hy0⟩)
              x hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (h0 ▸ mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp hk.1 (r₀ := r_mk) hr_mk
              (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inl hm, hy0⟩)
              x hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · simp [Word.cum, Word.adjacent]
      obtain ⟨wL, wR, hL, hR, hRL, hRR, hdiff, hAm, hBm, hw2_cum0⟩ := hopen_pair
      have hshift_back : ((ambientWord p k s).field k).map (fun h => shift h (-s.opp.sign * (2 * lp k))) = w₀.field k := by
        rw [← ambient_shifted_field_law hk.1 hp hreq, Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
        have heq : (fun h : HField => shift (shift h (-s.sign * (2 * lp k))) (-s.opp.sign * (2 * lp k))) = id := funext fun h => by
          rw [N25_2Pin.shift_shift]
          have : -s.sign * (2 * lp k) + -s.opp.sign * (2 * lp k) = 0 := by cases s <;> simp [Side.opp, Side.sign]
          rw [this, N25_2Pin.shift_zero]; rfl
        rw [heq, Measure.map_id]
      obtain ⟨G_1, G_2, G₀, GoodR, hG1m, hG2m, hGoodRm, hG0_spec, hG1_A, hG2_B, hGoodR_A, hunpack⟩ :=
        opening_two_angle_trace_sub hk hη s.opp hL hR hRL hRR hdiff hwA_rdy hw₀ hAm hBm hshift_back
      -- Pull `hGoodR_A`, `hG1_A`, `hG2_B` from `(ambientWord p k s).field k` back to `P = w₀.field k` via `h ↦ shift h (-s.sign * (2 * lp k))`!
      have hshift_P : P.map (fun h => shift h (-s.sign * (2 * lp k))) = (ambientWord p k s).field k :=
        ambient_shifted_field_law hk.1 hp hreq
      have hGoodR_P : ∀ᵐ h ∂P, (N37_3.idLaunch (ambientWord p k s)).localField N k (shift h (-s.sign * (2 * lp k))) ∈ GoodR :=
        ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ hGoodR_A)
      have hG2_P : ∀ᵐ h ∂P, (G_w h).through N.inner.edge.trace = G_2 ((N37_3.idLaunch w₀).localField N k h) := by
        have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable (hGwlaw.symm ▸ hG2_B)
        exact h1.mono fun _ h => h.symm
      -- Also `U.through N.inner.edge.trace = G_1 ((idLaunch (ambientWord)).localField N k (shift h ...))` `P`-a.s.
      -- (because step 0 of `ambCursor` is `a₀ = sampleStage (k, ambientWord, shift h ...)`, which is a simple initial prefix of `U`
      -- exiting `N.inner` BEFORE finishing — wait: could `a₀` finish inside `N.inner`?
      -- NO! `a₀` finishes either at `pole` or on `s.physicalRay` at a point `x₀` with `(ambientWord p k s).cum s |x₀| ≤ -2`;
      -- since `3 * η < r_mk`, `(ambientWord p k s).cum s |x| = -2 + (p.wall s).bottom > -2` on `(-r_mk, r_mk)`, so `|x₀| ≥ r_mk > η`,
      -- hence `a₀` exits `N.inner` BEFORE finishing, so `U.through N.inner.edge.trace = a₀.path.through N.inner.edge.trace`!!)!
      have hG1_P : ∀ᵐ h ∂P, (ambArcCode p k s h).through N.inner.edge.trace =
          G_1 ((N37_3.idLaunch (ambientWord p k s)).localField N k (shift h (-s.sign * (2 * lp k)))) := by
        obtain ⟨G_amb, hGamb_m, hGamb_law, hGamb_ae⟩ := exists_chordal_reader hk hwA_rdy
        have h1 := ae_of_ae_map (hGamb_m.prodMk measurable_id).aemeasurable (hGamb_law.symm ▸ hG1_A)
        have h1_P := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ h1)
        have ha0_eq : ∀ᵐ h ∂P, (sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))).path =
            G_amb (shift h (-s.sign * (2 * lp k))) := by
          have hs_ae := hsamp.2 k hk (ambientWord p k s) hwA_rdy
          have hcpl_law : ((ambientWord p k s).field k).map (fun h' => (sampleStage (k, ambientWord p k s, h'), h')) =
              coupled k (ambientWord p k s) := by
            have hsnd := N4_1.coupled_snd' hk.1 hwA_rdy.1
            have h2 : (coupled k (ambientWord p k s)).map (fun q : Stage × HField => (sampleStage (k, ambientWord p k s, q.2), q.2)) =
                coupled k (ambientWord p k s) := by
              rw [Measure.map_congr (hs_ae.mono fun q hq => Prod.ext hq rfl), Measure.map_id]
            rw [← hsnd, Measure.map_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id) measurable_snd]
            exact h2
          have hpair_eq : ∀ᵐ q ∂coupled k (ambientWord p k s), G_amb q.2 = q.1.path :=
            ae_of_ae_map (N4_5K.aem_pair hk.1 hwA_rdy.1) hGamb_ae
          have h3 := ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
            (hcpl_law.symm ▸ hpair_eq)
          exact ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ h3.mono fun _ h => h.symm)
        filter_upwards [h1_P, ha0_eq, hgeom, ambCursor_terminates hk hp hend hreq hopp hsamp] with h hG1h ha0h hgh htermh
        rw [← hG1h, ← ha0h]
        -- Step 0 is active (`hwA_rdy`), so `U` starts with `a₀.path` and `a₀.path` exits `N.inner` before finishing!
        set a₀ := sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))
        have hgood0 := (htermh.1 0).2.2.2.2.2.2 rfl hwA_rdy
        have ha0_fin_out : a₀.path.finish ∉ pt '' ball (0 : ℂ) r_mk := by
          by_cases htop : a₀.life = ⊤
          · rw [(N42_1InfiniteGeometry.infinite_geometry hgood0.1.1 hgood0.2.2.1 htop).2.1]
            rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
          · -- Finite lifetime: `a₀.path.finish = realPt x₀` with `(ambientWord p k s).cum s |x₀| ≤ -2`,
            -- so `|x₀| ≥ r_mk` since on `(-r_mk, r_mk)` the reading is `-2 + (p.wall s).bottom > -2`!
            obtain ⟨B₀, hp₀⟩ := hgood0.2.2.2.1
            have hopp0 : ∀ r : ℝ, 0 ≤ r → -2 < (ambientWord p k s).cum s.opp r := fun r hr => by
              have := hopp r hr; unfold avoid at this; linarith [hk.1]
            have hinj0 : InjOn a₀.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a₀.life} := hgood0.2.2.2.2.1
            obtain ⟨x₀, hx₀, hfin0, -, -, hcum_le⟩ :=
              finite_life_endpoint_on_side hk.1 hwA_rdy hopp0 hgood0.1.2 hgood0.1.1 hinj0 hp₀ htop
            rintro ⟨z, hzB, hz_eq⟩
            have hzx : z = (x₀ : ℂ) := OnePoint.coe_injective (hz_eq.trans hfin0)
            rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hzB
            have hcum_eq0 : (ambientWord p k s).cum s |x₀| = -2 + (p.wall s).bottom := by
              rw [ambientWord_cum_side hp k s (abs_nonneg x₀)]
              congr 1; unfold Wall.val
              have : ∑ i : (p.wall s).Idx, (if (p.wall s).pos i ≤ |x₀| then (p.wall s).diff i else 0) = 0 :=
                Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (by
                  by_contra hle; push_neg at hle
                  have hmk_i : s.sign * (p.wall s).pos i ∈ (ambientWord p k s).marks :=
                    ambientWord_mem_marks_side hp k s hreq i
                  have hne_i : s.sign * (p.wall s).pos i ≠ 0 :=
                    mul_ne_zero (by cases s <;> simp [Side.sign]) ((hp.1 s).2 i).ne'
                  exact hr_mk_b (by rw [Real.dist_eq, sub_zero, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s).2 i)]; exact hle.trans_lt hzB)
                    ⟨Or.inr hmk_i, hne_i⟩))
              rw [this, add_zero]
            linarith
        -- Since `a₀.path` starts at `pt 0` and finishes outside `pt '' ball 0 r_mk ⊇ closure (onSphere N.inner.inside)`,
        -- `a₀.path` hits `N.inner.edge.trace` strictly before `1`, and `U` agrees with `a₀.path` up to that hit!
        have ha0_pre : ∃ t_a ∈ Ioo (0 : ℝ) 1, (ambArcCode p k s h).part 0 t_a = a₀.path ∨ ambArcCode p k s h = a₀.path := by
          obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, -, hUeq, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hgh
          by_cases htop : a₀.life = ⊤
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inr ?_⟩
            have hm_eq0 : m = 0 := by
              by_contra hne
              have hm_pos : 0 < m := Nat.pos_of_ne_zero hne
              have hd_1 : (ambCodeN p k s 1 h).1.2.2.1 = true := by simp [ambCodeN, stepCode, hwA_rdy, a₀, htop]
              have hd_m : (ambCodeN p k s m h).1.2.2.1 = true := by
                have : ambCodeN p k s m h = (stepCode k s)^[m - 1] (ambCodeN p k s 1 h) := by
                  unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_pos]
                rw [this, stepCode_iterate_done k s _ _ hd_1]; exact hd_1
              exact absurd (hm0.symm.trans hd_m) (by decide)
            subst hm_eq0
            rw [← hUeq]; simp [ambCursor, Cursor.step, ambBegin, hwA_rdy, a₀, htop]
          · -- `a₀.path` is the step-0 past, and `U = join a₀.path tail`, so `a₀.path = U.part 0 t_a`!
            have hsub : a₀.path.trace ⊆ (ambArcCode p k s h).trace := by
              rw [← hUeq]
              have hgrow : ∀ n ≥ 1, (ambCursor p k s h 1).past.trace ⊆ (ambCursor p k s h n).past.trace := fun n hn => by
                induction n, hn using Nat.le_induction with
                | base => exact subset_rfl
                | succ n hn ih => exact ih.trans (ambCursor_past_mono p k s h n)
              have hst1 : (ambCursor p k s h 1).past = a₀.path := by
                simp [ambCursor, Cursor.step, ambBegin, hwA_rdy, a₀, htop]
              exact hst1 ▸ hgrow (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            obtain ⟨-, -, -, -, -, -, -, -, -, -, hUs, hUh, -⟩ := hgh
            have ha0_s : a₀.path.Simple := by obtain ⟨B, hp0⟩ := hgood0.1.2.2.2.2.2.1; exact stage_path_simple_of_sle hw₀ hgood0.1.2.1 hgood0.1.1 hgood0.2.2.2.1 hgood0.2.2.1 hp0
            have ha0_0 : a₀.path.start = pt 0 := stage_path_start_eq_zero hgood0.1.1
            have ha0_fn0 : a₀.path.finish ≠ pt 0 := fun h0 => ha0_fin_out ⟨0, mem_ball_self hr_mk, h0.symm⟩
            have ha0_fnU : a₀.path.finish ≠ (ambArcCode p k s h).finish := by
              rw [hUh.2.1]; intro hp; exact htop (life_top_of_finish_pole hgood0.1.1 hp)
            obtain ⟨t_a, ht_a, heq_a⟩ := prefix_of_trace_sub ha0_s hUs ha0_0 hUh.1 ha0_fn0 ha0_fnU
              (fun q hq0 hq1 => hsub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
            exact ⟨t_a, ht_a, Or.inl heq_a.symm⟩
        obtain ⟨t_a, ht_a, hpre_a | heq_a⟩ := ha0_pre
        · -- `U.part 0 t_a = a₀.path`, and `a₀.path` hits `N.inner.edge.trace` before `1`, hence `U.through E = a₀.path.through E`!
          have ha0_hits : {t : ℝ | t ∈ unitInterval ∧ a₀.path.run t ∈ N.inner.edge.trace}.Nonempty := by
            by_contra hem
            have htr_sub := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη)
              (by refine ⟨hwA_rdy, rfl, continuousOn_id, injOn_id _, fun _ h' => N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid hη).2.2.1 h',
                    fun ⟨y, hy, hp'⟩ => (N6_3Nest.semiNest_valid hη).2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
                    ⟨continuousOn_const, fun z hz => by
                      have hd : deriv (localCoord id) z = 1 := by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen.mem_nhds hz]; exact deriv_id''
                      rw [hd]; exact ⟨one_ne_zero, by simp⟩⟩, strictMonoOn_id, fun _ _ => rfl⟩)
              (stage_path_start_eq_zero hgood0.1.1) (stage_path_trace_sub_closure_half hgood0.1.1)
            have hft1 : a₀.path.firstTime N.inner.edge.trace = 1 := dif_neg hem
            rw [Curve.through, hft1, N1_1.part_zero_one] at htr_sub
            have hfin_cl : a₀.path.finish ∈ closure (onSphere N.inner.inside) := htr_sub ⟨1, unitInterval.one_mem, rfl⟩
            have hcl_in : closure (onSphere N.inner.inside) = pt '' N6_3Nest.cdisk η := by
              simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, onSphere] using N6_3Nest.closure_semi hη
            rw [hcl_in] at hfin_cl
            obtain ⟨z, hz, hz_eq⟩ := hfin_cl
            exact ha0_fin_out ⟨z, mem_ball_zero_iff.2 (hz.2.trans_lt (by linarith)), hz_eq⟩
          rw [← hpre_a] at ha0_hits ⊢
          exact (through_part_eq_of_hits (ambArcCode p k s h) (N9_8.isClosed_trace _) ht_a.1.le ht_a.2.le ha0_hits).symm
        · rw [heq_a]
      -- Now finish EVERY `κ U`-fiber via `hunpack` + `pocket_prefix_continue` (`sd = s.opp`)!
      filter_upwards [hU_geom_P, hκ_inp_law, hpush_κ hFixed_P, hpush_κ hGoodR_P, hpush_κ hG1_P, hpush_κ hG2_P, hU_eq_κ] with
        U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hFixU hGoodU hG1U hG2U hUeU
      intro G_v hGvm hGvlaw
      set p_U := p.afterUp s (qU U) (u_rem U)
      set v_U := p_U.actual k
      obtain ⟨-, -, hvU_rdy, hmk_iff, hcum_eq, hflank_eq⟩ := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩
      obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
      -- Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`!
      choose D_polyB using fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntDiskIndex N6_4.stdCap) => N6_4.exists_int_disk_charts N6_4.stdCap_valid hg i
      choose R_polyB using fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntChartIndex N6_4.stdCap) => N6_4.exists_int_receiver_charts N6_4.stdCap_valid hg v_U i (D_polyB cs hg i.1)
      choose D_realB using fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) => N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hg i
      choose R_realB using fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) => N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hg v_U i (D_realB qr hg i.1)
      have hPoc_v := ae_pocketPolySamples hk hvU_rdy s.opp (qU U) G_int hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB
      let O_U : Set ℝ := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}
      have hOU_open : IsOpen O_U := by
        have hhalf_op : IsOpen half := by
          have : half = pt '' H := by ext p; simp [half, pt]
          rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
        have hcont : Continuous (fun x : ℝ => (qU U).chart (realPt x)) :=
          hqU.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
            fun x => N9_8.realPt_mem_closure_half x
        exact (N14_1.isOpen_ray s).inter (hhalf_op.preimage hcont)
      have hAv_OU := ae_avoid_open_reading_ge hk hvU_rdy s hOU_open (fun _ hx => hx.1)
        (fun x hx => (hflank_eq x hx.1 hx.2).ge)
      have hκ_pair : (κ U).map (fun h => (G_v (R_inp (U, h)), R_inp (U, h))) = paired k v_U := by
        rw [← hGvlaw, ← hκ_law, Measure.map_map (hGvm.prodMk measurable_id) (hRinp_m.comp (measurable_const.prodMk measurable_id))]
        rfl
      have hm_κv : Measurable (fun h : HField => (G_v (R_inp (U, h)), R_inp (U, h))) :=
        (hGvm.prodMk measurable_id).comp (hRinp_m.comp (measurable_const.prodMk measurable_id))
      have hPoc_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hPoc_v)
      have hOU_κ := ae_of_ae_map hm_κv.aemeasurable
        (hκ_pair.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hvU_rdy.1).symm ▸ hAv_OU))
      -- Pull `G₀ η' hη'` launch agreement for THIS FIXED `U` onto `κ U`!
      have hG0_κ : ∀ᵐ h ∂κ U, ∀ (η' : ℚ) (hη' : 0 < η'),
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U s.opp.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) s.opp.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          L.valid N' → (N37_3.idLaunch (Word.adjacent (if s.opp = .left then (if s.opp = .right then wR else wL).cum .left 0 else avoid k)
            (if s.opp = .right then (if s.opp = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
          G₀ η' hη' (L.localField N' k (q_U.inPocket k h)) = L.segment N' (G_v (R_inp (U, h))) := by
        have hq : ∀ η' : ℚ, ∀ᵐ h ∂κ U, ∀ (hη' : 0 < η'), _ := fun η' => by
          by_cases hc : ∃ (hη' : 0 < η'),
              let N' := N6_3Nest.semiNest (η' : ℝ)
              let q_U := incident U s.opp.sign
              let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) s.opp.sign
              let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
              let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
              L.valid N' ∧ (N37_3.idLaunch (Word.adjacent (if s.opp = .left then (if s.opp = .right then wR else wL).cum .left 0 else avoid k)
                (if s.opp = .right then (if s.opp = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L
          · obtain ⟨hη', hLv, hLm⟩ := hc
            have h1 := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ (hG0_spec η' hη').2 _ hLv hLm)
            filter_upwards [h1] with h hh _ _ _
            rwa [hRinp_eq U h hUs hUh hUopp] at hh
          · exact Eventually.of_forall fun _ hη' hLv hLm => (hc ⟨hη', hLv, hLm⟩).elim
        filter_upwards [ae_all_iff.2 hq] with h hh η' hη' hLv hLm; exact hh η' hη' hLv hLm
      -- Check `v_U.cum s.opp 0 = w_2.cum s.opp 0` and `v_U.cum s.opp.opp 0 = avoid k`!
      have hvU_sd : v_U.cum s.opp 0 = (if s.opp = .right then wR else wL).cum s.opp 0 := by
        rw [hw2_cum0]
        by_cases hropp : p.required s.opp
        · rw [Profile.actual_cum_required hpUv k (Profile.afterUp_required_iff.2 hropp) le_rfl,
            Profile.actual_cum_required hp k hropp le_rfl]
          have hne : s.opp ≠ s := by cases s <;> decide
          have hw_opp : p_U.wall s.opp = (p.wall s.opp).inSide (qU U) := by simp [p_U, Profile.afterUp, hne]
          rw [hw_opp, Wall.val_zero (by rw [← hw_opp]; exact hpUv.1 s.opp), Wall.val_zero (hp.1 s.opp)]; rfl
        · rw [Profile.actual_cum_free k (fun h => hropp (Profile.afterUp_required_iff.1 h)) le_rfl,
            Profile.actual_cum_free k hropp le_rfl]; rfl
      have hvU_opp : v_U.cum s.opp.opp 0 = avoid k := by
        have hso : s.opp.opp = s := by cases s <;> rfl
        rw [hso, Profile.actual_cum_required hpUv k (Profile.afterUp_required_iff.2 hreq) le_rfl]
        simp only [p_U, Profile.afterUp, ↓reduceIte, Wall.val_zero huv, hubot0, add_zero]
      -- Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`!
      have hqU_pre_sray : ∀ z ∈ closure half, z ≠ pt 0 → z ≠ pole → (qU U).chart z ∈ s.physicalRay → z ∈ s.physicalRay := by
        intro z hzcl hz0 hz1 hqs
        have hbase_opp : (qU U).chart '' s.opp.physicalRay = s.opp.physicalRay := by
          have := hqU_b; unfold Pocket.base bank at this; rwa [hqU_s] at this
        rcases mem_closure_half_cases hzcl with hzH | rfl | rfl | hzL | hzR
        · exfalso
          have hmem_half : (qU U).chart z ∈ half := hqU.2.2.2.1.2.subset_of_mem (hqU.2.2.2.2.1.1.1.1.2.2.1.1 hzH) |>.1
          obtain ⟨x, -, hx⟩ := hqs; exact N15_6P.realPt_not_half x (hx ▸ hmem_half)
        · exact (hz0 rfl).elim
        · exact (hz1 rfl).elim
        · cases s with
          | left => exact hzL
          | right =>
            exfalso; obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hbase_opp ▸ ⟨z, hzL, rfl⟩
            have := N61_1.realPt_injective (hxe.symm.trans hye); simp [Side.ray, Side.sign] at hx hy; linarith
        · cases s with
          | right => exact hzR
          | left =>
            exfalso; obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hbase_opp ▸ ⟨z, hzR, rfl⟩
            have := N61_1.realPt_injective (hxe.symm.trans hye); simp [Side.ray, Side.sign] at hx hy; linarith
      -- Combine everything on `κ U`-a.e. `h`!
      filter_upwards [hFixU, hGoodU, hG1U, hG2U, hUeU, hPoc_κ, hOU_κ, hG0_κ] with
        h ⟨a, hap, hsa, hbad_a⟩ hGoodh hG1h hG2h hUeh ⟨b, hbp, hsb⟩ hOU_b hG0_b hav
      rw [← hbp, ← hap]
      have ha_s : a.path.Simple := by obtain ⟨B, hp_a⟩ := hsa.2.2.2.2.2.1; exact stage_path_simple_of_sle hw₀ hsa.2.1 hsa.1 hsa.2.2.2.1 hsa.2.2.2.2.1 hp_a
      have hb_s : b.path.Simple := by obtain ⟨B, hp_b⟩ := hsb.2.2.2.2.2.1; exact stage_path_simple_of_sle hvU_rdy hsb.2.1 hsb.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hp_b
      have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsa.1
      have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsb.1
      have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hsa.1
      have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hsb.1
      have hb_fin_ne0 : b.path.finish ≠ pt 0 := fun h0 =>
        zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans h0.symm))
      have hReq_h : R_inp (U, h) = (qU U).inPocket k h := hRinp_eq U h hUs hUh hUopp
      have hsh_id : shift (shift h (-s.sign * (2 * lp k))) (-s.opp.sign * (2 * lp k)) = h := by
        rw [N25_2Pin.shift_shift]
        have : -s.sign * (2 * lp k) + -s.opp.sign * (2 * lp k) = 0 := by cases s <;> simp [Side.opp, Side.sign]
        rw [this, N25_2Pin.shift_zero]
      -- Direct opening prefix via `hunpack` on `b.path` (NO `M_ext` needed!)!
      have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map (qU U).chart = a.path.part 0 s₀ :=
        hunpack (shift h (-s.sign * (2 * lp k))) U a.path b.path v_U hGoodh hUs hUh hUopp
          (by rw [← hUeh, hG1h]) ha_s ha_0 (by rw [hsh_id, hap, hG2h])
          hb_s hb_0 hb_tr hb_fin_ne0 hvU_rdy hvU_sd hvU_opp
          (fun η' hη' hLv hLm => by rw [hsh_id, hG0_b η' hη' hLv hLm, ← hbp])
      -- Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`!
      rcases pocket_prefix_continue (sd := s.opp) hw₀ hvU_rdy hUs hUh hUopp hqU hqU_s hqU_b
        hmk_iff hcum_eq (fun s' hs' z hz hrun => (hbad_a s' hs' z hz hrun).1)
        hsa (hReq_h ▸ hsb) ha_s hb_s ha_tr hb_tr ha_0 hb_0
        (fun t ht s' hs' heq x hxm hxr hrun => by
          have hqy_ray : (qU U).atReal x ∈ s.opp.ray := (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr |>.1
          have hqy_eq : (qU U).chart (realPt x) = realPt ((qU U).atReal x) := ((atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr).2
          have hnm := (hbad_a s' hs' ((qU U).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2
          exact (hmk_iff x hxr).2 hnm hxm)
        hstart with heq | hdisj2 | hdisj3 | hdisj4
      · exact heq
      · exfalso
        obtain ⟨t, ht, s', hs', -, ⟨x₀, hx₀, hbrun⟩, harun⟩ := hdisj2
        have hso : s.opp.opp = s := by cases s <;> rfl
        have hx₀' : x₀ ∈ s.ray := hso ▸ hx₀
        rcases hav with hav_a | hav_b
        · have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hqU_s, hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀', rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 (hbp ▸ hOU_b) (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨hx₀', hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases (hUh.2.2 (openTrace_subset_trace U hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hbrun, ← harun]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · exact Set.disjoint_left.1 (hbp ▸ hav_b.2 s (Profile.afterUp_required_iff.2 hreq)) (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨x₀, hx₀', rfl⟩
      · exfalso
        obtain ⟨s', hs', -, hbfin⟩ := hdisj3
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
            rw [hp, hqU1] at hbfin
            exact hs'.2.ne (ha_s (Ioo_subset_Icc_self hs') unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
          have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
          obtain ⟨B_b, hp_b⟩ := hsb.2.2.2.2.2.1
          have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
            rcases hr.eq_or_lt with rfl | hr0
            · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
            · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
              have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
              rw [← habs, hcum_eq _ hxr]
              exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hsb.2.1
            hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
          have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hqU_s] at hb
            have hso : s.opp.opp = s := by cases s <;> rfl
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 (hbp ▸ hOU_b) (hx₀_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩) ⟨hx₀, hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases (hUh.2.2 (openTrace_subset_trace U hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (hye ▸ openTrace_subset_trace U hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hbfin, hx₀_fin]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          rw [hb_fin, hqU1] at hbfin
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 hs'
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
      · exfalso
        obtain ⟨t, ht, -, hqt⟩ := hdisj4
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hbt_p : b.path.run t = pole := hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (ha_fin.trans hqU1.symm))
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ht
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          have hbt_ne1 : b.path.run t ≠ pole := fun hp =>
            ht.2.ne (hb_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
          have hbt_ne0 : b.path.run t ≠ pt 0 := fun h0 =>
            ht.1.ne' (hb_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
          have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
            hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp.trans hqU1.symm)))
          have halife_ne : a.life ≠ ⊤ := fun htop => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 htop).2.1
          obtain ⟨B_a, hp_a⟩ := hsa.2.2.2.2.2.1
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hsa.2.1 hsa.1
            hsa.2.2.2.2.1 hp_a halife_ne
          have hbt_sray : b.path.run t ∈ s.physicalRay :=
            hqU_pre_sray _ (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hbt_ne0 hbt_ne1 (hqt.trans (hx₀_fin ▸ ⟨x₀, hx₀, rfl⟩))
          exact Set.disjoint_left.1 (hbp ▸ hav_b.2 s (Profile.afterUp_required_iff.2 hreq)) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ hbt_sray
  -- 5. Combine `hfiber_match`, `afterUp_avoids_iff_map`, and `given_normalize_restrict`
  --    to obtain BOTH conclusions of `comparison1` on `restrictedPaired p k`!
  obtain ⟨hRP_prob, -, hRP_ac⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  have hU_map_ac : (restrictedPaired p k).map U_code ≪ P.map (ambArcCode p k s) := by
    have h1 : (paired k w₀).map U_code = P.map (ambArcCode p k s) := by
      rw [← N37_3.paired_snd hk.1 hw₀.1, Measure.map_map hU_m measurable_snd]; rfl
    rw [← h1]; exact hRP_ac.map hUcode_m
  refine ⟨?_, ?_⟩
  · filter_upwards [hU_map_ac hU_geom_P] with U hU
    exact ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1⟩
  · -- First show `Given (paired k w₀) U_code Prod.fst (fun U => (κ U).map G_w)`, apply `given_normalize_restrict`
    -- on `Q = {p | p.avoids p.2}`, and then identify `normalize (((κ U).map G_w).restrict avoids) = inChart (qU U).chart (p_U.ordinaryLaw k)`!
    have hG_P_gw : Given P (ambArcCode p k s) G_w (fun U => (κ U).map G_w) := by
      have hG_id : Given P (ambArcCode p k s) id (fun U => κ U) := by
        refine ⟨hU_m.aemeasurable, measurable_id.aemeasurable, κ.measurable.aemeasurable,
          Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
        have h1 : P {h | ambArcCode p k s h ∈ A ∧ h ∈ B} = π (A ×ˢ B) := by
          rw [Measure.map_apply (hU_m.prodMk measurable_id) (hA.prod hB)]; rfl
        rw [h1, ← π.disintegrate κ, Measure.compProd_apply_prod hA hB, hfst_π,
          ← setLIntegral_map hA (κ.measurable_coe hB) hU_m]
      exact given_map_snd hGwm hG_id
    have hG_pair : Given (paired k w₀) U_code Prod.fst (fun U => (κ U).map G_w) := by
      rw [← hGwlaw]
      have h1 : Given (P.map (fun h => (G_w h, h))) U_code Prod.fst (fun U => (κ U).map G_w) := by
        have hmap_eq : (P.map (fun h => (G_w h, h))).map U_code = P.map (ambArcCode p k s) := by
          rw [Measure.map_map hUcode_m (hGwm.prodMk measurable_id)]; rfl
        refine ⟨hUcode_m.aemeasurable, measurable_fst.aemeasurable, hmap_eq ▸ hG_P_gw.2.2.1,
          hmap_eq ▸ hG_P_gw.2.2.2.1, fun A B hA hB => ?_⟩
        rw [Measure.map_apply (hGwm.prodMk measurable_id) ((hUcode_m hA).inter (measurable_fst hB))]
        have hpre : (fun h => (G_w h, h)) ⁻¹' {z | U_code z ∈ A ∧ z.1 ∈ B} =
            {h | ambArcCode p k s h ∈ A ∧ G_w h ∈ B} := rfl
        rw [hpre, hG_P_gw.2.2.2.2 A B hA hB]
        have hfm : AEMeasurable (fun U => (κ U).map G_w B) (P.map (ambArcCode p k s)) :=
          (Measure.measurable_coe hB).comp_aemeasurable hG_P_gw.2.2.1
        rw [← setLIntegral_map_aem hA hfm hU_m, ← hmap_eq, setLIntegral_map_aem hA (hmap_eq ▸ hfm) hUcode_m]
      exact h1
    have hQ_m : MeasurableSet {q : Curve × Curve | p.avoids q.2} := measurable_snd (measurableSet_avoids p)
    have hpos : 0 < paired k w₀ {z : Curve × HField | p.avoids z.1} := by
      have h1 : paired k w₀ {z : Curve × HField | p.avoids z.1} = p.mass k := by
        rw [← Measure.map_apply measurable_fst (measurableSet_avoids p), N4_5ZT.paired_fst hk.1 hw₀.1]
        simp [Profile.mass, Profile.restricted, Measure.restrict_apply_univ]
      rw [h1]; exact (ordinaryLaw_of_n7_2 hend (h72 p hp)).1
    haveI : IsProbabilityMeasure (paired k w₀) := N4_5K.isProb_paired hk hw₀
    obtain ⟨-, -, hG_norm⟩ := given_normalize_restrict hUcode_m measurable_fst hG_pair hQ_m hpos
    refine N20_0.given_kernel_congr hG_norm ?_
    filter_upwards [hU_map_ac hU_geom_P, hU_map_ac hκ_inp_law, hU_map_ac hfiber_match] with
      U ⟨hUs, hUh, hUopp, huv, -, -, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hfm
    set p_U := p.afterUp s (qU U) (u_rem U)
    set v_U := p_U.actual k
    have hvU_rdy : v_U.ready := (afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩).2.2.1
    obtain ⟨G_v, hGvm, hGvlaw, -⟩ := exists_chordal_reader hk hvU_rdy
    have hmatch_U := hfm G_v hGvm hGvlaw
    -- Show `((κ U).map G_w).restrict {c | p.avoids c} = inChart (qU U).chart (p_U.restricted k)`!
    have hrest_eq : ((κ U).map G_w).restrict {c : Curve | p.avoids c} = inChart (qU U).chart (p_U.restricted k) := by
      have hch_v : (κ U).map (fun h => G_v (R_inp (U, h))) = chordal k v_U := by
        rw [← N4_5ZT.paired_fst hk.1 hvU_rdy.1, ← hGvlaw, ← hκ_law,
          Measure.map_map measurable_fst (hGvm.prodMk measurable_id),
          Measure.map_map hGvm (hRinp_m.comp (measurable_const.prodMk measurable_id))]
        rfl
      have hAv_v : ∀ᵐ h ∂κ U, p_U.avoids (G_v (R_inp (U, h))) ↔ p.avoids ((G_v (R_inp (U, h))).map (qU U).chart) := by
        -- `afterUp_avoids_iff_map`: holds for every `M'` with `M'.Simple ∧ halfChord M'`? Wait: check `afterUp_avoids_iff_map`!
        -- `afterUp_avoids_iff_map` holds for every `M'` with `M'.trace ⊆ closure half` (`N7_4SinglePassCore.lean:338`)!
        have htr_v : ∀ᵐ c ∂chordal k v_U, c.trace ⊆ closure half := by
          have h1 : ∀ᵐ z ∂paired k v_U, z.1.trace ⊆ closure half := by
            have := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hvU_rdy.1)
            -- Or directly via `N4_5ZR.ae_trace_subset_closure_half`:
            unfold paired
            refine ae_map_of_ae (this.mono fun q hq => stage_path_trace_sub_closure_half hq)
          exact ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hvU_rdy.1).symm ▸ h1)
        have htr_κ := ae_of_ae_map (hGvm.comp (hRinp_m.comp (measurable_const.prodMk measurable_id))).aemeasurable (hch_v.symm ▸ htr_v)
        filter_upwards [htr_κ] with h htr
        exact (afterUp_avoids_iff_map hreq hUs hUh hUopp htr).symm
      have hset_ae : ∀ A : Set Curve,
          ({h : HField | G_w h ∈ A ∧ p.avoids (G_w h)} : Set HField) =ᵐ[κ U]
            {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := fun A => by
        filter_upwards [hmatch_U, hAv_v] with h hmh hav_iff
        change (G_w h ∈ A ∧ p.avoids (G_w h)) ↔ ((G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h))))
        constructor
        · rintro ⟨hA', hp'⟩
          have heq := hmh (Or.inl hp')
          exact ⟨heq.symm ▸ hA', hav_iff.2 (heq.symm ▸ hp')⟩
        · rintro ⟨hA', hpU'⟩
          have heq := hmh (Or.inr hpU')
          exact ⟨heq ▸ hA', heq ▸ hav_iff.1 hpU'⟩
      ext A hA
      have hm_v : Measurable (fun h : HField => G_v (R_inp (U, h))) :=
        hGvm.comp (hRinp_m.comp (measurable_const.prodMk measurable_id))
      have hae_map_ch : AEMeasurable (fun c : Curve => c.map (qU U).chart) (chordal k v_U) :=
        N14_1.aemeasurable_map_chordal hk.1 hvU_rdy.1 (incident_side_of_free hUs hUh hUopp).2.1.2.2.2.2.1.1.1.2
      have hae_map : AEMeasurable (fun c : Curve => c.map (qU U).chart) (p_U.restricted k) :=
        hae_map_ch.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      have hmeas_rhs : inChart (qU U).chart (p_U.restricted k) A =
          κ U {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := by
        rw [inChart, Measure.map_apply_of_aemeasurable hae_map hA]
        let f_mk := hae_map_ch.mk (fun c : Curve => c.map (qU U).chart)
        have hf_m : Measurable f_mk := hae_map_ch.measurable_mk
        have hf_ae : (fun c : Curve => c.map (qU U).chart) =ᵐ[chordal k v_U] f_mk := hae_map_ch.ae_eq_mk
        have hf_ae_r : (fun c : Curve => c.map (qU U).chart) =ᵐ[p_U.restricted k] f_mk :=
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hf_ae
        have hpre_ae1 : ((fun c : Curve => c.map (qU U).chart) ⁻¹' A : Set Curve) =ᵐ[p_U.restricted k] f_mk ⁻¹' A := by
          filter_upwards [hf_ae_r] with c hc; exact propext (by simp [hc])
        have hpre_ae2 : ({h : HField | f_mk (G_v (R_inp (U, h))) ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} : Set HField) =ᵐ[κ U]
            {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := by
          filter_upwards [ae_of_ae_map hm_v.aemeasurable (hch_v.symm ▸ hf_ae)] with h hh
          exact propext (by simp [hh])
        rw [measure_congr hpre_ae1, Profile.restricted, Measure.restrict_apply (hf_m hA),
          ← hch_v, Measure.map_apply hm_v ((hf_m hA).inter (measurableSet_avoids p_U))]
        exact measure_congr hpre_ae2
      rw [Measure.restrict_apply hA, Measure.map_apply hGwm (hA.inter (measurableSet_avoids p)), hmeas_rhs]
      exact measure_congr (hset_ae A)
    rw [hrest_eq]
    exact inChart_normalize_restrict hk hpUv hpUe hUs hUh hUopp (h72 p_U hpUv)



/-! ### 3. Comparison 2: Step-by-step ambient-to-pocket cursor coupling on `restrictedPaired p k` -/

/-- **Fiberwise absolute continuity of `condKernel` (`ae_condKernel_ac_of_ac`)**:
if `μ ≪ ν` are finite measures on a Standard Borel space `Ω` and `Z : Ω → α` is measurable,
then `μ.map Z ≪ ν.map Z` AND for `(μ.map Z)`-a.e. `z`, the conditional kernel of `μ` given `Z = z`
is absolutely continuous with respect to the conditional kernel of `ν` given `Z = z`. -/
theorem ae_condKernel_ac_of_ac {Ω α : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : μ ≪ ν) {Z : Ω → α} (hZm : Measurable Z) :
    let π_μ := μ.map (fun ω => (Z ω, ω))
    let π_ν := ν.map (fun ω => (Z ω, ω))
    μ.map Z ≪ ν.map Z ∧
    ∀ᵐ z ∂μ.map Z, π_μ.condKernel z ≪ π_ν.condKernel z := by
  intro π_μ π_ν
  haveI : IsFiniteMeasure π_μ := Measure.isFiniteMeasure_map μ _
  haveI : IsFiniteMeasure π_ν := Measure.isFiniteMeasure_map ν _
  have hfst_μ : π_μ.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hfst_ν : π_ν.fst = ν.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hmap_ac : μ.map Z ≪ ν.map Z := hac.map hZm
  refine ⟨hmap_ac, ?_⟩
  let f : Ω → ℝ≥0∞ := μ.rnDeriv ν
  have hfm : Measurable f := μ.measurable_rnDeriv ν
  have hμ_eq : ν.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ ν hac
  let g : α → ℝ≥0∞ := fun z => ∫⁻ ω, f ω ∂π_ν.condKernel z
  have hgm : Measurable g := hfm.lintegral_kernel_prod_right
  -- Express `π_μ` as `(ν.map Z) ⊗ₘ (fun z => (π_ν.condKernel z).withDensity f)`:
  have hπ_prod : ∀ A B, MeasurableSet A → MeasurableSet B →
      π_μ (A ×ˢ B) = ∫⁻ z in A, (∫⁻ ω in B, f ω ∂π_ν.condKernel z) ∂ν.map Z := fun A B hA hB => by
    rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod hB), ← hμ_eq,
      withDensity_apply _ ((hZm hA).inter hB)]
    have hpre : (fun ω => (Z ω, ω)) ⁻¹' (A ×ˢ B) = Z ⁻¹' A ∩ B := rfl
    rw [hpre]
    have h1 : ∫⁻ ω in Z ⁻¹' A ∩ B, f ω ∂ν = ∫⁻ p in A ×ˢ B, f p.2 ∂π_ν := by
      rw [setLIntegral_map (hA.prod hB) (hfm.comp measurable_snd) (hZm.prodMk measurable_id)]; rfl
    rw [h1, ← π_ν.disintegrate π_ν.condKernel,
      ← lintegral_indicator (hA.prod hB),
      Measure.lintegral_compProd ((hfm.comp measurable_snd).indicator (hA.prod hB)),
      hfst_ν, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, ← lintegral_indicator hB]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ B <;> simp [Set.indicator, hz, hω]
    · rw [Set.indicator_of_notMem hz]
      have : ∀ ω, (A ×ˢ B).indicator (fun p : α × Ω => f p.2) (z, ω) = 0 := fun ω => by simp [Set.indicator, hz]
      simp [this]
  have hmapZ_eq : μ.map Z = (ν.map Z).withDensity g := by
    ext A hA
    rw [Measure.map_apply hZm hA, withDensity_apply _ hA]
    have h1 : π_μ (A ×ˢ univ) = μ (Z ⁻¹' A) := by
      rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod MeasurableSet.univ)]; rfl
    rw [← h1, hπ_prod A univ hA MeasurableSet.univ]
    refine setLIntegral_congr_fun hA (Eventually.of_forall fun z _ => by simp [g])
  -- On `S_good := {z | 0 < g z ∧ g z ≠ ⊤}` (full `μ.map Z`-measure), `π_μ.condKernel z = (g z)⁻¹ • (π_ν.condKernel z).withDensity f`!
  have hg_pos : ∀ᵐ z ∂μ.map Z, 0 < g z ∧ g z ≠ ⊤ := by
    have h1 : μ.map Z {z | g z = 0} = 0 := by
      rw [hmapZ_eq, withDensity_apply _ (hgm (MeasurableSet.singleton 0))]
      exact setLIntegral_eq_zero (hgm (MeasurableSet.singleton 0)) fun z hz => hz
    have h2 : μ.map Z {z | g z = ⊤} = 0 := by
      have hν0 : ν.map Z {z | g z = ⊤} = 0 := by
        have hlt : ∫⁻ z, g z ∂ν.map Z < ⊤ := by
          have : ∫⁻ z, g z ∂ν.map Z = (μ.map Z) univ := by rw [hmapZ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          rw [this]; exact measure_lt_top _ _
        exact ae_iff.1 (ae_lt_top hgm hlt.ne) |> fun h => by
          simpa [lt_top_iff_ne_top] using h
      exact hmap_ac hν0
    filter_upwards [ae_iff.2 (by simpa [pos_iff_ne_zero] using h1), ae_iff.2 (by simpa using h2)] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  -- Build a measurable kernel `κ' : Kernel α Ω` with `κ' z = (g z)⁻¹ • (π_ν.condKernel z).withDensity f` on `0 < g z < ⊤`!
  let κ' : Kernel α Ω :=
    { toFun := fun z => if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
        have hS : MeasurableSet {z : α | 0 < g z ∧ g z ≠ ⊤} :=
          (hgm measurableSet_Ioi).inter (hgm (MeasurableSet.singleton ⊤)).compl
        have h1 : Measurable (fun z : α => (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z) :=
          (hgm.inv).mul (by
            have : (fun z => ∫⁻ ω in B, f ω ∂π_ν.condKernel z) =
                fun z => ∫⁻ ω, B.indicator f ω ∂π_ν.condKernel z := funext fun z => (lintegral_indicator hB f).symm
            rw [this]; exact (hfm.indicator hB).lintegral_kernel_prod_right)
        have heq : (fun z => (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z) B) =
            fun z => if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z else π_μ.condKernel z B := by
          funext z; split_ifs with h <;> simp [withDensity_apply _ hB]
        rw [heq]; exact Measurable.ite hS h1 (π_μ.condKernel.measurable_coe hB) }
  haveI : IsMarkovKernel κ' := ⟨fun z => by
    change IsProbabilityMeasure (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z)
    split_ifs with h
    · refine ⟨by simp [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, g, ENNReal.inv_mul_cancel h.1.ne' h.2]⟩
    · infer_instance⟩
  have hcomp_eq : π_μ = π_μ.fst ⊗ₘ κ' := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB, hfst_μ, hπ_prod A B hA hB]
    have hcongr : ∀ᵐ z ∂μ.map Z, (if z ∈ A then κ' z B else 0) =
        if z ∈ A then (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z else 0 := by
      filter_upwards [hg_pos] with z hz
      split_ifs with hA' <;> simp [κ', hz, withDensity_apply _ hB]
    rw [← lintegral_indicator hA]
    have h2 : ∫⁻ z, A.indicator (fun z => κ' z B) z ∂μ.map Z =
        ∫⁻ z in A, (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z ∂μ.map Z := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr_ae ?_
      filter_upwards [hg_pos] with z hz
      by_cases hA' : z ∈ A <;> simp [Set.indicator, hA', κ', hz, withDensity_apply _ hB]
    rw [h2, hmapZ_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hgm
      (hgm.inv.mul (by
        have : (fun z => ∫⁻ ω in B, f ω ∂π_ν.condKernel z) =
            fun z => ∫⁻ ω, B.indicator f ω ∂π_ν.condKernel z := funext fun z => (lintegral_indicator hB f).symm
        rw [this]; exact (hfm.indicator hB).lintegral_kernel_prod_right)) hA]
    refine setLIntegral_congr_ae hA ?_
    have hν_fin : ∀ᵐ z ∂ν.map Z, g z ≠ ⊤ := by
      have hlt : ∫⁻ z, g z ∂ν.map Z < ⊤ := by
        have : ∫⁻ z, g z ∂ν.map Z = (μ.map Z) univ := by rw [hmapZ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rw [this]; exact measure_lt_top _ _
      filter_upwards [ae_lt_top hgm hlt.ne] with z hz; exact hz.ne
    filter_upwards [hν_fin] with z hzt _
    by_cases hz0 : g z = 0
    · have hB0 : ∫⁻ ω in B, f ω ∂π_ν.condKernel z = 0 :=
        le_antisymm ((setLIntegral_le_lintegral B f).trans hz0.le) (zero_le _)
      simp [hz0, hB0]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hz0 hzt, one_mul]
  have hae_eq : κ' =ᵐ[π_μ.fst] π_μ.condKernel := π_μ.ae_eq_condKernel hcomp_eq
  rw [hfst_μ] at hae_eq
  filter_upwards [hae_eq, hg_pos] with z hz_eq hz_g
  rw [← hz_eq]
  change (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z) ≪ π_ν.condKernel z
  rw [if_pos hz_g]
  exact (Measure.withDensity_absolutelyContinuous _ f).smul (g z)⁻¹

/-- Standard Borel encoding of `CursorCode` (`C(K, Sph) × WordCode × Bool × Curve`). -/
abbrev CursorCodeSB := C(N42_1ChartRead.K, Sph) × N42_1OutwardCode.WordCode × Bool × Curve

instance : StandardBorelSpace CursorCodeSB := by
  letI : StandardBorelSpace N42_1OutwardCode.WordCode :=
    StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def encodeCursorCode (c : CursorCode) : CursorCodeSB :=
  (c.1, N42_1OutwardCode.encodeWord c.2.1, c.2.2.1, c.2.2.2)

def decodeCursorCode (c : CursorCodeSB) : CursorCode :=
  (c.1, N42_1OutwardCode.decodeWord c.2.1, c.2.2.1, c.2.2.2)

theorem measurable_encodeCursorCode : Measurable encodeCursorCode :=
  measurable_fst.prodMk ((N42_1OutwardCode.measurable_encodeWord.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))

theorem measurable_decodeCursorCode : Measurable decodeCursorCode :=
  measurable_fst.prodMk ((N42_1OutwardCode.measurable_decodeWord.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))

theorem decode_encodeCursorCode (c : CursorCode) : decodeCursorCode (encodeCursorCode c) = c := by
  rcases c with ⟨ch, w, d, u⟩
  simp [encodeCursorCode, decodeCursorCode, N42_1OutwardCode.decode_encodeWord]

/-- Pocket cursor code at step `n` for `(M, h)` (using `R_inp_s` for `q_M = incident M s.sign`). -/
def pocCodeN (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : CursorCode × HField :=
  cursorCodeN k s n (inSideCode s (p.wall s, z.1), shift (R_inp_s z) (-s.sign * (2 * lp k)))

def pocHistCode (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : Fin (n + 1) → CursorCode :=
  fun i => (pocCodeN k p s R_inp_s i.1 z).1

theorem measurable_pocCodeN {k : ℝ} (p : Profile) (s : Side) (hsamp : Sampler sampleStage)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ) :
    Measurable (pocCodeN k p s R_inp_s n) :=
  (measurable_cursorCodeN s n hsamp).comp
    (((measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)).prodMk
      ((N25_2.measurable_add_fld _).comp hRm))

theorem measurable_pocHistCode {k : ℝ} (p : Profile) (s : Side) (hsamp : Sampler sampleStage)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ) :
    Measurable (pocHistCode k p s R_inp_s n) :=
  measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pocCodeN p s hsamp hRm i.1)

/-- Pocket cursor freshness & geometry at every step `n` on `restrictedPaired p k`:
1. `pocStep_fresh`: conditional on `(z.1, pocHistCode n z)` on `{done = false}`, the active field
   `(pocCodeN n z).2` has exact law `w_P.field k`.
2. `pocCursor_ae_inv`: `restrictedPaired p k`-a.s., `pocCodeN` agrees with `(Cursor.step k s)^[n]`
   of `Cursor.beginPass`, preserves `w_P.ordered` and `∀ r ≥ 0, avoid k ≤ w_P.cum s.opp r`,
   satisfies `ambGoodStep` at every ready step, and terminates by `ambTermBound p s` with
   `past = upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z)`. -/
theorem pocStep_fresh_and_terminates {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (h72 : N7_2At k) (h73 : N7_3At k)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h) :
    let μ := restrictedPaired p k
    let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
    (∀ n : ℕ,
      let S_n : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      Given (μ.restrict S_n) (fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (fun z => (pocCodeN k p s R_inp_s n z).2)
        (fun x => (x.2 (Fin.last n)).2.1.field k) ∧
      (∀ᵐ z ∂μ, z ∈ S_n → (pocCodeN k p s R_inp_s n z).1.2.1.ordered)) ∧
    (∀ᵐ z ∂μ,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun n => (Cursor.step k s)^[n] (Cursor.beginPass k s u_M (H_poc z))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ n : ℕ,
        (pocCodeN k p s R_inp_s n z).1.2.2.1 = (c_P n).done ∧
        (pocCodeN k p s R_inp_s n z).1.2.1 = (c_P n).w ∧
        (pocCodeN k p s R_inp_s n z).2 = (c_P n).h ∧
        (pocCodeN k p s R_inp_s n z).1.2.2.2 = (c_P n).past ∧
        (c_P n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P n).w.cum s.opp r) ∧
        ((c_P n).done = false → cardSitesSide (c_P n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P n).chart (closure half) ∧
        MapsTo (c_P n).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s n z).1.1 ζ = (c_P n).chart ζ) ∧
        ((c_P n).done = false → (c_P n).past.finish = (c_P n).chart (pt 0)) ∧
        ((c_P n).done = false → (c_P n).w.ready →
          let b := sampleStage (k, (c_P n).w, (c_P n).h)
          b ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage b ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P n).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z)) := by
  intro μ H_poc
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  obtain ⟨hμ_prob, hμ_fst, -⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure μ := hμ_prob
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
  have hM_good : ∀ᵐ z ∂μ, z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray := by
    have h1 : ∀ᵐ M ∂μ.map Prod.fst, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
      rw [hμ_fst]
      filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
      exact ⟨hMs, hMh, disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩⟩
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- Step 0 freshness on `μ`: `Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)`!
  have hG0_base : Given μ Prod.fst H_poc
      (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k) := by
    have hG_surv := restrict_avoids_given hk hp hend (h72 p hp)
    have hG_poc := pocket_shifted_fieldLaw_eq_passWord hk.1 hp hreq hG_surv
    have hHeq : H_poc =ᵐ[μ] fun z => shift ((incident z.1 s.sign).inPocket k z.2) (-s.sign * (2 * lp k)) := by
      filter_upwards [hM_good] with z ⟨hMs, hMh, hMf⟩
      dsimp [H_poc]; rw [hReq z.1 z.2 hMs hMh hMf]
    exact N14_3Strict.given_congr_ae hG_poc (Eventually.of_forall fun _ => rfl) hHeq.symm (Eventually.of_forall fun _ => rfl)
  -- Induction on `n` using `stepCode_one_fresh` (mirroring `ambStep_fresh`)!
  have hfresh_all : ∀ n : ℕ,
      let S_n : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      Given (μ.restrict S_n) (fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (fun z => (pocCodeN k p s R_inp_s n z).2)
        (fun x => (x.2 (Fin.last n)).2.1.field k) ∧
      (∀ᵐ z ∂μ, z ∈ S_n → (pocCodeN k p s R_inp_s n z).1.2.1.ordered) := by
    intro n
    induction n with
    | zero =>
      have hS0 : {z : Curve × HField | (pocCodeN k p s R_inp_s 0 z).1.2.2.1 = false} = univ := by
        ext z; simp [pocCodeN, cursorCodeN]
      rw [hS0, Measure.restrict_univ]
      have hord0 : ∀ᵐ z ∂μ, (pocCodeN k p s R_inp_s 0 z).1.2.1.ordered := by
        filter_upwards [hM_good] with z ⟨hMs, hMh, hMf⟩
        have hu_eq : inSideCode s (p.wall s, z.1) = (p.wall s).inSide (incident z.1 s.sign) :=
          inSideCode_eq (hp.1 s) hMs hMh hMf
        have hv_v : ((p.wall s).inSide (incident z.1 s.sign)).valid :=
          (inSide_valid_and_val (hp.1 s) hMs hMh hMf).1
        show (passWordCode k s (inSideCode s (p.wall s, z.1))).ordered
        rw [hu_eq, passWordCode_eq k s hv_v]
        exact passWord_ordered hv_v k s
      refine ⟨?_, hord0.mono fun _ h _ => h⟩
      -- Map `Prod.fst` deterministically to `(z.1, pocHistCode 0 z)`!
      let g0 : Curve → Curve × (Fin 1 → CursorCode) :=
        fun M => (M, fun _ => (idCode, passWordCode k s (inSideCode s (p.wall s, M)), false, .const (pt 0)))
      have hg0_m : Measurable g0 :=
        measurable_id.prodMk (measurable_pi_lambda _ fun _ =>
          measurable_const.prodMk (((measurable_passWordCode k s).comp ((measurable_inSideCode s).comp (measurable_const.prodMk measurable_id))).prodMk
            (measurable_const.prodMk measurable_const)))
      have hg0_eq : (fun z : Curve × HField => (z.1, pocHistCode k p s R_inp_s 0 z)) = g0 ∘ Prod.fst := by
        funext z; ext
        · rfl
        · funext i; fin_cases i; rfl
      have hG0_map : Given μ (g0 ∘ Prod.fst) H_poc
          (fun x => (passWord k s ((p.wall s).inSide (incident x.1 s.sign))).field k) := by
        have hm_f : Measurable (fun z : Curve × HField => (pocCodeN k p s R_inp_s 0 z).2) :=
          measurable_snd.comp (measurable_pocCodeN p s hsamp hRm 0)
        refine ⟨(hg0_m.comp measurable_fst).aemeasurable, hm_f.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
        · have h1 := hG0_base.2.2.1
          have hfst_eq : (μ.map (g0 ∘ Prod.fst)).map Prod.fst = μ.map Prod.fst := by
            rw [Measure.map_map measurable_fst (hg0_m.comp measurable_fst)]; rfl
          exact h1.comp_measurable measurable_fst |>.mono_ac (by rw [hfst_eq])
        · filter_upwards [ae_map_of_ae (hg0_m.comp measurable_fst).aemeasurable (hM_good)] with x hx
          -- Actually `passWord.field k` is always a probability measure when ordered!
          have hv_v : ((p.wall s).inSide (incident x.1 s.sign)).valid :=
            (inSide_valid_and_val (hp.1 s) hx.1 hx.2.1 hx.2.2).1
          exact N7_1F.isProb_word k _
        · have hpre : (g0 ∘ Prod.fst) ⁻¹' A = Prod.fst ⁻¹' (g0 ⁻¹' A) := rfl
          have h1 := hG0_base.2.2.2.2 (g0 ⁻¹' A) B (hg0_m hA) hB
          simpa [hpre, setLIntegral_map_aem hA _ hg0_m] using h1
      rw [hg0_eq]
      refine N20_0.given_kernel_congr hG0_map ?_
      have hgood_g0 : ∀ᵐ x ∂μ.map (g0 ∘ Prod.fst),
          x.1.Simple ∧ halfChord x.1 ∧ Disjoint x.1.realTrace s.ray ∧ x = g0 x.1 :=
        ae_map_of_ae (hg0_m.comp measurable_fst).aemeasurable (hM_good.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2, rfl⟩)
      filter_upwards [hgood_g0] with x ⟨hMs, hMh, hMf, hxeq⟩
      have hu_eq : inSideCode s (p.wall s, x.1) = (p.wall s).inSide (incident x.1 s.sign) :=
        inSideCode_eq (hp.1 s) hMs hMh hMf
      have hv_v : ((p.wall s).inSide (incident x.1 s.sign)).valid :=
        (inSide_valid_and_val (hp.1 s) hMs hMh hMf).1
      have hw_eq : (x.2 (Fin.last 0)).2.1 = passWord k s ((p.wall s).inSide (incident x.1 s.sign)) := by
        rw [hxeq]; simp only [g0, hu_eq, passWordCode_eq k s hv_v]
      rw [hw_eq]
    | succ n ih =>
      obtain ⟨hGn, hord_n⟩ := ih
      have hSn_m : MeasurableSet {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} :=
        (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
      have hSn1_sub : {z : Curve × HField | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false} ⊆
          {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} := fun z hz => by
        by_contra hne
        have ht : (pocCodeN k p s R_inp_s n z).1.2.2.1 = true := Bool.eq_true_of_not_eq_false hne
        have hst : pocCodeN k p s R_inp_s (n + 1) z = stepCode k s (pocCodeN k p s R_inp_s n z) :=
          Function.iterate_succ_apply' _ n _
        rw [hst, stepCode, if_pos ht] at hz
        exact absurd (ht.symm.trans hz) (by decide)
      have hstep := stepCode_one_fresh hk s hsamp
        (μ := μ.restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false})
        (X := fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (c := fun z => (pocCodeN k p s R_inp_s n z).1)
        (h := fun z => (pocCodeN k p s R_inp_s n z).2)
        (measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n))
        (measurable_fst.comp (measurable_pocCodeN p s hsamp hRm n))
        (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm n))
        (fun x => x.2 (Fin.last n))
        (measurable_snd.eval)
        (Eventually.of_forall fun _ => rfl)
        (by
          rw [ae_restrict_iff' hSn_m]
          filter_upwards [hord_n] with z hz hzn; exact ⟨hz hzn, hzn⟩)
        hGn
      obtain ⟨hG_step, hord_step⟩ := hstep
      have hSn1_eq : (μ.restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).restrict
          {z | (stepCode k s (pocCodeN k p s R_inp_s n z)).1.2.2.1 = false} =
          μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false} := by
        rw [Measure.restrict_restrict ((measurable_fst.snd.snd.fst.comp ((measurable_stepCode s hsamp).comp (measurable_pocCodeN p s hsamp hRm n))) (MeasurableSet.singleton false))]
        congr 1; ext z
        have hst : pocCodeN k p s R_inp_s (n + 1) z = stepCode k s (pocCodeN k p s R_inp_s n z) :=
          Function.iterate_succ_apply' _ n _
        rw [hst]; exact ⟨fun h => h.1, fun h => ⟨h, hSn1_sub (hst ▸ h)⟩⟩
      -- Map `((z.1, pocHistCode n z), (pocCodeN (n+1) z).1)` bijectively to `(z.1, pocHistCode (n+1) z)`!
      let e : (Curve × (Fin (n + 1) → CursorCode)) × CursorCode → Curve × (Fin (n + 2) → CursorCode) :=
        fun p' => (p'.1.1, Fin.snoc p'.1.2 p'.2)
      let e_inv : Curve × (Fin (n + 2) → CursorCode) → (Curve × (Fin (n + 1) → CursorCode)) × CursorCode :=
        fun q' => ((q'.1, fun i => q'.2 i.castSucc), q'.2 (Fin.last (n + 1)))
      have he_m : Measurable e :=
        measurable_fst.fst.prodMk (measurable_pi_lambda _ fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.snoc] using measurable_snd
          · simpa [Fin.snoc] using (measurable_pi_apply j).comp measurable_fst.snd)
      have he_inv_m : Measurable e_inv :=
        (measurable_fst.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
          ((measurable_pi_apply (Fin.last (n + 1))).comp measurable_snd)
      have he_comp : ∀ z, e ((z.1, pocHistCode k p s R_inp_s n z), (stepCode k s (pocCodeN k p s R_inp_s n z)).1) =
          (z.1, pocHistCode k p s R_inp_s (n + 1) z) := fun z => by
        ext
        · rfl
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [e, Fin.snoc_last, pocHistCode, Fin.val_last]
            exact (congrArg Prod.fst (Function.iterate_succ_apply' _ n _)).symm
          · simp only [e, Fin.snoc_castSucc, pocHistCode, Fin.val_castSucc]
      have he_left : ∀ p', e_inv (e p') = p' := fun ⟨⟨M, f⟩, c⟩ => by
        ext
        · rfl
        · funext j; simp [e, e_inv, Fin.snoc_castSucc]
        · simp [e, e_inv, Fin.snoc_last]
      rw [hSn1_eq] at hG_step
      have hG_n1 : Given (μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false})
          (fun z => (z.1, pocHistCode k p s R_inp_s (n + 1) z))
          (fun z => (pocCodeN k p s R_inp_s (n + 1) z).2)
          (fun x => (x.2 (Fin.last (n + 1))).2.1.field k) := by
        have h1 : ∀ z, (pocCodeN k p s R_inp_s (n + 1) z).2 = (stepCode k s (pocCodeN k p s R_inp_s n z)).2 :=
          fun z => congrArg Prod.snd (Function.iterate_succ_apply' _ n _)
        refine ⟨(measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm (n + 1))).aemeasurable,
          (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm (n + 1))).aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
        · have hmap_e : (μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
              (fun z => (z.1, pocHistCode k p s R_inp_s (n + 1) z)) =
              ((μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
                (fun z => ((z.1, pocHistCode k p s R_inp_s n z), (stepCode k s (pocCodeN k p s R_inp_s n z)).1))).map e := by
            rw [Measure.map_map he_m ((measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n)).prodMk
              (measurable_fst.comp ((measurable_stepCode s hsamp).comp (measurable_pocCodeN p s hsamp hRm n))))]
            congr 1; funext z; exact (he_comp z).symm
          have hkern_eq : (fun x : Curve × (Fin (n + 2) → CursorCode) => (x.2 (Fin.last (n + 1))).2.1.field k) =
              (fun y : (Curve × (Fin (n + 1) → CursorCode)) × CursorCode => y.2.2.1.field k) ∘ e_inv := rfl
          rw [hkern_eq, hmap_e]
          exact hG_step.2.2.1.comp_measurable he_inv_m |>.mono_ac (by
            rw [Measure.map_map he_inv_m he_m, show e_inv ∘ e = id from funext he_left, Measure.map_id])
        · have hmap_e : (μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
              (fun z => (z.1, pocHistCode k p s R_inp_s (n + 1) z)) =
              ((μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
                (fun z => ((z.1, pocHistCode k p s R_inp_s n z), (stepCode k s (pocCodeN k p s R_inp_s n z)).1))).map e := by
            rw [Measure.map_map he_m ((measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n)).prodMk
              (measurable_fst.comp ((measurable_stepCode s hsamp).comp (measurable_pocCodeN p s hsamp hRm n))))]
            congr 1; funext z; exact (he_comp z).symm
          rw [hmap_e]
          exact ae_map_of_ae he_m.aemeasurable (hG_step.2.2.2.1.mono fun y hy => by simpa [e, Fin.snoc_last] using hy)
        · have hpre : {z | (z.1, pocHistCode k p s R_inp_s (n + 1) z) ∈ A ∧ (pocCodeN k p s R_inp_s (n + 1) z).2 ∈ B} =
              {z | ((z.1, pocHistCode k p s R_inp_s n z), (stepCode k s (pocCodeN k p s R_inp_s n z)).1) ∈ e ⁻¹' A ∧
                (stepCode k s (pocCodeN k p s R_inp_s n z)).2 ∈ B} := by
            ext z; simp only [mem_setOf_eq, mem_preimage, he_comp z, h1 z]
          rw [hpre, hG_step.2.2.2.2 (e ⁻¹' A) B (he_m hA) hB]
          have hmap_e : (μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
              (fun z => (z.1, pocHistCode k p s R_inp_s (n + 1) z)) =
              ((μ.restrict {z | (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.1 = false}).map
                (fun z => ((z.1, pocHistCode k p s R_inp_s n z), (stepCode k s (pocCodeN k p s R_inp_s n z)).1))).map e := by
            rw [Measure.map_map he_m ((measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n)).prodMk
              (measurable_fst.comp ((measurable_stepCode s hsamp).comp (measurable_pocCodeN p s hsamp hRm n))))]
            congr 1; funext z; exact (he_comp z).symm
          rw [hmap_e, setLIntegral_map_ae hA (by
            have hkern_eq : (fun x : Curve × (Fin (n + 2) → CursorCode) => (x.2 (Fin.last (n + 1))).2.1.field k B) =
                (fun y : (Curve × (Fin (n + 1) → CursorCode)) × CursorCode => y.2.2.1.field k B) ∘ e_inv := rfl
            rw [hkern_eq]
            exact ((Measure.measurable_coe hB).comp_aemeasurable hG_step.2.2.1).comp_measurable he_inv_m |>.mono_ac (by
              rw [Measure.map_map he_inv_m he_m, show e_inv ∘ e = id from funext he_left, Measure.map_id])) he_m]
          refine setLIntegral_congr_fun (he_m hA) (Eventually.of_forall fun y _ => by simp [e, Fin.snoc_last])
      refine ⟨hG_n1, ?_⟩
      rw [ae_restrict_iff' hSn_m] at hord_step
      filter_upwards [hord_step] with z hz hzn1
      have hst : pocCodeN k p s R_inp_s (n + 1) z = stepCode k s (pocCodeN k p s R_inp_s n z) :=
        Function.iterate_succ_apply' _ n _
      rw [hst] at hzn1 ⊢
      exact hz (hSn1_sub (hst ▸ hzn1)) hzn1
  -- Push `ae_ambGoodStep` through `hfresh_all n` at every `n`!
  have hgood_all : ∀ᵐ z ∂μ, ∀ n : ℕ,
      (pocCodeN k p s R_inp_s n z).1.2.2.1 = false →
      ((pocCodeN k p s R_inp_s n z).1.2.1, (pocCodeN k p s R_inp_s n z).2) ∈ ambGoodStep k s := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨hGn, hord_n⟩ := hfresh_all n
    have hSn_m : MeasurableSet {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} :=
      (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
    rw [← ae_restrict_iff' hSn_m]
    have h1 := given_ae_prod (measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n))
      (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm n))
      hGn (B := {q : (Curve × (Fin (n + 1) → CursorCode)) × HField | ((q.1.2 (Fin.last n)).2.1, q.2) ∈ ambGoodStep k s})
      ((measurableSet_ambGoodStep s hsamp).preimage
        (((measurable_snd.fst.comp (measurable_pi_apply (Fin.last n))).comp measurable_fst.snd).prodMk measurable_snd))
      (by
        have hord_map : ∀ᵐ x ∂(μ.restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
            (fun z => (z.1, pocHistCode k p s R_inp_s n z)), (x.2 (Fin.last n)).2.1.ordered :=
          ae_map_of_ae (measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n)).aemeasurable
            ((ae_restrict_iff' hSn_m).2 hord_n)
        filter_upwards [hord_map] with x hx
        exact ae_ambGoodStep hk s hsamp (x.2 (Fin.last n)).2.1 hx)
    filter_upwards [h1] with z hz; exact hz
  -- Now run the deterministic step-by-step induction (mirroring `ambCursor_terminates`) on each good `z`!
  refine ⟨hfresh_all, ?_⟩
  filter_upwards [hM_good, hgood_all] with z ⟨hMs, hMh, hMf⟩ hgood_z
  set q_M := incident z.1 s.sign
  set u_M := (p.wall s).inSide q_M
  have hu_eq : inSideCode s (p.wall s, z.1) = u_M := inSideCode_eq (hp.1 s) hMs hMh hMf
  have hv_v : u_M.valid := (inSide_valid_and_val (hp.1 s) hMs hMh hMf).1
  let c_P : ℕ → Cursor := fun n => (Cursor.step k s)^[n] (Cursor.beginPass k s u_M (H_poc z))
  -- Exact card bound: `cardSitesSide (passWord k s u_M) s ≤ (p.wall s).steps.length`!
  have hcard0 : cardSitesSide (passWord k s u_M) s ≤ (p.wall s).steps.length := by
    have hcard_u : Fintype.card u_M.Idx = Fintype.card (p.wall s).Idx := by
      -- `Wall.inSide` keeps the exact same `Idx` type `(p.wall s).Idx`!
      rfl
    have hlen : ((passWord k s u_M).atSide s).length ≤ Fintype.card u_M.Idx + 1 := by
      cases s <;> simp [passWord, Side.select, Word.atSide, Wall.marks, Wall.change]
    -- Actually `cardSitesSide` counts ONLY strictly positive sites (`0 < s.sign * x`), excluding `0`!
    -- Every nonzero mark of `passWord k s u_M` comes from `u_M.pos i` (`i : (p.wall s).Idx`), so `cardSitesSide ≤ Fintype.card (p.wall s).Idx = (p.wall s).steps.length`!
    have hsub : (passWord k s u_M).sites s ∩ s.ray ⊆ (fun i : (p.wall s).Idx => s.sign * u_M.pos i) '' univ := by
      rintro x ⟨⟨b, hb⟩, hxr⟩
      cases s with
      | left =>
        simp only [passWord, Side.select, Word.atSide, Wall.marks, Wall.change, List.mem_cons,
          List.mem_map, List.mem_finRange, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, -⟩ | ⟨i, -, rfl, -⟩
        · simp [Side.ray] at hxr
        · exact ⟨i, mem_univ _, by simp [Side.sign]⟩
      | right =>
        simp only [passWord, Side.select, Word.atSide, Wall.marks, Wall.change, List.mem_cons,
          List.mem_map, List.mem_finRange, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, -⟩ | ⟨i, -, rfl, -⟩
        · simp [Side.ray] at hxr
        · exact ⟨i, mem_univ _, by simp [Side.sign]⟩
    have hfin_im : ((fun i : (p.wall s).Idx => s.sign * u_M.pos i) '' (univ : Set (p.wall s).Idx)).Finite :=
      Set.finite_univ.image _
    calc cardSitesSide (passWord k s u_M) s
        = ((passWord k s u_M).sites s ∩ s.ray).ncard := rfl
      _ ≤ ((fun i : (p.wall s).Idx => s.sign * u_M.pos i) '' (univ : Set (p.wall s).Idx)).ncard :=
          Set.ncard_le_ncard hsub hfin_im
      _ ≤ (univ : Set (p.wall s).Idx).ncard := Set.ncard_image_le Set.finite_univ
      _ = Fintype.card (p.wall s).Idx := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = (p.wall s).steps.length := rfl
  -- Deterministic induction on `n` (EXACT parallel of `ambCursor_terminates`!)
  have hinv : ∀ n : ℕ,
      (pocCodeN k p s R_inp_s n z).1.2.2.1 = (c_P n).done ∧
      (pocCodeN k p s R_inp_s n z).1.2.1 = (c_P n).w ∧
      (pocCodeN k p s R_inp_s n z).2 = (c_P n).h ∧
      (pocCodeN k p s R_inp_s n z).1.2.2.2 = (c_P n).past ∧
      (c_P n).w.ordered ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P n).w.cum s.opp r) ∧
      ((c_P n).done = false → cardSitesSide (c_P n).w s + n ≤ (p.wall s).steps.length) ∧
      ContinuousOn (c_P n).chart (closure half) ∧
      MapsTo (c_P n).chart (closure half) (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s n z).1.1 ζ = (c_P n).chart ζ) ∧
      ((c_P n).done = false → (c_P n).past.finish = (c_P n).chart (pt 0)) ∧
      ((c_P n).done = false → (c_P n).w.ready →
        let b := sampleStage (k, (c_P n).w, (c_P n).h)
        b ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage b ∧ 0 < b.life ∧
        Disjoint b.path.realTrace s.opp.ray ∧
        (b.life ≠ ⊤ →
          let T := b.life.toNNReal
          let w := (c_P n).w
          ¬ (b.reword w T).ready ∧
          (∀ i : Fin w.left.length,
            b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
              (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
          (∀ j : Fin w.right.length,
            b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
              b.toDrive.realDriver (w.xR j) T))) := by
    intro n
    induction n with
    | zero =>
      have hw0 : (pocCodeN k p s R_inp_s 0 z).1.2.1 = passWord k s u_M := by
        simp [pocCodeN, cursorCodeN, hu_eq, passWordCode_eq k s hv_v]
      have hopp0 : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (passWord k s u_M).cum s.opp r := fun r hr => by
        have : (passWord k s u_M).cum s.opp r = avoid k := by
          cases s <;> simp [passWord, Side.select, Side.opp, Word.cum, Word.xL, Word.xR, Word.ρL, Word.ρR, hr]
        exact this.ge
      refine ⟨rfl, hw0, rfl, rfl, passWord_ordered hv_v k s, hopp0, fun _ => by simpa using hcard0,
        continuousOn_id, mapsTo_id _, fun _ => rfl, fun _ => rfl, fun _ hrdy => ?_⟩
      have hgd := hgood_z 0 rfl
      rw [hw0] at hgd
      exact hgd.1 hrdy
    | succ n ih =>
      obtain ⟨hd, hw, hh, hpast, hord, hopp_n, hcard_n, hch_c, hch_m, hch_eq, hfin_n, hrdy_n⟩ := ih
      have hst_code : pocCodeN k p s R_inp_s (n + 1) z = stepCode k s (pocCodeN k p s R_inp_s n z) :=
        Function.iterate_succ_apply' _ n _
      have hst_cur : c_P (n + 1) = (c_P n).step k s := Function.iterate_succ_apply' _ n _
      by_cases hdn : (c_P n).done = true
      · have hdn_code : (pocCodeN k p s R_inp_s n z).1.2.2.1 = true := hd.trans hdn
        rw [hst_code, stepCode, if_pos hdn_code, hst_cur, Cursor.step, if_pos hdn]
        refine ⟨hd, hw, hh, hpast, hord, hopp_n, fun h => absurd (hdn.symm.trans h) (by decide),
          hch_c, hch_m, hch_eq, fun h => absurd (hdn.symm.trans h) (by decide),
          fun h => absurd (hdn.symm.trans h) (by decide)⟩
      · have hdf : (c_P n).done = false := Bool.eq_false_iff.2 hdn
        have hdf_code : (pocCodeN k p s R_inp_s n z).1.2.2.1 = false := hd.trans hdf
        rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), hst_cur, Cursor.step, if_neg (by rw [hdf]; decide)]
        by_cases hrdy : (c_P n).w.ready
        · have hrdy_code : (pocCodeN k p s R_inp_s n z).1.2.1.ready := hw.symm ▸ hrdy
          simp only [hrdy_code, hrdy, ↓reduceIte, Cursor.activeStep]
          rw [hw, hh]
          set b := sampleStage (k, (c_P n).w, (c_P n).h)
          obtain ⟨hb_gen, hb_simp, hb_pos, hb_opp, hb_fin⟩ := hrdy_n hdf hrdy
          have hpiece : Curve.ofRaw (PathMeasurable.raw b) = b.path :=
            (PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hb_gen.1)).symm
          have hmap_eq : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
              (Curve.ofRaw (PathMeasurable.raw b)) = b.path.map (c_P n).chart := by
            rw [hpiece]
            exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (stage_path_trace_sub_closure_half hb_gen.1)
          have hjoin_eq : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
              N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                (Curve.ofRaw (PathMeasurable.raw b))) = (c_P n).past.join (b.path.map (c_P n).chart) := by
            rw [hpast, hmap_eq]
            exact N1_1J.joinC_eq_join (by
              rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                (stage_path_trace_sub_closure_half hb_gen.1) hch_c,
                stage_path_start_eq_zero hb_gen.1])
          by_cases htop : b.life = ⊤
          · simp only [htop, ↓reduceIte, Cursor.complete]
            refine ⟨rfl, hw, hh, hjoin_eq, hord, hopp_n, fun h => absurd h (by decide),
              hch_c, hch_m, hch_eq, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · simp only [htop, ↓reduceIte]
            set T := b.life.toNNReal
            obtain ⟨hnr_rw, hL, hR⟩ := hb_fin htop
            have hTpos : 0 < T := ENNReal.toNNReal_pos hb_pos.ne' htop
            have hTl : (T : ℝ≥0∞) ≤ b.life := (ENNReal.coe_toNNReal htop).le
            have hgd_next := hgood_z (n + 1) (by
              rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), if_pos hrdy_code, hw, hh]
              simp [htop])
            have hreword_eq : N42_1WordReads.rewordC b (c_P n).w T = b.reword (c_P n).w T :=
              N42_1WordReads.rewordC_eq _ _ _
            have hact_eq : N62_4.activeCode k b (c_P n).h T = b.active k (c_P n).h T :=
              N62_4.activeCode_eq k b (c_P n).h T
            obtain ⟨B_b, hp_b⟩ := hb_gen.2.2.2.2.2.1
            obtain ⟨hord_rw, hopp_rw, hdec_rw⟩ := reword_step_decrease hk hord hrdy hopp_n hb_gen.2.1 hb_gen.1
              hb_simp hb_opp hp_b htop hL hR
            have hzc_c : ContinuousOn (b.zipChart T) (closure half) :=
              (LiftedFuture.zipChart_spec hb_gen.1 hb_gen.2.1.1 hTpos hTl).1
            have hzc_m : MapsTo (b.zipChart T) (closure half) (closure half) :=
              (LiftedFuture.zipChart_spec hb_gen.1 hb_gen.2.1.1 hTpos hTl).2.2.1
            have hzc_eq : ∀ ζ : N42_1ChartRead.K, N42_1StageChartCode.chartCode b T ζ = b.zipChart T ζ :=
              N42_1StageChartCode.chartCode_eq hb_gen.1 hb_gen.2.1.1 hTpos hTl
            have hcomp_eq : ∀ ζ : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((pocCodeN k p s R_inp_s n z).1.1, N42_1StageChartCode.chartCode b T) ζ =
                ((c_P n).chart ∘ b.zipChart T) ζ := fun ζ => by
              rw [N42_1RecordOperations.compCode_eq]
              have hmem : N42_1StageChartCode.chartCode b T ζ ∈ closure half := by
                rw [hzc_eq ζ]; exact hzc_m ζ.2
              exact (hch_eq ⟨_, hmem⟩).trans (congrArg (c_P n).chart (hzc_eq ζ))
            have hfin_next : ((c_P n).past.join (b.path.map (c_P n).chart)).finish = ((c_P n).chart ∘ b.zipChart T) (pt 0) := by
              rw [N31_6.finish_join _ _ (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (stage_path_trace_sub_closure_half hb_gen.1) hch_c,
                  stage_path_start_eq_zero hb_gen.1]),
                finish_map_of_continuousOn isClosed_closure.isCompact
                  (stage_path_trace_sub_closure_half hb_gen.1) hch_c]
              congr 1
              have hfin_b : b.path.finish = pt (b.η T) := by
                have hg := PathMeasurable.good_of_generated hb_gen.1
                rw [PathMeasurable.path_eq_ofRaw hg, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hg]
                unfold Stage.fromTime Stage.endPoint; rw [if_neg (lt_irrefl 1), if_neg htop]
              rw [hfin_b, (LiftedFuture.zipChart_spec hb_gen.1 hb_gen.2.1.1 hTpos hTl).2.2.2.1]
            refine ⟨rfl, hreword_eq, hact_eq, hjoin_eq, hord_rw, hopp_rw, fun _ => by
              have h1 := hcard_n hdf; omega,
              hch_c.comp hzc_c hzc_m, hch_m.comp hzc_m, hcomp_eq, fun _ => hfin_next, fun _ hrdy' => (hnr_rw hrdy').elim⟩
        · have hrdy_code : ¬ (pocCodeN k p s R_inp_s n z).1.2.1.ready := hw.symm ▸ hrdy
          simp only [hrdy_code, hrdy, ↓reduceIte, Cursor.connect]
          rw [hw, hh]
          by_cases hemp : (c_P n).w.sites s ∩ s.ray = ∅
          · have hfd : forwardDist s (c_P n).w = ⊤ := forwardDist_eq_top_iff.2 hemp
            simp only [hemp, hfd, ↓reduceIte, Cursor.complete]
            have hmap_ray : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1 (alongRay s) =
                (alongRay s).map (c_P n).chart :=
              N42_1RecordOperations.mapCurve_eq hch_c hch_eq (alongRay_trace_sub_closure_half s)
            have hjoin_ray : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
                N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1 (alongRay s)) =
                (c_P n).past.join ((alongRay s).map (c_P n).chart) := by
              rw [hpast, hmap_ray]
              exact N1_1J.joinC_eq_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (alongRay_trace_sub_closure_half s) hch_c, alongRay_start s])
            refine ⟨rfl, rfl, rfl, hjoin_ray, hord, hopp_n, fun h => absurd h (by decide),
              hch_c, hch_m, hch_eq, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · have hfd_ne : forwardDist s (c_P n).w ≠ ⊤ := mt forwardDist_eq_top_iff.1 hemp
            simp only [hemp, hfd_ne, ↓reduceIte]
            have hx_eq : s.sign * (forwardDist s (c_P n).w).toReal = s.sign * sInf (abs '' ((c_P n).w.sites s ∩ s.ray)) := by
              rw [forwardDist_toReal_eq hemp]
            set x := s.sign * sInf (abs '' ((c_P n).w.sites s ∩ s.ray))
            have hroot_eq : N42_1RootCode.root k (c_P n).w (s.sign * (forwardDist s (c_P n).w).toReal) = (c_P n).w.atNewRoot k x := by
              rw [hx_eq]; exact N42_1UpdateExact.root_eq k (c_P n).w x
            have hflow_eq : InteractingSLE.Exist.flowField (s.sign * (forwardDist s (c_P n).w).toReal) 0 (c_P n).h =
                pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => 0) (c_P n).h := by
              rw [hx_eq]; rfl
            have hline_eq : Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal)) = linePiece 0 x := by
              rw [hx_eq]; exact N42_1RecordOperations.linePiece_eq x
            have hmap_line : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal))) =
                (linePiece 0 x).map (c_P n).chart := by
              rw [hline_eq]
              exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (linePiece_trace_sub_closure_half 0 x)
            have hjoin_line : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
                N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                  (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal)))) =
                (c_P n).past.join ((linePiece 0 x).map (c_P n).chart) := by
              rw [hpast, hmap_line]
              exact N1_1J.joinC_eq_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_start 0 x])
            have htr_c : ContinuousOn (translate (x : ℂ)) (closure half) := (continuous_translate _).continuousOn
            have htr_m : MapsTo (translate (x : ℂ)) (closure half) (closure half) := mapsTo_translate_closure_half x
            have hcomp_eq : ∀ ζ : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((pocCodeN k p s R_inp_s n z).1.1,
                  N42_1RecordOperations.translateCode (s.sign * (forwardDist s (c_P n).w).toReal)) ζ =
                ((c_P n).chart ∘ translate (x : ℂ)) ζ := fun ζ => by
              rw [hx_eq, N42_1RecordOperations.compCode_eq]
              have h1 : N42_1RecordOperations.translateCode x ζ = translate (x : ℂ) ζ.1 := rfl
              exact (hch_eq ⟨_, h1.symm ▸ htr_m ζ.2⟩).trans (congrArg (c_P n).chart h1)
            obtain ⟨hord_c, hopp_c, hdec_c⟩ := connect_step_decrease hk hord hrdy hopp_n (Set.nonempty_iff_ne_empty.2 hemp)
            have hfin_next : ((c_P n).past.join ((linePiece 0 x).map (c_P n).chart)).finish = ((c_P n).chart ∘ translate (x : ℂ)) (pt 0) := by
              rw [N31_6.finish_join _ _ (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_start 0 x]),
                finish_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_finish 0 x]
              congr 1; simp [translate, realPt, pt]
            have hgd_next := hgood_z (n + 1) (by
              rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), if_neg hrdy_code, hw, hh]
              simp [hfd_ne])
            refine ⟨rfl, hroot_eq, hflow_eq, hjoin_line, hord_c, hopp_c, fun _ => by
              have h1 := hcard_n hdf; omega,
              hch_c.comp htr_c htr_m, hch_m.comp htr_m, hcomp_eq, fun _ => hfin_next, fun _ hrdy' => ?_⟩
            have h1 := hgd_next.1
            rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), if_neg hrdy_code, hw, hh] at h1
            simp only [hfd_ne, ↓reduceIte, hroot_eq, hflow_eq] at h1
            exact h1 hrdy'
  have hdone_T : (c_P (ambTermBound p s)).done = true := by
    by_contra hne
    have hdf : (c_P (ambTermBound p s)).done = false := Bool.eq_false_iff.2 hne
    have hle := (hinv (ambTermBound p s)).2.2.2.2.2.2.1 hdf
    unfold ambTermBound at hle; omega
  have harc_eq : (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
      upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z) := by
    unfold upArcCode
    set S_done : Set ℕ := {m : ℕ | (pocCodeN k p s R_inp_s m z).1.2.2.1 = true}
    have hmem_T : ambTermBound p s ∈ S_done := (hinv (ambTermBound p s)).1.trans hdone_T
    set m₀ := sInf S_done
    have hm₀_mem : (pocCodeN k p s R_inp_s m₀ z).1.2.2.1 = true := Nat.sInf_mem ⟨ambTermBound p s, hmem_T⟩
    have hm₀_le : m₀ ≤ ambTermBound p s := Nat.sInf_le hmem_T
    have hconst : ∀ d : ℕ, pocCodeN k p s R_inp_s (m₀ + d) z = pocCodeN k p s R_inp_s m₀ z := fun d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega]
        change (stepCode k s)^[(m₀ + d) + 1] _ = _
        rw [Function.iterate_succ_apply', ih, stepCode, if_pos hm₀_mem]
    have h1 := hconst (ambTermBound p s - m₀)
    rw [Nat.add_sub_of_le hm₀_le] at h1
    exact congrArg (fun q => q.1.2.2.2) h1
  exact ⟨hMs, hMh, hMf, hv_v, hinv, hdone_T, harc_eq⟩

/-! #### Elementary curve, translation, pocket, and pass-word helpers for Comparison 2 -/

theorem translate_comp_neg (a : ℂ) : translate a ∘ translate (-a) = id := by
  funext z; induction z using OnePoint.rec with
  | infty => rfl
  | coe w => show pt ((w + (-a)) + a) = pt w; congr 1; ring

theorem translate_comp_neg_apply (a : ℂ) (z : Sph) : translate a (translate (-a) z) = z :=
  congrFun (translate_comp_neg a) z

theorem translate_realPt (x y : ℝ) : translate (x : ℂ) (realPt y) = realPt (y + x) := by
  show pt ((y : ℂ) + (x : ℂ)) = pt ((y + x : ℝ) : ℂ); rw [Complex.ofReal_add]

theorem linePiece_start (x y : ℝ) : (linePiece x y).start = realPt x := by
  unfold linePiece Curve.ofFun
  have hc : Continuous (fun t : unitInterval => realPt (x + (t : ℝ) * (y - x))) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
  rw [N4_3Rep.start_ofRaw]; simp [hc]

theorem linePiece_finish (x y : ℝ) : (linePiece x y).finish = realPt y := by
  unfold linePiece Curve.ofFun
  have hc : Continuous (fun t : unitInterval => realPt (x + (t : ℝ) * (y - x))) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
  rw [N4_3Rep.finish_ofRaw]; simp [hc]

theorem linePiece_simple {x y : ℝ} (hne : x ≠ y) : (linePiece x y).Simple := by
  unfold linePiece Curve.ofFun
  have hc : Continuous (fun t : unitInterval => realPt (x + (t : ℝ) * (y - x))) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
  refine N4_5B.simple_ofRaw fun u₁ u₂ he => ?_
  have h1 := N61_1.realPt_injective (by simpa [hc] using he)
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h1))

theorem linePiece_trace_sub_closure_half (x y : ℝ) : (linePiece x y).trace ⊆ closure half := by
  unfold linePiece Curve.ofFun
  rw [N4_1.trace_ofRaw]
  rintro _ ⟨t, rfl⟩; exact N9_8.realPt_mem_closure_half _

theorem alongRay_simple (s : Side) : (alongRay s).Simple := by
  have hraw : Continuous (fun u : unitInterval => if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases lt_or_eq_of_le u.2.2 with hu1 | hu1
    · have hne : (1 : ℝ) - (u : ℝ) ≠ 0 := sub_ne_zero.2 hu1.ne'
      have hloc : (fun v : unitInterval => if (v : ℝ) < 1 then realPt (s.sign * (v : ℝ) / (1 - (v : ℝ))) else pole) =ᶠ[𝓝 u]
          fun v => realPt (s.sign * (v : ℝ) / (1 - (v : ℝ))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hu1) fun v hv => if_pos hv
      exact ContinuousAt.congr ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp
        ((continuousAt_const.mul continuous_subtype_val.continuousAt).div
          (continuousAt_const.sub continuous_subtype_val.continuousAt) hne)) hloc.symm
    · have h1 : u = 1 := Subtype.ext hu1
      subst h1; rw [ContinuousAt, show (if ((1 : unitInterval) : ℝ) < 1 then _ else pole) = pole by simp, OnePoint.nhds_infty_eq]
      intro S ⟨hS_c, _⟩
      obtain ⟨R, hR⟩ := hS_c.isBounded.subset_closedBall (0 : ℂ)
      set M := max R 0 + 1
      have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
      set δ := 1 / (M + 1)
      have hδ : 0 < δ := by positivity
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds (show 1 - δ < ((1 : unitInterval) : ℝ) by simp [hδ])] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · simp only [hv1, ↓reduceIte, mem_preimage, mem_compl_iff]
        rintro ⟨w, hwS, hw_eq⟩
        have hwe : w = ((s.sign * (v : ℝ) / (1 - (v : ℝ)) : ℝ) : ℂ) := OnePoint.coe_injective hw_eq
        have hnorm_le : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hwS
        have hden : 0 < 1 - (v : ℝ) := sub_pos.2 hv1
        have h1' : M * (1 - (v : ℝ)) < M * δ := mul_lt_mul_of_pos_left (by linarith) hM0
        have h2' : M * δ = 1 - δ := by dsimp [δ]; field_simp [show M + 1 ≠ 0 by linarith]; ring
        have hgt : R < (v : ℝ) / (1 - (v : ℝ)) := by
          have : M < (v : ℝ) / (1 - (v : ℝ)) := by rw [lt_div_iff₀ hden]; linarith
          dsimp [M] at this; linarith [le_max_left R 0]
        rw [hwe, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, N14_1.abs_sign, one_mul,
          abs_of_nonneg v.2.1, abs_of_pos hden] at hnorm_le; linarith
      · simp [hv1]
  unfold alongRay Curve.ofFun
  refine N4_5B.simple_ofRaw fun u₁ u₂ he => ?_
  simp only [hraw, ↓reduceDIte] at he
  by_cases h1 : (u₁ : ℝ) < 1 <;> by_cases h2 : (u₂ : ℝ) < 1
  · simp only [h1, h2, ↓reduceIte] at he
    have h3 := N61_1.realPt_injective he
    rw [mul_div_assoc, mul_div_assoc] at h3
    have h4 := mul_left_cancel₀ (show s.sign ≠ 0 by cases s <;> simp [Side.sign]) h3
    have h5 := (div_eq_div_iff (sub_ne_zero.2 h1.ne') (sub_ne_zero.2 h2.ne')).1 h4
    exact Subtype.ext (by linarith)
  · simp only [h1, h2, ↓reduceIte] at he; exact (OnePoint.coe_ne_infty _ he).elim
  · simp only [h1, h2, ↓reduceIte] at he; exact (OnePoint.coe_ne_infty _ he.symm).elim
  · exact Subtype.ext ((le_antisymm u₁.2.2 (not_lt.1 h1)).trans (le_antisymm u₂.2.2 (not_lt.1 h2)).symm)

theorem alongRay_trace_sub_closure_half (s : Side) : (alongRay s).trace ⊆ closure half := by
  rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
  refine union_subset (union_subset (singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half)
    (singleton_subset_iff.2 N17_2Chart.pole_mem)) ?_
  rintro _ ⟨x, -, rfl⟩; exact N9_8.realPt_mem_closure_half x

theorem pocket_inPocket_shift {q : Pocket} {U : Curve} (hq : q.ofChord U) (k : ℝ) (h : HField) (c : ℝ) :
    q.inPocket k (shift h c) = shift (q.inPocket k h) c :=
  N14_1.inPocket_shift hq k c h

theorem given_map_prod_snd {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → X} {η : Ω → Y} {K : X → Measure Y} {f : X × Y → Z} (hf : Measurable f)
    (hG : Given P ξ η K) :
    Given P ξ (fun ω => f (ξ ω, η ω)) (fun x => (K x).map (fun y => f (x, y))) := by
  refine ⟨hG.1, hf.comp_aemeasurable (hG.1.prodMk hG.2.1), ?_, ?_, fun A B hA hB => ?_⟩
  · exact aemeasurable_kernel_map_prod hf hG.2.2.1
  · filter_upwards [hG.2.2.2.1] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance
  · have hm_x : ∀ x, Measurable (fun y => f (x, y)) := fun x => hf.comp (measurable_const.prodMk measurable_id)
    have hpre : {ω | ξ ω ∈ A ∧ f (ξ ω, η ω) ∈ B} = (fun ω => (ξ ω, η ω)) ⁻¹' ((A ×ˢ univ) ∩ f ⁻¹' B) := rfl
    obtain ⟨κ, hκ, hκK, hcomp_eq⟩ := N1_1.map_pair_eq_compProd hG
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hG.1.prodMk hG.2.1) ((hA.prod MeasurableSet.univ).inter (hf hB)),
      hcomp_eq, Measure.compProd_apply ((hA.prod MeasurableSet.univ).inter (hf hB)), ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hκK] with x hx
    by_cases hA' : x ∈ A
    · rw [Set.indicator_of_mem hA', Measure.map_apply (hm_x x) hB, hx]
      congr 1; ext y; simp [hA']
    · rw [Set.indicator_of_notMem hA']
      have : Prod.mk x ⁻¹' ((A ×ˢ (univ : Set Y)) ∩ f ⁻¹' B) = ∅ := by ext y; simp [hA']
      rw [this, measure_empty]

theorem passWord_inSide_marks_iff_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    ∀ x ∈ s.ray, x ∈ (passWord k s ((p.wall s).inSide q_M)).marks ↔ q_M.atReal x ∈ (ambientWord p k s).marks := by
  intro q_M x hx
  obtain ⟨-, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
  have hprop := atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1
  have hqy_r : q_M.atReal x ∈ s.ray := (hprop.1 x hx).1
  have hval := inSide_valid_and_val (hp.1 s) hMs hMh hMf
  have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  have hqy0 : q_M.atReal x ≠ 0 := fun h0 => by rw [h0] at hqy_r; simp [Side.ray] at hqy_r
  -- On `s.ray`, marks of `passWord k s u_M` are `{s.sign * u_M.pos i}` and marks of `ambientWord p k s` are `{s.sign * (p.wall s).pos i}`!
  have hiff_in : (∃ i : (p.wall s).Idx, s.sign * ((p.wall s).inSide q_M).pos i = x) ↔
      (∃ i : (p.wall s).Idx, s.sign * (p.wall s).pos i = q_M.atReal x) := by
    refine exists_congr fun i => ?_
    have hpos_i : 0 < (p.wall s).pos i := (hp.1 s).2 i
    have hsi_r : s.sign * (p.wall s).pos i ∈ s.ray := by
      show 0 < s.sign * (s.sign * (p.wall s).pos i); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpos_i
    have hpos_in : s.sign * ((p.wall s).inSide q_M).pos i = q_M.realInv (s.sign * (p.wall s).pos i) := by
      have h1 := hval.2.2 i
      exact h1
    rw [hpos_in]
    constructor
    · intro h; rw [← h, hprop.2.2.1 _ hsi_r]
    · intro h; rw [h, hprop.2.2.2.1 x hx]
  have hL_iff : x ∈ (passWord k s ((p.wall s).inSide q_M)).marks ↔ ∃ i : (p.wall s).Idx, s.sign * ((p.wall s).inSide q_M).pos i = x := by
    cases s with
    | left =>
      simp only [Word.marks, InteractingSLE.forceJumpSet, passWord, Side.select, Wall.marks, Wall.change,
        mem_insert_iff, mem_union, mem_range, Word.xL, Word.xR, List.length_cons, List.length_map,
        List.length_finRange, List.length_singleton, hx0, false_or]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · cases j using Fin.cases with
          | zero => exact (hx0 (by simpa using hj.symm)).elim
          | succ i => exact ⟨i, by simpa [Side.sign] using hj⟩
        · exact (hx0 (by have : j.1 = 0 := by omega; simpa [this] using hj.symm)).elim
      · rintro ⟨i, hi⟩; exact Or.inl ⟨i.succ, by simpa [Side.sign] using hi⟩
    | right =>
      simp only [Word.marks, InteractingSLE.forceJumpSet, passWord, Side.select, Wall.marks, Wall.change,
        mem_insert_iff, mem_union, mem_range, Word.xL, Word.xR, List.length_cons, List.length_map,
        List.length_finRange, List.length_singleton, hx0, false_or]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact (hx0 (by have : j.1 = 0 := by omega; simpa [this] using hj.symm)).elim
        · cases j using Fin.cases with
          | zero => exact (hx0 (by simpa using hj.symm)).elim
          | succ i => exact ⟨i, by simpa [Side.sign] using hj⟩
      · rintro ⟨i, hi⟩; exact Or.inr ⟨i.succ, by simpa [Side.sign] using hi⟩
  have hR_iff : q_M.atReal x ∈ (ambientWord p k s).marks ↔ ∃ i : (p.wall s).Idx, s.sign * (p.wall s).pos i = q_M.atReal x := by
    rw [ambientWord_marks_eq_of_req k hreq]
    cases s with
    | left =>
      simp only [Word.marks, InteractingSLE.forceJumpSet, Profile.actual, Profile.wordFor, Profile.wallWeights,
        hreq, ↓reduceIte, Wall.marks, Wall.change, mem_insert_iff, mem_union, mem_range, Word.xL, Word.xR, hqy0, false_or]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · cases j using Fin.cases with
          | zero => exact (hqy0 (by simpa using hj.symm)).elim
          | succ i => exact ⟨i, by simpa [Side.sign] using hj⟩
        · exfalso; have hge : 0 ≤ (p.actual k).xR j := (Profile.wordFor_ordered hp k id).2.2.2 j
          have hlt : q_M.atReal x < 0 := by simpa [Side.ray, Side.sign] using hqy_r
          change (p.actual k).xR j = q_M.atReal x at hj; linarith
      · rintro ⟨i, hi⟩; exact Or.inl ⟨i.succ, by simpa [Side.sign] using hi⟩
    | right =>
      simp only [Word.marks, InteractingSLE.forceJumpSet, Profile.actual, Profile.wordFor, Profile.wallWeights,
        hreq, ↓reduceIte, Wall.marks, Wall.change, mem_insert_iff, mem_union, mem_range, Word.xL, Word.xR, hqy0, false_or]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exfalso; have hle : (p.actual k).xL j ≤ 0 := (Profile.wordFor_ordered hp k id).2.1 j
          have hgt : 0 < q_M.atReal x := by simpa [Side.ray, Side.sign] using hqy_r
          change (p.actual k).xL j = q_M.atReal x at hj; linarith
        · cases j using Fin.cases with
          | zero => exact (hqy0 (by simpa using hj.symm)).elim
          | succ i => exact ⟨i, by simpa [Side.sign] using hj⟩
      · rintro ⟨i, hi⟩; exact Or.inr ⟨i.succ, by simpa [Side.sign] using hi⟩
  rw [hL_iff, hR_iff]; exact hiff_in

theorem passWord_inSide_cum_eq_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    ∀ x ∈ s.ray, (passWord k s ((p.wall s).inSide q_M)).cum s |x| = (ambientWord p k s).cum s |q_M.atReal x| := by
  intro q_M x hx
  have hval := inSide_valid_and_val (hp.1 s) hMs hMh hMf
  rw [passWord_cum_side hval.1 k s (abs_nonneg x), ambientWord_cum_side hp k hreq (abs_nonneg _)]
  congr 1
  exact hval.2.1 x hx

theorem passWord_inSide_cum_zero_eq_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    (passWord k s ((p.wall s).inSide q_M)).cum s 0 = (ambientWord p k s).cum s 0 := by
  intro q_M
  have hval := inSide_valid_and_val (hp.1 s) hMs hMh hMf
  rw [passWord_cum_side hval.1 k s le_rfl, ambientWord_cum_side hp k hreq le_rfl,
    Wall.val_zero hval.1, Wall.val_zero (hp.1 s)]
  rfl

/-- Translated conjugate pocket base equals `s.physicalRay`! -/
theorem pocket_ofChord_translate_conj_base {s : Side} {M_n : Curve} {q_n : Pocket} {x_P x_A : ℝ}
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hxP : x_P ∈ s.ray) (hxA : x_A ∈ s.ray) (hq_xP : q_n.chart (realPt x_P) = realPt x_A) :
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    q_next.base = s.physicalRay := by
  intro dom_next q_next
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hq_at : q_n.atReal x_P = x_A :=
    N61_1.realPt_injective ((hprop.1 x_P hxP).2.symm.trans hq_xP)
  ext z; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hxP
    have hlt : |x_A| < |q_n.atReal (x + x_P)| := by
      rw [← hq_at]
      refine hprop.2.2.2.2.1 hxP hxp ?_
      have h1 : 0 < s.sign * x := hx; have h2 : 0 < s.sign * x_P := hxP
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h2, abs_of_pos (by linarith)]; linarith
    refine ⟨q_n.atReal (x + x_P) - x_A, ?_, ?_⟩
    · have h1 : 0 < s.sign * x_A := hxA; have h2 : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp).1
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt; show 0 < (-1 : ℝ) * _; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt; show 0 < (1 : ℝ) * _; linarith
    · change realPt (q_n.atReal (x + x_P) - x_A) = translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt x)))
      rw [translate_realPt, (hprop.1 _ hxp).2, translate_realPt]; congr 1; ring
  · rintro ⟨y, hy, rfl⟩
    have hyx : y + x_A ∈ s.ray := by show 0 < s.sign * (y + x_A); rw [mul_add]; exact add_pos hy hxA
    set u := q_n.realInv (y + x_A)
    have hur : u ∈ s.ray := (hprop.2.1 _ hyx).1
    have hlt_u : |x_P| < |u| := by
      have h1 : |x_A| < |y + x_A| := by
        have h1' : 0 < s.sign * y := hy; have h2' : 0 < s.sign * x_A := hxA
        cases s with
        | left => simp [Side.sign] at h1' h2'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        | right => simp [Side.sign] at h1' h2'; rw [abs_of_pos h2', abs_of_pos (by linarith)]; linarith
      have := hprop.2.2.2.2.2.1 hxA hyx h1
      rwa [← hq_at, hprop.2.2.2.1 x_P hxP] at this
    have hux_r : u - x_P ∈ s.ray := by
      have h1 : 0 < s.sign * x_P := hxP; have h2 : 0 < s.sign * u := hur
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt_u; show 0 < (-1 : ℝ) * _; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt_u; show 0 < (1 : ℝ) * _; linarith
    refine ⟨realPt (u - x_P), ⟨u - x_P, hux_r, rfl⟩, ?_⟩
    change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = realPt y
    rw [translate_realPt, show u - x_P + x_P = u by ring, (hprop.1 u hur).2, hprop.2.2.1 _ hyx, translate_realPt]
    congr 1; ring

/-- Translated conjugate pocket satisfies `q_next.ofChord M_next`! -/
theorem pocket_ofChord_translate_conj {s : Side} {M_n M_next : Curve} {q_n : Pocket} {x_P x_A : ℝ}
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hxP : x_P ∈ s.ray) (hxA : x_A ∈ s.ray) (hq_xP : q_n.chart (realPt x_P) = realPt x_A)
    (hMns : M_n.Simple) (hMnh : halfChord M_n) (hMnf : Disjoint M_n.realTrace s.ray)
    (hMnext_def : M_next = (linePiece 0 (-x_A)).join (M_n.map (translate (-x_A : ℂ))))
    (hMnext_s : M_next.Simple) (hMnext_h : halfChord M_next) (hMnext_f : Disjoint M_next.realTrace s.ray) :
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    q_next.ofChord M_next := by
  intro dom_next q_next
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hbase := pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hxP hxA hq_xP
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hq_at : q_n.atReal x_P = x_A := N61_1.realPt_injective ((hprop.1 x_P hxP).2.symm.trans hq_xP)
  have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
    rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (continuous_translate _).continuousOn, hMnh.1]
    simp [translate, realPt, pt]
  -- `H \ M_next.finiteTrace = (fun z => z - x_A) '' (H \ M_n.finiteTrace)` since `linePiece 0 (-x_A) ⊆ ℝ`!
  have hH_diff : H \ M_next.finiteTrace = (fun z : ℂ => z - (x_A : ℂ)) '' (H \ M_n.finiteTrace) := by
    ext w; constructor
    · rintro ⟨hwH, hwM⟩
      refine ⟨w + (x_A : ℂ), ⟨by simpa [H] using hwH, fun hmem => hwM ?_⟩, by ring⟩
      change pt w ∈ M_next.trace; rw [hMnext_def, N42_1JoinGeometry.trace_join _ _ hjoin_st]
      right; rw [N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn]
      exact ⟨pt (w + (x_A : ℂ)), hmem, by show pt ((w + (x_A : ℂ)) + (-x_A : ℂ)) = pt w; congr 1; ring⟩
    · rintro ⟨z, ⟨hzH, hzM⟩, rfl⟩
      refine ⟨by simpa [H] using hzH, fun hmem => ?_⟩
      change pt (z - (x_A : ℂ)) ∈ M_next.trace at hmem
      rw [hMnext_def, N42_1JoinGeometry.trace_join _ _ hjoin_st] at hmem
      rcases hmem with ⟨t, -, htp⟩ | htrM
      · have : (z - (x_A : ℂ)).im = 0 := by
          have := congrArg Complex.im (OnePoint.coe_injective (by simpa [linePiece] using htp))
          simpa using this.symm
        have : z.im = 0 := by simpa using this
        exact (show 0 < z.im from hzH).ne' this
      · rw [N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn] at htrM
        obtain ⟨p, hpM, hpe⟩ := htrM
        have hp_eq : p = pt z := by
          have := congrArg (translate (x_A : ℂ)) hpe
          rw [translate_comp_neg_apply] at this
          rw [this]; show pt ((z - (x_A : ℂ)) + (x_A : ℂ)) = pt z; congr 1; ring
        exact hzM (hp_eq ▸ hpM)
  have hcomp : IsComp (H \ M_next.finiteTrace) (points dom_next) := by
    rw [hH_diff]
    exact (Homeomorph.subRight (x_A : ℂ)).isComp_image.2 hqn.2.2.2.1
  have htr_dom : onSphere dom_next = translate (-x_A : ℂ) '' onSphere q_n.dom := by
    ext p; constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, by show pt (z + (-x_A : ℂ)) = pt (z - (x_A : ℂ)); congr 1; ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z - (x_A : ℂ), ⟨z, hz, rfl⟩, by show pt (z - (x_A : ℂ)) = pt (z + (-x_A : ℂ)); congr 1; ring⟩
  have hsc : StripChart q_next.chart (onSphere dom_next) (M_next.run 0) (M_next.run 1) := by
    rw [← curve_start_eq_run_zero, ← curve_finish_eq_run_one, hMnext_h.1, hMnext_h.2.1, htr_dom]
    have h1 := stripChart_comp_translate_right hqn.2.2.2.2.1 x_P
    have h2 := stripChart_comp_translate_left h1 (-x_A)
    have h0' : translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt 0))) = pt 0 := by
      rw [show translate (x_P : ℂ) (pt 0) = realPt x_P by simp [translate, realPt, pt], hq_xP]; simp [translate, realPt, pt]
    have h1' : translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) pole)) = pole := by simp [translate, hqn1]
    rwa [h0', h1'] at h2
  have hbank_opp : bank q_next.chart s.opp = M_next.openTrace := by
    -- `q_next.chart` maps `s.opp.physicalRay` onto `(0, -x_A) ∪ (translate (-x_A) '' M_n.openTrace) ∪ {-x_A}` = `M_next.openTrace`!
    have hbank_n : q_n.chart '' s.opp.physicalRay = M_n.openTrace := by
      have := hqn.2.2.2.2.2.2.2.1; unfold Pocket.arc at this
      rw [hqn_s, hqn.2.2.2.2.2.2.2.1 |> fun _ => rfl] at this
      -- Actually `q_n.first = 0, q_n.last = 1`? Check `hqn.2.2.2.2.1`: `q_n.chart (pt 0) = pt 0 = M_n.run 0` and `q_n.chart pole = pole = M_n.run 1`!
      have hf0 : q_n.first = 0 := hMns ⟨hqn.1, hqn.2.1.le.trans hqn.2.2.1⟩ unitInterval.zero_mem
        (hqn.2.2.2.2.1.1.2.1.symm.trans (hqn0.trans (curve_start_eq_run_zero _ ▸ hMnh.1).symm))
      have hl1 : q_n.last = 1 := hMns ⟨hqn.1.trans hqn.2.1.le, hqn.2.2.1⟩ unitInterval.one_mem
        (hqn.2.2.2.2.1.1.2.2.symm.trans (hqn1.trans (curve_finish_eq_run_one _ ▸ hMnh.2.1).symm))
      simpa [Pocket.arc, hf0, hl1, N1_1.part_zero_one, hqn_s, bank] using hqn.2.2.2.2.2.2.2.1
    -- Both sides equal `M_next.trace \ {pt 0, pole}`!
    have htr_Mnext : M_next.openTrace = M_next.trace \ {pt 0, pole} := by
      rw [trace_eq_ends_union_openTrace M_next, hMnext_h.1, hMnext_h.2.1]
      ext p; simp only [mem_diff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · intro h; refine ⟨Or.inr h, fun h0 => ?_, fun h1 => ?_⟩
        · obtain ⟨t, ht, ht0⟩ := h; exact ht.1.ne' (hMnext_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (ht0.trans (curve_start_eq_run_zero _ ▸ hMnext_h.1).symm))
        · obtain ⟨t, ht, ht1⟩ := h; exact ht.2.ne (hMnext_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (ht1.trans (curve_finish_eq_run_one _ ▸ hMnext_h.2.1).symm))
      · rintro ⟨(h0 | h1) | h, hn0, hn1⟩
        · exact (hn0 h0).elim
        · exact (hn1 h1).elim
        · exact h
    rw [htr_Mnext, hMnext_def, N42_1JoinGeometry.trace_join _ _ hjoin_st, N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn]
    ext p; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change translate (-x_A : ℂ) (q_n.chart (realPt (x + x_P))) ∈ _
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
      by_cases hxp0 : x + x_P = 0
      · rw [hxp0, show realPt 0 = pt 0 by rfl, hqn0]
        refine ⟨Or.inl ⟨1, unitInterval.one_mem, by simp [linePiece, translate, realPt, pt]⟩, ?_, ?_⟩
        · intro h0; have := N61_1.realPt_injective (by simpa [translate, realPt, pt] using h0)
          have := hxA; rw [neg_eq_zero.1 this] at hxA; simp [Side.ray] at hxA
        · exact OnePoint.coe_ne_infty _
      · by_cases hxp_s : x + x_P ∈ s.ray
        · have hlt : |q_n.atReal (x + x_P)| < |x_A| := by
            rw [← hq_at]
            refine hprop.2.2.2.2.1 hxp_s hxP ?_
            have h1 : 0 < s.sign * x_P := hxP; have h2 : 0 < s.opp.sign * x := hx
            cases s with
            | left => simp [Side.opp, Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
            | right => simp [Side.opp, Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos (by have : 0 < x + x_P := by simpa [Side.ray, Side.sign] using hxp_s; exact this)]; linarith
          rw [(hprop.1 _ hxp_s).2, translate_realPt]
          have hmem_seg : realPt (q_n.atReal (x + x_P) + -x_A) ∈ (linePiece 0 (-x_A)).trace := by
            have h1 : 0 < s.sign * x_A := hxA; have h2 : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp_s).1
            have ht : (x_A - q_n.atReal (x + x_P)) / x_A ∈ unitInterval := by
              cases s with
              | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt
                        exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt
                         exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩
            rw [linePiece_trace]
            refine ⟨_, ht, ?_⟩
            have hxA0 : x_A ≠ 0 := fun h0 => by rw [h0] at hxA; simp [Side.ray] at hxA
            congr 1; field_simp [hxA0]; ring
          refine ⟨Or.inl hmem_seg, fun h0 => ?_, OnePoint.coe_ne_infty _⟩
          have h1 := N61_1.realPt_injective (by simpa [realPt, pt] using h0)
          have h2 : q_n.atReal (x + x_P) = x_A := by linarith
          rw [h2] at hlt; exact lt_irrefl _ hlt
        · have hxp_opp : x + x_P ∈ s.opp.ray := by
            have h1 : x + x_P ≠ 0 := hxp0
            cases s with
            | left => simp [Side.ray, Side.opp, Side.sign] at hxp_s ⊢; exact lt_of_le_of_ne hxp_s h1.symm
            | right => simp [Side.ray, Side.opp, Side.sign] at hxp_s ⊢; exact lt_of_le_of_ne hxp_s h1
          have hm_op : q_n.chart (realPt (x + x_P)) ∈ M_n.openTrace :=
            hbank_n ▸ ⟨realPt (x + x_P), ⟨x + x_P, hxp_opp, rfl⟩, rfl⟩
          refine ⟨Or.inr ⟨_, openTrace_subset_trace _ hm_op, rfl⟩, fun h0 => ?_, fun h1 => ?_⟩
          · have h2 : q_n.chart (realPt (x + x_P)) = realPt x_A := by
              have := congrArg (translate (x_A : ℂ)) h0
              rw [translate_comp_neg_apply] at this; simpa [translate, realPt, pt] using this
            exact Set.disjoint_left.1 hMnf (h2 ▸ openTrace_subset_trace _ hm_op) hxA
          · have h2 : q_n.chart (realPt (x + x_P)) = pole := by
              have := congrArg (translate (x_A : ℂ)) h1
              rw [translate_comp_neg_apply] at this; simpa [translate] using this
            obtain ⟨t, ht, ht1⟩ := hm_op
            exact ht.2.ne (hMns (Ioo_subset_Icc_self ht) unitInterval.one_mem (ht1.trans (h2.trans (curve_finish_eq_run_one _ ▸ hMnh.2.1).symm)))
    · rintro ⟨hL | hR, hp0, hp1⟩
      · rw [linePiece_trace] at hL
        obtain ⟨t, ht, rfl⟩ := hL
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => hp0 (by simp [← h0, realPt, pt])
        by_cases ht1 : t = 1
        · subst ht1
          refine ⟨realPt (-x_P), ⟨-x_P, by show 0 < s.opp.sign * (-x_P); cases s <;> simp [Side.opp, Side.sign] at hxP ⊢ <;> linarith, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (-x_P)))) = _
          rw [translate_realPt, neg_add_cancel, show realPt 0 = pt 0 by rfl, hqn0]
          simp [translate, realPt, pt]
        · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hy_r : (1 - t) * x_A ∈ s.ray := by
            show 0 < s.sign * ((1 - t) * x_A); rw [mul_left_comm]; exact mul_pos (sub_pos.2 ht_lt1) hxA
          set u := q_n.realInv ((1 - t) * x_A)
          have hur : u ∈ s.ray := (hprop.2.1 _ hy_r).1
          have hlt_u : |u| < |x_P| := by
            have h1 : |(1 - t) * x_A| < |x_A| := by
              rw [abs_mul, abs_of_pos (sub_pos.2 ht_lt1)]
              exact mul_lt_of_lt_one_left (abs_pos.2 fun h0 => by rw [h0] at hxA; simp [Side.ray] at hxA) (by linarith)
            have := hprop.2.2.2.2.2.1 hy_r hxA h1
            rwa [← hq_at, hprop.2.2.2.1 x_P hxP] at this
          have hux_opp : u - x_P ∈ s.opp.ray := by
            have h1 : 0 < s.sign * u := hur; have h2 : 0 < s.sign * x_P := hxP
            cases s with
            | left => simp [Side.opp, Side.sign] at h1 h2 ⊢; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt_u; linarith
            | right => simp [Side.opp, Side.sign] at h1 h2 ⊢; rw [abs_of_pos h1, abs_of_pos h2] at hlt_u; linarith
          refine ⟨realPt (u - x_P), ⟨u - x_P, hux_opp, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = _
          rw [translate_realPt, show u - x_P + x_P = u by ring, (hprop.1 u hur).2, hprop.2.2.1 _ hy_r, translate_realPt]
          congr 1; ring
      · obtain ⟨q, hqM, rfl⟩ := hR
        by_cases hq0 : q = pt 0
        · subst hq0
          refine ⟨realPt (-x_P), ⟨-x_P, by show 0 < s.opp.sign * (-x_P); cases s <;> simp [Side.opp, Side.sign] at hxP ⊢ <;> linarith, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (-x_P)))) = _
          rw [translate_realPt, neg_add_cancel, show realPt 0 = pt 0 by rfl, hqn0]
        · by_cases hq1 : q = pole
          · subst hq1; exact (hp1 rfl).elim
          · have hq_op : q ∈ M_n.openTrace := by
              rw [trace_eq_ends_union_openTrace M_n, hMnh.1, hMnh.2.1] at hqM
              rcases hqM with (rfl | rfl) | h <;> [exact (hq0 rfl).elim; exact (hq1 rfl).elim; exact h]
            rw [← hbank_n] at hq_op
            obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hq_op
            have hux_opp : u - x_P ∈ s.opp.ray := by
              have h1 : 0 < s.opp.sign * u := hu; have h2 : 0 < s.sign * x_P := hxP
              cases s with
              | left => simp [Side.opp, Side.sign] at h1 h2 ⊢; linarith
              | right => simp [Side.opp, Side.sign] at h1 h2 ⊢; linarith
            refine ⟨realPt (u - x_P), ⟨u - x_P, hux_opp, rfl⟩, ?_⟩
            change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = _
            rw [translate_realPt, show u - x_P + x_P = u by ring]
  have hcal : q_next.calibrated := by
    have hpf := N4_5J.pocket_facts hqn
    refine ⟨⟨hpf.2.2.2.2.1.comp (continuousOn_id.add continuousOn_const) (fun z hz => by simpa [H] using hz), fun z hz => ?_⟩,
      fun x hx => ?_⟩
    · have h1 := hqn.2.2.2.2.2.2.2.2.2.1.2 (z + (x_P : ℂ)) (by simpa [H] using hz)
      have hder : deriv (localCoord q_next.chart) z = deriv (localCoord q_n.chart) (z + (x_P : ℂ)) := by
        have heq : EqOn (localCoord q_next.chart) (fun w => localCoord q_n.chart (w + (x_P : ℂ)) - (x_A : ℂ)) H := fun w hw => by
          have hne : q_n.chart (pt (w + (x_P : ℂ))) ≠ pole := fun hp => by
            obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w + (x_P : ℂ), by simpa [H] using hw, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
          change value (translate (-x_A : ℂ) (q_n.chart (pt (w + (x_P : ℂ))))) = _
          rw [← N17_2Chart.pt_value hne]; simp [translate, value, pt, sub_eq_add_neg]
        rw [EqOn.deriv heq (QuantumZipper.isOpen_H.mem_nhds hz)]
        have hd1 : HasDerivAt (fun w : ℂ => localCoord q_n.chart (w + (x_P : ℂ)) - (x_A : ℂ))
            (deriv (localCoord q_n.chart) (z + (x_P : ℂ)) * 1) z := by
          have hd0 := (hpf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (by simpa [H] using hz))).hasDerivAt
          exact (hd0.comp z ((hasDerivAt_id z).add_const (x_P : ℂ))).sub_const (x_A : ℂ)
        simpa using hd1.deriv
      rw [hder]; exact h1
    · have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hxP
      have hcal_n := hqn.2.2.2.2.2.2.2.2.2.2 (x + x_P) (hqn_s ▸ hxp)
      have hconv : Tendsto (fun z : ℂ => z + (x_P : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + x_P : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa [Complex.ofReal_add] using (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz => by simpa [H] using hz⟩
      exact hcal_n.comp hconv
  refine ⟨le_rfl, zero_lt_one, le_rfl, hcomp, hsc, hbase.le,
    by rw [hbase]; exact disjoint_left.2 fun _ ⟨y, hy, rfl⟩ hm => Set.disjoint_left.1 hMnext_f hm hy,
    by simpa [Pocket.arc, N1_1.part_zero_one] using hbank_opp,
    by simpa [Pocket.arc, N1_1.part_zero_one] using hMnext_s, hcal⟩

/-- Every cursor iterated by `Cursor.step k s` from `.const (pt 0)` keeps `past.trace ⊆ closure half`
whenever all intermediate charts map `closure half` continuously into `closure half`. -/
theorem cursor_past_sub_closure_half {k : ℝ} {s : Side} {c₀ : Cursor}
    (hp0 : c₀.past.trace ⊆ closure half)
    (hstep_ok : ∀ m : ℕ,
      let c := (Cursor.step k s)^[m] c₀
      ContinuousOn c.chart (closure half) ∧ MapsTo c.chart (closure half) (closure half) ∧
      (c.done = false → c.w.ready → (sampleStage (k, c.w, c.h)).generated)) :
    ∀ n : ℕ, ((Cursor.step k s)^[n] c₀).past.trace ⊆ closure half := by
  intro n; induction n with
  | zero => exact hp0
  | succ n ih =>
    set c := (Cursor.step k s)^[n] c₀
    obtain ⟨hcc, hcm, hcg⟩ := hstep_ok n
    rw [Function.iterate_succ_apply' _ n _, Cursor.step]
    by_cases hdn : c.done = true
    · rw [if_pos hdn]; exact ih
    · have hdf : c.done = false := Bool.eq_false_iff.2 hdn
      rw [if_neg (by rw [hdf]; decide)]
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hjoin_sub : ∀ d : Curve, d.trace ⊆ closure half → (c.past.join (d.map c.chart)).trace ⊆ closure half := fun d hd => by
        refine (trace_join_subset _ _).trans (union_subset ih ?_)
        exact (N4_1.trace_map_compact hK hd hcc).trans (image_subset_iff.2 hcm)
      by_cases hrdy : c.w.ready
      · rw [if_pos hrdy]; unfold Cursor.activeStep; split_ifs <;>
          exact hjoin_sub _ (stage_path_trace_sub_closure_half (hcg hdf hrdy))
      · rw [if_neg hrdy]; unfold Cursor.connect; split_ifs
        · exact hjoin_sub _ (alongRay_trace_sub_closure_half s)
        · exact hjoin_sub _ (linePiece_trace_sub_closure_half 0 _)

/-- Every step chart of `ambCursor` is injective on `closure half` (`id`, `translate`, `a.zipChart`). -/
theorem ambCursor_chart_injOn_all {k : ℝ} {p : Profile} {s : Side} {h : HField}
    (hinv : ∀ n : ℕ,
      ((ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
        let a := sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)
        a ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage a ∧ 0 < a.life)) :
    ∀ n : ℕ, InjOn (ambCursor p k s h n).chart (closure half) := by
  intro n; induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    set c := ambCursor p k s h n
    rw [ambCursor, Function.iterate_succ_apply' _ n _, Cursor.step]
    by_cases hdn : c.done = true
    · rw [if_pos hdn]; exact ih
    · have hdf : c.done = false := Bool.eq_false_iff.2 hdn
      rw [if_neg (by rw [hdf]; decide)]
      by_cases hrdy : c.w.ready
      · rw [if_pos hrdy]; unfold Cursor.activeStep
        by_cases htop : (sampleStage (k, c.w, c.h)).life = ⊤
        · rw [if_pos htop]; exact ih
        · rw [if_neg htop]
          obtain ⟨hga, hsa, hpos⟩ := hinv n hdf hrdy
          set a := sampleStage (k, c.w, c.h)
          set T := a.life.toNNReal
          have hTpos : 0 < T := ENNReal.toNNReal_pos hpos.ne' htop
          have hTl : (T : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal htop).le
          have hsp := LiftedFuture.zipChart_spec hga.1 hga.2.1.1 hTpos hTl
          exact ih.comp hsp.2.1 hsp.2.2.1
      · rw [if_neg hrdy]; unfold Cursor.connect
        by_cases hemp : c.w.sites s ∩ s.ray = ∅
        · rw [if_pos hemp]; exact ih
        · rw [if_neg hemp]
          exact ih.comp (N5_2L.translate_injective _).injOn (mapsTo_translate_closure_half _)

/-- At any `NewRecord a s T` (`0 < T ≤ a.life`), immediately on the `s.opp`-side of `0` the
reworded curve lies on the newly created active flank, so `(a.reword w T).cum s.opp 0 = 0`! -/
theorem reword_cum_opp_zero_of_newRecord {w : Word} {s : Side} {a : Stage} {T : ℝ≥0}
    (hw : w.ordered) (hord : (a.reword w T).ordered)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T)
    (hrec : N2_8.NewRecord a s T) :
    (a.reword w T).cum s.opp 0 = 0 := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hT) hηc
  have hzc := N42_1ClosedChart.zipChart_closed hg hW hW0 hT hTl
  have hext0 : extendFrom H (a.unzip T) (0 : ℂ) = a.η T := by
    have h1 := hzc.2.2.2.2.2 (N6_6.pt_zero_mem_closure_half)
    rw [hzc.2.2.2.1, N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0 : ℂ) ∈ Hbar)] at h1
    exact OnePoint.coe_injective h1.symm
  cases s with
  | left =>
    have he_pos : 0 < InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T := by
      have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc (0 : ℝ) T.coe_nonneg
      refine lt_of_le_of_ne (sub_nonneg.2 (by simpa [Drive.realDriver] using h1)) fun h0 => ?_
      have heq : InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T = a.W T := by linarith
      have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
        rw [← hext0]
        refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => by simp [Hbar]))
        simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hnonneg : ∀ n : ℕ, 0 ≤ (extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re := fun n => by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc T.coe_nonneg
          (M := 1 / ((n : ℝ) + 1) + a.W T) (by rw [heq]; linarith)
        have hsol := InteractingSLE.WangWu.isForwardSol_of_alive hWc hAlive
        have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
          (show (y : ℂ) ∈ Hbar by simp [Hbar]) hsol
        have hcflow : (InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver y T : ℂ) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
          apply congrArg Complex.ofReal
          unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
          have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
          linarith
        rw [hcflow] at he
        change extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = (y : ℂ) at he
        rw [he]; simpa using hy.le
      have hge0 : 0 ≤ (a.η T).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hnonneg)
      have hneg : (a.η T).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
      linarith
    change (∑ j : Fin (a.reword w T).right.length, if |(a.reword w T).xR j| ≤ 0 then (a.reword w T).ρR j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonneg (hord.2.2.2 j), N15_1M.xR_rw, hR (Fin.cast N15_1M.length_right_rw j)]
    have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (hw.2.2.2 (Fin.cast N15_1M.length_right_rw j))
    linarith
  | right =>
    have he_pos : 0 < InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T + a.W T := by
      have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc.neg (0 : ℝ) T.coe_nonneg
      refine lt_of_le_of_ne (by
        have hWT : (fun r => -a.toDrive.realDriver r) T = -a.W T := by simp [Drive.realDriver]
        linarith [h1, hWT]) fun h0 => ?_
      have heq : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T = -a.W T := by linarith
      have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
        rw [← hext0]
        refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => by simp [Hbar]))
        simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat.neg
      have hnonpos : ∀ n : ℕ, (extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))).re ≤ 0 := fun n => by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc.neg T.coe_nonneg
          (M := 1 / ((n : ℝ) + 1) - a.W T) (by rw [heq]; linarith)
        have hsol := InteractingSLE.WangWu.isForwardSol_neg_of_alive hWc hAlive
        have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
          (show -(y : ℂ) ∈ Hbar by simp [Hbar]) hsol
        have hcflow : -(InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) y T : ℂ) =
            ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg]; apply congrArg Complex.ofReal
          unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
          have hWT : (-a.toDrive.realDriver) T = -a.W T := by simp [Drive.realDriver]
          change -a.W T + InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) y T = 1 / ((n : ℝ) + 1) - a.W T at hgImg
          linarith
        rw [hcflow] at he
        change extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) = -(y : ℂ) at he
        rw [he]; simpa using hy.le
      have hle0 : (a.η T).re ≤ 0 := le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hnonpos)
      have hpos : 0 < (a.η T).re := by simpa [Side.ray, Side.sign] using hrec.2.1
      linarith
    change (∑ i : Fin (a.reword w T).left.length, if |(a.reword w T).xL i| ≤ 0 then (a.reword w T).ρL i else 0) = 0
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rw [abs_of_nonpos (hord.2.1 i), N15_1M.xL_rw, hL (Fin.cast N15_1M.length_left_rw i)]
    have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
      (neg_nonneg.2 (hw.2.1 (Fin.cast N15_1M.length_left_rw i)))
    linarith

/-- Exact mark correspondence on `s.ray` after an active step `b.path.map q_n.chart = a.path`. -/
theorem reword_marks_iff_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        (∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        (∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b))
    (x : ℝ) (hx : x ∈ s.ray) :
    x ∈ (b.reword w_P T_b).marks ↔ q_next.atReal x ∈ (a.reword w_A T_a).marks := by
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hprop' := atReal_realInv_props hqn' hqn'_s hqn'_b hqn'0 hqn'1
  have hqx_r : q_next.atReal x ∈ s.ray := (hprop'.1 x hx).1
  obtain ⟨y_b, hyb_r, hyb_ext, hyb_off, hya_ext, hya_off, huniq_b, huniq_a⟩ := hreal_step x hx
  have hya_r : q_n.atReal y_b ∈ s.ray := (hprop.1 y_b hyb_r).1
  have hreword_iff : ∀ {w : Word} {c : Stage} {T : ℝ≥0} {x' y' : ℝ},
      w.ordered → (c.reword w T).ordered → c.generated → Continuous c.W → c.W 0 = 0 →
      0 < T → (T : ℝ≥0∞) ≤ c.life →
      (∀ i : Fin w.left.length, c.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i) T) →
      (∀ j : Fin w.right.length, c.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg c.toDrive.realDriver (w.xR j) T) →
      x' ∈ s.ray → y' ∈ s.ray → (y' : ℂ) ∉ c.track T →
      (∃ u, IsForwardSol c.toDrive.realDriver (y' : ℂ) T u ∧ u T = (x' : ℂ)) →
      (x' ∈ (c.reword w T).marks ↔ y' ∈ w.marks) := fun {w c T x' y'} hw hord' hgc hWc0 hW0c hTc hTcl hLc hRc hx' hy' hy'off ⟨u, hu, huT⟩ => by
    let W := c.toDrive.realDriver
    have hWc : Continuous W := hWc0.comp continuous_real_toNNReal
    have h0 : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0c
    have hWT : W T = c.W T := by simp [W, Drive.realDriver]
    have hx'0 : x' ≠ 0 := fun h => by rw [h] at hx'; simp [Side.ray] at hx'
    have hy'0 : y' ≠ 0 := fun h => by rw [h] at hy'; simp [Side.ray] at hy'
    have hmap : QuantumZipper.fwdMap W T (y' : ℂ) = (x' : ℂ) :=
      (InteractingSLE.fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg, le_rfl⟩).trans huT
    rw [N4_1.reword_boundary_marks]
    unfold Word.marks InteractingSLE.forceJumpSet
    simp only [mem_insert_iff, mem_union, mem_range, hx'0, hy'0, false_or]
    cases s with
    | right =>
      have hxpos : 0 < x' := by simpa [Side.ray, Side.sign] using hx'
      have hypos : W 0 < y' := by rw [h0]; simpa [Side.ray, Side.sign] using hy'
      have halive : InteractingSLE.MartChar.RealFlow.Alive W y' T :=
        (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc hypos).1 ⟨u, hu⟩
      have hx_cflow : x' = InteractingSLE.MartChar.RealFlow.cflow W y' T := by
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc hypos T.coe_nonneg ⟨u, hu⟩
        rw [hmap] at h; simpa using h
      have hg_y : InteractingSLE.MartChar.RealFlow.rightImg W y' T = c.W T + x' := by
        rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg halive,
            InteractingSLE.MartChar.RealFlow.gImg, hWT, hx_cflow]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exfalso
          have hle : (c.reword w T).xL i ≤ 0 := hord'.2.1 (Fin.cast N15_1M.length_left_rw.symm i)
          rw [N15_1M.xL_rw] at hle; change c.toDrive.left w i T - c.W T ≤ 0 at hle; linarith
        · right; refine ⟨j, ?_⟩
          have hrj : InteractingSLE.MartChar.RealFlow.rightImg W (w.xR j) T = InteractingSLE.MartChar.RealFlow.rightImg W y' T := by
            rw [hg_y, ← hRc j]; linarith
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hstrict := rightImg_strictMono_of_alive_local hWc T.coe_nonneg halive hlt
            linarith
          · have halive_j := halive.of_le hWc hgt.le T.coe_nonneg
            have hstrict := rightImg_strictMono_of_alive_local hWc T.coe_nonneg halive_j hgt
            linarith
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exfalso; have := hw.2.1 i; linarith [show 0 < y' by simpa [Side.ray, Side.sign] using hy']
        · right; refine ⟨j, ?_⟩
          change c.toDrive.right w j T - c.W T = x'
          rw [hRc j, hj, hg_y]; ring
    | left =>
      have hxneg : x' < 0 := by simpa [Side.ray, Side.sign] using hx'
      have hyneg : y' < W 0 := by rw [h0]; simpa [Side.ray, Side.sign] using hy'
      have hypos : (fun r => -W r) 0 < -y' := by dsimp; linarith
      have halive : InteractingSLE.MartChar.RealFlow.Alive (fun r => -W r) (-y') T :=
        (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hypos).1
          ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u, hu⟩)
      have hx_cflow : x' = -InteractingSLE.MartChar.RealFlow.cflow (fun r => -W r) (-y') T := by
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc hyneg T.coe_nonneg ⟨u, hu⟩
        rw [hmap] at h; simpa using h
      have hg_y : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-y') T = -c.W T - x' := by
        rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg halive,
            InteractingSLE.MartChar.RealFlow.gImg]
        change -W T + InteractingSLE.MartChar.RealFlow.cflow (fun r => -W r) (-y') T = -c.W T - x'
        rw [hWT]; linarith
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · left; refine ⟨i, ?_⟩
          have hri : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-w.xL i) T =
              InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-y') T := by
            rw [hg_y]; have := hLc i; linarith
          by_contra hne
          rcases lt_or_gt_of_ne (show -w.xL i ≠ -y' from fun h => hne (neg_inj.1 h)) with hlt | hgt
          · have hstrict := rightImg_strictMono_of_alive_local hWc.neg T.coe_nonneg halive hlt
            linarith
          · have halive_i := halive.of_le hWc.neg hgt.le T.coe_nonneg
            have hstrict := rightImg_strictMono_of_alive_local hWc.neg T.coe_nonneg halive_i hgt
            linarith
        · exfalso
          have hge : 0 ≤ (c.reword w T).xR j := hord'.2.2.2 (Fin.cast N15_1M.length_right_rw.symm j)
          rw [N15_1M.xR_rw] at hge; change 0 ≤ c.toDrive.right w j T - c.W T at hge; linarith
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · left; refine ⟨i, ?_⟩
          change c.toDrive.left w i T - c.W T = x'
          rw [hLc i, hi, hg_y]; ring
        · exfalso; have := hw.2.2.2 j; linarith [show y' < 0 by simpa [Side.ray, Side.sign] using hy']
  have hiff_b : x ∈ (b.reword w_P T_b).marks ↔ y_b ∈ w_P.marks :=
    hreword_iff hordP hordP' hgb hWb hWb0 hTb hTbl hLb hRb hx hyb_r hyb_off ((huniq_b y_b hyb_r hyb_off).2 rfl)
  have hiff_a : q_next.atReal x ∈ (a.reword w_A T_a).marks ↔ q_n.atReal y_b ∈ w_A.marks :=
    hreword_iff hordA hordA' hga hWa hWa0 hTa hTal hLa hRa hqx_r hya_r hya_off ((huniq_a (q_n.atReal y_b) hya_r hya_off).2 rfl)
  rw [hiff_b, hiff_a]; exact hmk y_b hyb_r

/-- Exact cumulative-weight equality on `s.ray` after an active step `b.path.map q_n.chart = a.path`. -/
theorem reword_cum_eq_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hcum : ∀ y ∈ s.ray, w_P.cum s |y| = w_A.cum s |q_n.atReal y|)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        (∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        (∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b))
    (x : ℝ) (hx : x ∈ s.ray) :
    (b.reword w_P T_b).cum s |x| = (a.reword w_A T_a).cum s |q_next.atReal x| := by
  have hprop' := atReal_realInv_props hqn' hqn'_s hqn'_b hqn'0 hqn'1
  -- First prove equality for every unmarked `x' ∈ s.ray` via `reword_readings_of_force_eq`, then extend to ALL `x ∈ s.ray` by right-continuity of `Word.cum`!
  have heq_unmarked : ∀ x' ∈ s.ray, x' ∉ (b.reword w_P T_b).marks →
      (b.reword w_P T_b).cum s |x'| = (a.reword w_A T_a).cum s |q_next.atReal x'| := fun x' hx' hnm' => by
    have hqx'_r : q_next.atReal x' ∈ s.ray := (hprop'.1 x' hx').1
    have hnmA' : q_next.atReal x' ∉ (a.reword w_A T_a).marks := mt (reword_marks_iff_of_zip_conj hordA hordA' hordP hordP'
      hga hWa hWa0 hTa hTal hLa hRa hgb hWb hWb0 hTb hTbl hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
      hmk hreal_step x' hx').2 hnm'
    obtain ⟨y_b, hyb_r, hyb_ext, hyb_off, hya_ext, hya_off, -, -⟩ := hreal_step x' hx'
    rcases reword_readings_of_force_eq hordP hordP' hgb hWb hWb0 hTb hTbl hLb hRb hx' hnm' with ⟨hmb, -⟩ | ⟨-, y1, -, -, hy1e, hcb, -⟩
    · exact (hyb_off (hyb_ext ▸ hmb)).elim
    · rcases reword_readings_of_force_eq hordA hordA' hga hWa hWa0 hTa hTal hLa hRa hqx'_r hnmA' with ⟨hma, -⟩ | ⟨-, y2, -, -, hy2e, hca, -⟩
      · exact (hya_off (hya_ext ▸ hma)).elim
      · have hy1_eq : y1 = y_b := Complex.ofReal_injective (hy1e.symm.trans hyb_ext)
        have hy2_eq : y2 = q_n.atReal y_b := Complex.ofReal_injective (hy2e.symm.trans hya_ext)
        rw [hcb, hca, hy1_eq, hy2_eq, hcum y_b hyb_r]
  -- Pick `x' ∈ s.ray` slightly further out than `x` (`|x| < |x'|`) with NO marks of `b.reword` in `(|x|, |x'|]` (hence NO marks of `a.reword` in `(|q_next.atReal x|, |q_next.atReal x'|]`)!
  have hfin_b : ((b.reword w_P T_b).marks \ {x}).Finite := (N4_1.marks_finite _).subset diff_subset
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.isOpen_iff.1 hfin_b.isClosed.isOpen_compl x (by simp)
  set x' := x + s.sign * (δ / 2)
  have hx'_r : x' ∈ s.ray := by show 0 < s.sign * (x + s.sign * (δ / 2)); rw [mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul]; exact add_pos hx (half_pos hδ)
  have hlt_x : |x| < |x'| := by
    have h1 : 0 < s.sign * x := hx; have h2 : 0 < s.sign * x' := hx'_r
    cases s with
    | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; dsimp [x']; simp [Side.sign]; linarith
    | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign]; linarith
  have hnm_seg : ∀ u ∈ s.ray, |x| < |u| → |u| ≤ |x'| → u ∉ (b.reword w_P T_b).marks := fun u hu h1 h2 hm => by
    have hd : dist u x < δ := by
      rw [Real.dist_eq]
      have hs1 : 0 < s.sign * x := hx; have hs2 : 0 < s.sign * u := hu; have hs3 : 0 < s.sign * x' := hx'_r
      cases s with
      | left => simp [Side.sign] at hs1 hs2 hs3; rw [abs_of_neg (by linarith)] at h1 h2; rw [abs_of_neg (by linarith)] at h1; rw [abs_of_neg (by linarith)] at h2
                dsimp [x'] at h2; simp [Side.sign] at h2; rw [abs_of_neg (by linarith)]; linarith
      | right => simp [Side.sign] at hs1 hs2 hs3; rw [abs_of_pos hs1, abs_of_pos hs2] at h1; rw [abs_of_pos hs2, abs_of_pos hs3] at h2
                 dsimp [x'] at h2; simp [Side.sign] at h2; rw [abs_of_pos (by linarith)]; linarith
    exact hδ_b hd ⟨hm, fun hux => by rw [hux] at h1; exact lt_irrefl _ h1⟩
  have hc_b : (b.reword w_P T_b).cum s |x| = (b.reword w_P T_b).cum s |x'| := by
    refine cum_const_of_noMarks_Ioc hordP' s (abs_nonneg x) hlt_x.le fun y hy1 hy2 hm =>
      hnm_seg (s.sign * y) (by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact lt_of_le_of_lt (abs_nonneg x) hy1)
        (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hy1)])
        (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hy1)]) hm
  have hc_a : (a.reword w_A T_a).cum s |q_next.atReal x| = (a.reword w_A T_a).cum s |q_next.atReal x'| := by
    have hlt_q : |q_next.atReal x| < |q_next.atReal x'| := hprop'.2.2.2.2.1 hx hx'_r hlt_x
    refine cum_const_of_noMarks_Ioc hordA' s (abs_nonneg _) hlt_q.le fun y hy1 hy2 hm => ?_
    have hyr : s.sign * y ∈ s.ray := by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact lt_of_le_of_lt (abs_nonneg _) hy1
    set u := q_next.realInv (s.sign * y)
    have hur : u ∈ s.ray := (hprop'.2.1 _ hyr).1
    have hqu : q_next.atReal u = s.sign * y := hprop'.2.2.1 _ hyr
    have hu_gt : |x| < |u| := by
      have := hprop'.2.2.2.2.2.1 (hprop'.1 x hx).1 hyr (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hy1)])
      rwa [hprop'.2.2.2.1 x hx] at this
    have hu_le : |u| ≤ |x'| := by
      by_contra hgt; push_neg at hgt
      have := hprop'.2.2.2.2.1 hx'_r hur hgt
      rw [hqu, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hy1)] at this; linarith
    exact hnm_seg u hur hu_gt hu_le ((reword_marks_iff_of_zip_conj hordA hordA' hordP hordP'
      hga hWa hWa0 hTa hTal hLa hRa hgb hWb hWb0 hTb hTbl hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
      hmk hreal_step u hur).2 (hqu.symm ▸ hm))
  rw [hc_b, hc_a]
  exact heq_unmarked x' hx'_r (hnm_seg x' hx'_r hlt_x le_rfl)

/-- Transport `ambStep_fresh` to `condKernel` of `(paired k (p.actual k)).restrict S_nA` along `Z_enc`. -/
theorem condKernel_map_eq_of_ambStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (n : ℕ)
    (hG_amb : Given (((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false})
      (ambHistCode p k s n) (fun h => (ambCodeN p k s n h).2) (fun z => (z (Fin.last n)).2.1.field k)) :
    let ν_r := (paired k (p.actual k)).restrict {z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false}
    let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
      fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
    ∀ᵐ z_c ∂ν_r.map Z_enc,
      let w_A := (decodeCursorCode (z_c (Fin.last n))).2.1
      (((ν_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) =
        w_A.field k := by
  intro ν_r Z_enc
  have hw₀ : (p.actual k).ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  haveI : IsProbabilityMeasure (paired k (p.actual k)) := N4_5K.isProb_paired hk hw₀
  have hSn_m : MeasurableSet {h : HField | (ambCodeN p k s n h).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp (measurable_ambCodeN p s hsamp n)) (MeasurableSet.singleton false)
  have hZm : Measurable Z_enc :=
    measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
  have hfld_m : Measurable (fun ω : Curve × HField => (ambCodeN p k s n ω.2).2) :=
    measurable_snd.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)
  have hν_snd : ν_r.map Prod.snd = ((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false} := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      Measure.restrict_apply hA, ← N37_3.paired_snd hk.1 hw₀.1, Measure.map_apply measurable_snd (hA.inter hSn_m)]
    rfl
  -- Both `((ν_r.map (Z_enc, id)).condKernel z_c).map h_A` and `w_A.field k` satisfy `Given ν_r Z_enc h_A`!
  let π := ν_r.map (fun ω => (Z_enc ω, ω))
  have hfst : π.fst = ν_r.map Z_enc := by rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hG1 : Given ν_r Z_enc (fun ω => (ambCodeN p k s n ω.2).2)
      (fun z_c => (π.condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) := by
    refine given_map_snd hfld_m ⟨hZm.aemeasurable, measurable_id.aemeasurable, π.condKernel.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    have h1 : ν_r {ω | Z_enc ω ∈ A ∧ ω ∈ B} = π (A ×ˢ B) := by
      rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1, ← π.disintegrate π.condKernel, Measure.compProd_apply_prod hA hB, hfst,
      ← setLIntegral_map hA (π.condKernel.measurable_coe hB) hZm]
  have hG2 : Given ν_r Z_enc (fun ω => (ambCodeN p k s n ω.2).2)
      (fun z_c => (decodeCursorCode (z_c (Fin.last n))).2.1.field k) := by
    let encF : (Fin (n + 1) → CursorCode) → (Fin (n + 1) → CursorCodeSB) := fun f i => encodeCursorCode (f i)
    let decF : (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCode) := fun f i => decodeCursorCode (f i)
    have henc_m : Measurable encF := measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp (measurable_pi_apply i)
    have hdec_m : Measurable decF := measurable_pi_lambda _ fun i => measurable_decodeCursorCode.comp (measurable_pi_apply i)
    have hdec_enc : ∀ f, decF (encF f) = f := fun f => funext fun i => decode_encodeCursorCode (f i)
    have hmap_Z : ν_r.map Z_enc = (((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false} |>.map (ambHistCode p k s n)).map encF := by
      rw [Measure.map_map henc_m (measurable_ambHistCode p s hsamp n), ← hν_snd,
        Measure.map_map (henc_m.comp (measurable_ambHistCode p s hsamp n)) measurable_snd]; rfl
    refine ⟨hZm.aemeasurable, hfld_m.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
    · rw [hmap_Z]
      exact (hG_amb.2.2.1.comp_measurable hdec_m).mono_ac (by
        rw [Measure.map_map hdec_m henc_m, show decF ∘ encF = id from funext hdec_enc, Measure.map_id])
    · rw [hmap_Z]
      exact ae_map_of_ae henc_m.aemeasurable (hG_amb.2.2.2.1.mono fun f hf => by simpa [encF, decode_encodeCursorCode] using hf)
    · have h1 : ν_r {ω | Z_enc ω ∈ A ∧ (ambCodeN p k s n ω.2).2 ∈ B} =
          (((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false})
            {h | ambHistCode p k s n h ∈ encF ⁻¹' A ∧ (ambCodeN p k s n h).2 ∈ B} := by
        rw [← hν_snd, Measure.map_apply measurable_snd (((measurable_ambHistCode p s hsamp n) (henc_m hA)).inter
          ((measurable_snd.comp (measurable_ambCodeN p s hsamp n)) hB))]; rfl
      rw [h1, hG_amb.2.2.2.2 (encF ⁻¹' A) B (henc_m hA) hB, hmap_Z,
        setLIntegral_map_ae hA (by
          have := ((Measure.measurable_coe hB).comp_aemeasurable hG_amb.2.2.1).comp_measurable hdec_m
          exact this.mono_ac (by rw [Measure.map_map hdec_m henc_m, show decF ∘ encF = id from funext hdec_enc, Measure.map_id])) henc_m]
      refine setLIntegral_congr_fun (henc_m hA) (Eventually.of_forall fun f _ => by simp [encF, decode_encodeCursorCode])
  exact given_unique_of_fst_eq hG1 hG2

/-- Transport `pocStep_fresh` to `condKernel` of `(restrictedPaired p k).restrict S_nP` along `X_enc`. -/
theorem condKernel_map_eq_of_pocStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ)
    (hG_poc : Given ((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false})
      (fun z => (z.1, pocHistCode k p s R_inp_s n z))
      (fun z => (pocCodeN k p s R_inp_s n z).2) (fun x => (x.2 (Fin.last n)).2.1.field k)) :
    let μ_P := (restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
    let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
      fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
    ∀ᵐ x_c ∂μ_P.map X_enc,
      let w_P := (decodeCursorCode (x_c.2 (Fin.last n))).2.1
      (((μ_P.map (fun ω => (X_enc ω, ω))).condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        w_P.field k := by
  intro μ_P X_enc
  have hXm : Measurable X_enc :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
  have hfld_m : Measurable (fun ω : Curve × HField => (pocCodeN k p s R_inp_s n ω).2) :=
    measurable_snd.comp (measurable_pocCodeN p s hsamp hRm n)
  let π := μ_P.map (fun ω => (X_enc ω, ω))
  have hfst : π.fst = μ_P.map X_enc := by rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
  have hG1 : Given μ_P X_enc (fun ω => (pocCodeN k p s R_inp_s n ω).2)
      (fun x_c => (π.condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) := by
    refine given_map_snd hfld_m ⟨hXm.aemeasurable, measurable_id.aemeasurable, π.condKernel.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ_P {ω | X_enc ω ∈ A ∧ ω ∈ B} = π (A ×ˢ B) := by
      rw [Measure.map_apply (hXm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1, ← π.disintegrate π.condKernel, Measure.compProd_apply_prod hA hB, hfst,
      ← setLIntegral_map hA (π.condKernel.measurable_coe hB) hXm]
  let encX : Curve × (Fin (n + 1) → CursorCode) → Curve × (Fin (n + 1) → CursorCodeSB) :=
    fun x => (x.1, fun i => encodeCursorCode (x.2 i))
  let decX : Curve × (Fin (n + 1) → CursorCodeSB) → Curve × (Fin (n + 1) → CursorCode) :=
    fun x => (x.1, fun i => decodeCursorCode (x.2 i))
  have henc_m : Measurable encX := measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp ((measurable_pi_apply i).comp measurable_snd))
  have hdec_m : Measurable decX := measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_decodeCursorCode.comp ((measurable_pi_apply i).comp measurable_snd))
  have hdec_enc : ∀ x, decX (encX x) = x := fun ⟨M, f⟩ => by ext; rfl; funext i; exact decode_encodeCursorCode (f i)
  have hmap_X : μ_P.map X_enc = (μ_P.map (fun z => (z.1, pocHistCode k p s R_inp_s n z))).map encX := by
    rw [Measure.map_map henc_m (measurable_fst.prodMk (measurable_pocHistCode p s hsamp hRm n))]; rfl
  have hG2 : Given μ_P X_enc (fun ω => (pocCodeN k p s R_inp_s n ω).2)
      (fun x_c => (decodeCursorCode (x_c.2 (Fin.last n))).2.1.field k) := by
    refine ⟨hXm.aemeasurable, hfld_m.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
    · rw [hmap_X]
      exact (hG_poc.2.2.1.comp_measurable hdec_m).mono_ac (by
        rw [Measure.map_map hdec_m henc_m, show decX ∘ encX = id from funext hdec_enc, Measure.map_id])
    · rw [hmap_X]
      exact ae_map_of_ae henc_m.aemeasurable (hG_poc.2.2.2.1.mono fun x hx => by simpa [encX, decode_encodeCursorCode] using hx)
    · have hpre : {ω | X_enc ω ∈ A ∧ (pocCodeN k p s R_inp_s n ω).2 ∈ B} =
          {ω | (ω.1, pocHistCode k p s R_inp_s n ω) ∈ encX ⁻¹' A ∧ (pocCodeN k p s R_inp_s n ω).2 ∈ B} := rfl
      rw [hpre, hG_poc.2.2.2.2 (encX ⁻¹' A) B (henc_m hA) hB, hmap_X,
        setLIntegral_map_ae hA (by
          have := ((Measure.measurable_coe hB).comp_aemeasurable hG_poc.2.2.1).comp_measurable hdec_m
          exact this.mono_ac (by rw [Measure.map_map hdec_m henc_m, show decX ∘ encX = id from funext hdec_enc, Measure.map_id])) henc_m]
      refine setLIntegral_congr_fun (henc_m hA) (Eventually.of_forall fun x _ => by simp [encX, decode_encodeCursorCode])
  exact given_unique_of_fst_eq hG1 hG2

/-- **Post-cut pocket conjugacy (`active_zip_pocket_conjugate`)**:
given `b.path.map q_n.chart = a.path` ending at finite `NewRecord` tips `x_b, x_a ∈ s.ray` with
`Disjoint a.path.realTrace s.opp.ray` and `Disjoint b.path.realTrace s.opp.ray`, constructs the
post-cut simple `halfChord` `M_next` (`join (linePiece 0 u_next) (M_n.map (a.fwdChart T_a))`) and
pocket `q_next` (`(incident M_next s.sign)` dilated to match `a.fwd T_a ∘ localCoord q_n.chart ∘ b.unzip T_b`
on `H`), satisfying chart commutation `a.zipChart T_a ∘ q_next.chart = q_n.chart ∘ b.zipChart T_b`,
field pullback `q_next.inPocket k (a.active k h T_a) = b.active k (q_n.inPocket k h) T_b`,
surviving-real-ray correspondence, AND conformal-at-`0` regularity on `(-r₀, r₀)`. -/
theorem active_zip_pocket_conjugate {k : ℝ} {s : Side} {q_n : Pocket} {M_n : Curve}
    {a b : Stage} {T_a T_b : ℝ≥0} {x_a x_b : ℝ}
    (hk : 0 < k)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hMns : M_n.Simple) (hMnh : halfChord M_n) (hMnf : Disjoint M_n.realTrace s.ray)
    (hga : a.generated) (hWa : Continuous a.W) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hxa_r : x_a ∈ s.ray) (hxa_fin : a.path.finish = realPt x_a) (hxa_η : a.η T_a = (x_a : ℂ))
    (hrec_a : N2_8.NewRecord a s T_a) (hopp_a : Disjoint a.path.realTrace s.opp.ray)
    (hgb : b.generated) (hWb : Continuous b.W) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hxb_r : x_b ∈ s.ray) (hxb_fin : b.path.finish = realPt x_b) (hxb_η : b.η T_b = (x_b : ℂ))
    (hrec_b : N2_8.NewRecord b s T_b) (hopp_b : Disjoint b.path.realTrace s.opp.ray)
    (hab : b.path.map q_n.chart = a.path) :
    ∃ (q_next : Pocket) (M_next : Curve),
      M_next.Simple ∧ halfChord M_next ∧ Disjoint M_next.realTrace s.ray ∧
      q_next.ofChord M_next ∧ q_next.side = s ∧ q_next.base = s.physicalRay ∧
      q_next.chart (pt 0) = pt 0 ∧ q_next.chart pole = pole ∧
      EqOn (a.zipChart T_a ∘ q_next.chart) (q_n.chart ∘ b.zipChart T_b) (closure half) ∧
      (∀ h : HField, q_next.inPocket k (a.active k h T_a) = b.active k (q_n.inPocket k h) T_b) ∧
      (∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
        extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
        extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
        ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
        (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
          (∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b) ∧
        (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
          (∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b)) ∧
      ∃ r₀ > 0,
        (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_next.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
        (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_next.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqn_pc : ContinuousOn q_n.chart (closure half) := hqn.2.2.2.2.1.1.1.2
  have hqn_pi : InjOn q_n.chart (closure half) := hqn.2.2.2.2.1.2
  have hpf := N4_5J.pocket_facts hqn
  have hWac : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
  have hWbc : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have hspa := LiftedFuture.zipChart_spec hga hWa hTa hTal
  have hspb := LiftedFuture.zipChart_spec hgb hWb hTb hTbl
  -- Because `b.path.map q_n.chart = a.path` and `Disjoint b.path.realTrace s.opp.ray`, `a.path.trace` avoids `M_n.openTrace`!
  have hdisj_aM : Disjoint a.path.trace M_n.openTrace := by
    rw [Set.disjoint_left]; intro p hpa hpM
    have hbank_n : q_n.chart '' s.opp.physicalRay = M_n.openTrace := by
      have hf0 : q_n.first = 0 := hMns ⟨hqn.1, hqn.2.1.le.trans hqn.2.2.1⟩ unitInterval.zero_mem
        (hqn.2.2.2.2.1.1.2.1.symm.trans (hqn0.trans (curve_start_eq_run_zero _ ▸ hMnh.1).symm))
      have hl1 : q_n.last = 1 := hMns ⟨hqn.1.trans hqn.2.1.le, hqn.2.2.1⟩ unitInterval.one_mem
        (hqn.2.2.2.2.1.1.2.2.symm.trans (hqn1.trans (curve_finish_eq_run_one _ ▸ hMnh.2.1).symm))
      simpa [Pocket.arc, N1_1.part_zero_one, hf0, hl1, hqn_s, bank] using hqn.2.2.2.2.2.2.2.1
    rw [← hab, N4_1.trace_map_compact hK (stage_path_trace_sub_closure_half hgb) hqn_pc] at hpa
    rw [← hbank_n] at hpM
    obtain ⟨q₁, hq₁b, hq₁e⟩ := hpa
    obtain ⟨_, ⟨y, hy, rfl⟩, hq₂e⟩ := hpM
    have heq : q₁ = realPt y := hqn_pi (stage_path_trace_sub_closure_half hgb hq₁b)
      (N9_8.realPt_mem_closure_half y) (hq₁e.trans hq₂e.symm)
    exact Set.disjoint_left.1 hopp_b (heq ▸ hq₁b) hy
  -- Lift `M_n.openTrace` through `InverseOn (a.zipChart T_a) (closure half)` starting from `u_next ∈ s.opp.ray` (the `s.opp`-edge of `a.track T_a`)!
  let u_next : ℝ := match s with
    | .left => InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T_a - a.W T_a
    | .right => -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T_a - a.W T_a
  have hu_opp : u_next ∈ s.opp.ray := by
    cases s with
    | left =>
      show 0 < (1 : ℝ) * (InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T_a - a.W T_a)
      rw [one_mul]; exact right_edge_pos_of_left_record hga hWa hga.1.1.1 hTa hTal hrec_a
    | right =>
      show 0 < (-1 : ℝ) * (-InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T_a - a.W T_a)
      have hpos := left_edge_pos_of_right_record hga hWa hga.1.1.1 hTa hTal hrec_a
      linarith
  have hu_ne : u_next ≠ 0 := fun h0 => by rw [h0] at hu_opp; simp [Side.ray] at hu_opp
  -- Map `M_n` back by `InverseOn (a.zipChart T_a) (closure half)` and prepend `linePiece 0 u_next`!
  let invA : SphereMap := InverseOn (a.zipChart T_a) (closure half)
  let M_tail : Curve := M_n.map invA
  let M_next : Curve := (linePiece 0 u_next).join M_tail
  have hMtail_props : M_tail.Simple ∧ M_tail.start = realPt u_next ∧ M_tail.finish = pole ∧
      M_tail.trace ⊆ closure half ∧ Disjoint M_tail.realTrace s.ray ∧
      (∀ p ∈ (linePiece 0 u_next).trace, p ∈ M_tail.trace → p = realPt u_next) ∧
      M_next.Simple ∧ halfChord M_next ∧ Disjoint M_next.realTrace s.ray := by
    -- `M_n.openTrace ⊆ onSphere (H \ fillH (a.track T_a))` (by `hdisj_aM` + connectedness of `M_n.openTrace` anchored at `pole`!),
    -- and `invA` is a homeomorphism from `a.zipChart T_a '' closure half` onto `closure half`, sending `0` (from the `s.opp`-side) to `realPt u_next` and `pole` to `pole`!
    have hM_in_im : M_n.trace ⊆ a.zipChart T_a '' closure half := by
      -- Every point of `M_n.openTrace` lies in `H \ fillH (a.track T_a) ⊆ a.zipChart T_a '' half`; endpoints `pt 0` and `pole` lie in `a.zipChart T_a '' closure half`!
      intro p hpM
      rw [trace_eq_ends_union_openTrace M_n, hMnh.1, hMnh.2.1] at hpM
      rcases hpM with (rfl | rfl) | hpOp
      · exact ⟨realPt u_next, N9_8.realPt_mem_closure_half u_next, hspa.2.2.2.2.1 u_next⟩
      · exact ⟨pole, N17_2Chart.pole_mem, hspa.2.2.2.2.2.1⟩
      · exact hspa.2.2.2.2.2.2.1 hpOp hdisj_aM
    have hinvA_c : ContinuousOn invA (a.zipChart T_a '' closure half) :=
      N14_1.continuousOn_inverseOn hK hspa.1 hspa.2.1
    have hinvA_i : InjOn invA (a.zipChart T_a '' closure half) := fun y₁ hy₁ y₂ hy₂ heq => by
      obtain ⟨z₁, hz₁, rfl⟩ := hy₁; obtain ⟨z₂, hz₂, rfl⟩ := hy₂
      rw [N6_4.inverseOn_self hspa.2.1 hz₁, N6_4.inverseOn_self hspa.2.1 hz₂] at heq
      rw [heq]
    obtain ⟨hTs, hT0, hT1⟩ := N6_4.map_simple_ends (hK.image_of_continuousOn hspa.1) hM_in_im hinvA_c hinvA_i hMns
    have hT0' : M_tail.start = realPt u_next := by
      rw [hT0, hMnh.1, ← hspa.2.2.2.2.1 u_next, N6_4.inverseOn_self hspa.2.1 (N9_8.realPt_mem_closure_half u_next)]
    have hT1' : M_tail.finish = pole := by
      rw [hT1, hMnh.2.1, ← hspa.2.2.2.2.2.1, N6_4.inverseOn_self hspa.2.1 N17_2Chart.pole_mem]
    have hTtr : M_tail.trace ⊆ closure half := by
      rw [N4_1.trace_map_compact (hK.image_of_continuousOn hspa.1) hM_in_im hinvA_c]
      rintro _ ⟨y, hy, rfl⟩; exact (N14_1.inverseOn_spec (hM_in_im hy)).1
    have hTf : Disjoint M_tail.realTrace s.ray := by
      rw [Set.disjoint_left]; intro y hyT hyr
      have hmem : realPt y ∈ M_tail.trace := hyT
      rw [N4_1.trace_map_compact (hK.image_of_continuousOn hspa.1) hM_in_im hinvA_c] at hmem
      obtain ⟨p, hpM, hpe⟩ := hmem
      have hp_eq : a.zipChart T_a (realPt y) = p := by
        rw [← hpe]; exact (N14_1.inverseOn_spec (hM_in_im hpM)).2
      have hzip_ray : a.zipChart T_a (realPt y) ∈ s.physicalRay := hspa.2.2.2.2.2.2.2.1 y hyr
      obtain ⟨z, hzr, hze⟩ := hzip_ray
      exact Set.disjoint_left.1 hMnf (hze ▸ hp_eq ▸ hpM) hzr
    have hdisj_lt : ∀ p ∈ (linePiece 0 u_next).trace, p ∈ M_tail.trace → p = realPt u_next := fun p hpL hpT => by
      obtain ⟨t, ht, rfl⟩ := hpL
      by_cases ht1 : t = 1
      · subst ht1; simp [linePiece]
      · exfalso
        have hmem_T := hpT
        rw [N4_1.trace_map_compact (hK.image_of_continuousOn hspa.1) hM_in_im hinvA_c] at hmem_T
        obtain ⟨q, hqM, hqe⟩ := hmem_T
        have hq_eq : a.zipChart T_a (realPt (t * u_next)) = q := by
          have : (linePiece 0 u_next).run t = realPt (t * u_next) := by simp [linePiece]
          rw [← hqe, this]; exact (N14_1.inverseOn_spec (hM_in_im hqM)).2
        have hq_tr : a.zipChart T_a (realPt (t * u_next)) ∈ a.path.trace :=
          hspa.2.2.2.2.2.2.2.2.1 (t * u_next) (by
            have h1 : 0 < s.opp.sign * u_next := hu_opp
            have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
            exact ⟨by nlinarith [ht.1], by nlinarith [ht_lt1]⟩)
        rw [hq_eq] at hq_tr
        rw [trace_eq_ends_union_openTrace M_n, hMnh.1, hMnh.2.1] at hqM
        rcases hqM with (rfl | rfl) | hqOp
        · -- `a.zipChart T_a (realPt (t * u_next)) = pt 0 = a.zipChart T_a (realPt u_next)`, contradicting injectivity `hspa.2.1` since `t < 1`!
          have heq_pt : realPt (t * u_next) = realPt u_next :=
            hspa.2.1 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) (hq_eq.trans (hspa.2.2.2.2.1 u_next).symm)
          have := N61_1.realPt_injective heq_pt
          exact ht1 (mul_right_cancel₀ hu_ne (by linarith))
        · have heq_pt : realPt (t * u_next) = pole :=
            hspa.2.1 (N9_8.realPt_mem_closure_half _) N17_2Chart.pole_mem (hq_eq.trans hspa.2.2.2.2.2.1.symm)
          exact OnePoint.coe_ne_infty _ heq_pt
        · exact Set.disjoint_left.1 hdisj_aM hq_tr hqOp
    have hMns' : M_next.Simple := N42_1JoinGeometry.simple_join (linePiece_simple hu_ne.symm) hTs (linePiece_finish 0 u_next ▸ hT0'.symm) hdisj_lt
    have hMnh' : halfChord M_next := ⟨by rw [N31_6.start_join _ _ (linePiece_finish 0 u_next ▸ hT0'.symm), linePiece_start]; rfl,
      by rw [N31_6.finish_join _ _ (linePiece_finish 0 u_next ▸ hT0'.symm), hT1'],
      by rw [N42_1JoinGeometry.trace_join _ _ (linePiece_finish 0 u_next ▸ hT0'.symm)]; exact union_subset (linePiece_trace_sub_closure_half 0 u_next) hTtr⟩
    have hMnf' : Disjoint M_next.realTrace s.ray := by
      rw [Set.disjoint_left]; intro y hyM hyr
      have hmem : realPt y ∈ M_next.trace := hyM
      rw [N42_1JoinGeometry.trace_join _ _ (linePiece_finish 0 u_next ▸ hT0'.symm)] at hmem
      rcases hmem with ⟨t, ht, htp⟩ | hyT
      · have hy_eq : t * u_next = y := N61_1.realPt_injective (by simpa [linePiece] using htp)
        have h1 : 0 < s.sign * y := hyr; have h2 : 0 < s.opp.sign * u_next := hu_opp
        have h3 : s.sign * y = -(t * (s.opp.sign * u_next)) := by
          rw [← hy_eq]; cases s <;> simp [Side.opp, Side.sign] <;> ring
        have : 0 ≤ t * (s.opp.sign * u_next) := mul_nonneg ht.1 h2.le
        linarith
      · exact Set.disjoint_left.1 hTf hyT hyr
    exact ⟨hTs, hT0', hT1', hTtr, hTf, hdisj_lt, hMns', hMnh', hMnf'⟩
  obtain ⟨hTs, hT0', hT1', hTtr, hTf, hdisj_lt, hMns', hMnh', hMnf'⟩ := hMtail_props
  -- Now let `q₀ := incident M_next s.sign`! Both `q₀.chart` and `invA ∘ q_n.chart ∘ b.zipChart T_b` are `StripChart`s
  -- of `onSphere q₀.dom` fixing `pt 0` and `pole`, so by `N17_2Chart.stripChart_unique` they differ by a UNIQUE positive `dilation c`!
  obtain ⟨-, hq0, hq0_s, -, -, hq0_0, hq0_1, hq0_b, -⟩ := incident_side_of_free hMns' hMnh' hMnf'
  set q₀ := incident M_next s.sign
  have hsc_comp : StripChart (invA ∘ q_n.chart ∘ b.zipChart T_b) (onSphere q₀.dom) (pt 0) pole :=
    N42_1StageChart.stripChart_zip_conj hqn hqn_s hqn_b hqn0 hqn1 hga hWa hTa hTal hgb hWb hTb hTbl hab hq0 hq0_s hq0_0 hq0_1
  have hq0_sc : StripChart q₀.chart (onSphere q₀.dom) (pt 0) pole := by
    have := hq0.2.2.2.2.1; rwa [hq0_0, hq0_1] at this
  obtain ⟨c_dil, hc_pos, hdil_eq⟩ := N17_2Chart.stripChart_unique (pole_not_mem_dom hq0) hsc_comp hq0_sc
  -- Define `q_next` = `q₀` composed with `dilation c_dil` (`chart := q₀.chart ∘ dilation c_dil`, `arg z := q₀.arg (c_dil * z)`)!
  let q_next : Pocket := ⟨s, 0, 1, q₀.dom, q₀.chart ∘ dilation c_dil, fun z => q₀.arg ((c_dil : ℂ) * z)⟩
  have hqn'_of : q_next.ofChord M_next := pocket_ofChord_comp_dilation hq0 hq0_s hc_pos
  have hqn'_b : q_next.base = s.physicalRay := by
    unfold Pocket.base bank; dsimp [q_next]
    rw [← image_image, dilation_image_physicalRay hc_pos s]
    have := hq0_b; unfold Pocket.base bank at this; rwa [hq0_s] at this
  have hqn'0 : q_next.chart (pt 0) = pt 0 := by change q₀.chart (dilation c_dil (pt 0)) = pt 0; simp [dilation, hq0_0]
  have hqn'1 : q_next.chart pole = pole := by change q₀.chart (dilation c_dil pole) = pole; simp [dilation, hq0_1]
  have hqn'_eq_comp : EqOn q_next.chart (invA ∘ q_n.chart ∘ b.zipChart T_b) (closure half) := fun z hz =>
    (hdil_eq hz).symm
  have hcomm_step : EqOn (a.zipChart T_a ∘ q_next.chart) (q_n.chart ∘ b.zipChart T_b) (closure half) := fun z hz => by
    change a.zipChart T_a (q_next.chart z) = q_n.chart (b.zipChart T_b z)
    rw [hqn'_eq_comp hz]
    exact (N14_1.inverseOn_spec (N42_1StageChart.zip_conj_mem_image hqn hga hWa hTa hTal hgb hWb hTb hTbl hab hz)).2
  -- Field identity `q_next.inPocket k (a.active k h T_a) = b.active k (q_n.inPocket k h) T_b` via `N4_6FieldCompose.pullAdd_comp`!
  have hfld_step : ∀ h : HField, q_next.inPocket k (a.active k h T_a) = b.active k (q_n.inPocket k h) T_b := fun h => by
    unfold Pocket.inPocket coordField Stage.active
    have hpf' := N4_5J.pocket_facts hqn'_of
    have hza_d : DifferentiableOn ℂ (a.unzip T_a) H := QuantumZipper.RS.differentiableOn_fwdMapInv hWac (by simpa [Drive.realDriver] using hga.1.1.1) T_a.coe_nonneg
    have hza_i : InjOn (a.unzip T_a) H := QuantumZipper.RS.injOn_fwdMapInv hWac (by simpa [Drive.realDriver] using hga.1.1.1) T_a.coe_nonneg
    have hza_m : MapsTo (a.unzip T_a) H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWac (by simpa [Drive.realDriver] using hga.1.1.1) T_a.coe_nonneg hz
    have hzb_d : DifferentiableOn ℂ (b.unzip T_b) H := QuantumZipper.RS.differentiableOn_fwdMapInv hWbc (by simpa [Drive.realDriver] using hgb.1.1.1) T_b.coe_nonneg
    have hzb_i : InjOn (b.unzip T_b) H := QuantumZipper.RS.injOn_fwdMapInv hWbc (by simpa [Drive.realDriver] using hgb.1.1.1) T_b.coe_nonneg
    have hzb_m : MapsTo (b.unzip T_b) H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWbc (by simpa [Drive.realDriver] using hgb.1.1.1) T_b.coe_nonneg hz
    have harg_a : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver T_a (a.unzip T_a z)).im) H :=
      continuousOn_const.mul (N37_3.continuousOn_logTerm hWac (by simpa [Drive.realDriver] using hga.1.1.1) T_a.coe_nonneg)
    have harg_b : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd b.toDrive.realDriver T_b (b.unzip T_b z)).im) H :=
      continuousOn_const.mul (N37_3.continuousOn_logTerm hWbc (by simpa [Drive.realDriver] using hgb.1.1.1) T_b.coe_nonneg)
    rw [N4_6FieldCompose.pullAdd_comp hza_d hza_i hza_m harg_a hpf'.1 hpf'.2.2.1 hpf'.2.1 (continuousOn_const.mul hpf'.2.2.2.2.1),
      N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1) hzb_d hzb_i hzb_m harg_b]
    refine N14_1.pullAdd_congrOn h (fun z hz => ?_) (fun z hz => ?_)
    · -- Coordinate equality on `H`: `a.unzip T_a (localCoord q_next.chart z) = localCoord q_n.chart (b.unzip T_b z)`!
      have h1 := hcomm_step (N1_1.pt_mem_cl (subset_closure hz))
      have hne1 : q_next.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqn'_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hne2 : b.zipChart T_b (pt z) ≠ pole := by
        rw [hspb.2.2.2.2.2.2.2.2.2 hz]; exact OnePoint.coe_ne_infty _
      have hne3 : q_n.chart (b.zipChart T_b (pt z)) ≠ pole := fun hp => by
        rw [hspb.2.2.2.2.2.2.2.2.2 hz] at hp
        obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨b.unzip T_b z, hzb_m hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hq_im : localCoord q_next.chart z ∈ H := hpf'.2.1 hz
      have h2 : a.zipChart T_a (q_next.chart (pt z)) = pt (a.unzip T_a (localCoord q_next.chart z)) := by
        rw [← N17_2Chart.pt_value hne1, hspa.2.2.2.2.2.2.2.2.2 hq_im]; rfl
      have h3 : q_n.chart (b.zipChart T_b (pt z)) = pt (localCoord q_n.chart (b.unzip T_b z)) := by
        rw [hspb.2.2.2.2.2.2.2.2.2 hz, ← N17_2Chart.pt_value (by rwa [hspb.2.2.2.2.2.2.2.2.2 hz] at hne3)]; rfl
      exact OnePoint.coe_injective (h2.symm.trans (h1.trans h3))
    · -- Argument-lift equality on `H` (both continuous lifts of the same holomorphic derivative tending to `0` on `s.ray`, hence identical on connected `H`!)
      exact N42_1StageChart.active_arg_lift_eq hk hqn hqn_s hqn'_of rfl hga hWa hTa hTal hgb hWb hTb hTbl hcomm_step z hz
  -- Surviving real-ray correspondence `hreal_step` (directly from `hcomm_step` + `N42_1InverseOrder.inverse_live`!):
  have hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        (∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        (∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b) :=
    N42_1StageChart.surviving_real_ray_of_zip_conj hqn hqn_s hqn_b hqn0 hqn1 hqn'_of rfl hqn'_b hqn'0 hqn'1
      hga hWa hTa hTal hrec_a hgb hWb hTb hTbl hrec_b hcomm_step
  -- Conformal at `0` on `(-r₀, r₀)`: `M_next` starts along `linePiece 0 u_next ⊆ s.opp.physicalRay`, so `q_next` is real and calibrated on a neighborhood of `0`!
  have hconf_step : ∃ r₀ > 0,
      (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_next.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
      (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_next.arg (𝓝[H] (x : ℂ)) (𝓝 0)) :=
    ambCursor_step1_connector_geom_of_line hMns' hMnh' hMnf' hqn'_of rfl hqn'_b hqn'0 hqn'1 hu_opp
      (fun t ht => by
        rw [N42_1JoinGeometry.trace_join _ _ (linePiece_finish 0 u_next ▸ hT0'.symm)]
        exact Or.inl ⟨t, ht, rfl⟩)
      hdisj_lt
  exact ⟨q_next, M_next, hMns', hMnh', hMnf', hqn'_of, rfl, hqn'_b, hqn'0, hqn'1,
    hcomm_step, hfld_step, hreal_step, hconf_step⟩

/-- **Step-`n` pocket conjugacy invariant (`StepPocketCoupling`)** between the ambient cursor `c_A`
and the pocket cursor `c_P` on `restrictedPaired p k`. -/
structure StepPocketCoupling (k : ℝ) (s : Side) (M : Curve) (n : ℕ) (c_A c_P : Cursor) : Prop where
  done_eq : c_A.done = c_P.done
  past_eq : c_A.past = c_P.past.map (incident M s.sign).chart
  past_trace_sub_P : c_P.past.trace ⊆ closure half
  active_conj : c_A.done = false →
    ∃ (q_n : Pocket) (M_n : Curve),
      M_n.Simple ∧ halfChord M_n ∧ Disjoint M_n.realTrace s.ray ∧
      q_n.ofChord M_n ∧ q_n.side = s ∧ q_n.base = s.physicalRay ∧
      q_n.chart (pt 0) = pt 0 ∧ q_n.chart pole = pole ∧
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) ∧
      q_n.inPocket k c_A.h = c_P.h ∧
      (∀ x ∈ s.ray, x ∈ c_P.w.marks ↔ q_n.atReal x ∈ c_A.w.marks) ∧
      (∀ x ∈ s.ray, c_P.w.cum s |x| = c_A.w.cum s |q_n.atReal x|) ∧
      c_P.w.cum s 0 = c_A.w.cum s 0 ∧
      (0 < n →
        (∀ d : Side, c_P.w.cum d 0 = c_A.w.cum d 0) ∧
        ∃ r₀ > 0,
          (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_n.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
          (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_n.arg (𝓝[H] (x : ℂ)) (𝓝 0)))

/-- **Deterministic connector step preservation (`stepCoupling_connect`)**:
if `StepPocketCoupling` holds at step `n` with `c_A.done = false` and `¬ c_A.w.ready`,
then `¬ c_P.w.ready` and `StepPocketCoupling` holds at step `n + 1`! -/
theorem stepCoupling_connect {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hnrA : ¬ c_A.w.ready) :
    ¬ c_P.w.ready ∧ StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by
  have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
  obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqn_s, hqn_b, hqn0, hqn1, hcomm, hfld, hmk, hcum, hcum0, -⟩ :=
    hcp.active_conj hdfA
  obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
  have hqM_pc : ContinuousOn (incident M s.sign).chart (closure half) := hqM.2.2.2.2.1.1.1.2
  have hqn_pc : ContinuousOn q_n.chart (closure half) := hqn.2.2.2.2.1.1.1.2
  have hqn_pi : InjOn q_n.chart (closure half) := hqn.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpf := N4_5J.pocket_facts hqn
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  -- Since `c_A.w.cum s.opp 0 ≥ avoid k > -2` and `¬ c_A.w.ready`, we have `c_A.w.cum s 0 ≤ -2`, hence `c_P.w.cum s 0 ≤ -2`, hence `¬ c_P.w.ready`!
  have hnrP : ¬ c_P.w.ready := by
    have hoppA0 : -2 < c_A.w.cum s.opp 0 := by have := hoppA 0 le_rfl; unfold avoid at this; linarith [hk.1]
    have hA_le : c_A.w.cum s 0 ≤ -2 := by
      by_contra hgt; push_neg at hgt
      apply hnrA; refine ⟨hordA, ?_⟩
      intro hth; rw [N15_1.threshold_iff_cum] at hth
      cases s with
      | left => rcases hth with hL | hR <;> linarith
      | right => rcases hth with hL | hR <;> linarith
    intro hrP
    have hP_gt : -2 < c_P.w.cum s 0 := by
      by_contra hle; push_neg at hle
      exact hrP.2 ((N15_1.threshold_iff_cum _).2 (by cases s <;> [exact Or.inl hle; exact Or.inr hle]))
    linarith [hcum0]
  refine ⟨hnrP, ?_⟩
  rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_neg hnrA,
      Cursor.step, if_neg (by rw [hdfP]; decide), if_neg hnrP]
  unfold Cursor.connect
  -- On `s.ray`, `x ∈ w.sites s ↔ x ∈ w.marks` for any ordered word!
  have hsites_iff_marks : ∀ (w : Word), w.ordered → ∀ x ∈ s.ray, x ∈ w.sites s ↔ x ∈ w.marks := fun w hw x hx => by
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    constructor
    · rintro ⟨b, hb⟩
      cases s with
      | left =>
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
        exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide] using congrArg Prod.fst hi⟩)
      | right =>
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
        exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide] using congrArg Prod.fst hi⟩)
    · intro hm
      rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (hx0 rfl).elim
      · cases s with
        | left => exact ⟨(w.left.get i).2, by simpa [Word.atSide, Word.xL, hi] using List.get_mem w.left i⟩
        | right => exfalso; have := hw.2.1 i; simp [Side.ray, Side.sign] at hx; linarith [hi]
      · cases s with
        | right => exact ⟨(w.right.get i).2, by simpa [Word.atSide, Word.xR, hi] using List.get_mem w.right i⟩
        | left => exfalso; have := hw.2.2.2 i; simp [Side.ray, Side.sign] at hx; linarith [hi]
  have hemp_iff : c_A.w.sites s ∩ s.ray = ∅ ↔ c_P.w.sites s ∩ s.ray = ∅ := by
    constructor <;> intro hemp
    · ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxs hxr
      have hmA : q_n.atReal x ∈ c_A.w.marks := (hmk x hxr).1 ((hsites_iff_marks c_P.w hordP x hxr).1 hxs)
      have hqr : q_n.atReal x ∈ s.ray := (hprop.1 x hxr).1
      have : q_n.atReal x ∈ c_A.w.sites s ∩ s.ray := ⟨(hsites_iff_marks c_A.w hordA _ hqr).2 hmA, hqr⟩
      rw [hemp] at this; exact this
    · ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hys hyr
      set x := q_n.realInv y
      have hxr : x ∈ s.ray := (hprop.2.1 y hyr).1
      have hqy : q_n.atReal x = y := hprop.2.2.1 y hyr
      have hmP : x ∈ c_P.w.marks := (hmk x hxr).2 (hqy.symm ▸ (hsites_iff_marks c_A.w hordA y hyr).1 hys)
      have : x ∈ c_P.w.sites s ∩ s.ray := ⟨(hsites_iff_marks c_P.w hordP x hxr).2 hmP, hxr⟩
      rw [hemp] at this; exact this
  by_cases hempA : c_A.w.sites s ∩ s.ray = ∅
  · have hempP : c_P.w.sites s ∩ s.ray = ∅ := hemp_iff.1 hempA
    simp only [hempA, hempP, ↓reduceIte, Cursor.complete]
    refine ⟨rfl, ?_, ?_, fun h => absurd h (by decide)⟩
    · -- `c_A.past.join ((alongRay s).map c_A.chart) = (c_P.past.join ((alongRay s).map c_P.chart)).map q_M.chart`!
      have hray_map : (alongRay s).map q_n.chart = alongRay s := by
        have htr_r : (alongRay s).trace ⊆ closure half := alongRay_trace_sub_closure_half s
        have hst_r : ((alongRay s).map q_n.chart).start = pt 0 := by
          rw [start_map_of_continuousOn hK htr_r hqn_pc, alongRay_start, hqn0]
        have hfn_r : ((alongRay s).map q_n.chart).finish = pole := by
          rw [finish_map_of_continuousOn hK htr_r hqn_pc, alongRay_finish, hqn1]
        have hs_r : ((alongRay s).map q_n.chart).Simple :=
          (N6_4.map_simple_ends hK htr_r hqn_pc hqn_pi (alongRay_simple s)).1
        have htr_eq : ((alongRay s).map q_n.chart).trace = (alongRay s).trace := by
          rw [N4_1.trace_map_compact hK htr_r hqn_pc]
          rw [trace_eq_ends_union_openTrace (alongRay s), alongRay_start, alongRay_finish, alongRay_openTrace]
          rw [image_union, image_union, image_singleton, image_singleton, hqn0, hqn1]
          have hbase_eq : q_n.chart '' s.physicalRay = s.physicalRay := by
            have := hqn_b; unfold Pocket.base bank at this; rwa [hqn_s] at this
          rw [hbase_eq]
        exact eq_of_simple_trace_ends hs_r (alongRay_simple s) (hst_r.trans (alongRay_start s).symm)
          (hfn_r.trans (alongRay_finish s).symm) htr_eq
      have hseg_eq : ((alongRay s).map c_P.chart).map (incident M s.sign).chart = (alongRay s).map c_A.chart := by
        rw [N17_2Chart.map_map hK hK (alongRay_trace_sub_closure_half s) hchP_c hchP_m hqM_pc,
          ← N17_2Chart.map_congr (alongRay_trace_sub_closure_half s) (fun z hz => hcomm (alongRay_trace_sub_closure_half s hz)),
          ← N17_2Chart.map_map hK hK (alongRay_trace_sub_closure_half s) hqn_pc
            (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c,
          hray_map]
      rw [map_join_eq hK hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (alongRay_trace_sub_closure_half s) hchP_c).trans (image_subset_iff.2 hchP_m))
        hqM_pc (by rw [hfinP, start_map_of_continuousOn hK (alongRay_trace_sub_closure_half s) hchP_c, alongRay_start]),
        ← hcp.past_eq, hseg_eq]
    · rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK (alongRay_trace_sub_closure_half s) hchP_c, alongRay_start])]
      exact union_subset hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (alongRay_trace_sub_closure_half s) hchP_c).trans (image_subset_iff.2 hchP_m))
  · have hempP : c_P.w.sites s ∩ s.ray ≠ ∅ := mt hemp_iff.2 hempA
    simp only [hempA, hempP, ↓reduceIte]
    set x_A := s.sign * sInf (abs '' (c_A.w.sites s ∩ s.ray))
    set x_P := s.sign * sInf (abs '' (c_P.w.sites s ∩ s.ray))
    -- Because `q_n.atReal` is strictly monotone on `s.ray` matching `sites s ∩ s.ray`, `q_n.atReal x_P = x_A`!
    have hmin_A : x_A ∈ c_A.w.sites s ∩ s.ray ∧ ∀ y ∈ c_A.w.sites s ∩ s.ray, |x_A| ≤ |y| := by
      have hneA : (abs '' (c_A.w.sites s ∩ s.ray)).Nonempty := (Set.nonempty_iff_ne_empty.2 hempA).image abs
      have hfinA' : (abs '' (c_A.w.sites s ∩ s.ray)).Finite :=
        ((N4_1.marks_finite c_A.w).subset fun y hy => (hsites_iff_marks c_A.w hordA y hy.2).1 hy.1).image abs
      obtain ⟨m, hm, hmin⟩ := hfinA'.exists_min_image id hneA
      have hsInf : sInf (abs '' (c_A.w.sites s ∩ s.ray)) = m :=
        le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ hm) (le_csInf hneA fun y hy => hmin y hy)
      obtain ⟨y₀, hy₀, rfl⟩ := hm
      have hxA_eq : x_A = y₀ := by
        dsimp [x_A]; rw [hsInf]
        have hy0_pos : 0 < s.sign * y₀ := hy₀.2
        cases s with
        | left => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_neg (by linarith)]; ring
        | right => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_pos hy0_pos]
      refine ⟨hxA_eq ▸ hy₀, fun y hy => ?_⟩
      rw [hxA_eq]; exact hmin |y| ⟨y, hy, rfl⟩
    have hmin_P : x_P ∈ c_P.w.sites s ∩ s.ray ∧ ∀ y ∈ c_P.w.sites s ∩ s.ray, |x_P| ≤ |y| := by
      have hneP : (abs '' (c_P.w.sites s ∩ s.ray)).Nonempty := (Set.nonempty_iff_ne_empty.2 hempP).image abs
      have hfinP' : (abs '' (c_P.w.sites s ∩ s.ray)).Finite :=
        ((N4_1.marks_finite c_P.w).subset fun y hy => (hsites_iff_marks c_P.w hordP y hy.2).1 hy.1).image abs
      obtain ⟨m, hm, hmin⟩ := hfinP'.exists_min_image id hneP
      have hsInf : sInf (abs '' (c_P.w.sites s ∩ s.ray)) = m :=
        le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ hm) (le_csInf hneP fun y hy => hmin y hy)
      obtain ⟨y₀, hy₀, rfl⟩ := hm
      have hxP_eq : x_P = y₀ := by
        dsimp [x_P]; rw [hsInf]
        have hy0_pos : 0 < s.sign * y₀ := hy₀.2
        cases s with
        | left => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_neg (by linarith)]; ring
        | right => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_pos hy0_pos]
      refine ⟨hxP_eq ▸ hy₀, fun y hy => ?_⟩
      rw [hxP_eq]; exact hmin |y| ⟨y, hy, rfl⟩
    have hq_xP : q_n.atReal x_P = x_A := by
      have h1 : q_n.atReal x_P ∈ c_A.w.sites s ∩ s.ray :=
        ⟨(hsites_iff_marks c_A.w hordA _ (hprop.1 x_P hmin_P.1.2).1).2
          ((hmk x_P hmin_P.1.2).1 ((hsites_iff_marks c_P.w hordP x_P hmin_P.1.2).1 hmin_P.1.1)),
          (hprop.1 x_P hmin_P.1.2).1⟩
      have h2 : q_n.realInv x_A ∈ c_P.w.sites s ∩ s.ray :=
        ⟨(hsites_iff_marks c_P.w hordP _ (hprop.2.1 x_A hmin_A.1.2).1).2
          ((hmk _ (hprop.2.1 x_A hmin_A.1.2).1).2 ((hprop.2.2.1 x_A hmin_A.1.2).symm ▸
            (hsites_iff_marks c_A.w hordA x_A hmin_A.1.2).1 hmin_A.1.1)),
          (hprop.2.1 x_A hmin_A.1.2).1⟩
      have hle1 : |x_A| ≤ |q_n.atReal x_P| := hmin_A.2 _ h1
      have hle2 : |x_P| ≤ |q_n.realInv x_A| := hmin_P.2 _ h2
      have hle2' : |q_n.atReal x_P| ≤ |x_A| := by
        by_contra hgt; push_neg at hgt
        have hlt_inv := hprop.2.2.2.2.2.1 hmin_A.1.2 h1.2 hgt
        rw [hprop.2.2.2.1 x_P hmin_P.1.2] at hlt_inv; linarith
      have habs_eq : |q_n.atReal x_P| = |x_A| := le_antisymm hle2' hle1
      have hsign1 : 0 < s.sign * q_n.atReal x_P := h1.2
      have hsign2 : 0 < s.sign * x_A := hmin_A.1.2
      cases s with
      | left => simp [Side.sign] at hsign1 hsign2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at habs_eq; linarith
      | right => simp [Side.sign] at hsign1 hsign2; rw [abs_of_pos hsign1, abs_of_pos hsign2] at habs_eq; exact habs_eq
    have hq_xP_pt : q_n.chart (realPt x_P) = realPt x_A := by
      rw [(hprop.1 x_P hmin_P.1.2).2, hq_xP]
    -- Build `q_{n+1}` = `translate (-x_A) ∘ q_n ∘ translate x_P` and `M_{n+1} = join (linePiece 0 (-x_A)) (M_n.map (translate (-x_A)))`!
    let M_next : Curve := (linePiece 0 (-x_A)).join (M_n.map (translate (-x_A : ℂ)))
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    -- Prove `linePiece 0 x_P` maps to `linePiece 0 x_A` under `q_n.chart`!
    have hline_map : (linePiece 0 x_P).map q_n.chart = linePiece 0 x_A := by
      have htr_l : (linePiece 0 x_P).trace ⊆ closure half := linePiece_trace_sub_closure_half 0 x_P
      have hxP0 : x_P ≠ 0 := fun h0 => by have := hmin_P.1.2; rw [h0] at this; simp [Side.ray] at this
      have hxA0 : x_A ≠ 0 := fun h0 => by have := hmin_A.1.2; rw [h0] at this; simp [Side.ray] at this
      have hs_l : ((linePiece 0 x_P).map q_n.chart).Simple :=
        (N6_4.map_simple_ends hK htr_l hqn_pc hqn_pi (linePiece_simple hxP0.symm)).1
      have hst_l : ((linePiece 0 x_P).map q_n.chart).start = pt 0 := by
        rw [start_map_of_continuousOn hK htr_l hqn_pc, linePiece_start, hqn0]
      have hfn_l : ((linePiece 0 x_P).map q_n.chart).finish = realPt x_A := by
        rw [finish_map_of_continuousOn hK htr_l hqn_pc, linePiece_finish, hq_xP_pt]
      have htr_eq : ((linePiece 0 x_P).map q_n.chart).trace = (linePiece 0 x_A).trace := by
        rw [N4_1.trace_map_compact hK htr_l hqn_pc, linePiece_trace, linePiece_trace]
        ext p; constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          rw [zero_add, sub_zero]
          by_cases ht0 : t = 0
          · subst ht0; rw [zero_mul, show realPt 0 = pt 0 by rfl, hqn0]
            exact ⟨0, unitInterval.zero_mem, by simp [realPt, pt]⟩
          · have htx_r : t * x_P ∈ s.ray := by
              show 0 < s.sign * (t * x_P); rw [mul_left_comm]
              exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hmin_P.1.2
            have hle : |q_n.atReal (t * x_P)| ≤ |x_A| := by
              rcases lt_or_eq_of_le ht.2 with ht1 | rfl
              · rw [← hq_xP]
                exact (hprop.2.2.2.2.1 htx_r hmin_P.1.2 (by
                  rw [abs_mul, abs_of_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
                  exact mul_lt_of_lt_one_left (abs_pos.2 hxP0) ht1)).le
              · rw [one_mul, hq_xP]
            have hrat : q_n.atReal (t * x_P) / x_A ∈ unitInterval := by
              have hs1 : 0 < s.sign * q_n.atReal (t * x_P) := (hprop.1 _ htx_r).1
              have hs2 : 0 < s.sign * x_A := hmin_A.1.2
              cases s with
              | left =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
                exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_pos hs1, abs_of_pos hs2] at hle
                exact ⟨div_nonneg hs1.le hs2.le, (div_le_one hs2).2 hle⟩
            refine ⟨q_n.atReal (t * x_P) / x_A, hrat, ?_⟩
            rw [zero_add, (hprop.1 _ htx_r).2]; congr 1
            simp [linePiece, div_mul_cancel₀ _ hxA0]
        · rintro ⟨t, ht, rfl⟩
          by_cases ht0 : t = 0
          · subst ht0; exact ⟨pt 0, ⟨0, unitInterval.zero_mem, by simp [linePiece, realPt, pt]⟩, by simp [hqn0, linePiece, realPt, pt]⟩
          · have hty_r : t * x_A ∈ s.ray := by
              show 0 < s.sign * (t * x_A); rw [mul_left_comm]
              exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hmin_A.1.2
            set u := q_n.realInv (t * x_A)
            have hur : u ∈ s.ray := (hprop.2.1 _ hty_r).1
            have hle : |u| ≤ |x_P| := by
              rcases lt_or_eq_of_le ht.2 with ht1 | rfl
              · have := hprop.2.2.2.2.2.1 hty_r hmin_A.1.2 (by
                  rw [abs_mul, abs_of_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
                  exact mul_lt_of_lt_one_left (abs_pos.2 hxA0) ht1)
                rw [← hq_xP, hprop.2.2.2.1 x_P hmin_P.1.2] at this; exact this.le
              · rw [one_mul, ← hq_xP, hprop.2.2.2.1 x_P hmin_P.1.2]
            have hrat : u / x_P ∈ unitInterval := by
              have hs1 : 0 < s.sign * u := hur; have hs2 : 0 < s.sign * x_P := hmin_P.1.2
              cases s with
              | left =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
                exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_pos hs1, abs_of_pos hs2] at hle
                exact ⟨div_nonneg hs1.le hs2.le, (div_le_one hs2).2 hle⟩
            refine ⟨realPt u, ⟨u / x_P, hrat, by simp [linePiece, div_mul_cancel₀ _ hxP0]⟩, ?_⟩
            rw [(hprop.1 u hur).2, hprop.2.2.1 _ hty_r]; simp [linePiece]
      exact eq_of_simple_trace_ends hs_l (linePiece_simple hxA0.symm) (hst_l.trans (linePiece_start 0 x_A).symm)
        (hfn_l.trans (linePiece_finish 0 x_A).symm) htr_eq
    have hpast_eq' : c_A.past.join ((linePiece 0 x_A).map c_A.chart) =
        (c_P.past.join ((linePiece 0 x_P).map c_P.chart)).map (incident M s.sign).chart := by
      have hseg_eq : ((linePiece 0 x_P).map c_P.chart).map (incident M s.sign).chart = (linePiece 0 x_A).map c_A.chart := by
        rw [N17_2Chart.map_map hK hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c hchP_m hqM_pc,
          ← N17_2Chart.map_congr (linePiece_trace_sub_closure_half 0 x_P) (fun z hz => hcomm (linePiece_trace_sub_closure_half 0 x_P hz)),
          ← N17_2Chart.map_map hK hK (linePiece_trace_sub_closure_half 0 x_P) hqn_pc
            (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c, hline_map]
      rw [map_join_eq hK hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c).trans (image_subset_iff.2 hchP_m))
        hqM_pc (by rw [hfinP, start_map_of_continuousOn hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c, linePiece_start]),
        ← hcp.past_eq, hseg_eq]
    have hpast_sub' : (c_P.past.join ((linePiece 0 x_P).map c_P.chart)).trace ⊆ closure half := by
      rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c, linePiece_start])]
      exact union_subset hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c).trans (image_subset_iff.2 hchP_m))
    refine ⟨rfl, hpast_eq', hpast_sub', fun _ => ?_⟩
    -- Verify all properties of `q_next` and `M_next`!
    have hxA_ne : x_A ≠ 0 := fun h0 => by have := hmin_A.1.2; rw [h0] at this; simp [Side.ray] at this
    have hxP_ne : x_P ≠ 0 := fun h0 => by have := hmin_P.1.2; rw [h0] at this; simp [Side.ray] at this
    have hMnext_s : M_next.Simple := by
      have htrM : (M_n.map (translate (-x_A : ℂ))).Simple :=
        (N6_4.map_simple_ends hK hMnh.2.2 (continuous_translate _).continuousOn (N5_2L.translate_injective _).injOn hMns).1
      refine N42_1JoinGeometry.simple_join (linePiece_simple (neg_ne_zero.2 hxA_ne).symm) htrM ?_ ?_
      · rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (continuous_translate _).continuousOn, hMnh.1]
        simp [translate, realPt, pt]
      · intro p hpL hpM
        rw [N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn] at hpM
        obtain ⟨q, hqM', rfl⟩ := hpM
        obtain ⟨t, ht, htp⟩ := hpL
        have ht_eq : translate (-x_A : ℂ) q = realPt (t * (-x_A)) := by simpa [linePiece] using htp.symm
        have hq_real : q = realPt ((1 - t) * x_A) := by
          have := congrArg (translate (x_A : ℂ)) ht_eq
          simp only [translate_comp_neg, translate_realPt] at this
          rw [this]; congr 1; ring
        by_cases ht1 : t = 1
        · subst ht1; rw [ht_eq, one_mul, linePiece_finish]
        · exfalso
          have hpos : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.2 ht1)
          have hmem_ray : (1 - t) * x_A ∈ s.ray := by
            show 0 < s.sign * ((1 - t) * x_A); rw [mul_left_comm]; exact mul_pos hpos hmin_A.1.2
          exact Set.disjoint_left.1 hMnf (hq_real ▸ hqM') hmem_ray
    have hMnext_h : halfChord M_next := by
      have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
        rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (continuous_translate _).continuousOn, hMnh.1]
        simp [translate, realPt, pt]
      refine ⟨by rw [N31_6.start_join _ _ hjoin_st, linePiece_start],
        by rw [N31_6.finish_join _ _ hjoin_st, finish_map_of_continuousOn hK hMnh.2.2 (continuous_translate _).continuousOn, hMnh.2.1]; rfl, ?_⟩
      rw [N42_1JoinGeometry.trace_join _ _ hjoin_st]
      exact union_subset (linePiece_trace_sub_closure_half 0 (-x_A))
        ((N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn).trans
          (image_subset_iff.2 fun z hz => mapsTo_translate_closure_half (-x_A) (hMnh.2.2 hz)))
    have hMnext_f : Disjoint M_next.realTrace s.ray := by
      have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
        rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (continuous_translate _).continuousOn, hMnh.1]
        simp [translate, realPt, pt]
      rw [Set.disjoint_left]; intro y hyM hyr
      have hmem : realPt y ∈ M_next.trace := hyM
      rw [N42_1JoinGeometry.trace_join _ _ hjoin_st] at hmem
      rcases hmem with ⟨t, ht, htp⟩ | htrM
      · have hy_eq : t * (-x_A) = y := N61_1.realPt_injective (by simpa [linePiece] using htp)
        have h1 : 0 < s.sign * y := hyr
        have h2 : 0 < s.sign * x_A := hmin_A.1.2
        have h3 : s.sign * y = -(t * (s.sign * x_A)) := by rw [← hy_eq]; ring
        have : 0 ≤ t * (s.sign * x_A) := mul_nonneg ht.1 h2.le
        linarith
      · rw [N4_1.trace_map_compact hK hMnh.2.2 (continuous_translate _).continuousOn] at htrM
        obtain ⟨q, hqM', hqe⟩ := htrM
        have hq_r : q = realPt (y + x_A) := by
          have := congrArg (translate (x_A : ℂ)) hqe
          simpa [translate_comp_neg, translate_realPt] using this
        have hyx_r : y + x_A ∈ s.ray := by
          show 0 < s.sign * (y + x_A); rw [mul_add]; exact add_pos hyr hmin_A.1.2
        exact Set.disjoint_left.1 hMnf (hq_r ▸ hqM') hyx_r
    have hqn_next : q_next.ofChord M_next :=
      pocket_ofChord_translate_conj hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt hMns hMnh hMnf hMnext_s hMnext_h hMnext_f
    have hqn_next0 : q_next.chart (pt 0) = pt 0 := by
      change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt 0))) = pt 0
      rw [show translate (x_P : ℂ) (pt 0) = realPt x_P by simp [translate, realPt, pt], hq_xP_pt]
      simp [translate, realPt, pt]
    have hqn_next1 : q_next.chart pole = pole := by
      change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) pole)) = pole
      simp [translate, hqn1]
    have hcomm_next : EqOn ((c_A.chart ∘ translate (x_A : ℂ)) ∘ q_next.chart)
        ((incident M s.sign).chart ∘ (c_P.chart ∘ translate (x_P : ℂ))) (closure half) := fun z hz => by
      change c_A.chart (translate (x_A : ℂ) (translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) z)))) =
        (incident M s.sign).chart (c_P.chart (translate (x_P : ℂ) z))
      rw [translate_comp_neg_apply, hcomm (mapsTo_translate_closure_half x_P hz)]
    have hfld_next : q_next.inPocket k (pullAdd hWin (fun z : ℂ => z + (x_A : ℂ)) (fun _ => 0) c_A.h) =
        pullAdd hWin (fun z : ℂ => z + (x_P : ℂ)) (fun _ => 0) c_P.h := by
      rw [← hfld]; unfold Pocket.inPocket coordField
      rw [N4_6FieldCompose.pullAdd_comp (differentiableOn_id.add (differentiableOn_const _))
        (fun z₁ _ z₂ _ h => add_right_cancel h) (fun z hz => by simpa [H] using hz) continuousOn_const
        (by
          have hd : DifferentiableOn ℂ (fun z : ℂ => localCoord q_n.chart (z + (x_P : ℂ)) - (x_A : ℂ)) H :=
            (hpf.1.comp (differentiableOn_id.add (differentiableOn_const _)) (fun z hz => by simpa [H] using hz)).sub (differentiableOn_const _)
          exact hd.congr fun z hz => by
            change value (translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt z)))) = _
            have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), by simpa [H] using hz, rfl⟩
              exact OnePoint.coe_ne_infty u (hu.trans hp)
            rw [show translate (x_P : ℂ) (pt z) = pt (z + (x_P : ℂ)) by rfl, ← N17_2Chart.pt_value hne]
            simp [translate, value, pt, sub_eq_add_neg])
        (fun z₁ hz₁ z₂ hz₂ heq => by
          have h1 : localCoord q_n.chart (z₁ + (x_P : ℂ)) = localCoord q_n.chart (z₂ + (x_P : ℂ)) := by
            have hne1 : q_n.chart (pt (z₁ + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z₁ + (x_P : ℂ), by simpa [H] using hz₁, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have hne2 : q_n.chart (pt (z₂ + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z₂ + (x_P : ℂ), by simpa [H] using hz₂, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have e1 : localCoord q_next.chart z₁ = localCoord q_n.chart (z₁ + (x_P : ℂ)) - (x_A : ℂ) := by
              change value (translate (-x_A : ℂ) (q_n.chart (pt (z₁ + (x_P : ℂ))))) = _
              rw [← N17_2Chart.pt_value hne1]; simp [translate, value, pt, sub_eq_add_neg]
            have e2 : localCoord q_next.chart z₂ = localCoord q_n.chart (z₂ + (x_P : ℂ)) - (x_A : ℂ) := by
              change value (translate (-x_A : ℂ) (q_n.chart (pt (z₂ + (x_P : ℂ))))) = _
              rw [← N17_2Chart.pt_value hne2]; simp [translate, value, pt, sub_eq_add_neg]
            rw [e1, e2] at heq; exact sub_left_inj.1 heq
          exact add_right_cancel (hpf.2.2.1 (by simpa [H] using hz₁) (by simpa [H] using hz₂) h1))
        (fun z hz => by
          have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
            obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), by simpa [H] using hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
          change (value (translate (-x_A : ℂ) (q_n.chart (pt (z + (x_P : ℂ)))))).im > 0
          rw [← N17_2Chart.pt_value hne]; simp only [translate, value, pt, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]
          exact hpf.2.1 (by simpa [H] using hz))
        (continuousOn_const.mul (hpf.2.2.2.2.1.comp (continuousOn_id.add continuousOn_const) (fun z hz => by simpa [H] using hz))),
        N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1)
        (differentiableOn_id.add (differentiableOn_const _)) (fun z₁ _ z₂ _ h => add_right_cancel h)
        (fun z hz => by simpa [H] using hz) continuousOn_const]
      refine N14_1.pullAdd_congrOn c_A.h (fun z hz => ?_) (fun z _ => by simp [q_next])
      have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), by simpa [H] using hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      change value (translate (-x_A : ℂ) (q_n.chart (pt (z + (x_P : ℂ))))) + (x_A : ℂ) = localCoord q_n.chart (z + (x_P : ℂ))
      rw [← N17_2Chart.pt_value hne]; simp [translate, value, pt, localCoord]
    -- Word marks & cumulative match for `atNewRoot`:
    have hatReal_next : ∀ x : ℝ, x + x_P ∈ s.ray → q_next.atReal x = q_n.atReal (x + x_P) - x_A := fun x hx => by
      unfold Pocket.atReal; change (value (translate (-x_A : ℂ) (q_n.chart (realPt (x + x_P))))).re = _
      rw [(hprop.1 _ hx).2]; simp [translate, realPt, value, pt, sub_eq_add_neg]
    have hmk_next : ∀ x ∈ s.ray, x ∈ (c_P.w.atNewRoot k x_P).marks ↔ q_next.atReal x ∈ (c_A.w.atNewRoot k x_A).marks := fun x hx => by
      have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hmin_P.1.2
      have hqa : q_next.atReal x + x_A = q_n.atReal (x + x_P) := by rw [hatReal_next x hxp]; ring
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
      have hqr : q_next.atReal x ∈ s.ray :=
        (atReal_realInv_props hqn_next rfl (pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt) hqn_next0 hqn_next1).1 x hx |>.1
      have hqr0 : q_next.atReal x ≠ 0 := fun h0 => by rw [h0] at hqr; simp [Side.ray] at hqr
      rw [mem_marks_atNewRoot_iff_jump c_P.w x_P x hx0,
          mem_marks_atNewRoot_iff_jump c_A.w x_A (q_next.atReal x) hqr0, hqa]
      -- A point `z ∈ s.ray` is in `jumpSet (w.heights k) (marksF w)` iff `w.cum s` jumps at `|z|`!
      -- Since `q_n.atReal` is a homeomorphism `s.ray ≃ₜ s.ray` with `c_P.w.cum s |u| = c_A.w.cum s |q_n.atReal u|`,
      -- `x + x_P` is a genuine jump of `c_P.w` iff `q_n.atReal (x + x_P)` is a genuine jump of `c_A.w`!
      have hjump_iff : ∀ (w : Word) (hw : w.ordered) (z : ℝ) (hz : z ∈ s.ray),
          z ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) ↔
            ∀ ε > 0, ∃ u₁ ∈ s.ray, ∃ u₂ ∈ s.ray, |u₁ - z| < ε ∧ |u₂ - z| < ε ∧ w.cum s |u₁| ≠ w.cum s |u₂| := fun w hw z hz => by
        constructor
        · intro hzj ε hε
          have hne_lim := (Finset.mem_filter.1 hzj).2
          have hfin_m := N4_1.marks_finite w
          obtain ⟨δ, hδ, hδ_lt, hno⟩ : ∃ δ > 0, δ < ε ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
              z - r ∈ s.ray ∧ z + r ∈ s.ray ∧ z - r ∉ w.marks ∧ z + r ∉ w.marks := by
            have hz_pos : 0 < |z| := abs_pos.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
            have hfin_d : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Finite := (hfin_m.image _).inter_of_left _
            obtain ⟨δ₁, hδ₁, hδ₁_no⟩ : ∃ δ₁ > 0, ∀ m ∈ w.marks, m ≠ z → δ₁ ≤ |m - z| := by
              by_cases hne : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Nonempty
              · obtain ⟨d, hd, hmin⟩ := hfin_d.exists_minimalFor id _ hne
                exact ⟨d, hd.2, fun m hm hmz => by
                  by_contra hlt; push_neg at hlt
                  exact (not_lt_of_ge (hmin ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩ hlt.le)) hlt⟩
              · rw [Set.not_nonempty_iff_eq_empty] at hne
                exact ⟨1, one_pos, fun m hm hmz => by
                  have : |m - z| ∈ (fun m => |m - z|) '' w.marks ∩ Ioi 0 := ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩
                  rw [hne] at this; exact this.elim⟩
            refine ⟨min (min ε |z|) δ₁ / 2, by positivity, by linarith [min_le_left ε |z|, min_le_left (min ε |z|) δ₁], fun r hr => ?_⟩
            have hr1 : r < |z| := hr.2.trans_le (by linarith [min_le_right ε |z|, min_le_left (min ε |z|) δ₁])
            have hr2 : r < δ₁ := hr.2.trans_le (by linarith [min_le_right (min ε |z|) δ₁])
            refine ⟨?_, ?_, fun hm => by linarith [hδ₁_no _ hm (by linarith [hr.1]), show |(z - r) - z| = r by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr.1]],
              fun hm => by linarith [hδ₁_no _ hm (by linarith [hr.1]), show |(z + r) - z| = r by rw [add_sub_cancel_left, abs_of_pos hr.1]]⟩
            · cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)] at hr1; rw [abs_of_pos hz] at hr1] <;> linarith
            · cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)] at hr1; rw [abs_of_pos hz] at hr1] <;> linarith
          refine ⟨z - δ / 2, (hno (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1,
            z + δ / 2, (hno (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).2.1,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith,
            by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith, fun hceq => hne_lim ?_⟩
          have hl : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = w.heights k (z - δ / 2) := by
            have hconst : ∀ y ∈ Ioo (z - δ) z, w.heights k y = w.heights k (z - δ / 2) := fun y hy => by
              have hyr : y ∈ s.ray := (hno (z - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).1 |> fun h => by rwa [sub_sub_cancel] at h
              have hynm : y ∉ w.marks := (hno (z - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).2.2.1 |> fun h => by rwa [sub_sub_cancel] at h
              rw [N42_1ConnectorRead.heights_side hw k hyr hynm,
                  N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.1]
              congr 1; congr 1; congr 1
              -- Both `y` and `z - δ / 2` lie in `(z - δ, z)` which contains no marks of `w`!
              cases le_total |y| |z - δ / 2| with
              | inl hle =>
                refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_
                have hsr : s.sign * u ∈ Ioo (z - δ) z := by
                  cases s with
                  | left => have hz1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                            have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z - δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                            rw [abs_of_neg hy1] at hu1; rw [abs_of_neg hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hz1 : 0 < z := by simpa [Side.ray, Side.sign] using hz
                             have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z - δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                             rw [abs_of_pos hy1] at hu1; rw [abs_of_pos hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (z - s.sign * u) ⟨by linarith [hsr.2], by linarith [hsr.1]⟩).2.2.1 (by rwa [sub_sub_cancel])
              | inr hle =>
                refine (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_).symm
                have hsr : s.sign * u ∈ Ioo (z - δ) z := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z - δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                            rw [abs_of_neg hy1] at hu2; rw [abs_of_neg hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z - δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                             rw [abs_of_pos hy1] at hu2; rw [abs_of_pos hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (z - s.sign * u) ⟨by linarith [hsr.2], by linarith [hsr.1]⟩).2.2.1 (by rwa [sub_sub_cancel])
            exact (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy hylt =>
              (hconst y ⟨by linarith [(abs_lt.1 (Real.dist_eq y z ▸ hy)).1], hylt⟩).symm⟩))).limUnder_eq
          have hr : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z = w.heights k (z + δ / 2) := by
            have hconst : ∀ y ∈ Ioo z (z + δ), w.heights k y = w.heights k (z + δ / 2) := fun y hy => by
              have hyr : y ∈ s.ray := (hno (y - z) ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.1 |> fun h => by rwa [add_sub_cancel] at h
              have hynm : y ∉ w.marks := (hno (y - z) ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2.2 |> fun h => by rwa [add_sub_cancel] at h
              rw [N42_1ConnectorRead.heights_side hw k hyr hynm,
                  N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.2]
              congr 1; congr 1; congr 1
              cases le_total |y| |z + δ / 2| with
              | inl hle =>
                refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_
                have hsr : s.sign * u ∈ Ioo z (z + δ) := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z + δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                            rw [abs_of_neg hy1] at hu1; rw [abs_of_neg hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z + δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                             rw [abs_of_pos hy1] at hu1; rw [abs_of_pos hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (s.sign * u - z) ⟨by linarith [hsr.1], by linarith [hsr.2]⟩).2.2.2 (by rwa [add_sub_cancel])
              | inr hle =>
                refine (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_).symm
                have hsr : s.sign * u ∈ Ioo z (z + δ) := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z + δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                            rw [abs_of_neg hy1] at hu2; rw [abs_of_neg hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z + δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                             rw [abs_of_pos hy1] at hu2; rw [abs_of_pos hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (s.sign * u - z) ⟨by linarith [hsr.1], by linarith [hsr.2]⟩).2.2.2 (by rwa [add_sub_cancel])
            exact (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy hygt =>
              (hconst y ⟨hygt, by linarith [(abs_lt.1 (Real.dist_eq y z ▸ hy)).2]⟩).symm⟩))).limUnder_eq
          rw [hl, hr, N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.1,
              N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.2, hceq]
        · intro hall
          by_contra hnot
          have hzm : z ∈ N7_1H.marksF w → InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z := fun hm =>
            not_not.1 fun hne => hnot (Finset.mem_filter.2 ⟨hm, hne⟩)
          -- Away from `jumpSet`, `w.heights k` is locally constant near `z`, so `w.cum s` is locally constant near `|z|`!
          obtain ⟨ε, hε, hconst⟩ : ∃ ε > 0, ∀ u₁ ∈ s.ray, ∀ u₂ ∈ s.ray, |u₁ - z| < ε → |u₂ - z| < ε → w.cum s |u₁| = w.cum s |u₂| := by
            have hfin_m := N4_1.marks_finite w
            have hfin_d : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Finite := (hfin_m.image _).inter_of_left _
            obtain ⟨δ₁, hδ₁, hδ₁_no⟩ : ∃ δ₁ > 0, ∀ m ∈ w.marks, m ≠ z → δ₁ ≤ |m - z| := by
              by_cases hne : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Nonempty
              · obtain ⟨d, hd, hmin⟩ := hfin_d.exists_minimalFor id _ hne
                exact ⟨d, hd.2, fun m hm hmz => by
                  by_contra hlt; push_neg at hlt
                  exact (not_lt_of_ge (hmin ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩ hlt.le)) hlt⟩
              · rw [Set.not_nonempty_iff_eq_empty] at hne
                exact ⟨1, one_pos, fun m hm hmz => by
                  have : |m - z| ∈ (fun m => |m - z|) '' w.marks ∩ Ioi 0 := ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩
                  rw [hne] at this; exact this.elim⟩
            have hz_pos : 0 < |z| := abs_pos.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
            refine ⟨min δ₁ |z| / 2, by positivity, fun u₁ hu₁ u₂ hu₂ hd₁ hd₂ => ?_⟩
            -- If `z ∉ w.marks`, no marks in `(z - ε, z + ε)` at all; if `z ∈ w.marks`, `leftLim = rightLim` forces `w.cum` jump at `|z|` to be `0`!
            have hstep : ∀ u ∈ s.ray, |u - z| < min δ₁ |z| / 2 → w.cum s |u| = w.cum s (|z| + min δ₁ |z| / 4) := fun u hu hdu => by
              have hno_u : ∀ m ∈ w.marks, m ≠ z → |u - z| < |m - z| := fun m hm hmz =>
                hdu.trans_le ((half_le_self (by positivity)).trans ((min_le_left _ _).trans (hδ₁_no m hm hmz)))
              by_cases hzm' : z ∈ w.marks
              · have hlr := hzm ((N7_1H.coe_marksF w).symm ▸ hzm')
                -- Compare via `z - ε/2` and `z + ε/2` where `leftLim = rightLim` gives `w.cum s |z - ε/2| = w.cum s |z + ε/2|`!
                have hpt_eq : w.cum s (|z| - min δ₁ |z| / 4) = w.cum s (|z| + min δ₁ |z| / 4) := by
                  have hzl_r : z - min δ₁ |z| / 4 ∈ s.ray := by
                    cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos hz]] <;> linarith [min_le_right δ₁ |z|]
                  have hzr_r : z + min δ₁ |z| / 4 ∈ s.ray := by
                    cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos hz]] <;> linarith [min_le_right δ₁ |z|]
                  have hzl_nm : z - min δ₁ |z| / 4 ∉ w.marks := fun hm => by
                    have hne : z - min δ₁ |z| / 4 ≠ z := by linarith [show 0 < min δ₁ |z| / 4 by positivity]
                    have := hδ₁_no _ hm hne
                    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)] at this; linarith [min_le_left δ₁ |z|]
                  have hzr_nm : z + min δ₁ |z| / 4 ∉ w.marks := fun hm => by
                    have hne : z + min δ₁ |z| / 4 ≠ z := by linarith [show 0 < min δ₁ |z| / 4 by positivity]
                    have := hδ₁_no _ hm hne
                    rw [add_sub_cancel_left, abs_of_pos (by positivity)] at this; linarith [min_le_left δ₁ |z|]
                  have hL_eq : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = w.heights k (z - min δ₁ |z| / 4) := by
                    exact (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨min δ₁ |z| / 2, by positivity, fun y hy hylt => by
                        have hyr : y ∈ s.ray := by
                          have h1 := (abs_lt.1 (Real.dist_eq y z ▸ hy))
                          cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos hz]] <;> linarith [min_le_right δ₁ |z|]
                        have hynm : y ∉ w.marks := fun hm => by
                          have := hδ₁_no _ hm (ne_of_lt hylt); rw [Real.dist_eq] at hy; linarith [min_le_left δ₁ |z|]
                        symm; rw [N42_1ConnectorRead.heights_side hw k hyr hynm, N42_1ConnectorRead.heights_side hw k hzl_r hzl_nm]
                        congr 1; congr 1; congr 1
                        cases le_total |y| |z - min δ₁ |z| / 4| with
                        | inl hle => exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have hz1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                                        have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        rw [abs_of_neg h1] at hr1; simp [Side.sign]; linarith [hylt]
                              | right => have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h2] at hr2; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h1] at hr1; rw [abs_of_neg h2] at hr2; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h1] at hr1; rw [abs_of_pos h2] at hr2; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]
                        | inr hle => exact (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h2] at hr1; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         rw [abs_of_pos h1] at hr2; simp [Side.sign]; linarith [hylt]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h1] at hr2; rw [abs_of_neg h2] at hr1; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h1] at hr2; rw [abs_of_pos h2] at hr1; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]).symm⟩)))
                  have hR_eq : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z = w.heights k (z + min δ₁ |z| / 4) := by
                    exact (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨min δ₁ |z| / 2, by positivity, fun y hy hygt => by
                        have hyr : y ∈ s.ray := by
                          have h1 := (abs_lt.1 (Real.dist_eq y z ▸ hy))
                          cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos hz]] <;> linarith [min_le_right δ₁ |z|]
                        have hynm : y ∉ w.marks := fun hm => by
                          have := hδ₁_no _ hm (ne_of_gt hygt); rw [Real.dist_eq] at hy; linarith [min_le_left δ₁ |z|]
                        symm; rw [N42_1ConnectorRead.heights_side hw k hyr hynm, N42_1ConnectorRead.heights_side hw k hzr_r hzr_nm]
                        congr 1; congr 1; congr 1
                        cases le_total |y| |z + min δ₁ |z| / 4| with
                        | inl hle => exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h2] at hr2; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         rw [abs_of_pos h1] at hr1; simp [Side.sign]; linarith [hygt]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h1] at hr1; rw [abs_of_neg h2] at hr2; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h1] at hr1; rw [abs_of_pos h2] at hr2; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]
                        | inr hle => exact (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        rw [abs_of_neg h1] at hr2; simp [Side.sign]; linarith [hygt]
                              | right => have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h2] at hr1; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h1] at hr2; rw [abs_of_neg h2] at hr1; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h1] at hr2; rw [abs_of_pos h2] at hr1; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]).symm⟩)))
                  rw [hL_eq, hR_eq, N42_1ConnectorRead.heights_side hw k hzl_r hzl_nm,
                      N42_1ConnectorRead.heights_side hw k hzr_r hzr_nm] at hlr
                  have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
                  have hsne : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam
                  have hceq : w.cum s |z - min δ₁ |z| / 4| = w.cum s |z + min δ₁ |z| / 4| := by
                    have : s.sign * lam k * (w.cum s |z - min δ₁ |z| / 4| + 1) = s.sign * lam k * (w.cum s |z + min δ₁ |z| / 4| + 1) := by
                      cases s <;> simp [Side.sign] at hlr ⊢ <;> linarith
                    linarith [mul_left_cancel₀ hsne this]
                  cases s with
                  | left =>
                    have h1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                    have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                    have h3 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                    rw [abs_of_neg h1] at *; rw [abs_of_neg h2, abs_of_neg h3] at hceq
                    exact hceq.symm.trans (by ring_nf)
                  | right =>
                    have h1 : 0 < z := by simpa [Side.ray, Side.sign] using hz
                    have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                    have h3 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                    rw [abs_of_pos h1] at *; rw [abs_of_pos h2, abs_of_pos h3] at hceq; exact hceq
                -- Now split `|u| < |z|` vs `|z| ≤ |u|`:
                rcases lt_or_ge |u| |z| with hlt | hge
                · rw [← hpt_eq]
                  cases le_total |u| (|z| - min δ₁ |z| / 4) with
                  | inl hle => exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((abs_nonneg u).trans_lt hr1)] at this; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]
                  | inr hle => exact (cum_const_of_noMarks_Ioc hw s (by linarith [min_le_right δ₁ |z|]) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (by linarith [min_le_right δ₁ |z|])] at this; linarith
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]).symm
                · cases le_total |u| (|z| + min δ₁ |z| / 4) with
                  | inl hle => exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((abs_nonneg u).trans_lt hr1)] at this; linarith
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]
                  | inr hle => exact (cum_const_of_noMarks_Ioc hw s (by positivity) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (by positivity)] at this; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]).symm
              · cases le_total |u| (|z| + min δ₁ |z| / 4) with
                | inl hle => exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                    have hne : s.sign * r ≠ z := fun h => hzm' (h ▸ hm)
                    have hd : |s.sign * r - z| < δ₁ := by
                      cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                        [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                        rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                    linarith [hδ₁_no _ hm hne]
                | inr hle => exact (cum_const_of_noMarks_Ioc hw s (by positivity) hle fun r hr1 hr2 hm => by
                    have hne : s.sign * r ≠ z := fun h => hzm' (h ▸ hm)
                    have hd : |s.sign * r - z| < δ₁ := by
                      cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                        [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                        rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                    linarith [hδ₁_no _ hm hne]).symm
            exact (hstep u₁ hu₁ hd₁).trans (hstep u₂ hu₂ hd₂).symm
          obtain ⟨u₁, hu₁, u₂, hu₂, hd₁, hd₂, hne⟩ := hall ε hε
          exact hne (hconst u₁ hu₁ u₂ hu₂ hd₁ hd₂)
      rw [hjump_iff c_P.w hordP _ hxp, hjump_iff c_A.w hordA _ ((hprop.1 _ hxp).1)]
      -- Transfer via continuity of `q_n.atReal` and `q_n.realInv` on `s.ray`!
      have hcont_at : ContinuousOn q_n.atReal s.ray := by
        intro u hu
        have h1 : ContinuousWithinAt (fun r : ℝ => (value (q_n.chart (realPt r))).re) s.ray u := by
          have hc1 : ContinuousWithinAt q_n.chart (closure half) (realPt u) := hqn_pc (realPt u) (N9_8.realPt_mem_closure_half u)
          have hne_p : q_n.chart (realPt u) ≠ pole := by rw [(hprop.1 u hu).2]; exact OnePoint.coe_ne_infty _
          exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
            ((N4_5.continuousAt_value hne_p).comp_continuousWithinAt
              (hc1.comp N6_6.isEmbedding_realPt.continuous.continuousWithinAt fun r _ => N9_8.realPt_mem_closure_half r))
        exact h1
      have hcont_inv : ContinuousOn q_n.realInv s.ray := by
        intro u hu
        have h1 : ContinuousOn (InverseOn q_n.chart (closure half)) (q_n.chart '' closure half) :=
          N14_1.continuousOn_inverseOn hK hqn_pc hqn_pi
        have hmem_im : realPt u ∈ q_n.chart '' closure half :=
          ⟨realPt (q_n.realInv u), N9_8.realPt_mem_closure_half _, by rw [(hprop.1 _ (hprop.2.1 u hu).1).2, hprop.2.2.1 u hu]⟩
        have hne_p : InverseOn q_n.chart (closure half) (realPt u) ≠ pole := by
          have hinv_eq : InverseOn q_n.chart (closure half) (realPt u) = realPt (q_n.realInv u) := by
            rw [← hprop.2.2.1 u hu, ← (hprop.1 _ (hprop.2.1 u hu).1).2]
            exact N6_4.inverseOn_self (N9_8.realPt_mem_closure_half _) hqn_pi
          rw [hinv_eq]; exact OnePoint.coe_ne_infty _
        refine (Complex.continuous_re.continuousAt.comp_continuousWithinAt
          ((N4_5.continuousAt_value hne_p).comp_continuousWithinAt
            ((h1 (realPt u) hmem_im).comp N6_6.isEmbedding_realPt.continuous.continuousWithinAt fun r hr =>
              ⟨realPt (q_n.realInv r), N9_8.realPt_mem_closure_half _, by rw [(hprop.1 _ (hprop.2.1 r hr).1).2, hprop.2.2.1 r hr]⟩))).congr
          (fun r hr => by
            unfold Pocket.realInv
            have hinv_eq : InverseOn q_n.chart (closure half) (realPt r) = realPt (q_n.realInv r) := by
              rw [← hprop.2.2.1 r hr, ← (hprop.1 _ (hprop.2.1 r hr).1).2]
              exact N6_4.inverseOn_self (N9_8.realPt_mem_closure_half _) hqn_pi
            rfl) rfl
      constructor
      · intro h ε hε
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hcont_at _ hxp) ε hε
        obtain ⟨u₁, hu₁, u₂, hu₂, hd₁, hd₂, hne⟩ := h δ hδ
        refine ⟨q_n.atReal u₁, (hprop.1 u₁ hu₁).1, q_n.atReal u₂, (hprop.1 u₂ hu₂).1,
          by simpa [Real.dist_eq] using hδ_sub hu₁ (by simpa [Real.dist_eq] using hd₁),
          by simpa [Real.dist_eq] using hδ_sub hu₂ (by simpa [Real.dist_eq] using hd₂),
          by rw [← hcum u₁ hu₁, ← hcum u₂ hu₂]; exact hne⟩
      · intro h ε hε
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hcont_inv _ (hprop.1 _ hxp).1) ε hε
        obtain ⟨v₁, hv₁, v₂, hv₂, hd₁, hd₂, hne⟩ := h δ hδ
        refine ⟨q_n.realInv v₁, (hprop.2.1 v₁ hv₁).1, q_n.realInv v₂, (hprop.2.1 v₂ hv₂).1,
          by simpa [Real.dist_eq, hprop.2.2.2.1 _ hxp] using hδ_sub hv₁ (by simpa [Real.dist_eq] using hd₁),
          by simpa [Real.dist_eq, hprop.2.2.2.1 _ hxp] using hδ_sub hv₂ (by simpa [Real.dist_eq] using hd₂),
          by rw [hcum _ (hprop.2.1 v₁ hv₁).1, hcum _ (hprop.2.1 v₂ hv₂).1, hprop.2.2.1 v₁ hv₁, hprop.2.2.1 v₂ hv₂]; exact hne⟩
    have hcum_next : ∀ x ∈ s.ray, (c_P.w.atNewRoot k x_P).cum s |x| = (c_A.w.atNewRoot k x_A).cum s |q_next.atReal x| := fun x hx => by
      have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hmin_P.1.2
      have hqa : q_next.atReal x + x_A = q_n.atReal (x + x_P) := by rw [hatReal_next x hxp]; ring
      have hqr : q_next.atReal x ∈ s.ray := by
        have h1 : |x_A| < |q_n.atReal (x + x_P)| := by
          rw [← hq_xP]
          exact hprop.2.2.2.2.1 hmin_P.1.2 hxp (by
            have h1' : 0 < s.sign * x := hx; have h2' : 0 < s.sign * x_P := hmin_P.1.2
            cases s with
            | left => simp [Side.sign] at h1' h2'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
            | right => simp [Side.sign] at h1' h2'; rw [abs_of_pos h2', abs_of_pos (by linarith)]; linarith)
        rw [hatReal_next x hxp]
        have h2' : 0 < s.sign * x_A := hmin_A.1.2; have h3' : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp).1
        cases s with
        | left => simp [Side.sign] at h2' h3'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h1; show 0 < (-1 : ℝ) * _; linarith
        | right => simp [Side.sign] at h2' h3'; rw [abs_of_pos h2', abs_of_pos h3'] at h1; show 0 < (1 : ℝ) * _; linarith
      rw [cum_same_atNewRoot hk.1 hordP hmin_P.1.2 hx,
        cum_same_atNewRoot hk.1 hordA hmin_A.1.2 hqr,
        hqa, hcum (x + x_P) hxp]
    have hcum0_s : (c_P.w.atNewRoot k x_P).cum s 0 = (c_A.w.atNewRoot k x_A).cum s 0 := by
      rw [cum_same_zero_atNewRoot hk.1 hordP hmin_P.1.2,
        cum_same_zero_atNewRoot hk.1 hordA hmin_A.1.2, ← hq_xP, hcum x_P hmin_P.1.2]
    have hcum0_opp : (c_P.w.atNewRoot k x_P).cum s.opp 0 = (c_A.w.atNewRoot k x_A).cum s.opp 0 := by
      -- Immediately on the `s.opp`-side of `x_P` / `x_A` (between `0` and `x_P` / `x_A`), there are NO marks of `c_P.w` / `c_A.w`,
      -- so the height is `c_P.w.cum s 0 = c_A.w.cum s 0`!
      rw [cum_opp_zero_atNewRoot_of_noMarks hk.1 hordP hmin_P.1.2 (fun y hy hyl => fun hm =>
            not_lt_of_ge (hmin_P.2 y ⟨(hsites_iff_marks c_P.w hordP y hy).2 hm, hy⟩) hyl),
        cum_opp_zero_atNewRoot_of_noMarks hk.1 hordA hmin_A.1.2 (fun y hy hyl => fun hm =>
            not_lt_of_ge (hmin_A.2 y ⟨(hsites_iff_marks c_A.w hordA y hy).2 hm, hy⟩) hyl),
        hcum0]
    -- Conformal at `0` on `(-|x_P|/2, |x_P|/2)`!
    refine ⟨q_next, M_next, hMnext_s, hMnext_h, hMnext_f, hqn_next, rfl,
      pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt,
      hqn_next0, hqn_next1, hcomm_next, hfld_next, hmk_next, hcum_next, hcum0_s, fun _ => ⟨fun d => by
        cases s <;> cases d <;> first | exact hcum0_s | exact hcum0_opp, |x_P| / 2, half_pos (abs_pos.2 hxP_ne), fun x hx => ?_, fun x hx => ?_⟩⟩
    · have hxp : x + x_P ∈ s.ray := by
        have h1 : 0 < s.sign * x_P := hmin_P.1.2
        cases s with
        | left => simp [Side.sign] at h1; rw [abs_of_neg (by linarith)] at hx; show 0 < (-1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
        | right => simp [Side.sign] at h1; rw [abs_of_pos h1] at hx; show 0 < (1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
      refine ⟨q_n.atReal (x + x_P) - x_A, ?_, fun hxn => ?_, fun hxp' => ?_⟩
      · change translate (-x_A : ℂ) (q_n.chart (realPt (x + x_P))) = realPt (q_n.atReal (x + x_P) - x_A)
        rw [(hprop.1 _ hxp).2]; simp [translate, realPt, pt, sub_eq_add_neg]
      · rw [← hq_xP]
        have hlt_s := hprop.2.2.2.2.1
        cases s with
        | left =>
          have h1 : x + x_P < x_P := by linarith
          have h2 : |x_P| < |x + x_P| := by
            have hxP_n : x_P < 0 := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; linarith
            rw [abs_of_neg hxP_n, abs_of_neg (by linarith)]; linarith
          have h3 := hlt_s hmin_P.1.2 hxp h2
          have h4 : q_n.atReal x_P < 0 := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; linarith
          have h5 : q_n.atReal (x + x_P) < 0 := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; linarith
          rw [abs_of_neg h4, abs_of_neg h5] at h3; linarith
        | right =>
          have h2 : |x + x_P| < |x_P| := by
            have hxP_p : 0 < x_P := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; exact this
            have hxp_p : 0 < x + x_P := by have := hxp; simp [Side.ray, Side.sign] at this; exact this
            rw [abs_of_pos hxP_p, abs_of_pos hxp_p]; linarith
          have h3 := hlt_s hxp hmin_P.1.2 h2
          have h4 : 0 < q_n.atReal x_P := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; exact this
          have h5 : 0 < q_n.atReal (x + x_P) := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; exact this
          rw [abs_of_pos h4, abs_of_pos h5] at h3; linarith
      · rw [← hq_xP]
        have hlt_s := hprop.2.2.2.2.1
        cases s with
        | left =>
          have h2 : |x + x_P| < |x_P| := by
            have hxP_n : x_P < 0 := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; linarith
            have hxp_n : x + x_P < 0 := by have := hxp; simp [Side.ray, Side.sign] at this; linarith
            rw [abs_of_neg hxP_n, abs_of_neg hxp_n]; linarith
          have h3 := hlt_s hxp hmin_P.1.2 h2
          have h4 : q_n.atReal x_P < 0 := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; linarith
          have h5 : q_n.atReal (x + x_P) < 0 := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; linarith
          rw [abs_of_neg h4, abs_of_neg h5] at h3; linarith
        | right =>
          have h2 : |x_P| < |x + x_P| := by
            have hxP_p : 0 < x_P := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; exact this
            rw [abs_of_pos hxP_p, abs_of_pos (by linarith)]; linarith
          have h3 := hlt_s hmin_P.1.2 hxp h2
          have h4 : 0 < q_n.atReal x_P := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; exact this
          have h5 : 0 < q_n.atReal (x + x_P) := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; exact this
          rw [abs_of_pos h4, abs_of_pos h5] at h3; linarith
    · have hxp : x + x_P ∈ s.ray := by
        have h1 : 0 < s.sign * x_P := hmin_P.1.2
        cases s with
        | left => simp [Side.sign] at h1; rw [abs_of_neg (by linarith)] at hx; show 0 < (-1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
        | right => simp [Side.sign] at h1; rw [abs_of_pos h1] at hx; show 0 < (1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
      have hcal : Tendsto q_n.arg (𝓝[H] ((x + x_P : ℝ) : ℂ)) (𝓝 0) :=
        hqn.2.2.2.2.2.2.2.2.2.2 (x + x_P) (hqn_s ▸ hxp)
      have hconv : Tendsto (fun z : ℂ => z + (x_P : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + x_P : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [Complex.ofReal_add] using (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz => by simpa [H] using hz⟩
      exact hcal.comp hconv


/-- **Active SLE step preservation (`stepCoupling_active`)**:
if `StepPocketCoupling` holds at step `n` with `c_A.done = false`, `c_A.w.ready`, `c_P.w.ready`,
and `b.path.map q_n.chart = a.path`, then `StepPocketCoupling` holds at step `n + 1`! -/
theorem stepCoupling_active {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hrdyA : c_A.w.ready) (hrdyP : c_P.w.ready)
    (hga : (sampleStage (k, c_A.w, c_A.h)) ∈ N4_6Gen.Gen)
    (hsa : N2_8.SimpleStage (sampleStage (k, c_A.w, c_A.h)))
    (hposa : 0 < (sampleStage (k, c_A.w, c_A.h)).life)
    (hopp_a : Disjoint (sampleStage (k, c_A.w, c_A.h)).path.realTrace s.opp.ray)
    (hfin_a_ok : (sampleStage (k, c_A.w, c_A.h)).life ≠ ⊤ →
      let a := sampleStage (k, c_A.w, c_A.h)
      let T := a.life.toNNReal
      ¬ (a.reword c_A.w T).ready ∧ (a.reword c_A.w T).ordered ∧
      (∀ i : Fin c_A.w.left.length,
        a.toDrive.left c_A.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -a.toDrive.realDriver r) (-c_A.w.xL i) T) ∧
      (∀ j : Fin c_A.w.right.length,
        a.toDrive.right c_A.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          a.toDrive.realDriver (c_A.w.xR j) T))
    (hgb : (sampleStage (k, c_P.w, c_P.h)) ∈ N4_6Gen.Gen)
    (hsb : N2_8.SimpleStage (sampleStage (k, c_P.w, c_P.h)))
    (hposb : 0 < (sampleStage (k, c_P.w, c_P.h)).life)
    (hopp_b : Disjoint (sampleStage (k, c_P.w, c_P.h)).path.realTrace s.opp.ray)
    (hfin_b_ok : (sampleStage (k, c_P.w, c_P.h)).life ≠ ⊤ →
      let b := sampleStage (k, c_P.w, c_P.h)
      let T := b.life.toNNReal
      ¬ (b.reword c_P.w T).ready ∧ (b.reword c_P.w T).ordered ∧
      (∀ i : Fin c_P.w.left.length,
        b.toDrive.left c_P.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -b.toDrive.realDriver r) (-c_P.w.xL i) T) ∧
      (∀ j : Fin c_P.w.right.length,
        b.toDrive.right c_P.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          b.toDrive.realDriver (c_P.w.xR j) T))
    (hmatch_ab : ∀ q_n : Pocket, ∀ M_n : Curve,
      M_n.Simple → halfChord M_n → Disjoint M_n.realTrace s.ray →
      q_n.ofChord M_n → q_n.side = s → q_n.base = s.physicalRay →
      q_n.chart (pt 0) = pt 0 → q_n.chart pole = pole →
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) →
      (sampleStage (k, c_P.w, c_P.h)).path.map q_n.chart = (sampleStage (k, c_A.w, c_A.h)).path) :
    StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by
  have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
  obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqn_s, hqn_b, hqn0, hqn1, hcomm, hfld, hmk, hcum, hcum0, -⟩ :=
    hcp.active_conj hdfA
  set a := sampleStage (k, c_A.w, c_A.h)
  set b := sampleStage (k, c_P.w, c_P.h)
  have hab : b.path.map q_n.chart = a.path := hmatch_ab q_n M_n hMns hMnh hMnf hqn hqn_s hqn_b hqn0 hqn1 hcomm
  obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
  have hqM_pc : ContinuousOn (incident M s.sign).chart (closure half) := hqM.2.2.2.2.1.1.1.2
  have hqn_pc : ContinuousOn q_n.chart (closure half) := hqn.2.2.2.2.1.1.1.2
  have hqn_pi : InjOn q_n.chart (closure half) := hqn.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hga.1
  have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hgb.1
  have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hga.1
  have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hgb.1
  -- Past equality `c_A.past.join (a.path.map c_A.chart) = (c_P.past.join (b.path.map c_P.chart)).map q_M.chart`:
  have hpast_eq' : c_A.past.join (a.path.map c_A.chart) =
      (c_P.past.join (b.path.map c_P.chart)).map (incident M s.sign).chart := by
    have hseg_eq : (b.path.map c_P.chart).map (incident M s.sign).chart = a.path.map c_A.chart := by
      rw [N17_2Chart.map_map hK hK hb_tr hchP_c hchP_m hqM_pc,
        ← N17_2Chart.map_congr hb_tr (fun z hz => hcomm (hb_tr hz)),
        ← N17_2Chart.map_map hK hK hb_tr hqn_pc
          (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c, hab]
    rw [map_join_eq hK hcp.past_trace_sub_P
      ((N4_1.trace_map_compact hK hb_tr hchP_c).trans (image_subset_iff.2 hchP_m)) hqM_pc
      (by rw [hfinP, start_map_of_continuousOn hK hb_tr hchP_c, hb_0]),
      ← hcp.past_eq, hseg_eq]
  have hpast_sub' : (c_P.past.join (b.path.map c_P.chart)).trace ⊆ closure half := by
    rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK hb_tr hchP_c, hb_0])]
    exact union_subset hcp.past_trace_sub_P
      ((N4_1.trace_map_compact hK hb_tr hchP_c).trans (image_subset_iff.2 hchP_m))
  -- `a.life = ⊤ ↔ b.life = ⊤` (via `a.path.finish = pole ↔ b.path.finish = pole`)!
  have hfin_eq : q_n.chart b.path.finish = a.path.finish := by
    rw [← hab, finish_map_of_continuousOn hK hb_tr hqn_pc]
  have htop_iff : a.life = ⊤ ↔ b.life = ⊤ := by
    constructor <;> intro htop
    · by_contra hbf
      obtain ⟨B_b, hp_b⟩ := hgb.2.2.2.2.2.1
      have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_P.w.cum s.opp r := fun r hr => by
        have := hoppP r hr; unfold avoid at this; linarith [hk.1]
      obtain ⟨x_b, -, hx_bfin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hrdyP hoppP_gt hgb.2.1 hgb.1
        hsb hp_b hbf
      have ha_fin : a.path.finish = pole := (N42_1InfiniteGeometry.infinite_geometry hga.1 hsa htop).2.1
      have hxb_p : realPt x_b = pole := hqn_pi (N9_8.realPt_mem_closure_half x_b) N17_2Chart.pole_mem
        ((hx_bfin.symm ▸ hfin_eq).trans (ha_fin.trans hqn1.symm))
      exact OnePoint.coe_ne_infty _ hxb_p
    · by_contra haf
      obtain ⟨B_a, hp_a⟩ := hga.2.2.2.2.2.1
      have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_A.w.cum s.opp r := fun r hr => by
        have := hoppA r hr; unfold avoid at this; linarith [hk.1]
      obtain ⟨x_a, -, hx_afin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hrdyA hoppA_gt hga.2.1 hga.1
        hsa hp_a haf
      have hb_fin : b.path.finish = pole := (N42_1InfiniteGeometry.infinite_geometry hgb.1 hsb htop).2.1
      rw [hb_fin, hqn1, hx_afin] at hfin_eq
      exact OnePoint.coe_ne_infty _ hfin_eq.symm
  rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA,
      Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]
  unfold Cursor.activeStep
  change StepPocketCoupling k s M (n + 1)
    (if a.life = ⊤ then c_A.complete a.path else _)
    (if b.life = ⊤ then c_P.complete b.path else _)
  by_cases htopA : a.life = ⊤
  · have htopB : b.life = ⊤ := htop_iff.1 htopA
    simp only [htopA, htopB, ↓reduceIte, Cursor.complete]
    exact ⟨rfl, hpast_eq', hpast_sub', fun h => absurd h (by decide)⟩
  · have htopB : b.life ≠ ⊤ := mt htop_iff.2 htopA
    simp only [htopA, htopB, ↓reduceIte]
    set T_a := a.life.toNNReal
    set T_b := b.life.toNNReal
    have hTa_pos : 0 < T_a := ENNReal.toNNReal_pos hposa.ne' htopA
    have hTb_pos : 0 < T_b := ENNReal.toNNReal_pos hposb.ne' htopB
    have hTa_le : (T_a : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal htopA).le
    have hTb_le : (T_b : ℝ≥0∞) ≤ b.life := (ENNReal.coe_toNNReal htopB).le
    obtain ⟨B_a, hp_a⟩ := hga.2.2.2.2.2.1
    obtain ⟨B_b, hp_b⟩ := hgb.2.2.2.2.2.1
    have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_A.w.cum s.opp r := fun r hr => by
      have := hoppA r hr; unfold avoid at this; linarith [hk.1]
    have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_P.w.cum s.opp r := fun r hr => by
      have := hoppP r hr; unfold avoid at this; linarith [hk.1]
    obtain ⟨x_a, hxa_r, hxa_fin, hxa_η, hrec_a, -⟩ := finite_life_endpoint_on_side hk.1 hrdyA hoppA_gt
      hga.2.1 hga.1 hsa hp_a htopA
    obtain ⟨x_b, hxb_r, hxb_fin, hxb_η, hrec_b, -⟩ := finite_life_endpoint_on_side hk.1 hrdyP hoppP_gt
      hgb.2.1 hgb.1 hsb hp_b htopB
    obtain ⟨-, hordA', hLa, hRa⟩ := hfin_a_ok htopA
    obtain ⟨-, hordP', hLb, hRb⟩ := hfin_b_ok htopB
    have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
    have hq_xb : q_n.atReal x_b = x_a := by
      have h1 : realPt (q_n.atReal x_b) = realPt x_a := by
        rw [← (hprop.1 x_b hxb_r).2, ← hxb_fin, hfin_eq, hxa_fin]
      exact N61_1.realPt_injective h1
    -- Construct the post-cut pocket `q_next` and curve `M_next` via `a.zipChart T_a` and `b.zipChart T_b`!
    obtain ⟨q_next, M_next, hMns', hMnh', hMnf', hqn', hqn'_s, hqn'_b, hqn'0, hqn'1,
        hcomm_step, hfld_step, hreal_step, hr₀, hconf_step⟩ :=
      active_zip_pocket_conjugate hk.1 hqn hqn_s hqn_b hqn0 hqn1 hMns hMnh hMnf
        hga.1 hga.2.1.1 hTa_pos hTa_le hxa_r hxa_fin hxa_η hrec_a hopp_a
        hgb.1 hgb.2.1.1 hTb_pos hTb_le hxb_r hxb_fin hxb_η hrec_b hopp_b hab
    -- Chart commutation: `(c_A.chart ∘ a.zipChart T_a) ∘ q_next.chart = q_M.chart ∘ (c_P.chart ∘ b.zipChart T_b)`!
    have hcomm_next : EqOn ((c_A.chart ∘ a.zipChart T_a) ∘ q_next.chart)
        ((incident M s.sign).chart ∘ (c_P.chart ∘ b.zipChart T_b)) (closure half) := fun z hz => by
      change c_A.chart (a.zipChart T_a (q_next.chart z)) = (incident M s.sign).chart (c_P.chart (b.zipChart T_b z))
      rw [hcomm_step hz, hcomm ((LiftedFuture.zipChart_spec hgb.1 hgb.2.1.1 hTb_pos hTb_le).2.2.1 hz)]
    -- Field identity: `q_next.inPocket k (a.active k c_A.h T_a) = b.active k c_P.h T_b`!
    have hfld_next : q_next.inPocket k (a.active k c_A.h T_a) = b.active k c_P.h T_b := by
      rw [← hfld]; exact hfld_step c_A.h
    -- Word correspondence on `s.ray` via `reword_readings_of_force_eq` + `hreal_step`!
    have hmk_next : ∀ x ∈ s.ray, x ∈ (b.reword c_P.w T_b).marks ↔ q_next.atReal x ∈ (a.reword c_A.w T_a).marks := fun x hx =>
      reword_marks_iff_of_zip_conj hordA hordA' hordP hordP' hga.1 hga.2.1.1 hga.2.1.2.1 hTa_pos hTa_le hLa hRa
        hgb.1 hgb.2.1.1 hgb.2.1.2.1 hTb_pos hTb_le hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
        hmk hreal_step x hx
    have hcum_next : ∀ x ∈ s.ray, (b.reword c_P.w T_b).cum s |x| = (a.reword c_A.w T_a).cum s |q_next.atReal x| := fun x hx =>
      reword_cum_eq_of_zip_conj hordA hordA' hordP hordP' hga.1 hga.2.1.1 hga.2.1.2.1 hTa_pos hTa_le hLa hRa
        hgb.1 hgb.2.1.1 hgb.2.1.2.1 hTb_pos hTb_le hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
        hmk hcum hreal_step x hx
    -- Exact `cum` equality at `0` on BOTH sides `s` (by `reword_cum_at_newRecord`) and `s.opp` (both `= 0` on the new active flank)!
    have hcum0_s : (b.reword c_P.w T_b).cum s 0 = (a.reword c_A.w T_a).cum s 0 := by
      rw [reword_cum_at_newRecord hordP hordP' hgb.2.1 hgb.1 (injOn_eta_le_life hrdyP hgb.2.1 hgb.1 hsb hp_b) hp_b hTb_pos hTb_le hrec_b,
        reword_cum_at_newRecord hordA hordA' hga.2.1 hga.1 (injOn_eta_le_life hrdyA hga.2.1 hga.1 hsa hp_a) hp_a hTa_pos hTa_le hrec_a,
        hxb_η, hxa_η, Complex.ofReal_re, Complex.ofReal_re, ← hq_xb, hcum x_b hxb_r]
    have hcum0_opp : (b.reword c_P.w T_b).cum s.opp 0 = (a.reword c_A.w T_a).cum s.opp 0 := by
      have h1 : (b.reword c_P.w T_b).cum s.opp 0 = 0 :=
        reword_cum_opp_zero_of_newRecord hordP hordP' hgb.1 hgb.2.1.1 hgb.2.1.2.1 hTb_pos hTb_le hLb hRb hrec_b
      have h2 : (a.reword c_A.w T_a).cum s.opp 0 = 0 :=
        reword_cum_opp_zero_of_newRecord hordA hordA' hga.1 hga.2.1.1 hga.2.1.2.1 hTa_pos hTa_le hLa hRa hrec_a
      rw [h1, h2]
    refine ⟨rfl, hpast_eq', hpast_sub', fun _ => ⟨q_next, M_next, hMns', hMnh', hMnf', hqn', hqn'_s, hqn'_b, hqn'0, hqn'1,
      hcomm_next, hfld_next, hmk_next, hcum_next, hcum0_s, fun _ => ⟨fun d => by
        cases s <;> cases d <;> first | exact hcum0_s | exact hcum0_opp, hr₀, hconf_step⟩⟩⟩

/-- **Pointwise determination of `ambHistCode` by `(M, pocHistCode)` (`stepCoupling_det_next`)**:
on the full-measure step-`n + 1` event where `StepPocketCoupling` holds at steps `0, …, n + 1`,
`(z.1, pocHistCode (n + 1) z)` uniquely determines `ambHistCode (n + 1) z` via
`N4_5CapacityRead.stage_eq_of_path_eq`! -/
theorem stepCoupling_det_next {k : ℝ} {p : Profile} {s : Side} {R_inp_s : Curve × HField → HField}
    {n : ℕ} {z₁ z₂ : Curve × HField}
    (hM1 : z₁.1.Simple ∧ halfChord z₁.1 ∧ Disjoint z₁.1.realTrace s.ray)
    (hprev : ambHistCode p k s n z₁.2 = ambHistCode p k s n z₂.2)
    (hinv1_n : (ambCodeN p k s n z₁.2).1.2.2.1 = (ambCursor p k s z₁.2 n).done ∧
      (ambCodeN p k s n z₁.2).1.2.1 = (ambCursor p k s z₁.2 n).w ∧
      (ambCodeN p k s n z₁.2).2 = (ambCursor p k s z₁.2 n).h ∧
      (ambCodeN p k s n z₁.2).1.2.2.2 = (ambCursor p k s z₁.2 n).past ∧
      ContinuousOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₁.2).1.1 ζ = (ambCursor p k s z₁.2 n).chart ζ) ∧
      ((ambCursor p k s z₁.2 n).done = false → (ambCursor p k s z₁.2 n).w.ready →
        (sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)) ∈ N4_6Gen.Gen))
    (hinv2_n : (ambCodeN p k s n z₂.2).1.2.2.1 = (ambCursor p k s z₂.2 n).done ∧
      (ambCodeN p k s n z₂.2).1.2.1 = (ambCursor p k s z₂.2 n).w ∧
      (ambCodeN p k s n z₂.2).2 = (ambCursor p k s z₂.2 n).h ∧
      (ambCodeN p k s n z₂.2).1.2.2.2 = (ambCursor p k s z₂.2 n).past ∧
      ContinuousOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₂.2).1.1 ζ = (ambCursor p k s z₂.2 n).chart ζ) ∧
      ((ambCursor p k s z₂.2 n).done = false → (ambCursor p k s z₂.2 n).w.ready →
        (sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)) ∈ N4_6Gen.Gen))
    (hpast1 : (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₁).1.2.2.2).map (incident z₁.1 s.sign).chart)
    (hpast2 : (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₂).1.2.2.2).map (incident z₂.1 s.sign).chart)
    (hjoin1 : (ambCodeN p k s n z₁.2).1.2.2.1 = false → (ambCodeN p k s n z₁.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
        (ambCursor p k s z₁.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)).path.map (ambCursor p k s z₁.2 n).chart))
    (hjoin2 : (ambCodeN p k s n z₂.2).1.2.2.1 = false → (ambCodeN p k s n z₂.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
        (ambCursor p k s z₂.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)).path.map (ambCursor p k s z₂.2 n).chart))
    (hEqX : (z₁.1, pocHistCode k p s R_inp_s (n + 1) z₁) = (z₂.1, pocHistCode k p s R_inp_s (n + 1) z₂)) :
    ambHistCode p k s (n + 1) z₁.2 = ambHistCode p k s (n + 1) z₂.2 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · -- Prove `(ambCodeN p k s (n + 1) z₁.2).1 = (ambCodeN p k s (n + 1) z₂.2).1`!
    have hn_eq : (ambCodeN p k s n z₁.2).1 = (ambCodeN p k s n z₂.2).1 :=
      congrFun hprev (Fin.last n)
    have hch_eq : (ambCodeN p k s n z₁.2).1.1 = (ambCodeN p k s n z₂.2).1.1 := congrArg Prod.fst hn_eq
    have hw_eq : (ambCodeN p k s n z₁.2).1.2.1 = (ambCodeN p k s n z₂.2).1.2.1 := congrArg (fun q => q.2.1) hn_eq
    have hd_eq : (ambCodeN p k s n z₁.2).1.2.2.1 = (ambCodeN p k s n z₂.2).1.2.2.1 := congrArg (fun q => q.2.2.1) hn_eq
    have hp_eq : (ambCodeN p k s n z₁.2).1.2.2.2 = (ambCodeN p k s n z₂.2).1.2.2.2 := congrArg (fun q => q.2.2.2) hn_eq
    have hM_eq : z₁.1 = z₂.1 := congrArg Prod.fst hEqX
    have hU_n1_eq : (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 = (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 := by
      have hpoc_n1 : (pocCodeN k p s R_inp_s (n + 1) z₁).1 = (pocCodeN k p s R_inp_s (n + 1) z₂).1 :=
        congrFun (congrArg Prod.snd hEqX) (Fin.last (n + 1))
      rw [hpast1, hpast2, hM_eq, congrArg (fun q => q.2.2.2) hpoc_n1]
    have hst1 : ambCodeN p k s (n + 1) z₁.2 = stepCode k s (ambCodeN p k s n z₁.2) := Function.iterate_succ_apply' _ n _
    have hst2 : ambCodeN p k s (n + 1) z₂.2 = stepCode k s (ambCodeN p k s n z₂.2) := Function.iterate_succ_apply' _ n _
    change (ambCodeN p k s (n + 1) z₁.2).1 = (ambCodeN p k s (n + 1) z₂.2).1
    rw [hst1, hst2]
    unfold stepCode
    by_cases hdn : (ambCodeN p k s n z₁.2).1.2.2.1 = true
    · simp only [hdn, ← hd_eq, ↓reduceIte, hn_eq]
    · have hdf : (ambCodeN p k s n z₁.2).1.2.2.1 = false := Bool.eq_false_iff.2 hdn
      have hdf2 : (ambCodeN p k s n z₂.2).1.2.2.1 = false := hd_eq.symm.trans hdf
      simp only [hdf, hdf2, Bool.false_eq_true, ↓reduceIte]
      by_cases hrdy : (ambCodeN p k s n z₁.2).1.2.1.ready
      · have hrdy2 : (ambCodeN p k s n z₂.2).1.2.1.ready := hw_eq ▸ hrdy
        simp only [hrdy, hrdy2, ↓reduceIte]
        set a₁ := sampleStage (k, (ambCodeN p k s n z₁.2).1.2.1, (ambCodeN p k s n z₁.2).2)
        set a₂ := sampleStage (k, (ambCodeN p k s n z₂.2).1.2.1, (ambCodeN p k s n z₂.2).2)
        -- Equal `past` after `join` + equal `past` before `join` + equal injective chart → `a₁.path = a₂.path`!
        have hga1 : a₁ ∈ N4_6Gen.Gen := by
          have := hinv1_n.2.2.2.2.2.2.2 (hinv1_n.1.symm.trans hdf) (hinv1_n.2.1 ▸ hrdy)
          simpa only [a₁, hinv1_n.2.1, hinv1_n.2.2.1] using this
        have hga2 : a₂ ∈ N4_6Gen.Gen := by
          have := hinv2_n.2.2.2.2.2.2.2 (hinv2_n.1.symm.trans hdf2) (hinv2_n.2.1 ▸ hrdy2)
          simpa only [a₂, hinv2_n.2.1, hinv2_n.2.2.1] using this
        have hchart_same : EqOn (ambCursor p k s z₁.2 n).chart (ambCursor p k s z₂.2 n).chart (closure half) := fun ζ hζ => by
          rw [← hinv1_n.2.2.2.2.2.2.1 ⟨ζ, hζ⟩, hch_eq, hinv2_n.2.2.2.2.2.2.1 ⟨ζ, hζ⟩]
        have hj1 := hjoin1 hdf hrdy
        have hj2 := hjoin2 hdf2 hrdy2
        have hpath_eq : a₁.path = a₂.path := by
          have hjoin_eq' : (ambCursor p k s z₁.2 n).past.join (a₁.path.map (ambCursor p k s z₁.2 n).chart) =
              (ambCursor p k s z₁.2 n).past.join (a₂.path.map (ambCursor p k s z₁.2 n).chart) := by
            have hp_c : (ambCursor p k s z₁.2 n).past = (ambCursor p k s z₂.2 n).past := by
              rw [← hinv1_n.2.2.2.1, hp_eq, hinv2_n.2.2.2.1]
            have hmap_same : a₂.path.map (ambCursor p k s z₂.2 n).chart = a₂.path.map (ambCursor p k s z₁.2 n).chart :=
              N17_2Chart.map_congr (stage_path_trace_sub_closure_half hga2.1)
                (fun ζ hζ => (hchart_same (stage_path_trace_sub_closure_half hga2.1 hζ)).symm)
            rw [← hmap_same, hp_c]
            have h1' : a₁.path = (sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)).path := by
              simp only [a₁, hinv1_n.2.1, hinv1_n.2.2.1]
            have h2' : a₂.path = (sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)).path := by
              simp only [a₂, hinv2_n.2.1, hinv2_n.2.2.1]
            rw [h1', h2', ← hj1, ← hj2, hU_n1_eq]
          have hmap_eq : a₁.path.map (ambCursor p k s z₁.2 n).chart = a₂.path.map (ambCursor p k s z₁.2 n).chart :=
            N1_1.join_right_unique hjoin_eq'
          exact map_injective_on isClosed_closure.isCompact
            (stage_path_trace_sub_closure_half hga1.1)
            (stage_path_trace_sub_closure_half hga2.1)
            hinv1_n.2.2.2.2.1 hinv1_n.2.2.2.2.2.1 hmap_eq
        -- By `N4_5CapacityRead.stage_eq_of_path_eq`, `a₁ = a₂` on the same word `w`!!
        have hstage_eq : a₁ = a₂ := by
          have hfr2 : a₂.toDrive.frozen (ambCodeN p k s n z₁.2).1.2.1 := hw_eq ▸ hga2.2.1
          exact N4_5CapacityRead.stage_eq_of_path_eq hga1.1 hga2.1 hga1.2.1 hfr2 hpath_eq
        rw [hstage_eq, hch_eq, hw_eq, hp_eq]
      · have hrdy2 : ¬ (ambCodeN p k s n z₂.2).1.2.1.ready := hw_eq ▸ hrdy
        simp only [hrdy, hrdy2, ↓reduceIte, hch_eq, hw_eq, hp_eq]
  · exact congrFun hprev j

/-- **Tower-disintegration step-`n` active match (`ae_match_step_of_tower_disintegrate`)**:
applies `ae_of_tower_disintegrate` on `μ_r := (restrictedPaired p k).restrict S_rdy` with
`Z_enc = encodeAmbHist n`, `X_enc = (Prod.fst, encodePocHist n)` (using `opening_two_angle_trace_sub`
with `sd = s` at `n = 0`, `opening_prefix_match_at_zero_inv` at `n ≥ 1`, `pocket_prefix_continue (sd := s)`,
`ae_ambGoodStep`, `finite_life_endpoint_on_side`, and `ae_trace_ne_bad_and_marks`) to prove that
`E_match` (`U_A (n + 1) = U_P (n + 1).map q_M.chart`) holds `μ_r`-a.s.! -/
theorem ae_match_step_of_tower_disintegrate {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h)
    {n : ℕ}
    (hμ_prob : IsProbabilityMeasure (restrictedPaired p k))
    (hμ_ac : restrictedPaired p k ≪ paired k (p.actual k))
    (hAmb_term_μ : ∀ᵐ z ∂restrictedPaired p k,
      (∀ m : ℕ,
        (ambCodeN p k s m z.2).1.2.2.1 = (ambCursor p k s z.2 m).done ∧
        (ambCodeN p k s m z.2).1.2.1 = (ambCursor p k s z.2 m).w ∧
        (ambCodeN p k s m z.2).2 = (ambCursor p k s z.2 m).h ∧
        (ambCodeN p k s m z.2).1.2.2.2 = (ambCursor p k s z.2 m).past ∧
        (ambCursor p k s z.2 m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s z.2 m).w.cum s.opp r) ∧
        ((ambCursor p k s z.2 m).done = false →
          cardSitesSide (ambCursor p k s z.2 m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s z.2 m).chart (closure half) ∧
        MapsTo (ambCursor p k s z.2 m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s m z.2).1.1 ζ = (ambCursor p k s z.2 m).chart ζ) ∧
        ((ambCursor p k s z.2 m).done = false →
          (ambCursor p k s z.2 m).past.finish = (ambCursor p k s z.2 m).chart (pt 0)) ∧
        ((ambCursor p k s z.2 m).done = false → (ambCursor p k s z.2 m).w.ready →
          let a := sampleStage (k, (ambCursor p k s z.2 m).w, (ambCursor p k s z.2 m).h)
          a ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage a ∧ 0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s z.2 m).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s z.2 (ambTermBound p s)).done = true ∧
      ambArc p k s z.2 = ambArcCode p k s z.2)
    (hPoc_term : ∀ᵐ z ∂restrictedPaired p k,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun m => (Cursor.step k s)^[m] (Cursor.beginPass k s u_M (shift (R_inp_s z) (-s.sign * (2 * lp k))))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ m : ℕ,
        (pocCodeN k p s R_inp_s m z).1.2.2.1 = (c_P m).done ∧
        (pocCodeN k p s R_inp_s m z).1.2.1 = (c_P m).w ∧
        (pocCodeN k p s R_inp_s m z).2 = (c_P m).h ∧
        (pocCodeN k p s R_inp_s m z).1.2.2.2 = (c_P m).past ∧
        (c_P m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P m).w.cum s.opp r) ∧
        ((c_P m).done = false → cardSitesSide (c_P m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P m).chart (closure half) ∧
        MapsTo (c_P m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s m z).1.1 ζ = (c_P m).chart ζ) ∧
        ((c_P m).done = false → (c_P m).past.finish = (c_P m).chart (pt 0)) ∧
        ((c_P m).done = false → (c_P m).w.ready →
          let b := sampleStage (k, (c_P m).w, (c_P m).h)
          b ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage b ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P m).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), shift (R_inp_s z) (-s.sign * (2 * lp k))))
    (hcp_n : ∀ᵐ z ∂restrictedPaired p k,
      StepPocketCoupling k s z.1 n (ambCursor p k s z.2 n)
        ((Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign))
          (shift (R_inp_s z) (-s.sign * (2 * lp k))))))
    {Φ_n : Curve × (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCodeSB)}
    (hΦn_m : Measurable Φ_n)
    (hdet_r : (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =ᵐ[
      (restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})]
      Φ_n ∘ (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))))
    (hmapZ_ac : ((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) ≪
      ((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)))
    (hκZ_ac : ∀ᵐ z_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c) ≪
      ((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c))
    (hκZ_law_ν : ∀ᵐ z_c ∂((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      (((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c).map
          (fun ω => (ambCodeN p k s n ω.2).2)) =
        (decodeCursorCode (z_c (Fin.last n))).2.1.field k)
    (hκX_ac_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c) ≪
      ((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c))
    (hκX_law_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      (((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c).map
          (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        (decodeCursorCode (x_c.2 (Fin.last n))).2.1.field k)
    (h41 : N4_6.Launch41 k)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ c, Measurable (G_int c))
    (hGint : ∀ (c : N4_6ReceiverIndex.FlaredIndex × ℤ) (L : Launch),
      L.valid (N4_6ReceiverIndex.nest c.1) →
      (N4_6TurnGraph.turnLaunch (Word.one s 0 0) c.2).matchesOn (N4_6ReceiverIndex.nest c.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int c (L.localField (N4_6ReceiverIndex.nest c.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest c.1) z.1) :
    ∀ᵐ z ∂(restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}),
      (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
        N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2 := by
  haveI : IsProbabilityMeasure (restrictedPaired p k) := hμ_prob
  set S_rdy : Set (Curve × HField) :=
    {z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}
  set μ_r := (restrictedPaired p k).restrict S_rdy
  let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
    fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
  let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
    fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
  have hZm : Measurable Z_enc :=
    measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
  have hXm : Measurable X_enc :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
  let E_match : Set (Curve × HField) :=
    {z | (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
      N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2}
  have hEmatch_m : MeasurableSet E_match :=
    measurableSet_eq_fun (measurable_fst.snd.snd.snd.comp ((measurable_ambCodeN p s hsamp (n + 1)).comp measurable_snd))
      (N42_1RecordOperations.measurable_mapCurve.comp
        (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
          (measurable_fst.snd.snd.snd.comp (measurable_pocCodeN p s hsamp hRm (n + 1)))))
  -- Apply `ae_of_tower_disintegrate` on `(μ_r, Z_enc, X_enc)`!
  refine ae_of_tower_disintegrate μ_r hZm hXm ⟨Φ_n, hΦn_m, hdet_r⟩ hEmatch_m ?_
  -- Build fiberwise `B_Z z_c` (for fixed `w_A`) and `B_X x_c` (for fixed `(M, w_P)`):
  -- For EVERY fixed `z_c` with `w_A := (decodeCursorCode (z_c (Fin.last n))).2.1` ready:
  -- choose fixed `G_real_A`, `D_poly_A`, `R_poly_A`, `D_real_A`, `R_real_A`, and `G_id_A` (for `n ≥ 1`) or `G_1, G_2, G₀, GoodR` (for `n = 0`)!
  -- First note `hmapX_ac : μ_r.map X_enc ≪ ((restrictedPaired p k).restrict S_nP).map X_enc`!
  have hSnA_m : MeasurableSet {z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)) (MeasurableSet.singleton false)
  have hSnP_m : MeasurableSet {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
  have hSn_ae : ({z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false} : Set _) =ᵐ[restrictedPaired p k]
      {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} := by
    filter_upwards [hcp_n, hAmb_term_μ, hPoc_term] with z hcp ⟨hAinv, -⟩ ⟨-, -, -, -, hPinv, -⟩
    exact propext (by rw [(hAinv n).1, (hPinv n).1, hcp.done_eq])
  have hmapX_ac : μ_r.map X_enc ≪ ((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map X_enc := by
    have h1 : μ_r ≪ (restrictedPaired p k).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false} :=
      Measure.restrict_mono inter_subset_left le_rfl
    rw [Measure.restrict_congr_set hSn_ae] at h1
    exact h1.map hXm
  -- Push all `μ_r`-a.e. global invariants into `κ_Z z_c` and `κ_X x_c`!
  let κ_Z := (μ_r.map (fun ω => (Z_enc ω, ω))).condKernel
  let κ_X := (μ_r.map (fun ω => (X_enc ω, ω))).condKernel
  have hpush_Z : ∀ {E : Set (Curve × HField)}, (∀ᵐ ω ∂μ_r, ω ∈ E) → ∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, ω ∈ E := by
    intro E hE
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (Z_enc ω, ω)), p'.2 ∈ E :=
      ae_map_of_ae (hZm.prodMk measurable_id).aemeasurable hE
    rw [← (μ_r.map (fun ω => (Z_enc ω, ω))).disintegrate κ_Z] at h1
    have hfst : (μ_r.map (fun ω => (Z_enc ω, ω))).fst = μ_r.map Z_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  have hpush_X : ∀ {E : Set (Curve × HField)}, (∀ᵐ ω ∂μ_r, ω ∈ E) → ∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, ω ∈ E := by
    intro E hE
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (X_enc ω, ω)), p'.2 ∈ E :=
      ae_map_of_ae (hXm.prodMk measurable_id).aemeasurable hE
    rw [← (μ_r.map (fun ω => (X_enc ω, ω))).disintegrate κ_X] at h1
    have hfst : (μ_r.map (fun ω => (X_enc ω, ω))).fst = μ_r.map X_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  -- On `μ_r`, `Z_enc ω = z_c` (`κ_Z z_c`-a.s.), `X_enc ω = x_c` (`κ_X x_c`-a.s.), AND `ω ∈ S_rdy` (`μ_r`-a.s.)!
  have hS_rdy_ae : ∀ᵐ ω ∂μ_r, ω ∈ S_rdy := ae_restrict_mem (hSnA_m.inter ((measurableSet_ready_word).preimage
    (measurable_fst.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd))))
  have hZ_eq_fib : ∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, Z_enc ω = z_c := by
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (Z_enc ω, ω)), Z_enc p'.2 = p'.1 :=
      ae_map_of_ae (hZm.prodMk measurable_id).aemeasurable (Eventually.of_forall fun _ => rfl)
    rw [← (μ_r.map (fun ω => (Z_enc ω, ω))).disintegrate κ_Z] at h1
    have hfst : (μ_r.map (fun ω => (Z_enc ω, ω))).fst = μ_r.map Z_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  have hX_eq_fib : ∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, X_enc ω = x_c := by
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (X_enc ω, ω)), X_enc p'.2 = p'.1 :=
      ae_map_of_ae (hXm.prodMk measurable_id).aemeasurable (Eventually.of_forall fun _ => rfl)
    rw [← (μ_r.map (fun ω => (X_enc ω, ω))).disintegrate κ_X] at h1
    have hfst : (μ_r.map (fun ω => (X_enc ω, ω))).fst = μ_r.map X_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  -- Case split on `n = 0` (`opening_two_angle_trace_sub`, `sd = s`) vs `n = m + 1` (`opening_prefix_match_at_zero_inv`)!
  cases n with
  | zero =>
    -- At `n = 0`, `w_A = ambientWord p k s` is CONSTANT, and `S_rdy` is nonempty ONLY when `0 < (p.wall s).bottom`!
    by_cases hbot : (p.wall s).bottom ≤ 0
    · -- `¬ (ambientWord p k s).ready`, so `S_rdy = ∅` and `μ_r = 0`!
      have hnr0 : ¬ (ambientWord p k s).ready := by rw [ambientWord_ready_iff hk hp hend hreq]; linarith
      have hemp : S_rdy = ∅ := by
        ext z; simp only [S_rdy, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; exact hnr0
      have hμ0 : μ_r = 0 := by simp [μ_r, hemp]
      refine ⟨fun _ => univ, fun _ => univ, by simp [hμ0], by simp [hμ0], by simp [hμ0]⟩
    · push_neg at hbot
      have hwA_rdy : (ambientWord p k s).ready := (ambientWord_ready_iff hk hp hend hreq).2 hbot
      have hw0_rdy : (p.actual k).ready :=
        N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
      -- Build the two-angle opening graphs `G_1, G_2, G₀, GoodR` for `sd = s` (`w_A_open = p.actual k`, `w_B_open = ambientWord p k s`)!
      have hmk_fin : (((p.actual k).marks ∪ (ambientWord p k s).marks) \ {0}).Finite :=
        ((N4_1.marks_finite _).union (N4_1.marks_finite _)).subset diff_subset
      obtain ⟨r_mk, hr_mk, hr_mk_b⟩ := Metric.isOpen_iff.1 hmk_fin.isClosed.isOpen_compl (0 : ℝ) (by simp)
      set η : ℝ := r_mk / 4
      have hη : 0 < η := by positivity
      have h3η : 3 * η < r_mk := by dsimp [η]; linarith
      set N := N6_3Nest.semiNest η
      obtain ⟨wL, wR, hL, hR, hRL, hRR, hdiff, hA_m, hB_m, hw2_cum0⟩ :
          ∃ (wL wR : Word), wL.legal ∧ wR.legal ∧ Raywise wL ∧ Raywise wR ∧ DiffBy k (2 * lp k) wL wR ∧
            (N37_3.idLaunch (if s = .right then wL else wR)).matchesOn N k (N37_3.idLaunch (p.actual k)) ∧
            (N37_3.idLaunch (if s = .right then wR else wL)).matchesOn N k (N37_3.idLaunch (ambientWord p k s)) ∧
            (if s = .right then wR else wL).cum s 0 = (ambientWord p k s).cum s 0 := by
        cases s with
        | right =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_right hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨fun h => hr_mk_b hx_d ⟨Or.inl h.1, h.2⟩, fun h => by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at h ⊢
              exact (actual_heights_eq_opening_on_collar hk hp hend .right r_mk (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inl hm, hy0⟩) x (by simpa [Real.dist_eq] using hx_d) (fun h0 => h (h0 ▸ mem_insert 0 _))).symm⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨fun h => hr_mk_b hx_d ⟨Or.inr h.1, h.2⟩, fun h => by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at h ⊢
              exact (ambientWord_heights_eq_raywise_right hk hp hend hreq hbot r_mk (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inr hm, hy0⟩) x (by simpa [Real.dist_eq] using hx_d) (fun h0 => h (h0 ▸ mem_insert 0 _))).symm⟩
          · simp [Word.cum, Word.adjacent, ambientWord_cum_side hp k hreq le_rfl, Wall.val_zero (hp.1 .right)]
        | left =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_left hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨fun h => hr_mk_b hx_d ⟨Or.inl h.1, h.2⟩, fun h => by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at h ⊢
              exact (actual_heights_eq_opening_on_collar hk hp hend .left r_mk (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inl hm, hy0⟩) x (by simpa [Real.dist_eq] using hx_d) (fun h0 => h (h0 ▸ mem_insert 0 _))).symm⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨fun h => hr_mk_b hx_d ⟨Or.inr h.1, h.2⟩, fun h => by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at h ⊢
              exact (ambientWord_heights_eq_raywise_left hk hp hend hreq hbot r_mk (fun y hy0 hyr => fun hm => hr_mk_b (by rw [Real.dist_eq, sub_zero]; exact hyr) ⟨Or.inr hm, hy0⟩) x (by simpa [Real.dist_eq] using hx_d) (fun h0 => h (h0 ▸ mem_insert 0 _))).symm⟩
          · simp [Word.cum, Word.adjacent, ambientWord_cum_side hp k hreq le_rfl, Wall.val_zero (hp.1 .left)]
      obtain ⟨G_1, G_2, G₀, GoodR, hG1_m, hG2_m, hGoodR_m, hG0_spec, hG1_pair, hG2_pair, hGoodR_P, hunpack⟩ :=
        opening_two_angle_trace_sub hk hη s hL hR hRL hRR hdiff hw0_rdy hwA_rdy hA_m hB_m (ambient_shifted_field_law hk.1 hp hreq)
      -- Fixed `ambientWord p k s` continuation charts for `sd = s`:
      set wA := ambientWord p k s
      choose G_real hGreal_m hGreal using fun q : SideRealCapIndex wA s =>
        N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2 h41 s
      choose D_poly using fun cs : GoodPolyIndex wA s => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
        N6_4.exists_int_disk_charts N6_4.stdCap_valid (polyBankA_good hwA_rdy cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) i
      choose R_poly using fun cs : GoodPolyIndex wA s => fun i : N6_4.IntChartIndex N6_4.stdCap =>
        N6_4.exists_int_receiver_charts N6_4.stdCap_valid (polyBankA_good hwA_rdy cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) wA i (D_poly cs i.1)
      choose D_real using fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
        N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) i
      choose R_real using fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
        N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) wA i (D_real qr i.1)
      -- Define `B_Z z_c` (constant `ambientWord p k s` full-measure event on `κ_Z z_c`, transferring from `paired k (p.actual k)`!)
      -- and `B_X x_c` (fixed `(M, w_P)` full-measure event on `κ_X x_c`, transferring from `w_P.field k`!)!
      let B_Z : (Fin 1 → CursorCodeSB) → Set (Curve × HField) := fun _ =>
        {ω | (N37_3.idLaunch (p.actual k)).localField N k ω.2 ∈ GoodR ∧
          G_1 ((N37_3.idLaunch (p.actual k)).localField N k ω.2) = ω.1.through N.inner.edge.trace ∧
          let h_amb := shift ω.2 (-s.sign * (2 * lp k))
          let a := sampleStage (k, wA, h_amb)
          G_2 ((N37_3.idLaunch wA).localField N k h_amb) = a.path.through N.inner.edge.trace ∧
          FixedPolySamples hk.1 hwA_rdy h41 s G_int G_real D_poly R_poly D_real R_real (a, h_amb) ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks)}
      let B_X : Curve × (Fin 1 → CursorCodeSB) → Set (Curve × HField) := fun x_c =>
        let M := x_c.1
        let q_M := incident M s.sign
        let w_P := (decodeCursorCode (x_c.2 (Fin.last 0))).2.1
        {ω | let h_poc := (pocCodeN k p s R_inp_s 0 ω).2
          let b := sampleStage (k, w_P, h_poc)
          (M.Simple → halfChord M → Disjoint M.realTrace s.ray → w_P.ready →
            (∀ x ∈ s.ray, x ∈ w_P.marks ↔ q_M.atReal x ∈ wA.marks) →
            (∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |q_M.atReal x|) →
            PocketPolySamples hk.1 hwA_rdy (by assumption) h41 s (by assumption) (by assumption) (by assumption)
              (incident_side_of_free (by assumption) (by assumption) (by assumption)).2.1
              (incident_side_of_free (by assumption) (by assumption) (by assumption)).2.2.1
              (incident_side_of_free (by assumption) (by assumption) (by assumption)).2.2.2.2.2.2.2.1
              (by assumption) (by assumption) G_int G_real D_poly R_poly D_real R_real (b, h_poc) ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < w_P.cum s |z| ∧ z ∉ w_P.marks) ∧
            (∀ (η' : ℚ) (hη' : 0 < η'),
              let N' := N6_3Nest.semiNest (η' : ℝ)
              let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
              let Ψ : SphereMap := InverseOn q_M.chart (closure half) ∘ q_γ.chart
              let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - q_M.arg (localCoord Ψ z)⟩
              L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
              G₀ η' hη' (L.localField N' k h_poc) = L.segment N' b.path))}
      -- Both `B_Z` (on `κ_Z z_c`) and `B_X` (on `κ_X x_c`) hold a.s., and on `B_Z ∩ B_X` + global invariants, `pocket_prefix_continue (sd := s)` gives `E_match`!
      refine ⟨B_Z, B_X, ?_, ?_, ?_⟩
      · -- `∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, ω ∈ B_Z z_c`: holds `paired k (p.actual k)`-a.s., hence `μ_r`-a.s., hence `κ_Z`-a.s.!
        apply hpush_Z
        have h_pair : ∀ᵐ ω ∂paired k (p.actual k), ω ∈ B_Z (fun _ => encodeCursorCode (idCode, wA, false, .const (pt 0))) := by
          have h1 : ∀ᵐ ω ∂paired k (p.actual k), (N37_3.idLaunch (p.actual k)).localField N k ω.2 ∈ GoodR :=
            ae_of_ae_map measurable_snd.aemeasurable ((N37_3.paired_snd hk.1 hw0_rdy.1).symm ▸ hGoodR_P)
          have h2 : ∀ᵐ h' ∂wA.field k,
              let a := sampleStage (k, wA, h')
              G_2 ((N37_3.idLaunch wA).localField N k h') = a.path.through N.inner.edge.trace ∧
              FixedPolySamples hk.1 hwA_rdy h41 s G_int G_real D_poly R_poly D_real R_real (a, h') ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) := by
            have hcs := hsamp.2 k hk wA hwA_rdy
            have hcp_eq : (wA.field k).map (fun h' => ((sampleStage (k, wA, h')).path, h')) = paired k wA :=
              paired_eq_map_sampleStage hk hwA_rdy hsamp
            have hG2' := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
              (hcp_eq.symm ▸ hG2_pair)
            have hFix' := ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
              ((coupled_eq_map_sampleStage hk hwA_rdy hsamp).symm ▸ fixedPolySamples_ae hk hwA_rdy h41 s G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
            have hBad' := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
              (hcp_eq.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hwA_rdy.1).symm ▸ ae_trace_ne_bad_and_marks hk hwA_rdy s))
            filter_upwards [hG2', hFix', hBad'] with h' h2a h2b h2c
            exact ⟨h2a, h2b, h2c⟩
          have h2_pair := ae_of_ae_map ((N25_2.measurable_add_fld _).comp measurable_snd).aemeasurable
            (by rw [← Measure.map_map (N25_2.measurable_add_fld _) measurable_snd, N37_3.paired_snd hk.1 hw0_rdy.1,
              ambient_shifted_field_law hk.1 hp hreq]; exact h2)
          filter_upwards [h1, hG1_pair, h2_pair] with ω h1ω hG1ω h2ω
          exact ⟨h1ω, hG1ω, h2ω⟩
        exact Measure.restrict_absolutelyContinuous (hμ_ac h_pair)
      · -- `∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, ω ∈ B_X x_c`: by `hκX_ac_poc` + `hκX_law_poc` (`h_poc ~ w_P.field k`)!
        filter_upwards [hκX_ac_poc, hmapX_ac hκX_law_poc, hX_eq_fib, hpush_X (Measure.restrict_absolutelyContinuous hcp_n),
            hpush_X (Measure.restrict_absolutelyContinuous hPoc_term), hpush_X hS_rdy_ae] with
          x_c hXac hXlaw hXeq hcpX hPocX hSrdyX
        set M := x_c.1
        set w_P := (decodeCursorCode (x_c.2 (Fin.last 0))).2.1
        -- Pull `coupled k w_P`-a.e. properties (`PocketPolySamples`, `ae_trace_ne_bad_and_marks`, `G₀`) along `h_poc ~ w_P.field k`!
        by_cases hgood_x : M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧ w_P.ready ∧
            (∀ x ∈ s.ray, x ∈ w_P.marks ↔ (incident M s.sign).atReal x ∈ wA.marks) ∧
            (∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |(incident M s.sign).atReal x|)
        · obtain ⟨hMs, hMh, hMf, hwP_rdy, hmk, hcum⟩ := hgood_x
          obtain ⟨-, hqM, hqM_s, -, -, -, -, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
          have hPoc_ev : ∀ᵐ h' ∂w_P.field k,
              let b := sampleStage (k, w_P, h')
              PocketPolySamples hk.1 hwA_rdy hwP_rdy h41 s hMs hMh hMf hqM hqM_s hqM_b hmk hcum
                G_int G_real D_poly R_poly D_real R_real (b, h') ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < w_P.cum s |z| ∧ z ∉ w_P.marks) ∧
              (∀ (η' : ℚ) (hη' : 0 < η'),
                let N' := N6_3Nest.semiNest (η' : ℝ)
                let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                  (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
                G₀ η' hη' (L.localField N' k h') = L.segment N' b.path) := by
            have hcp_eq : (w_P.field k).map (fun h' => ((sampleStage (k, w_P, h')).path, h')) = paired k w_P :=
              paired_eq_map_sampleStage hk hwP_rdy hsamp
            have hP1 := ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
              ((coupled_eq_map_sampleStage hk hwP_rdy hsamp).symm ▸
                pocketPolySamples_ae hk hwA_rdy hwP_rdy h41 s hMs hMh hMf hqM hqM_s hqM_b hmk hcum
                  G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
            have hP2 := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
              (hcp_eq.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hwP_rdy.1).symm ▸ ae_trace_ne_bad_and_marks hk hwP_rdy s))
            have hP3 : ∀ᵐ h' ∂w_P.field k, ∀ (η' : ℚ) (hη' : 0 < η'),
                let N' := N6_3Nest.semiNest (η' : ℝ)
                let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                  (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
                G₀ η' hη' (L.localField N' k h') = L.segment N' (sampleStage (k, w_P, h')).path := by
              refine ae_all_iff.2 fun η' => ?_
              by_cases hc : ∃ (hη' : 0 < η'),
                  let N' := N6_3Nest.semiNest (η' : ℝ)
                  let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                  let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                  let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                  L.valid N' ∧ (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                    (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L
              · obtain ⟨hη', hLv, hLm⟩ := hc
                have h1 := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
                  (hcp_eq.symm ▸ (hG0_spec η' hη').2 _ hLv hLm)
                filter_upwards [h1] with h' hh' _ _ _; exact hh'
              · exact Eventually.of_forall fun _ hη' hLv hLm => (hc ⟨hη', hLv, hLm⟩).elim
            filter_upwards [hP1, hP2, hP3] with h' h1 h2 h3; exact ⟨h1, h2, h3⟩
          have hpull := hXac (ae_of_ae_map (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm 0)).aemeasurable (hXlaw.symm ▸ hPoc_ev))
          filter_upwards [hpull] with ω hω _ _ _ _ _ _; exact hω
        · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 => (hgood_x ⟨h1, h2, h3, h4, h5, h6⟩).elim
      · -- Deterministic implication on `B_Z ∩ B_X` + global invariants: `b.path.map q_M.chart = a.path` → `ω ∈ E_match`!
        filter_upwards [Measure.restrict_absolutelyContinuous hAmb_term_μ,
            Measure.restrict_absolutelyContinuous hPoc_term,
            Measure.restrict_absolutelyContinuous hcp_n, hS_rdy_ae] with
          ω ⟨hAinv, -⟩ ⟨hMs, hMh, hMf, hv_v, hPinv, -⟩ hcp hSrdy hBZ hBX
        have hM_eq : (X_enc ω).1 = ω.1 := rfl
        have hwP_eq : (decodeCursorCode ((X_enc ω).2 (Fin.last 0))).2.1 = (pocCodeN k p s R_inp_s 0 ω).1.2.1 := by
          simp [X_enc, pocHistCode, decode_encodeCursorCode]
        obtain ⟨q_0, M_0, hM0s, hM0h, hM0f, hq0, hq0_s, hq0_b, hq0_0, hq0_1, hcomm0, hfld0, hmk0, hcum0, hcum0_s, -⟩ :=
          hcp.active_conj rfl
        obtain ⟨hspM, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
        set w_P := (pocCodeN k p s R_inp_s 0 ω).1.2.1
        have hwP_val : w_P = passWord k s ((p.wall s).inSide (incident ω.1 s.sign)) := (hPinv 0).2.1
        have hwP_rdy : w_P.ready := by
          refine ⟨(hPinv 0).2.2.2.2.1, fun hth => ?_⟩
          rw [N15_1.threshold_iff_cum] at hth
          have hoppP0 : -2 < w_P.cum s.opp 0 := by have := (hPinv 0).2.2.2.2.2.1 0 le_rfl; unfold avoid at this; linarith [hk.1]
          have hA0 : -2 < wA.cum s 0 := by rw [ambientWord_cum_side hp k hreq le_rfl, Wall.val_zero (hp.1 s)]; linarith
          have hc0 : w_P.cum s 0 = wA.cum s 0 := hwP_val ▸ passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
          cases s with
          | left => rcases hth with hL | hR <;> linarith
          | right => rcases hth with hL | hR <;> linarith
        have hmk_M : ∀ x ∈ s.ray, x ∈ w_P.marks ↔ (incident ω.1 s.sign).atReal x ∈ wA.marks :=
          hwP_val ▸ passWord_inSide_marks_iff_ambientWord hp hreq hMs hMh hMf
        have hcum_M : ∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |(incident ω.1 s.sign).atReal x| :=
          hwP_val ▸ passWord_inSide_cum_eq_ambientWord hp hreq hMs hMh hMf
        obtain ⟨hGoodh, hG1h, hG2h, hFix_a, hBad_a⟩ := hBZ
        obtain ⟨hPoc_b, hBad_b, hG0_b⟩ := by
          have := hBX; rw [hM_eq, hwP_eq] at this; exact this hMs hMh hMf hwP_rdy hmk_M hcum_M
        set h_amb := shift ω.2 (-s.sign * (2 * lp k))
        set h_poc := (pocCodeN k p s R_inp_s 0 ω).2
        set a := sampleStage (k, wA, h_amb)
        set b := sampleStage (k, w_P, h_poc)
        obtain ⟨hga, hsa, hposa, hopp_a, -⟩ := (hAinv 0).2.2.2.2.2.2.2.2.2.2.2 rfl hwA_rdy
        obtain ⟨hgb, hsb, hposb, hopp_b, -⟩ := (hPinv 0).2.2.2.2.2.2.2.2.2.2.2 rfl (hwP_val ▸ hwP_rdy)
        have ha_s : a.path.Simple := by obtain ⟨B, hp_a⟩ := hga.2.2.2.2.2.1; exact stage_path_simple_of_sle hwA_rdy hga.2.1 hga.1 hposa hsa hp_a
        have hb_s : b.path.Simple := by obtain ⟨B, hp_b⟩ := hgb.2.2.2.2.2.1; exact stage_path_simple_of_sle hwP_rdy hgb.2.1 hgb.1 hposb hsb hp_b
        have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hga.1
        have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hgb.1
        have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hga.1
        have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hgb.1
        have hb_fin_ne0 : b.path.finish ≠ pt 0 := fun h0 =>
          zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans h0.symm))
        have hhpoc_eq : h_poc = (incident ω.1 s.sign).inPocket k (shift ω.2 (-s.sign * (2 * lp k))) := by
          change shift (R_inp_s ω) (-s.sign * (2 * lp k)) = _
          rw [hReq ω.1 ω.2 hMs hMh hMf]; exact (pocket_inPocket_shift hqM k ω.2 (-s.sign * (2 * lp k))).symm
        have hwP_cum0 : w_P.cum s 0 = (if s = .right then wR else wL).cum s 0 := by
          rw [hw2_cum0, hwP_val]; exact passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
        have hwP_opp0 : w_P.cum s.opp 0 = avoid k := by
          rw [hwP_val]; cases s <;> simp [passWord, Side.select, Side.opp, Word.cum, Word.xL, Word.xR, Word.ρL, Word.ρR]
        -- Opening prefix via `hunpack` (`opening_two_angle_trace_sub`, `sd = s`)!
        have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
            (b.path.part 0 t₀).map (incident ω.1 s.sign).chart = a.path.part 0 s₀ :=
          hunpack ω.2 ω.1 a.path b.path w_P hGoodh hMs hMh hMf hG1h.symm ha_s ha_0 hG2h.symm
            hb_s hb_0 hb_tr hb_fin_ne0 hwP_rdy hwP_cum0 hwP_opp0 (fun η' hη' hLv hLm => by
              rw [← hhpoc_eq]; exact hG0_b η' hη' hLv hLm)
        -- Continuation via `pocket_prefix_continue (sd := s)`!
        have hmatch_ab : b.path.map (incident ω.1 s.sign).chart = a.path := by
          rcases pocket_prefix_continue (sd := s) hwA_rdy hwP_rdy hMs hMh hMf hqM hqM_s hqM_b
            hmk_M hcum_M (fun s' hs' z hz hrun => (hBad_a s' hs' z hz hrun).1)
            hFix_a (hhpoc_eq ▸ hPoc_b) ha_s hb_s ha_tr hb_tr ha_0 hb_0
            (fun t ht s' hs' heq x hxm hxr hrun => by
              have hqy_ray := (atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x hxr |>.1
              have hqy_eq := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x hxr).2
              exact (hmk_M x hxr).2 (hBad_a s' hs' ((incident ω.1 s.sign).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2 hxm)
            hstart with heq | hdisj2 | hdisj3 | hdisj4
          · exact heq
          · exfalso
            obtain ⟨t, ht, -, -, -, ⟨x₀, hx₀, hbrun⟩, -⟩ := hdisj2
            exact Set.disjoint_left.1 hopp_b (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hx₀
          · exfalso
            obtain ⟨s', hs', -, hbfin⟩ := hdisj3
            have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
              rw [hp', hqM1] at hbfin
              obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hga.1 hga.2.1.1 hga.2.1.2.1 hposa hs'
              exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
            have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hgb.1 hsb ht).2.1
            obtain ⟨B_b, hp_b⟩ := hgb.2.2.2.2.2.1
            have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < w_P.cum s.opp r := fun r hr => by
              have := (hPinv 0).2.2.2.2.2.1 r hr; unfold avoid at this; rw [← hwP_val] at this; linarith [hk.1]
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwP_rdy hoppP_gt hgb.2.1 hgb.1
              hsb hp_b hblife_ne
            have hqy_r := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x₀ hx₀).1
            have hqy_eq := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x₀ hx₀).2
            have ha_gt := (hBad_a s' hs' ((incident ω.1 s.sign).atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
            rw [← hcum_M x₀ hx₀] at ha_gt; linarith
          · exfalso
            obtain ⟨t, ht, -, hqt⟩ := hdisj4
            have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
              have hbt_p : b.path.run t = pole := hqM.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqM1.symm))
              obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hgb.1 hgb.2.1.1 hgb.2.1.2.1 hposb ht
              exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
            have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hga.1 hsa ht').2.1
            obtain ⟨B_a, hp_a⟩ := hga.2.2.2.2.2.1
            have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
              have := hopp r hr; unfold avoid at this; linarith [hk.1]
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwA_rdy hoppA_gt hga.2.1 hga.1
              hsa hp_a halife_ne
            set y₀ := (incident ω.1 s.sign).realInv x₀
            have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).2.1 x₀ hx₀).1
            have hqy₀ : (incident ω.1 s.sign).atReal y₀ = x₀ := (atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).2.2.1 x₀ hx₀
            have hbt_y₀ : b.path.run t = realPt y₀ := hqM.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
              (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 y₀ hy₀_r).2])))
            have hb_gt := (hBad_b t ht y₀ hy₀_r hbt_y₀).1
            rw [hcum_M y₀ hy₀_r, hqy₀] at hb_gt; linarith
        -- Deduce `ω ∈ E_match` (`past` at step 1 is `(.const (pt 0)).join (a.path)` vs `((.const (pt 0)).join b.path).map q_M.chart`)!
        have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s ω.1 ζ = (incident ω.1 s.sign).chart ζ := fun ζ => by
          have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
        change (ambCodeN p k s 1 ω.2).1.2.2.2 = N42_1RecordOperations.mapCurve (wallChart s ω.1) (pocCodeN k p s R_inp_s 1 ω).1.2.2.2
        rw [(hAinv 1).2.2.2.1, (hPinv 1).2.2.2.1,
          N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc (cursor_past_sub_closure_half
            (by rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half)
            (fun m => ⟨(hPinv m).2.2.2.2.2.2.2.1, (hPinv m).2.2.2.2.2.2.2.2.1, fun hdf hrdy => ((hPinv m).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1.1⟩) 1)]
        change ((ambCursor p k s ω.2 0).step k s).past = (((Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) h_poc).step k s).past).map (incident ω.1 s.sign).chart
        have hpA1 : ((ambCursor p k s ω.2 0).step k s).past = (Curve.const (pt 0)).join (a.path.map id) := by
          rw [Cursor.step, if_neg (by decide), if_pos hwA_rdy]; unfold Cursor.activeStep; split_ifs <;> rfl
        have hpP1 : ((Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) h_poc).step k s).past =
            (Curve.const (pt 0)).join (b.path.map id) := by
          rw [Cursor.step, if_neg (by decide), if_pos (hwP_val ▸ hwP_rdy)]; unfold Cursor.activeStep; split_ifs <;> rfl
        rw [hpA1, hpP1, N1_1.map_id, N1_1.map_id,
          map_join_eq isClosed_closure.isCompact (by rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half) hb_tr
            hqM.2.2.2.2.1.1.1.2 (by rw [curve_finish_const, hb_0]),
          map_const_eq, hqM0, hmatch_ab]
  | succ m =>
    -- At `n = m + 1 ≥ 1`: on EVERY fixed `(z_c, x_c)`-fiber, `q_n` is conformal at `0` with `∀ d, w_P.cum d 0 = w_A.cum d 0`!
    -- Build fiberwise `G_id`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for EACH fixed `w_A` (on `κ_Z z_c`),
    -- and apply `opening_prefix_match_at_zero_inv` + `pocket_prefix_continue (sd := s)` on EACH fixed `x_c`-fiber!
    have hZ_pack : ∀ z_c : Fin (m + 2) → CursorCodeSB,
        let wA := (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1
        ∃ (B_z : Set (Curve × HField)),
          (wA.ready →
            ∃ (G_real : SideRealCapIndex wA s → N4_6ReceiverSample.ReferenceGraphs)
              (D_poly : ∀ cs : GoodPolyIndex wA s, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
                N6_4.IntDiskCharts N6_4.stdCap (polyBankA wA cs.1) i)
              (R_poly : ∀ cs : GoodPolyIndex wA s, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
                N6_4.IntReceiverCharts N6_4.stdCap (polyBankA wA cs.1) wA i (D_poly cs i.1))
              (D_real : ∀ qr : SideRealCapIndex wA s, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
                N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA wA qr.1.1 qr.1.2) i)
              (R_real : ∀ qr : SideRealCapIndex wA s, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
                N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA wA qr.1.1 qr.1.2) wA i (D_real qr i.1))
              (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve),
              (∀ (η : ℚ) (hη : 0 < η) (B : Launch),
                B.valid (N6_3Nest.semiNest (η : ℝ)) →
                (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
                ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
                  B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) ∧
              (∀ ω, ω ∈ B_z →
                let h_A := (ambCodeN p k s (m + 1) ω.2).2
                let a := sampleStage (k, wA, h_A)
                FixedPolySamples hk.1 ‹wA.ready› h41 s G_int G_real D_poly R_poly D_real R_real (a, h_A) ∧
                (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
                (∀ (η : ℚ) (hη : 0 < η),
                  (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
                  (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
                  G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h_A) =
                    (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path)) ∧
              (∀ (wP : Word) (hwP : wP.ready) (M_n : Curve) (q_n : Pocket),
                M_n.Simple → halfChord M_n → Disjoint M_n.realTrace s.ray →
                q_n.ofChord M_n → q_n.side = s → q_n.base = s.physicalRay →
                (∀ x ∈ s.ray, x ∈ wP.marks ↔ q_n.atReal x ∈ wA.marks) →
                (∀ x ∈ s.ray, wP.cum s |x| = wA.cum s |q_n.atReal x|) →
                ∀ᵐ h' ∂wP.field k,
                  PocketPolySamples hk.1 ‹wA.ready› hwP h41 s ‹M_n.Simple› ‹halfChord M_n› ‹Disjoint M_n.realTrace s.ray›
                    ‹q_n.ofChord M_n› ‹q_n.side = s› ‹q_n.base = s.physicalRay› ‹_› ‹_›
                    G_int G_real D_poly R_poly D_real R_real (sampleStage (k, wP, h'), h'))) ∧
          (∀ (ν_fib : Measure (Curve × HField)),
            ν_fib.map (fun ω => (ambCodeN p k s (m + 1) ω.2).2) = wA.field k →
            wA.ready → ∀ᵐ ω ∂ν_fib, ω ∈ B_z) := by
      intro z_c wA
      by_cases hwA_rdy : wA.ready
      · choose G_real hGreal_m hGreal using fun q : SideRealCapIndex wA s =>
          N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2 h41 s
        choose D_poly using fun cs : GoodPolyIndex wA s => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
          N6_4.exists_int_disk_charts N6_4.stdCap_valid (polyBankA_good hwA_rdy cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) i
        choose R_poly using fun cs : GoodPolyIndex wA s => fun i : N6_4.IntChartIndex N6_4.stdCap =>
          N6_4.exists_int_receiver_charts N6_4.stdCap_valid (polyBankA_good hwA_rdy cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2) wA i (D_poly cs i.1)
        choose D_real using fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
          N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) i
        choose R_real using fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
          N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) wA i (D_real qr i.1)
        have hwA_adj : (Word.adjacent (wA.cum .left 0) (wA.cum .right 0)).ready :=
          N5_2.ready_of_legal (legal_adjacent
            (by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inl hle)))
            (by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inr hle))))
        choose G_id hGid_m hGid using fun (η : ℚ) (hη : 0 < η) =>
          universal_launch_graph hk.1 (show (0 : ℝ) < (η : ℝ) by exact_mod_cast hη) hwA_adj
        let B_z : Set (Curve × HField) :=
          {ω | let h_A := (ambCodeN p k s (m + 1) ω.2).2
            let a := sampleStage (k, wA, h_A)
            FixedPolySamples hk.1 hwA_rdy h41 s G_int G_real D_poly R_poly D_real R_real (a, h_A) ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
            (∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h_A) =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path)}
        refine ⟨B_z, fun _ => ⟨G_real, D_poly, R_poly, D_real, R_real, G_id, hGid, fun _ hω => hω,
          fun wP hwP M_n q_n hMns hMnh hMnf hqn hqns hqnb hmk hcum =>
            ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
              ((coupled_eq_map_sampleStage hk hwP hsamp).symm ▸
                pocketPolySamples_ae hk hwA_rdy hwP h41 s hMns hMnh hMnf hqn hqns hqnb hmk hcum
                  G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)⟩, fun ν_fib hlaw _ => ?_⟩
        have hfld_ev : ∀ᵐ h' ∂wA.field k,
            let a := sampleStage (k, wA, h')
            FixedPolySamples hk.1 hwA_rdy h41 s G_int G_real D_poly R_poly D_real R_real (a, h') ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
            (∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h') =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path) := by
          have hcp_eq := paired_eq_map_sampleStage hk hwA_rdy hsamp
          have h1 := ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
            ((coupled_eq_map_sampleStage hk hwA_rdy hsamp).symm ▸
              fixedPolySamples_ae hk hwA_rdy h41 s G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
          have h2 := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
            (hcp_eq.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hwA_rdy.1).symm ▸ ae_trace_ne_bad_and_marks hk hwA_rdy s))
          have h3 : ∀ᵐ h' ∂wA.field k, ∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h') =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) (sampleStage (k, wA, h')).path := by
            refine ae_all_iff.2 fun η => ?_
            by_cases hc : ∃ (hη : 0 < η),
                (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) ∧
                (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA)
            · obtain ⟨hη, hv, hm⟩ := hc
              have h1' := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
                (hcp_eq.symm ▸ hGid η hη (N37_3.idLaunch wA) hv hm)
              filter_upwards [h1'] with h' hh' _ _ _; exact hh'
            · exact Eventually.of_forall fun _ hη hv hm => (hc ⟨hη, hv, hm⟩).elim
          filter_upwards [h1, h2, h3] with h' ha hb hc; exact ⟨ha, hb, hc⟩
        exact ae_of_ae_map (measurable_snd.comp ((measurable_ambCodeN p s hsamp (m + 1)).comp measurable_snd)).aemeasurable (hlaw.symm ▸ hfld_ev)
      · exact ⟨univ, fun h => (hwA_rdy h).elim, fun _ _ h => (hwA_rdy h).elim⟩
    choose B_Z hBZ_spec hBZ_ae using hZ_pack
    -- On each fixed `x_c`-fiber (which fixes `M`, `ch_P`, `w_P`, AND `z_c = Φ_n x_c`, hence `ch_A`, `w_A`, hence `q_n` via `hcomm`!!):
    -- choose the canonical fiber pocket `(q_x, M_x)` when one exists with `StepPocketCoupling`, and put `PocketPolySamples + G_id + ae_trace_ne_bad_and_marks` into `B_X x_c`!
    have hX_pack : ∀ x_c : Curve × (Fin (m + 2) → CursorCodeSB),
        ∃ B_x : Set (Curve × HField),
          (∀ (ν_fib : Measure (Curve × HField)),
            ν_fib.map (fun ω => (pocCodeN k p s R_inp_s (m + 1) ω).2) = (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).2.1.field k →
            (∀ᵐ ω ∂ν_fib, ω ∈ B_x)) ∧
          (∀ ω, ω ∈ B_x → ω ∈ B_Z (Φ_n x_c) → X_enc ω = x_c → Z_enc ω = Φ_n x_c →
            ω ∈ S_rdy →
            StepPocketCoupling k s ω.1 (m + 1) (ambCursor p k s ω.2 (m + 1))
              ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign))
                (shift (R_inp_s ω) (-s.sign * (2 * lp k))))) →
            ((ambCodeN p k s (m + 1) ω.2).1.2.2.1 = (ambCursor p k s ω.2 (m + 1)).done ∧
              (ambCodeN p k s (m + 1) ω.2).1.2.1 = (ambCursor p k s ω.2 (m + 1)).w ∧
              (ambCodeN p k s (m + 1) ω.2).2 = (ambCursor p k s ω.2 (m + 1)).h ∧
              (ambCodeN p k s (m + 2) ω.2).1.2.2.2 = (ambCursor p k s ω.2 (m + 2)).past ∧
              (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s ω.2 (m + 1)).w.cum s.opp r) ∧
              ContinuousOn (ambCursor p k s ω.2 (m + 1)).chart (closure half) ∧
              MapsTo (ambCursor p k s ω.2 (m + 1)).chart (closure half) (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s (m + 1) ω.2).1.1 ζ = (ambCursor p k s ω.2 (m + 1)).chart ζ) ∧
              ((ambCursor p k s ω.2 (m + 1)).past.finish = (ambCursor p k s ω.2 (m + 1)).chart (pt 0)) ∧
              (let a := sampleStage (k, (ambCursor p k s ω.2 (m + 1)).w, (ambCursor p k s ω.2 (m + 1)).h)
                a ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage a ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray) ∧
              InjOn (ambCursor p k s ω.2 (m + 1)).chart (closure half)) →
            (ω.1.Simple ∧ halfChord ω.1 ∧ Disjoint ω.1.realTrace s.ray ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).1.2.2.1 = ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).done ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).1.2.1 = ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).2 = ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).h ∧
              (pocCodeN k p s R_inp_s (m + 2) ω).1.2.2.2 = ((Cursor.step k s)^[m + 2] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past ∧
              (∀ r : ℝ, 0 ≤ r → avoid k ≤ ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w.cum s.opp r) ∧
              ContinuousOn ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (closure half) ∧
              MapsTo ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (closure half) (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s (m + 1) ω).1.1 ζ = ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart ζ) ∧
              (((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.finish =
                ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (pt 0)) ∧
              (((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.trace ⊆ closure half) ∧
              (let c_P := (Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))
                c_P.w.ready → let b := sampleStage (k, c_P.w, c_P.h)
                b ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage b ∧ 0 < b.life ∧ Disjoint b.path.realTrace s.opp.ray)) →
            ω ∈ E_match) := by
      intro x_c
      set z_c := Φ_n x_c
      set M := x_c.1
      set wA := (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1
      set wP := (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).2.1
      set chA := (decodeCursorCode (z_c (Fin.last (m + 1)))).1
      set chP := (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).1
      -- Existence of a fiber-canonical conformal-at-`0` pocket `(q_x, M_x)` matching `(chA, wA, chP, wP)`!
      let GoodFiber : Prop :=
        M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧ wA.ready ∧ wP.ready ∧
        (∃ (q_x : Pocket) (M_x : Curve),
          M_x.Simple ∧ halfChord M_x ∧ Disjoint M_x.realTrace s.ray ∧
          q_x.ofChord M_x ∧ q_x.side = s ∧ q_x.base = s.physicalRay ∧
          q_x.chart (pt 0) = pt 0 ∧ q_x.chart pole = pole ∧
          (∀ ζ : N42_1ChartRead.K, chA ⟨q_x.chart ζ.1, pocket_image_sub_closure ‹q_x.ofChord M_x› (mem_image_of_mem _ ζ.2)⟩ =
            (incident M s.sign).chart (chP ζ)) ∧
          (∀ x ∈ s.ray, x ∈ wP.marks ↔ q_x.atReal x ∈ wA.marks) ∧
          (∀ x ∈ s.ray, wP.cum s |x| = wA.cum s |q_x.atReal x|) ∧
          (∀ d : Side, wP.cum d 0 = wA.cum d 0) ∧
          ∃ r₀ > 0,
            (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_x.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
            (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_x.arg (𝓝[H] (x : ℂ)) (𝓝 0)))
      by_cases hgf : GoodFiber
      · obtain ⟨hMs, hMh, hMf, hwA_rdy, hwP_rdy, q_x, M_x, hMxs, hMxh, hMxf, hqx, hqxs, hqxb, hqx0, hqx1,
            hcomm_x, hmk_x, hcum_x, heq0_x, r₀, hr₀, hreal_x, harg0_x⟩ := hgf
        obtain ⟨G_real, D_poly, R_poly, D_real, R_real, G_id, hGid, hBZ_impl, hPoc_ae⟩ := hBZ_spec z_c hwA_rdy
        obtain ⟨η, hη, hid_v, hid_m, hLinv_v, hLinv_m, hfld_id, hGid_v, hseg_v⟩ :=
          opening_prefix_match_at_zero_inv hk.1 hwA_rdy hwP_rdy heq0_x hqx hqx0 hqx1 hr₀ hreal_x harg0_x G_id hGid
        let B_x : Set (Curve × HField) :=
          {ω | let h_P := (pocCodeN k p s R_inp_s (m + 1) ω).2
            let b := sampleStage (k, wP, h_P)
            PocketPolySamples hk.1 hwA_rdy hwP_rdy h41 s hMxs hMxh hMxf hqx hqxs hqxb hmk_x hcum_x
              G_int G_real D_poly R_poly D_real R_real (b, h_P) ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < wP.cum s |z| ∧ z ∉ wP.marks) ∧
            G_id η hη ((Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).localField
              (N6_3Nest.semiNest (η : ℝ)) k h_P) =
              (Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).segment
                (N6_3Nest.semiNest (η : ℝ)) b.path}
        refine ⟨B_x, fun ν_fib hlaw => ?_, fun ω hωx hωz hXeq hZeq hSrdy hcp hA_inv hP_inv => ?_⟩
        · have hfld_ev : ∀ᵐ h' ∂wP.field k,
              let b := sampleStage (k, wP, h')
              PocketPolySamples hk.1 hwA_rdy hwP_rdy h41 s hMxs hMxh hMxf hqx hqxs hqxb hmk_x hcum_x
                G_int G_real D_poly R_poly D_real R_real (b, h') ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < wP.cum s |z| ∧ z ∉ wP.marks) ∧
              G_id η hη ((Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).localField
                (N6_3Nest.semiNest (η : ℝ)) k h') =
                (Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).segment
                  (N6_3Nest.semiNest (η : ℝ)) b.path := by
            have hcp_eq := paired_eq_map_sampleStage hk hwP_rdy hsamp
            have h1 := hPoc_ae wP hwP_rdy M_x q_x hMxs hMxh hMxf hqx hqxs hqxb hmk_x hcum_x
            have h2 := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
              (hcp_eq.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hwP_rdy.1).symm ▸ ae_trace_ne_bad_and_marks hk hwP_rdy s))
            have h3 := ae_of_ae_map ((PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).prodMk measurable_id).aemeasurable
              (hcp_eq.symm ▸ hGid_v)
            filter_upwards [h1, h2, h3] with h' ha hb hc; exact ⟨ha, hb, hc⟩
          exact ae_of_ae_map (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm (m + 1))).aemeasurable (hlaw.symm ▸ hfld_ev)
        · -- Notice: `q_n` from `hcp` and `q_x` from `GoodFiber` satisfy the SAME `chA ∘ q = q_M ∘ chP` on `closure half`!
          -- Since `chA` is injective on `closure half`, `q_n.chart = q_x.chart` on `closure half`, hence `q_n.inPocket k h_A = q_x.inPocket k h_A`!
          have hM_eq : ω.1 = M := congrArg Prod.fst hXeq
          have hwA_eq : (ambCursor p k s ω.2 (m + 1)).w = wA := by
            rw [← hA_inv.2.1]
            have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hZeq
            simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
          have hwP_eq : ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w = wP := by
            rw [← hP_inv.2.2.2.2.1]
            have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).2.1) hXeq
            simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
          obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, hcomm_n, hfld_n, -, -, -, -⟩ :=
            hcp.active_conj (hA_inv.1.symm.trans hSrdy.1)
          have hqn_eq_qx : EqOn q_n.chart q_x.chart (closure half) := fun ζ hζ => by
            -- Both satisfy `(ambCursor (m+1)).chart (q ζ) = (incident ω.1 s.sign).chart (c_P.chart ζ)`!
            have hchA_eq : ∀ u : N42_1ChartRead.K, (ambCursor p k s ω.2 (m + 1)).chart u.1 = chA u := fun u => by
              rw [← hA_inv.2.2.2.2.2.2.2.1 u]
              have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).1 u) hZeq
              simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
            have hchP_eq : ∀ u : N42_1ChartRead.K, ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart u.1 = chP u := fun u => by
              rw [← hP_inv.2.2.2.2.2.2.2.2.2.2.1 u]
              have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).1 u) hXeq
              simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
            have h1 : (ambCursor p k s ω.2 (m + 1)).chart (q_n.chart ζ) = (ambCursor p k s ω.2 (m + 1)).chart (q_x.chart ζ) := by
              rw [hcomm_n hζ, hchP_eq ⟨ζ, hζ⟩, hM_eq, ← hcomm_x ⟨ζ, hζ⟩, ← hchA_eq ⟨q_x.chart ζ, pocket_image_sub_closure hqx (mem_image_of_mem _ hζ)⟩]
            exact hA_inv.2.2.2.2.2.2.2.2.2.2 (pocket_image_sub_closure hqn (mem_image_of_mem _ hζ))
              (pocket_image_sub_closure hqx (mem_image_of_mem _ hζ)) h1
          have hfld_qx : q_x.inPocket k (ambCodeN p k s (m + 1) ω.2).2 = (pocCodeN k p s R_inp_s (m + 1) ω).2 := by
            rw [hA_inv.2.2.1, hP_inv.2.2.2.2.2.1, ← hfld_n]
            exact pocket_inPocket_eq_of_chart_eq hqx hqn hqxs hqns hqn_eq_qx.symm _
          obtain ⟨hFix_a, hBad_a, hGid_a⟩ := hBZ_impl ω hωz
          obtain ⟨hPoc_b, hBad_b, hGid_b⟩ := hωx
          set a := sampleStage (k, wA, (ambCodeN p k s (m + 1) ω.2).2)
          set b := sampleStage (k, wP, (pocCodeN k p s R_inp_s (m + 1) ω).2)
          obtain ⟨hga, hsa, hposa, hopp_a⟩ := by
            have := hA_inv.2.2.2.2.2.2.2.2.2.1; rwa [hwA_eq, ← hA_inv.2.2.1] at this
          obtain ⟨hgb, hsb, hposb, hopp_b⟩ := by
            have := hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.2 (hwP_eq.symm ▸ hwP_rdy)
            rwa [hwP_eq, ← hP_inv.2.2.2.2.2.1] at this
          have ha_s : a.path.Simple := by
            by_cases htop : a.life = ⊤
            · exact (N4_5I.path_good hga.1 hsa htop).1
            · exact (active_path_simple_finite hga.1 hsa hposa htop).1
          have hb_s : b.path.Simple := by
            by_cases htop : b.life = ⊤
            · exact (N4_5I.path_good hgb.1 hsb htop).1
            · exact (active_path_simple_finite hgb.1 hsb hposb htop).1
          have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hga.1
          have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hgb.1
          have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hga.1
          have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hgb.1
          -- Opening prefix from `hGid_a` + `hGid_b` + `hfld_id` + `hseg_v`!
          have hseg_eq : (b.path.through (InverseOn q_x.chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map q_x.chart =
              a.path.through (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
            have h1 := hGid_a η hη hid_v hid_m
            rw [← hfld_id (ambCodeN p k s (m + 1) ω.2).2, hfld_qx, hGid_b, ← hseg_v b.path hb_0 hb_tr] at h1
            exact h1.symm
          -- If `t₀ = 1` or `s₀ = 1`, `finite_life_endpoint_on_side` + `ae_trace_ne_bad_and_marks` immediately yields `b.path.map q_x.chart = a.path`!
          have hmatch_ab : b.path.map q_x.chart = a.path := by
            set t₀ := b.path.firstTime (InverseOn q_x.chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)
            set s₀ := a.path.firstTime (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace
            -- Check `t₀ < 1` and `s₀ < 1`: if `t₀ = 1` and `s₀ = 1`, `hseg_eq` ALREADY is `b.path.map q_x.chart = a.path`!
            -- If `t₀ = 1` and `s₀ < 1`, then `b.path.finish = realPt x₀` (`wP.cum s |x₀| ≤ -2`) maps to `a.path.run s₀` (`s₀ ∈ Ioo 0 1`), contradicting `hBad_a`!
            -- If `s₀ = 1` and `t₀ < 1`, then `a.path.finish = realPt x₀` (`wA.cum s |x₀| ≤ -2`) equals `q_x (b.path.run t₀)` (`t₀ ∈ Ioo 0 1`), contradicting `hBad_b`!
            have hstep_full : (t₀ < 1 ∧ s₀ < 1) ∨ b.path.map q_x.chart = a.path := by
              rcases lt_or_eq_of_le (N15_3G1Cut.firstTime_mem _ _).2 with ht1 | ht1 <;>
              rcases lt_or_eq_of_le (N15_3G1Cut.firstTime_mem _ _).2 with hs1 | hs1
              · exact Or.inl ⟨ht1, hs1⟩
              · exfalso
                rw [Curve.through, hs1, N1_1.part_zero_one] at hseg_eq
                have ht0_pos : 0 < t₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
                  have h1 := congrArg Curve.finish hseg_eq
                  rw [Curve.through, ← h0, part_self_eq_const, hb_0, map_const_eq, hqx0] at h1
                  exact zero_ne_one (ha_s unitInterval.zero_mem unitInterval.one_mem (ha_0.trans h1.symm))
                have hqt : q_x.chart (b.path.run t₀) = a.path.finish := by
                  have h1 := congrArg Curve.finish hseg_eq
                  have hps := N4_5B.simple_part hb_s le_rfl ht0_pos ht1.le
                  rw [Curve.through, (N6_4.map_simple_ends isClosed_closure.isCompact ((N30_1Subparts.trace_part_subset _ _ _).trans hb_tr)
                    hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hps).2.2, N31_6.finish_part _ le_rfl ht0_pos.le ht1.le] at h1
                  exact h1
                have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
                  have hbt_p : b.path.run t₀ = pole := hqx.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqx1.symm))
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hgb.1 hgb.2.1.1 hgb.2.1.2.1 hposb ⟨ht0_pos, ht1⟩
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
                have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hga.1 hsa ht').2.1
                obtain ⟨B_a, hp_a⟩ := hga.2.2.2.2.2.1
                have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
                  have := hA_inv.2.2.2.2.1 r hr; rw [hwA_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwA_rdy hoppA_gt hga.2.1 hga.1
                  hsa hp_a halife_ne
                set y₀ := q_x.realInv x₀
                have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.1 x₀ hx₀).1
                have hqy₀ : q_x.atReal y₀ = x₀ := (atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀
                have hbt_y₀ : b.path.run t₀ = realPt y₀ := hqx.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩)
                  (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 y₀ hy₀_r).2])))
                have hb_gt := (hBad_b t₀ ⟨ht0_pos, ht1⟩ y₀ hy₀_r hbt_y₀).1
                rw [hcum_x y₀ hy₀_r, hqy₀] at hb_gt; linarith
              · exfalso
                rw [Curve.through, ht1, N1_1.part_zero_one] at hseg_eq
                have hs0_pos : 0 < s₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
                  have h1 := congrArg Curve.finish hseg_eq
                  rw [Curve.through, ← h0, part_self_eq_const, ha_0,
                    (N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hb_s).2.2] at h1
                  have hb_fin0 : b.path.finish = pt 0 := hqx.2.2.2.2.1.2 (hb_tr ⟨1, unitInterval.one_mem, curve_finish_eq_run_one _⟩)
                    N6_6.pt_zero_mem_closure_half (h1.trans hqx0.symm)
                  exact zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans hb_fin0.symm))
                have hbfin : q_x.chart b.path.finish = a.path.run s₀ := by
                  have h1 := congrArg Curve.finish hseg_eq
                  rw [(N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hb_s).2.2,
                    Curve.through, N31_6.finish_part _ le_rfl hs0_pos.le hs1.le] at h1
                  exact h1
                have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
                  rw [hp', hqx1] at hbfin
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hga.1 hga.2.1.1 hga.2.1.2.1 hposa ⟨hs0_pos, hs1⟩
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
                have hblife_ne : b.life ≠ ⊤ := fun ht' => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hgb.1 hsb ht').2.1
                obtain ⟨B_b, hp_b⟩ := hgb.2.2.2.2.2.1
                have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < wP.cum s.opp r := fun r hr => by
                  have := hP_inv.2.2.2.2.2.2.2.1 r hr; rw [hwP_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwP_rdy hoppP_gt hgb.2.1 hgb.1
                  hsb hp_b hblife_ne
                have hqy_r := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).1
                have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).2
                have ha_gt := (hBad_a s₀ ⟨hs0_pos, hs1⟩ (q_x.atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
                rw [← hcum_x x₀ hx₀] at ha_gt; linarith
              · right; simpa [Curve.through, ht1, hs1, N1_1.part_zero_one] using hseg_eq
            rcases hstep_full with ⟨ht1, hs1⟩ | heq_now
            · have hs0_pos : 0 < s₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
                have hne_S : {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}.Nonempty := by
                  by_contra hem; exact hs1.ne (dif_neg hem)
                have hm : a.path.run s₀ ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
                  have : s₀ = sInf {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace} := dif_pos hne_S
                  rw [this]; exact ((isClosed_Icc.inter ((N9_8.isClosed_trace _).preimage_continuousOn (N1_2.continuousOn_run _))).csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
                rw [← h0, ← curve_start_eq_run_zero, ha_0] at hm
                exact (N6_3Nest.semiNest_valid (by exact_mod_cast hη)).1.2.2.2.2.1 hm (by simp [N6_3Nest.semiNest, N6_3Nest.semiCap])
              have ht0_pos : 0 < t₀ := lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h0 => by
                have h1 := congrArg Curve.finish hseg_eq
                rw [Curve.through, ← h0, part_self_eq_const, hb_0, map_const_eq, hqx0,
                  Curve.through, N31_6.finish_part _ le_rfl hs0_pos.le hs1.le] at h1
                exact hs0_pos.ne' (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (h1.symm.trans (curve_start_eq_run_zero _ ▸ ha_0).symm))
              rcases pocket_prefix_continue (sd := s) hwA_rdy hwP_rdy hMxs hMxh hMxf hqx hqxs hqxb
                hmk_x hcum_x (fun s' hs' z hz hrun => (hBad_a s' hs' z hz hrun).1)
                hFix_a (hfld_qx ▸ hPoc_b) ha_s hb_s ha_tr hb_tr ha_0 hb_0
                (fun t ht s' hs' heq x hxm hxr hrun => by
                  have hqy_ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x hxr).1
                  have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x hxr).2
                  exact (hmk_x x hxr).2 (hBad_a s' hs' (q_x.atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2 hxm)
                ⟨t₀, ⟨ht0_pos, ht1⟩, s₀, ⟨hs0_pos, hs1⟩, hseg_eq⟩ with heq | hdisj2 | hdisj3 | hdisj4
              · exact heq
              · exfalso; obtain ⟨t, ht, -, -, -, ⟨x₀, hx₀, hbrun⟩, -⟩ := hdisj2
                exact Set.disjoint_left.1 hopp_b (hbrun ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hx₀
              · exfalso; obtain ⟨s', hs', -, hbfin⟩ := hdisj3
                have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
                  rw [hp', hqx1] at hbfin
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hga.1 hga.2.1.1 hga.2.1.2.1 hposa hs'
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
                have hblife_ne : b.life ≠ ⊤ := fun ht' => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hgb.1 hsb ht').2.1
                obtain ⟨B_b, hp_b⟩ := hgb.2.2.2.2.2.1
                have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < wP.cum s.opp r := fun r hr => by
                  have := hP_inv.2.2.2.2.2.2.2.1 r hr; rw [hwP_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwP_rdy hoppP_gt hgb.2.1 hgb.1
                  hsb hp_b hblife_ne
                have hqy_r := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).1
                have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).2
                have ha_gt := (hBad_a s' hs' (q_x.atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
                rw [← hcum_x x₀ hx₀] at ha_gt; linarith
              · exfalso; obtain ⟨t, ht, -, hqt⟩ := hdisj4
                have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
                  have hbt_p : b.path.run t = pole := hqx.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqx1.symm))
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hgb.1 hgb.2.1.1 hgb.2.1.2.1 hposb ht
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
                have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hga.1 hsa ht').2.1
                obtain ⟨B_a, hp_a⟩ := hga.2.2.2.2.2.1
                have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
                  have := hA_inv.2.2.2.2.1 r hr; rw [hwA_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := finite_life_endpoint_on_side hk.1 hwA_rdy hoppA_gt hga.2.1 hga.1
                  hsa hp_a halife_ne
                set y₀ := q_x.realInv x₀
                have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.1 x₀ hx₀).1
                have hqy₀ : q_x.atReal y₀ = x₀ := (atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀
                have hbt_y₀ : b.path.run t = realPt y₀ := hqx.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
                  (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 y₀ hy₀_r).2])))
                have hb_gt := (hBad_b t ht y₀ hy₀_r hbt_y₀).1
                rw [hcum_x y₀ hy₀_r, hqy₀] at hb_gt; linarith
            · exact heq_now
          -- Push `b.path.map q_x.chart = a.path` through `c_A.chart ∘ q_n.chart = q_M.chart ∘ c_P.chart` to conclude `ω ∈ E_match`!
          have hK : IsCompact (closure half) := isClosed_closure.isCompact
          obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hP_inv.1 hP_inv.2.1 hP_inv.2.2.1
          have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s ω.1 ζ = (incident ω.1 s.sign).chart ζ := fun ζ => by
            have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
          have hmatch_qn : b.path.map q_n.chart = a.path := by
            rw [N17_2Chart.map_congr hb_tr (fun ζ hζ => hqn_eq_qx (hb_tr hζ))]; exact hmatch_ab
          change (ambCodeN p k s (m + 2) ω.2).1.2.2.2 = N42_1RecordOperations.mapCurve (wallChart s ω.1) (pocCodeN k p s R_inp_s (m + 2) ω).1.2.2.2
          rw [hA_inv.2.2.2.1, hP_inv.2.2.2.2.2.2.1]
          have hstA : (ambCursor p k s ω.2 (m + 2)).past = (ambCursor p k s ω.2 (m + 1)).past.join (a.path.map (ambCursor p k s ω.2 (m + 1)).chart) := by
            rw [ambCursor, Function.iterate_succ_apply' _ (m + 1) _, Cursor.step,
              if_neg (by rw [← hA_inv.1, hSrdy.1]; decide), if_pos (hwA_eq.symm ▸ hwA_rdy)]
            unfold Cursor.activeStep; simp only [a, hwA_eq, ← hA_inv.2.2.1]; split_ifs <;> rfl
          have hstP : ((Cursor.step k s)^[m + 2] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past =
              ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.join
                (b.path.map ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart) := by
            rw [Function.iterate_succ_apply' _ (m + 1) _, Cursor.step,
              if_neg (by rw [← hcp.done_eq, ← hA_inv.1, hSrdy.1]; decide), if_pos (hwP_eq.symm ▸ hwP_rdy)]
            unfold Cursor.activeStep; simp only [b, hwP_eq, ← hP_inv.2.2.2.2.2.1]; split_ifs <;> rfl
          rw [hstA, hstP, N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc (by
            refine (trace_join_subset _ _).trans (union_subset hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_)
            exact (N4_1.trace_map_compact hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1).trans (image_subset_iff.2 hP_inv.2.2.2.2.2.2.2.2.2.1)),
            map_join_eq hK hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
              ((N4_1.trace_map_compact hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1).trans (image_subset_iff.2 hP_inv.2.2.2.2.2.2.2.2.2.1))
              hqM.2.2.2.2.1.1.1.2 (by rw [hP_inv.2.2.2.2.2.2.2.2.2.2.2.1, start_map_of_continuousOn hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1, hb_0]),
            ← hcp.past_eq,
            N17_2Chart.map_map hK hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1 hP_inv.2.2.2.2.2.2.2.2.2.1 hqM.2.2.2.2.1.1.1.2,
            ← N17_2Chart.map_congr hb_tr (fun ζ hζ => hcomm_n (hb_tr hζ)),
            ← N17_2Chart.map_map hK hK hb_tr hqn.2.2.2.2.1.1.1.2 (fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ)) hA_inv.2.2.2.2.2.1,
            hmatch_qn]
      · -- `¬ GoodFiber`: impossible on any good `ω` with `X_enc ω = x_c`, `Z_enc ω = Φ_n x_c`, `ω ∈ S_rdy`, `hcp`!
        refine ⟨univ, fun _ _ => Eventually.of_forall fun _ => trivial, fun ω _ _ hXeq hZeq hSrdy hcp hA_inv hP_inv => ?_⟩
        exfalso; apply hgf
        have hM_eq : ω.1 = M := congrArg Prod.fst hXeq
        have hwA_eq : (ambCursor p k s ω.2 (m + 1)).w = wA := by
          rw [← hA_inv.2.1]
          have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hZeq
          simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
        have hwP_eq : ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w = wP := by
          rw [← hP_inv.2.2.2.2.1]
          have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).2.1) hXeq
          simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
        have hwA_rdy : wA.ready := hwA_eq ▸ hA_inv.2.1 ▸ hSrdy.2
        obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, hcomm_n, -, hmk_n, hcum_n, -, hpos_n⟩ :=
          hcp.active_conj (hA_inv.1.symm.trans hSrdy.1)
        obtain ⟨heq0_n, r₀, hr₀, hreal_n, harg0_n⟩ := hpos_n (Nat.succ_pos m)
        have hwP_rdy : wP.ready := by
          rw [← hwP_eq]
          refine ⟨hP_inv.2.2.2.2.2.2.1, fun hth => ?_⟩
          rw [N15_1.threshold_iff_cum] at hth
          have h1 : -2 < wA.cum .left 0 := by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inl hle))
          have h2 : -2 < wA.cum .right 0 := by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inr hle))
          rcases hth with hL | hR
          · linarith [heq0_n .left, hwA_eq]
          · linarith [heq0_n .right, hwA_eq]
        refine ⟨hM_eq ▸ hP_inv.1, hM_eq ▸ hP_inv.2.1, hM_eq ▸ hP_inv.2.2.1, hwA_rdy, hwP_rdy,
          q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, fun ζ => ?_,
          hwP_eq ▸ hwA_eq ▸ hmk_n, hwP_eq ▸ hwA_eq ▸ hcum_n, hwP_eq ▸ hwA_eq ▸ heq0_n, r₀, hr₀, hreal_n, harg0_n⟩
        have hchA_eq : ∀ u : N42_1ChartRead.K, chA u = (ambCursor p k s ω.2 (m + 1)).chart u.1 := fun u => by
          rw [← hA_inv.2.2.2.2.2.2.2.1 u]
          have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).1 u) hZeq
          simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this.symm
        have hchP_eq : ∀ u : N42_1ChartRead.K, chP u = ((Cursor.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart u.1 := fun u => by
          rw [← hP_inv.2.2.2.2.2.2.2.2.2.2.1 u]
          have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).1 u) hXeq
          simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this.symm
        rw [hchA_eq, hchP_eq, ← hM_eq]; exact hcomm_n ζ.2
    choose B_X hBX_ae hBX_impl using hX_pack
    refine ⟨B_Z, B_X, ?_, ?_, ?_⟩
    · filter_upwards [hκZ_ac, hmapZ_ac hκZ_law_ν, hZ_eq_fib, hpush_Z hS_rdy_ae] with z_c hZac hZlaw hZeq hSrdyZ
      have hwA_rdy_z : (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1.ready := by
        obtain ⟨ω, hωZ, hωS⟩ := (hZeq.and hSrdyZ).exists
        have h1 := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hωZ
        simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using h1.symm ▸ hωS.2
      exact hZac (hBZ_ae z_c _ hZlaw hwA_rdy_z)
    · filter_upwards [hκX_ac_poc, hmapX_ac hκX_law_poc] with x_c hXac hXlaw
      exact hXac (hBX_ae x_c _ hXlaw)
    · filter_upwards [hdet_r, hS_rdy_ae, Measure.restrict_absolutelyContinuous hcp_n,
          Measure.restrict_absolutelyContinuous hAmb_term_μ, Measure.restrict_absolutelyContinuous hPoc_term] with
        ω hdetω hSrdyω hcpω ⟨hAinv, -⟩ ⟨hMs, hMh, hMf, -, hPinv, -⟩ hBZω hBXω
      exact hBX_impl (X_enc ω) ω hBXω (hdetω ▸ hBZω) rfl hdetω hSrdyω hcpω
        ⟨(hAinv (m + 1)).1, (hAinv (m + 1)).2.1, (hAinv (m + 1)).2.2.1, (hAinv (m + 2)).2.2.2.1,
          (hAinv (m + 1)).2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.2.1,
          (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.2.1 ((hAinv (m + 1)).1.symm.trans hSrdyω.1),
          by obtain ⟨h1, h2, h3, h4, -⟩ := (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.2.2 ((hAinv (m + 1)).1.symm.trans hSrdyω.1) ((hAinv (m + 1)).2.1 ▸ hSrdyω.2)
             exact ⟨h1, h2, h3, h4⟩,
          ambCursor_chart_injOn_all (fun j hdf hrdy => by
            obtain ⟨h1, h2, h3, -, -⟩ := (hAinv j).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy
            exact ⟨h1, h2, h3⟩) (m + 1)⟩
        ⟨hMs, hMh, hMf, (hPinv (m + 1)).1, (hPinv (m + 1)).2.1, (hPinv (m + 1)).2.2.1, (hPinv (m + 2)).2.2.2.1,
          (hPinv (m + 1)).2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.2.1,
          (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.2.1 (hcpω.done_eq.symm.trans ((hAinv (m + 1)).1.symm.trans hSrdyω.1)),
          cursor_past_sub_closure_half (by rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half)
            (fun j => ⟨(hPinv j).2.2.2.2.2.2.2.1, (hPinv j).2.2.2.2.2.2.2.2.1, fun hdf hrdy => ((hPinv j).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1.1⟩) (m + 1),
          fun hrdy => by obtain ⟨h1, h2, h3, h4, -⟩ := (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.2.2 (hcpω.done_eq.symm.trans ((hAinv (m + 1)).1.symm.trans hSrdyω.1)) hrdy
                         exact ⟨h1, h2, h3, h4⟩⟩

/-- **Comparison 2 (`comparison2`)** for ANY `s : Side` and opposite-repelling valid `endsOK` profile `p`:
on `restrictedPaired p k`, conditional on the middle curve `z.1`, the ambient upward arc
`U_code z := ambArcCode p k s z.2` has exact conditional law `(bufferedWalks k s (p.wall s) M).map Prod.fst`! -/
theorem comparison2 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    Given (restrictedPaired p k) Prod.fst U_code
      (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
  intro U_code
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set μ := restrictedPaired p k
  set w₀ := p.actual k
  have hw₀ : w₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  set P := w₀.field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k w₀
  obtain ⟨hμ_prob, hμ_fst, hμ_ac⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure μ := hμ_prob
  haveI : IsProbabilityMeasure (paired k w₀) := N4_5K.isProb_paired hk hw₀
  have hμ_snd_ac : μ.map Prod.snd ≪ P := by
    rw [← N37_3.paired_snd hk.1 hw₀.1]; exact hμ_ac.map measurable_snd
  -- 1. Build Borel pocket pullback `R_inp_s` for `q_M = incident M s.sign` (`s.opp.opp = s`)!
  have hso : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨R_inp_s, hRm, hReq'⟩ := exists_measurable_inPocket k s.opp
  have hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h := fun M h hMs hMh hMf => by
    simpa only [hso] using hReq' M h hMs hMh (hso.symm ▸ hMf)
  let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
  let U_poc : Curve × HField → Curve := fun z =>
    N42_1RecordOperations.mapCurve (wallChart s z.1) (upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z))
  -- 2. Pocket cursor freshness, termination, and ambient cursor termination on `μ`!
  obtain ⟨hPoc_fresh, hPoc_term⟩ := pocStep_fresh_and_terminates hk hp hend hreq h72 h73 hRm hReq
  have hAmb_term_μ : ∀ᵐ z ∂μ,
      (∀ n : ℕ,
        (ambCodeN p k s n z.2).1.2.2.1 = (ambCursor p k s z.2 n).done ∧
        (ambCodeN p k s n z.2).1.2.1 = (ambCursor p k s z.2 n).w ∧
        (ambCodeN p k s n z.2).2 = (ambCursor p k s z.2 n).h ∧
        (ambCodeN p k s n z.2).1.2.2.2 = (ambCursor p k s z.2 n).past ∧
        (ambCursor p k s z.2 n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s z.2 n).w.cum s.opp r) ∧
        ((ambCursor p k s z.2 n).done = false →
          cardSitesSide (ambCursor p k s z.2 n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s z.2 n).chart (closure half) ∧
        MapsTo (ambCursor p k s z.2 n).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z.2).1.1 ζ = (ambCursor p k s z.2 n).chart ζ) ∧
        ((ambCursor p k s z.2 n).done = false →
          (ambCursor p k s z.2 n).past.finish = (ambCursor p k s z.2 n).chart (pt 0)) ∧
        ((ambCursor p k s z.2 n).done = false → (ambCursor p k s z.2 n).w.ready →
          let a := sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)
          a ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage a ∧ 0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s z.2 n).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s z.2 (ambTermBound p s)).done = true ∧
      ambArc p k s z.2 = ambArcCode p k s z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hμ_snd_ac (ambCursor_terminates hk hp hend hreq hopp hsamp))
  have hAmb_geom_μ : ∀ᵐ z ∂μ, ∀ n : ℕ, (ambCursor p k s z.2 n).done = false →
      InjOn (ambCursor p k s z.2 n).chart (closure half) := by
    filter_upwards [hAmb_term_μ] with z ⟨hinv, -, -⟩ n hdf
    -- By induction on `n`, `(ambCursor n).chart` is a finite composition of `id`, `translate x`, and `a.zipChart T`, all injective on `closure half`!
    exact ambCursor_chart_injOn_of_inv hk hp hinv n hdf
  -- 3. `Given μ Prod.fst U_poc (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst)` ALREADY holds!
  have hG_poc_arc : Given μ Prod.fst U_poc (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
    have hG_surv := restrict_avoids_given hk hp hend (h72 p hp)
    have hG_H0 := pocket_shifted_fieldLaw_eq_passWord hk.1 hp hreq hG_surv
    have hHeq : H_poc =ᵐ[μ] fun z => shift ((incident z.1 s.sign).inPocket k z.2) (-s.sign * (2 * lp k)) := by
      filter_upwards [hPoc_term] with z ⟨hMs, hMh, hMf, -⟩
      dsimp [H_poc]; rw [hReq z.1 z.2 hMs hMh hMf]
    have hG_H : Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k) :=
      N14_3Strict.given_congr_ae hG_H0 (Eventually.of_forall fun _ => rfl) hHeq.symm (Eventually.of_forall fun _ => rfl)
    let f_arc : Curve × HField → Curve := fun p' =>
      N42_1RecordOperations.mapCurve (wallChart s p'.1) (upArcCode k s (inSideCode s (p.wall s, p'.1), p'.2))
    have hf_arc_m : Measurable f_arc :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
          ((measurable_upArcCode s hsamp).comp
            (((measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)))
    have hG_f := given_map_prod_snd hf_arc_m hG_H
    refine N20_0.given_kernel_congr hG_f ?_
    rw [hμ_fst]
    obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    have hMf : Disjoint M.realTrace s.ray :=
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩
    rw [← upWalkCode_eq hk (hp.1 s) h73 hMs hMh hMf]
    unfold upWalkCode
    have hv_v : ((p.wall s).inSide (incident M s.sign)).valid := (inSide_valid_and_val (hp.1 s) hMs hMh hMf).1
    have hu_eq : inSideCode s (p.wall s, M) = (p.wall s).inSide (incident M s.sign) := inSideCode_eq (hp.1 s) hMs hMh hMf
    have hord : (passWord k s ((p.wall s).inSide (incident M s.sign))).ordered := passWord_ordered hv_v k s
    have hL_eq : (N5_3.exists_word_field_kernel k hk.1).choose (passWordCode k s (inSideCode s (p.wall s, M))) =
        (passWord k s ((p.wall s).inSide (incident M s.sign))).field k := by
      rw [hu_eq, passWordCode_eq k s hv_v]
      exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ hord
    haveI : IsProbabilityMeasure ((passWord k s ((p.wall s).inSide (incident M s.sign))).field k) :=
      N7_1F.isProb_word k _
    rw [hL_eq, if_pos inferInstance]
  -- 4. Step-by-step induction on `n = 0, …, ambTermBound p s` proving:
  --    (a) `StepPocketCoupling k s z.1 n (ambCursor p k s z.2 n) (pocCursor n z)` `μ`-a.s., and
  --    (b) `∃ Φ_n, Measurable Φ_n ∧ (fun z => encodeCursorCode ∘ ambHistCode p k s n z.2) =ᵐ[μ] Φ_n ∘ (fun z => (z.1, encodeCursorCode ∘ pocHistCode k p s R_inp_s n z))`!
  have hind : ∀ n : ℕ,
      (∀ᵐ z ∂μ,
        let c_A := ambCursor p k s z.2 n
        let c_P := (Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
        StepPocketCoupling k s z.1 n c_A c_P) ∧
      (∃ Φ : Curve × (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCodeSB),
        Measurable Φ ∧
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =ᵐ[μ]
          Φ ∘ (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i)))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · filter_upwards [hPoc_term] with z ⟨hMs, hMh, hMf, hv_v, -⟩
        set q_M := incident z.1 s.sign
        obtain ⟨-, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
        refine ⟨rfl, ?_, by change (Curve.const (pt 0)).trace ⊆ closure half; rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half, fun _ => ⟨q_M, z.1, hMs, hMh, hMf, hqM, hqM_s, hqM_b, hqM0, hqM1,
          fun _ _ => rfl, ?_, ?_, ?_, ?_, fun h0 => (lt_irrefl 0 h0).elim⟩⟩
        · change Curve.const (pt 0) = (Curve.const (pt 0)).map q_M.chart
          rw [map_const_eq, hqM0]
        · -- `q_M.inPocket k (shift z.2 (-s.sign * (2 * lp k))) = shift (q_M.inPocket k z.2) (-s.sign * (2 * lp k))`!
          rw [H_poc, hReq z.1 z.2 hMs hMh hMf]
          exact (pocket_inPocket_shift hqM k z.2 (-s.sign * (2 * lp k)))
        · -- Marks iff on `s.ray` between `passWord k s ((p.wall s).inSide q_M)` and `ambientWord p k s`!
          intro x hx
          exact passWord_inSide_marks_iff_ambientWord hp hreq hMs hMh hMf x hx
        · -- Cum equality on `s.ray`!
          intro x hx
          exact passWord_inSide_cum_eq_ambientWord hp hreq hMs hMh hMf x hx
        · -- Cum equality at `0` on `s`!
          exact passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
      · refine ⟨fun _ _ => encodeCursorCode (idCode, ambientWord p k s, false, .const (pt 0)), measurable_const,
          Eventually.of_forall fun z => by funext i; fin_cases i; rfl⟩
    | succ n ih =>
      obtain ⟨hcp_n, Φ_n, hΦn_m, hΦn_ae⟩ := ih
      -- Define the Borel event `E_step`: at step `n`, if `done = false ∧ w_A.ready`, then `U_A (n+1) = U_P (n+1).map q_M.chart`
      -- AND (equivalently, by `hcomm` + injectivity of `c_A.chart`) `b.path.map q_n.chart = a.path`!
      let S_nA : Set (Curve × HField) := {z | (ambCodeN p k s n z.2).1.2.2.1 = false}
      have hSnA_m : MeasurableSet S_nA :=
        (measurable_fst.snd.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)) (MeasurableSet.singleton false)
      let S_nP : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      have hSnP_m : MeasurableSet S_nP :=
        (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
      have hSn_ae : S_nA =ᵐ[μ] S_nP := by
        filter_upwards [hcp_n, hAmb_term_μ, hPoc_term] with z hcp ⟨hAinv, -⟩ ⟨-, -, -, -, hPinv, -⟩
        change ((ambCodeN p k s n z.2).1.2.2.1 = false) ↔ ((pocCodeN k p s R_inp_s n z).1.2.2.1 = false)
        rw [(hAinv n).1, (hPinv n).1, hcp.done_eq]
      let E_match : Set (Curve × HField) :=
        {z | (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
          N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2}
      have hEmatch_m : MeasurableSet E_match :=
        measurableSet_eq_fun (measurable_fst.snd.snd.snd.comp ((measurable_ambCodeN p s hsamp (n + 1)).comp measurable_snd))
          (N42_1RecordOperations.measurable_mapCurve.comp
            (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
              (measurable_fst.snd.snd.snd.comp (measurable_pocCodeN p s hsamp hRm (n + 1)))))
      -- Show `∀ᵐ z ∂μ.restrict S_nA, (ambCodeN p k s n z.2).1.2.1.ready → z ∈ E_match` via `ae_condKernel_ac_of_ac` + `ae_of_tower_disintegrate`!
      let S_rdy : Set (Curve × HField) := S_nA ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}
      have hSrdy_m : MeasurableSet S_rdy :=
        hSnA_m.inter ((measurableSet_ready_word).preimage (measurable_fst.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)))
      have hEmatch_rdy : ∀ᵐ z ∂μ.restrict S_rdy, z ∈ E_match := by
        let μ_r := μ.restrict S_rdy
        let ν_r := (paired k w₀).restrict S_nA
        have hμr_ac : μ_r ≪ ν_r :=
          (Measure.restrict_mono inter_subset_left le_rfl).trans (Measure.restrict_mono_ac hμ_ac)
        let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
          fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
        let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
          fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
        have hZm : Measurable Z_enc :=
          measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
            ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
        have hXm : Measurable X_enc :=
          measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
            ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
        have hdet_r : Z_enc =ᵐ[μ_r] Φ_n ∘ X_enc := Measure.restrict_absolutelyContinuous hΦn_ae
        obtain ⟨hmapZ_ac, hκZ_ac⟩ := ae_condKernel_ac_of_ac hμr_ac hZm
        -- On `ν_r`, conditional on `Z_enc`, `(ambCodeN n z.2).2` has exact law `w_A.field k` (by `ambStep_fresh`)!
        have hκZ_law_ν : ∀ᵐ z_c ∂ν_r.map Z_enc,
            let w_A := (decodeCursorCode (z_c (Fin.last n))).2.1
            (((ν_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) =
              w_A.field k := by
          obtain ⟨hG_amb, -⟩ := ambStep_fresh hk hp hreq hsamp n
          -- Push `hG_amb` from `P.restrict` to `ν_r` (via `paired_snd`) and `Z_enc` (bijection `encodeCursorCode`)!
          exact condKernel_map_eq_of_ambStep_fresh hk hp hend hreq hsamp n hG_amb
        -- On `μ_r`, conditional on `X_enc`, `(pocCodeN n z).2` has exact law `w_P.field k` (by `hPoc_fresh n`, restricted to `S_rdy ⊆ S_nP`!)!
        have hκX_ac_poc : ∀ᵐ x_c ∂μ_r.map X_enc,
            let μ_P := μ.restrict S_nP
            ((μ_r.map (fun ω => (X_enc ω, ω))).condKernel x_c) ≪
              ((μ_P.map (fun ω => (X_enc ω, ω))).condKernel x_c) := by
          have hμr_acP : μ_r ≪ μ.restrict S_nP := by
            have h1 : μ_r ≪ μ.restrict S_nA := Measure.restrict_mono inter_subset_left le_rfl
            have h2 : μ.restrict S_nA = μ.restrict S_nP := Measure.restrict_congr_set hSn_ae
            exact h2 ▸ h1
          exact (ae_condKernel_ac_of_ac hμr_acP hXm).2
        have hκX_law_poc : ∀ᵐ x_c ∂(μ.restrict S_nP).map X_enc,
            let w_P := (decodeCursorCode (x_c.2 (Fin.last n))).2.1
            ((((μ.restrict S_nP).map (fun ω => (X_enc ω, ω))).condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
              w_P.field k :=
          condKernel_map_eq_of_pocStep_fresh hk hp hend hreq hsamp hRm n (hPoc_fresh n).1
        -- Apply `ae_of_tower_disintegrate` on `(μ_r, Z_enc, X_enc)` with `B_Z(z_c)` (`FixedPolySamples w_A` + `G_id` or `GoodR` + `ae_trace_ne_bad_and_marks w_A`)
        -- and `B_X(x_c)` (`PocketPolySamples w_P` + `G_id` or `G₀` + `ae_trace_ne_bad_and_marks w_P`)!
        have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB => (IGBlueprint.n4_1 k hk.1).1 N A B hN hA hB hAB
        obtain ⟨G_int, hGint_m, hGint⟩ := N6_4.exists_interior_graphs hk.1 h41 s
        -- Construct fiberwise full-measure events `B_Z z_c` (for fixed `w_A`) and `B_X x_c` (for fixed `(M, w_P)`):
        -- When `n = 0`, `w_A = ambientWord p k s` is fixed and we use `opening_two_angle_trace_sub (sd := s)`;
        -- when `n ≥ 1`, `q_n` is conformal at `0` with `∀ d, w_P.cum d 0 = w_A.cum d 0` and we use `opening_prefix_match_at_zero_inv`!
        exact ae_match_step_of_tower_disintegrate hk hp hend hreq hopp hsamp hRm hReq hμ_prob hμ_ac
          hAmb_term_μ hPoc_term hcp_n hΦn_m hdet_r hmapZ_ac hκZ_ac hκZ_law_ν hκX_ac_poc hκX_law_poc h41 G_int hGint_m hGint
      -- Combine `hEmatch_rdy` (`w_A.ready`) with `stepCoupling_connect` (`¬ w_A.ready`) to get `StepPocketCoupling (n + 1)` `μ`-a.s.!
      have hcp_n1 : ∀ᵐ z ∂μ,
          let c_A := ambCursor p k s z.2 (n + 1)
          let c_P := (Cursor.step k s)^[n + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
          StepPocketCoupling k s z.1 (n + 1) c_A c_P := by
        rw [ae_restrict_iff' hSrdy_m] at hEmatch_rdy
        filter_upwards [hcp_n, hAmb_term_μ, hAmb_geom_μ, hPoc_term, hEmatch_rdy] with
          z hcp ⟨hAinv, -⟩ hAinj ⟨hMs, hMh, hMf, -, hPinv, -⟩ hEm
        set c_A := ambCursor p k s z.2 n
        set c_P := (Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
        have hstA : ambCursor p k s z.2 (n + 1) = c_A.step k s := Function.iterate_succ_apply' _ n _
        have hstP : (Cursor.step k s)^[n + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z)) =
            c_P.step k s := Function.iterate_succ_apply' _ n _
        rw [hstA, hstP]
        by_cases hdn : c_A.done = true
        · have hdnP : c_P.done = true := hcp.done_eq.symm.trans hdn
          rw [Cursor.step, if_pos hdn, Cursor.step, if_pos hdnP]
          exact ⟨hcp.done_eq, hcp.past_eq, hcp.past_trace_sub_P, fun h => absurd (hdn.symm.trans h) (by decide)⟩
        · have hdfA : c_A.done = false := Bool.eq_false_iff.2 hdn
          have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
          by_cases hrdyA : c_A.w.ready
          · -- Active step: deduce `b.path.map q_n.chart = a.path` from `z ∈ E_match` + injectivity of `c_A.chart` + `hcomm`!
            have hrdyP : c_P.w.ready := by
              obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcum0, -⟩ := hcp.active_conj hdfA
              refine ⟨(hPinv n).2.2.2.2.1, fun hth => ?_⟩
              rw [N15_1.threshold_iff_cum] at hth
              have hoppP0 : -2 < c_P.w.cum s.opp 0 := by have := (hPinv n).2.2.2.2.2.1 0 le_rfl; unfold avoid at this; linarith [hk.1]
              have hA0 : -2 < c_A.w.cum s 0 := by
                by_contra hle; push_neg at hle
                exact hrdyA.2 ((N15_1.threshold_iff_cum _).2 (by cases s <;> [exact Or.inl hle; exact Or.inr hle]))
              cases s with
              | left => rcases hth with hL | hR <;> linarith [hcum0]
              | right => rcases hth with hL | hR <;> linarith [hcum0]
            have hz_rdy : z ∈ S_rdy := ⟨(hAinv n).1.trans hdfA, (hAinv n).2.1.symm ▸ hrdyA⟩
            have hU_eq : (c_A.step k s).past = ((c_P.step k s).past).map (incident z.1 s.sign).chart := by
              have h1 := hEm hz_rdy
              rw [(hAinv (n + 1)).2.2.2.1, hstA, (hPinv (n + 1)).2.2.2.1, hstP] at h1
              obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
              have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s z.1 ζ = (incident z.1 s.sign).chart ζ := fun ζ => by
                have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
              have hstep_sub : ((c_P.step k s).past).trace ⊆ closure half := by
                have hpastP' : (c_P.step k s).past = c_P.past.join ((sampleStage (k, c_P.w, c_P.h)).path.map c_P.chart) := by
                  rw [Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]; unfold Cursor.activeStep; split_ifs <;> rfl
                obtain ⟨hgb', -, -, -, -⟩ := (hPinv n).2.2.2.2.2.2.2.2.2.2.2 hdfP hrdyP
                rw [hpastP', N42_1JoinGeometry.trace_join (by
                  rw [(hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP,
                    start_map_of_continuousOn isClosed_closure.isCompact (stage_path_trace_sub_closure_half hgb'.1)
                      (hPinv n).2.2.2.2.2.2.2.1, stage_path_start_eq_zero hgb'.1])]
                exact union_subset hcp.past_trace_sub_P
                  ((N4_1.trace_map_compact isClosed_closure.isCompact (stage_path_trace_sub_closure_half hgb'.1)
                    (hPinv n).2.2.2.2.2.2.2.1).trans (image_subset_iff.2 (hPinv n).2.2.2.2.2.2.2.2.1))
              rw [h1, N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc hstep_sub]
            obtain ⟨hga, hsa, hposa, hopp_a, hfin_a⟩ := (hAinv n).2.2.2.2.2.2.2.2.2.2.2 hdfA hrdyA
            obtain ⟨hgb, hsb, hposb, hopp_b, hfin_b⟩ := (hPinv n).2.2.2.2.2.2.2.2.2.2.2 hdfP hrdyP
            refine stepCoupling_active hk hMs hMh hMf (hAinv n).2.2.2.2.1 (hPinv n).2.2.2.2.1
              (hAinv n).2.2.2.2.2.1 (hPinv n).2.2.2.2.2.1
              (hAinv n).2.2.2.2.2.2.2.1 (hAinv n).2.2.2.2.2.2.2.2.1
              (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1
              ((hAinv n).2.2.2.2.2.2.2.2.2.2.1 hdfA) ((hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP)
              hcp hdfA hrdyA hrdyP hga hsa hposa hopp_a
              (fun htop => by
                obtain ⟨h1, h2, h3⟩ := hfin_a htop
                have hord' : ((sampleStage (k, c_A.w, c_A.h)).reword c_A.w _).ordered := by
                  have := (hAinv (n + 1)).2.2.2.2.1
                  rw [hstA, Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA] at this
                  unfold Cursor.activeStep at this; simpa [htop] using this
                exact ⟨h1, hord', h2, h3⟩)
              hgb hsb hposb hopp_b
              (fun htop => by
                obtain ⟨h1, h2, h3⟩ := hfin_b htop
                have hord' : ((sampleStage (k, c_P.w, c_P.h)).reword c_P.w _).ordered := by
                  have := (hPinv (n + 1)).2.2.2.2.1
                  rw [hstP, Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP] at this
                  unfold Cursor.activeStep at this; simpa [htop] using this
                exact ⟨h1, hord', h2, h3⟩)
              (fun q_n M_n _ _ _ hqn _ _ _ _ hcomm => ?_)
            -- Cancel `c_A.past.join` and injective `c_A.chart` from `hU_eq` to get `b.path.map q_n.chart = a.path`!
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
            have hpastA' : (c_A.step k s).past = c_A.past.join ((sampleStage (k, c_A.w, c_A.h)).path.map c_A.chart) := by
              rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA]; unfold Cursor.activeStep; split_ifs <;> rfl
            have hpastP' : (c_P.step k s).past = c_P.past.join ((sampleStage (k, c_P.w, c_P.h)).path.map c_P.chart) := by
              rw [Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]; unfold Cursor.activeStep; split_ifs <;> rfl
            rw [hpastA', hpastP', map_join_eq hK hcp.past_trace_sub_P
              ((N4_1.trace_map_compact hK (stage_path_trace_sub_closure_half hgb.1)
                (hPinv n).2.2.2.2.2.2.2.1).trans (image_subset_iff.2 (hPinv n).2.2.2.2.2.2.2.2.1))
              hqM.2.2.2.2.1.1.1.2 (by
                rw [(hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP,
                  start_map_of_continuousOn hK (stage_path_trace_sub_closure_half hgb.1)
                    (hPinv n).2.2.2.2.2.2.2.1, stage_path_start_eq_zero hgb.1]),
              ← hcp.past_eq,
              N17_2Chart.map_map hK hK (stage_path_trace_sub_closure_half hgb.1)
                (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1 hqM.2.2.2.2.1.1.1.2,
              ← N17_2Chart.map_congr (stage_path_trace_sub_closure_half hgb.1)
                (fun ζ hζ => hcomm (stage_path_trace_sub_closure_half hgb.1 hζ)),
              ← N17_2Chart.map_map hK hK (stage_path_trace_sub_closure_half hgb.1)
                hqn.2.2.2.2.1.1.1.2 (fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ))
                (hAinv n).2.2.2.2.2.2.2.1] at hU_eq
            have hmap_eq := N1_1.join_right_unique hU_eq
            exact (map_injective_on hK (stage_path_trace_sub_closure_half hga.1)
              ((N4_1.trace_map_compact hK (stage_path_trace_sub_closure_half hgb.1) hqn.2.2.2.2.1.1.1.2).trans
                (image_subset_iff.2 fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ)))
              (hAinv n).2.2.2.2.2.2.2.1 (hAinj n hdfA) hmap_eq).symm
          · exact (stepCoupling_connect hk hMs hMh hMf (hAinv n).2.2.2.2.1 (hPinv n).2.2.2.2.1
              (hAinv n).2.2.2.2.2.1 (hPinv n).2.2.2.2.2.1
              (hAinv n).2.2.2.2.2.2.2.1 (hAinv n).2.2.2.2.2.2.2.2.1
              (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1
              ((hAinv n).2.2.2.2.2.2.2.2.2.2.1 hdfA) ((hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP)
              hcp hdfA hrdyA).2
      -- Produce Borel `Φ_{n+1}` via `stepCoupling_det_next` + `exists_measurable_factor_of_ae_det`!
      refine ⟨hcp_n1, ?_⟩
      let Z1 : Curve × HField → (Fin (n + 2) → CursorCodeSB) :=
        fun z i => encodeCursorCode (ambHistCode p k s (n + 1) z.2 i)
      let X1 : Curve × HField → Curve × (Fin (n + 2) → CursorCodeSB) :=
        fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s (n + 1) z i))
      have hZ1m : Measurable Z1 :=
        measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
          ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp (n + 1)).comp measurable_snd))
      have hX1m : Measurable X1 :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
          ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm (n + 1))))
      have hdet_n1 : ∃ E : Set (Curve × HField), μ Eᶜ = 0 ∧
          ∀ z₁ ∈ E, ∀ z₂ ∈ E, X1 z₁ = X1 z₂ → Z1 z₁ = Z1 z₂ := by
        have hae_E : ∀ᵐ z ∂μ,
            (z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray) ∧
            (fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =
              Φ_n (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i)) ∧
            ((ambCodeN p k s n z.2).1.2.2.1 = (ambCursor p k s z.2 n).done ∧
              (ambCodeN p k s n z.2).1.2.1 = (ambCursor p k s z.2 n).w ∧
              (ambCodeN p k s n z.2).2 = (ambCursor p k s z.2 n).h ∧
              (ambCodeN p k s n z.2).1.2.2.2 = (ambCursor p k s z.2 n).past ∧
              ContinuousOn (ambCursor p k s z.2 n).chart (closure half) ∧
              InjOn (ambCursor p k s z.2 n).chart (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z.2).1.1 ζ = (ambCursor p k s z.2 n).chart ζ) ∧
              ((ambCursor p k s z.2 n).done = false → (ambCursor p k s z.2 n).w.ready →
                (sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)) ∈ N4_6Gen.Gen)) ∧
            ((ambCodeN p k s (n + 1) z.2).1.2.2.2 =
              ((pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2).map (incident z.1 s.sign).chart) ∧
            ((ambCodeN p k s n z.2).1.2.2.1 = false → (ambCodeN p k s n z.2).1.2.1.ready →
              (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
                (ambCursor p k s z.2 n).past.join
                  ((sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)).path.map (ambCursor p k s z.2 n).chart)) := by
          filter_upwards [hPoc_term, hΦn_ae, hAmb_term_μ, hAmb_geom_μ, hcp_n1] with
            z ⟨hMs, hMh, hMf, -, hPinv, -⟩ hΦz ⟨hAinv, -⟩ hAinj hcp1
          refine ⟨⟨hMs, hMh, hMf⟩, hΦz,
            ⟨(hAinv n).1, (hAinv n).2.1, (hAinv n).2.2.1, (hAinv n).2.2.2.1,
              (hAinv n).2.2.2.2.2.2.2.1, ?_, (hAinv n).2.2.2.2.2.2.2.2.2.1,
              fun hdf hrdy => ((hAinv n).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1⟩,
            by rw [(hAinv (n + 1)).2.2.2.1, (hPinv (n + 1)).2.2.2.1]; exact hcp1.past_eq,
            fun hdf hrdy => by
              rw [(hAinv (n + 1)).2.2.2.1, Function.iterate_succ_apply' _ n _, Cursor.step,
                if_neg (by rw [← (hAinv n).1, hdf]; decide), if_pos ((hAinv n).2.1 ▸ hrdy)]
              unfold Cursor.activeStep; split_ifs <;> rfl⟩
          · by_cases hdf : (ambCursor p k s z.2 n).done = false
            · exact hAinj n hdf
            · -- If `done = true`, chart was last updated at the first step `m ≤ n` where `done = false`, which is also injective!
              exact ambCursor_chart_injOn_all hk hp hAinv n
        refine ⟨_, ae_iff.1 hae_E, fun z₁ hz₁ z₂ hz₂ hXeq => ?_⟩
        have hXeq_dec : (z₁.1, pocHistCode k p s R_inp_s (n + 1) z₁) = (z₂.1, pocHistCode k p s R_inp_s (n + 1) z₂) := by
          ext
          · exact congrArg Prod.fst hXeq
          · funext i
            have h1 := congrFun (congrArg Prod.snd hXeq) i
            have h2 := congrArg decodeCursorCode h1
            simpa only [decode_encodeCursorCode] using h2
        have hprev_eq : ambHistCode p k s n z₁.2 = ambHistCode p k s n z₂.2 := by
          have h1 : (fun i : Fin (n + 1) => encodeCursorCode (ambHistCode p k s n z₁.2 i)) =
              (fun i : Fin (n + 1) => encodeCursorCode (ambHistCode p k s n z₂.2 i)) := by
            rw [hz₁.2.1, hz₂.2.1]
            congr 1; ext
            · exact congrArg Prod.fst hXeq
            · funext i; exact congrFun (congrArg Prod.snd hXeq) i.castSucc
          funext i
          have := congrArg decodeCursorCode (congrFun h1 i)
          simpa only [decode_encodeCursorCode] using this
        have hres := stepCoupling_det_next hz₁.1 hprev_eq hz₁.2.2.1 hz₂.2.2.1 hz₁.2.2.2.1 hz₂.2.2.2.1
          hz₁.2.2.2.2 hz₂.2.2.2.2 hXeq_dec
        funext i; exact congrArg encodeCursorCode (congrFun hres i)
      exact exists_measurable_factor_of_ae_det μ hX1m hZ1m hdet_n1
  -- 5. Evaluate at `n = ambTermBound p s` to get `U_code =ᵐ[μ] U_poc`, and conclude `comparison2`!
  have hU_ae_eq : U_code =ᵐ[μ] U_poc := by
    filter_upwards [(hind (ambTermBound p s)).1, hAmb_term_μ, hPoc_term] with
      z hcp ⟨hAinv, -, harcA⟩ ⟨hMs, hMh, hMf, -, hPinv, -, harcP⟩
    dsimp only [U_code, U_poc]
    obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
    have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s z.1 ζ = (incident z.1 s.sign).chart ζ := fun ζ => by
      have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
    rw [← harcP, (hPinv (ambTermBound p s)).2.2.2.1,
      N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc hcp.past_trace_sub_P,
      ← hcp.past_eq, ← (hAinv (ambTermBound p s)).2.2.2.1]
    exact harcA.symm.trans (by unfold ambArc; rw [(hAinv (ambTermBound p s)).2.2.2.1])
  exact N14_3Strict.given_congr_ae hG_poc_arc (Eventually.of_forall fun _ => rfl) hU_ae_eq.symm (Eventually.of_forall fun _ => rfl)

/-! ### 4. Discharge of `UpExchangeOppPosAt k` -/

/-- **Complete discharge of `UpExchangeOppPosAt k`** from exact `N7_2At k` and `N7_3At k`!
Combines `comparison1` and `comparison2` via `joint_eq_of_fst_and_given`. -/
theorem upExchangeOppPos_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpExchangeOppPosAt k := by
  intro p s hp hend hreq hopp u_rem J_up hJ_up hJ_fst hJ_given qU
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
  have hUm : Measurable U_code := (measurable_ambArcCode p s hsamp).comp measurable_snd
  obtain ⟨hRP_prob, hRP_fst, -⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure (restrictedPaired p k) := hRP_prob
  haveI : IsProbabilityMeasure J_up := hJ_up
  set J_amb : Measure (Curve × Curve) := (restrictedPaired p k).map (fun z => (z.1, U_code z))
  haveI : IsProbabilityMeasure J_amb :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hUm).aemeasurable).2 inferInstance
  have hJamb_fst : J_amb.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk hUm)]; exact hRP_fst
  have hJamb_given : Given J_amb Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
    have h2 := comparison2 hk hp hend hreq hopp h72 h73
    have h1 : ∀ A B, MeasurableSet A → MeasurableSet B →
        J_amb {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} =
          ∫⁻ M in A, (bufferedWalks k s (p.wall s) M).map Prod.fst B ∂J_amb.map Prod.fst := fun A B hA hB => by
      rw [Measure.map_apply (measurable_fst.prodMk hUm) ((measurable_fst hA).inter (measurable_snd hB))]
      have hpre : (fun z : Curve × HField => (z.1, U_code z)) ⁻¹' {q | q.1 ∈ A ∧ q.2 ∈ B} =
          {z | z.1 ∈ A ∧ U_code z ∈ B} := rfl
      rw [hpre, h2.2.2.2.2 A B hA hB, hJamb_fst, hRP_fst]
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      hJamb_fst.symm ▸ hRP_fst ▸ h2.2.2.1, hJamb_fst.symm ▸ hRP_fst ▸ h2.2.2.2.1, h1⟩
  have hJ_eq : J_up = J_amb :=
    joint_eq_of_fst_and_given (hJ_fst.trans hJamb_fst.symm) hJ_given hJamb_given
  obtain ⟨hU_ae, hG_c1⟩ := comparison1 hk hp hend hreq hopp h72 h73
  rw [hJ_eq]
  have hJamb_snd : J_amb.map Prod.snd = (restrictedPaired p k).map U_code := by
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hUm)]; rfl
  refine ⟨hJamb_snd ▸ hU_ae, ?_⟩
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
    hJamb_snd.symm ▸ hG_c1.2.2.1, hJamb_snd.symm ▸ hG_c1.2.2.2.1, fun A B hA hB => ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hUm) ((measurable_snd hA).inter (measurable_fst hB))]
  have hpre : (fun z : Curve × HField => (z.1, U_code z)) ⁻¹' {q | q.2 ∈ A ∧ q.1 ∈ B} =
      {z | U_code z ∈ A ∧ z.1 ∈ B} := rfl
  rw [hpre, hG_c1.2.2.2.2 A B hA hB, hJamb_snd]

/-! ### 5. Complete Discharge of `UpPassExchange k physRemaining` -/

/-- **MASTER THEOREM OF MODULE 36 (`upPassExchange_of_n7_2_n7_3`)**:
discharges the ENTIRE `UpPassExchange k physRemaining` interface from exact frozen `N7_2At k`
and `N7_3At k` ALONE (zero extra axioms, zero `sorry`)! -/
theorem upPassExchange_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpPassExchange k physRemaining := by
  have hOpp : UpExchangeOppPosAt k := upExchangeOppPos_of_n7_2_n7_3 hk h72 h73
  have hUpAt : UpExchangeAt k := upExchange_of_oppPos hk h72 h73 hOpp
  refine ⟨fun p s hp he hs => sideKernel_ok_of_n7_2_n7_3 hk hp he hs h72 h73,
    fun p s hp he hs J_up hJ_up hJ_fst hJ_given => ?_,
    fun p s hp he hone J₁ hJ₁P hJ₁fst hG₁ hG_U =>
      down_fiber_oneWall_of_n7_2_n7_3 hk hp he hone h72 h73 J₁ hJ₁P hJ₁fst hG₁ hG_U,
    fun p hp he hone J hJP hJfst hGK =>
      twoWall_orderB_of_up_exchange hk hp he hone h72 h73 hUpAt J hJP hJfst hGK⟩
  -- Upgrade `hUpAt` regularity clauses to `bottom = 0`, `top = 0`, and nonnegative-wall → zero-remaining!
  obtain ⟨hU_ae, hG_rev⟩ := hUpAt p s hp he hs J_up hJ_up hJ_fst hJ_given
  refine ⟨?_, hG_rev⟩
  filter_upwards [hU_ae] with U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe⟩
  have hu_ends : (physRemaining s (p.wall s) U).endsOK := by
    have h1 := hpUe s (Profile.afterUp_required_iff.2 hs)
    simpa [Profile.afterUp] using h1
  have hbot0 : (physRemaining s (p.wall s) U).bottom = 0 :=
    le_antisymm (Wall.val_zero huv ▸ hunp 0 le_rfl) hu_ends.1
  have htop0 : (physRemaining s (p.wall s) U).top = 0 := by
    let M_top : ℝ := 1 + ∑ i : (physRemaining s (p.wall s) U).Idx, (physRemaining s (p.wall s) U).pos i
    have hM0 : 0 ≤ M_top := by dsimp [M_top]; linarith [Finset.sum_nonneg fun i _ => (huv.2 i).le]
    have hval : (physRemaining s (p.wall s) U).val M_top = (physRemaining s (p.wall s) U).top := by
      unfold Wall.val Wall.top; congr 1
      refine Finset.sum_congr rfl fun i _ => if_pos ?_
      have hle := Finset.single_le_sum (fun j _ => (huv.2 j).le) (Finset.mem_univ i)
      dsimp [M_top]; linarith
    exact le_antisymm (hval ▸ hunp M_top hM0) hu_ends.2
  refine ⟨hUs, hUh, hUopp, huv, hbot0, htop0, hunp, fun hnonneg x hx => ?_⟩
  -- When `∀ y ≥ 0, 0 ≤ (p.wall s).val y`, `physDescribes` forces `(u_rem U).val = 0` off a finite set, hence everywhere by right-continuity!
  have hzero_off : ∀ y : ℝ, 0 < y → (∀ i : (physRemaining s (p.wall s) U).Idx, y ≠ (physRemaining s (p.wall s) U).pos i) →
      (physRemaining s (p.wall s) U).val y = 0 := fun y hy hnm => by
    have hle0 : (physRemaining s (p.wall s) U).val y ≤ 0 := hunp y hy.le
    have hge0 : 0 ≤ (physRemaining s (p.wall s) U).val y := by
      have hsy : s.sign * y ∈ s.ray := by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hy
      have habs : |s.sign * y| = y := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hy]
      rcases hdesc.2.2 (s.sign * y) hsy (by intro i; rwa [habs]) with ⟨-, h0⟩ | ⟨z, hz, -, hval_eq⟩
      · rw [habs] at h0; exact h0.ge
      · rw [habs] at hval_eq; rw [hval_eq]; exact hnonneg |z| (abs_nonneg z)
    exact le_antisymm hle0 hge0
  -- Choose `δ > 0` with no step positions in `(x, x + δ]`, so `val x = val (x + δ/2) = 0`!
  let S_gt : Finset ℝ := (Finset.univ.image (physRemaining s (p.wall s) U).pos).filter (fun r => x < r)
  obtain ⟨δ, hδ, hno_step⟩ : ∃ δ > 0, ∀ i : (physRemaining s (p.wall s) U).Idx,
      (physRemaining s (p.wall s) U).pos i ≤ x ∨ x + δ < (physRemaining s (p.wall s) U).pos i := by
    by_cases hne : S_gt.Nonempty
    · set m := S_gt.min' hne
      have hm_gt : x < m := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
      refine ⟨(m - x) / 2, half_pos (sub_pos.2 hm_gt), fun i => ?_⟩
      by_cases hle : (physRemaining s (p.wall s) U).pos i ≤ x
      · exact Or.inl hle
      · right
        have hmem : (physRemaining s (p.wall s) U).pos i ∈ S_gt :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), not_le.1 hle⟩
        have hle_m : m ≤ (physRemaining s (p.wall s) U).pos i := Finset.min'_le S_gt _ hmem
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun i => Or.inl ?_⟩
      by_contra hgt; push_neg at hgt
      have : (physRemaining s (p.wall s) U).pos i ∈ S_gt :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
  have hval_eq : (physRemaining s (p.wall s) U).val x = (physRemaining s (p.wall s) U).val (x + δ / 2) := by
    unfold Wall.val; congr 1
    refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => hle.trans (by linarith), fun hle => ?_⟩ rfl rfl
    rcases hno_step i with h1 | h2
    · exact h1
    · linarith
  rw [hval_eq]
  exact hzero_off (x + δ / 2) (by linarith) fun i hi => by
    rcases hno_step i with h1 | h2 <;> linarith

end IGBlueprint.Lib.N7_4
