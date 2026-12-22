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

/-!
# Node 7.4: Curves, joins, maps and strip charts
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
lemma alive_of_forall_driver_lt_rightImg {w : ℝ → ℝ} (hw : Continuous w)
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
lemma rightImg_strictMono_of_alive_local {w : ℝ → ℝ} (hw : Continuous w)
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
    rw [heq]; exact h2ε'_le s hs
  set δ : ℝ := min ((y - x) / 2) ((ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t)))
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.2 hxy)) (mul_pos (half_pos hε') (Real.exp_pos _))
  set z : ℝ := y - δ
  have hxz : x < z := by have := min_le_left ((y - x) / 2) ((ε' / 2) * Real.exp (-(2 / ε' ^ 2 * t))); linarith
  have hzy : z < y := by linarith
  have hz_alive : InteractingSLE.MartChar.RealFlow.Alive w z t := by
    refine (InteractingSLE.MartChar.RealFlow.alive_iff_regFlow hw ht).2 ⟨m, fun s hs => ?_⟩
    have hdiff := InteractingSLE.MartChar.RealFlow.abs_regFlow_sub_le hw hε' z y hs.1
    have hsub : |y - z| = δ := by rw [show y - z = δ by ring, abs_of_pos hδ]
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
    have h1 := (abs_le.1 (hdiff.trans hbd)).2
    linarith [hreg_y s hs]
  have h1 := InteractingSLE.MartChar.RealFlow.rightImg_le_gImg hw ht hxz hz_alive
  have h2 := (InteractingSLE.MartChar.RealFlow.cflow_lt_and_sub_le hw hz_alive hzy ht ⟨ht, le_rfl⟩).1
  have h3 := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hw ht hy
  unfold InteractingSLE.MartChar.RealFlow.gImg at h1 h3
  linarith

theorem curve_start_eq_run_zero (c : Curve) : c.start = c.run 0 := rfl

theorem curve_finish_eq_run_one (c : Curve) : c.finish = c.run 1 := rfl

theorem curve_start_eq_rep_zero (c : Curve) : c.start = c.rep 0 := (N7_1C.rep_zero c).symm

theorem curve_finish_const (z : Sph) : (Curve.const z).finish = z := by
  unfold Curve.const
  have hraw : Curve.ofFun (fun _ : ℝ => z) = Curve.ofRaw (ContinuousMap.const unitInterval z) :=
    N17_2Chart.ofFun_eq fun _ => rfl
  rw [hraw, N4_3Rep.finish_ofRaw]; rfl

theorem curve_trace_const (z : Sph) : (Curve.const z).trace = {z} := by
  unfold Curve.const
  have hraw : Curve.ofFun (fun _ : ℝ => z) = Curve.ofRaw (ContinuousMap.const unitInterval z) :=
    N17_2Chart.ofFun_eq fun _ => rfl
  rw [hraw, N19_2.trace_ofRaw]
  ext w; simp [eq_comm]

theorem part_self_eq_const (c : Curve) (t : ℝ) : c.part t t = Curve.const (c.run t) := by
  unfold Curve.part Curve.const
  refine N17_2Chart.ofFun_congr fun u => by simp

theorem trace_join_subset {a b : Curve} (hab : a.finish = b.start) :
    (a.join b).trace ⊆ a.trace ∪ b.trace := (N42_1JoinGeometry.trace_join hab).subset

noncomputable def homeo_of_simple {Y : Curve} (hYs : Y.Simple) : unitInterval ≃ₜ Y.trace :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun u : unitInterval => (⟨Y.rep u, ⟨(u : ℝ), u.2, N17_2Chart.run_coe Y u⟩⟩ : Y.trace))
    ⟨fun u₁ u₂ h => N7_1C.injective_rep hYs (congrArg Subtype.val h),
     fun ⟨y, t, ht, hty⟩ => ⟨⟨t, ht⟩, Subtype.ext (show Y.rep ⟨t, ht⟩ = y by rw [← N17_2Chart.run_coe Y ⟨t, ht⟩]; exact hty)⟩⟩)
    (Y.rep.continuous.subtype_mk _)

theorem pocket_image_sub_closure {C : Curve} {p : Pocket} (hp : p.ofChord C)
    {z : Sph} (hz : z ∈ p.chart '' closure half) : z ∈ closure half := by
  rw [N6_6Branch.closed_image hp] at hz
  exact closure_mono ((N6_6Region.dom_in hp).trans sdiff_subset) hz

theorem norm_eq_of_mem_semiCap_edge {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : pt z ∈ (N6_3Nest.semiCap ρ).edge.trace) : ‖z‖ = ρ := by
  obtain ⟨u, -, hwe⟩ := N6_3Nest.mem_arc_trace hz
  have h : z = N6_3Nest.arcF ρ u := OnePoint.coe_injective hwe
  rw [h, N6_3Nest.arcF, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ, mul_one]

theorem map_congr_id {c : Curve} {f : SphereMap} {K : Set Sph} (hc : c.trace ⊆ K)
    (hf : ∀ z ∈ K, f z = z) : c.map f = c := by
  exact (N17_2Chart.map_congr hc (fun z hz => hf z hz)).trans (N1_1.map_id c)

theorem map_const_eq (f : SphereMap) (z : Sph) : (Curve.const z).map f = Curve.const (f z) := by
  unfold Curve.map Curve.const
  refine N17_2Chart.ofFun_congr fun u => ?_
  have hrun : (Curve.const z).run (u : ℝ) = z := by
    have hmem : (Curve.const z).run (u : ℝ) ∈ (Curve.const z).trace := ⟨(u : ℝ), u.2, rfl⟩
    simpa [curve_trace_const] using hmem
  show f ((Curve.const z).run (u : ℝ)) = f z
  exact congrArg f hrun

theorem start_map_of_continuousOn {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).start = f c.start := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.start_ofRaw]
  change f (c.rep 0) = f (c.run 0)
  rw [N7_1C.rep_zero]

theorem finish_map_of_continuousOn {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.finish_ofRaw]
  change f (c.rep 1) = f (c.run 1)
  rw [N7_1C.rep_one]

theorem map_join_eq {a b : Curve} {f : SphereMap} {K : Set Sph}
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
    simp only [N1_1J.conc, dif_pos hrep_eq]
    change N1_1J.concF a.rep b.rep u ∈ K
    unfold N1_1J.concF
    split_ifs <;> [exact hp_mem _; exact hq_mem _]
  rw [← N1_1J.joinC_eq_join hab, N1_1J.joinC, N17_2Chart.map_ofRaw hK hconc_mem hf,
    ← N1_1J.joinC_eq_join hfab, N1_1J.joinC]
  let pa := N17_2Chart.comp f a.rep hf hp_mem
  let pb := N17_2Chart.comp f b.rep hf hq_mem
  have hpa_eq : matchCost pa (a.map f).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← N17_2Chart.map_eq hK ha hf, N17_2Chart.ofRaw_rep]; exact N1_1J.fd_self _
  have hpb_eq : matchCost pb (b.map f).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← N17_2Chart.map_eq hK hb hf, N17_2Chart.ofRaw_rep]; exact N1_1J.fd_self _
  have hpa_pb : pa 1 = pb 0 := congrArg f hrep_eq
  have hrep_f : (a.map f).rep 1 = (b.map f).rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]; exact hfab
  have hcomp_eq : N17_2Chart.comp f (N1_1J.conc (a.rep, b.rep)) hf hconc_mem = N1_1J.conc (pa, pb) := by
    ext u; simp only [N17_2Chart.comp_apply, N1_1J.conc, dif_pos hrep_eq, dif_pos hpa_pb]
    change f (N1_1J.concF a.rep b.rep u) = N1_1J.concF pa pb u
    unfold N1_1J.concF
    split_ifs <;> rfl
  rw [hcomp_eq]
  apply Quot.sound
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  by_contra hlt; push_neg at hlt
  obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt (by rw [hpa_eq]; exact half_pos hlt)
  obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt (by rw [hpb_eq]; exact half_pos hlt)
  have he1_0 : (e₁ 0 : ℝ) = 0 := congrArg Subtype.val (show e₁ 0 = 0 from OrderIso.map_bot e₁)
  have he1_1 : (e₁ 1 : ℝ) = 1 := congrArg Subtype.val (show e₁ 1 = 1 from OrderIso.map_top e₁)
  have he2_0 : (e₂ 0 : ℝ) = 0 := congrArg Subtype.val (show e₂ 0 = 0 from OrderIso.map_bot e₂)
  have he2_1 : (e₂ 1 : ℝ) = 1 := congrArg Subtype.val (show e₂ 1 = 1 from OrderIso.map_top e₂)
  let g : ℝ → ℝ := fun t => if t ≤ 1 / 2 then (e₁ (projIcc 0 1 zero_le_one (2 * t)) : ℝ) / 2
    else (1 + (e₂ (projIcc 0 1 zero_le_one (2 * t - 1)) : ℝ)) / 2
  have hg_cont : Continuous g := by
    refine Continuous.if_le
      ((continuous_subtype_val.comp (e₁.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))).div_const 2)
      ((continuous_const.add (continuous_subtype_val.comp (e₂.continuous.comp (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const))))).div_const 2)
      continuous_id continuous_const fun t ht => ?_
    have h1 : (2 : ℝ) * t = 1 := by linarith
    have h2 : (2 : ℝ) * t - 1 = 0 := by linarith
    rw [h1, show (1 : ℝ) - 1 = 0 by ring, N1_1J.proj_one, N1_1J.proj_zero, he1_1, he2_0]; norm_num
  have hg_mem : ∀ u : unitInterval, g u ∈ unitInterval := fun u => by
    dsimp only [g]; split_ifs
    · have h1 := (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ)))).2.1
      have h2 := (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ)))).2.2
      exact ⟨by linarith, by linarith⟩
    · have h1 := (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1))).2.1
      have h2 := (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1))).2.2
      exact ⟨by linarith, by linarith⟩
  have hg_mono : StrictMono (fun u : unitInterval => (⟨g u, hg_mem u⟩ : unitInterval)) := by
    intro u v huv
    change g u < g v; dsimp only [g]
    split_ifs with hu hv hv
    · have h1 : projIcc 0 1 zero_le_one (2 * (u : ℝ)) < projIcc 0 1 zero_le_one (2 * (v : ℝ)) := by
        change (projIcc 0 1 zero_le_one (2 * (u : ℝ)) : ℝ) < _
        rw [projIcc_of_mem zero_le_one ⟨by linarith [u.2.1], by linarith⟩,
            projIcc_of_mem zero_le_one ⟨by linarith [v.2.1], by linarith⟩]; linarith [show (u : ℝ) < v from huv]
      exact div_lt_div_of_pos_right (Subtype.coe_lt_coe.2 (e₁.strictMono h1)) two_pos
    · have hle : (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) : ℝ) ≤ 1 := (e₁ _).2.2
      have hgt : 0 < (e₂ (projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1)) : ℝ) := by
        have hpos : (0 : unitInterval) < projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1) := by
          change (0 : ℝ) < _; rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [v.2.2]⟩]; linarith
        have := Subtype.coe_lt_coe.2 (e₂.strictMono hpos)
        rwa [he2_0] at this
      linarith
    · exact absurd ((show (u : ℝ) < v from huv).le.trans hv) hu
    · have h1 : projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) < projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1) := by
        change (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) : ℝ) < _
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [u.2.2]⟩,
            projIcc_of_mem zero_le_one ⟨by linarith, by linarith [v.2.2]⟩]; linarith [show (u : ℝ) < v from huv]
      have := Subtype.coe_lt_coe.2 (e₂.strictMono h1); linarith
  have hg0 : (⟨g 0, hg_mem 0⟩ : unitInterval) = 0 := Subtype.ext (by
    change g 0 = 0; simp only [g]
    rw [if_pos (by norm_num), mul_zero, N1_1J.proj_zero, he1_0, zero_div])
  have hg1 : (⟨g 1, hg_mem 1⟩ : unitInterval) = 1 := Subtype.ext (by
    change g 1 = 1; simp only [g]
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, N1_1J.proj_one, he2_1]; norm_num)
  let e : unitInterval ≃o unitInterval :=
    StrictMono.orderIsoOfSurjective (fun u => ⟨g u, hg_mem u⟩) hg_mono fun y => by
      have hconn : IsPreconnected ((fun u : unitInterval => g u) '' univ) :=
        isPreconnected_univ.image _ (hg_cont.comp continuous_subtype_val).continuousOn
      have hmem : (y : ℝ) ∈ (fun u : unitInterval => g u) '' univ :=
        hconn.Icc_subset ⟨0, mem_univ _, congrArg Subtype.val hg0⟩ ⟨1, mem_univ _, congrArg Subtype.val hg1⟩ y.2
      obtain ⟨u, -, hu⟩ := hmem; exact ⟨u, Subtype.ext hu⟩
  refine (not_le_of_gt (half_lt_self hlt)) ?_
  refine (CurveBorel.matchCost_le_mc _ _ e).trans (CurveBorel.mc_le _ _ e fun u => ?_)
  have hc1 : ∀ v, N1_1J.conc (pa, pb) v = N1_1J.concF pa pb v := fun v => by
    rw [N1_1J.conc, dif_pos hpa_pb]; rfl
  have hc2 : ∀ v, N1_1J.conc ((a.map f, b.map f).1.rep, (a.map f, b.map f).2.rep) v =
      N1_1J.concF (a.map f).rep (b.map f).rep v := fun v => by
    rw [N1_1J.conc, dif_pos hrep_f]; rfl
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have heu : (e u : ℝ) = (e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) : ℝ) / 2 := by
      change g u = _; simp only [g]; rw [if_pos hu]
    have heu_le : (e u : ℝ) ≤ 1 / 2 := by rw [heu]; linarith [(e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ)))).2.2]
    rw [hc1, hc2]
    rw [show N1_1J.concF pa pb u = pa (projIcc 0 1 zero_le_one (2 * (u : ℝ))) from if_pos hu,
      show N1_1J.concF (a.map f).rep (b.map f).rep (e u) =
        (a.map f).rep (projIcc 0 1 zero_le_one (2 * (e u : ℝ))) from if_pos heu_le]
    have h2e : projIcc 0 1 zero_le_one (2 * (e u : ℝ)) = e₁ (projIcc 0 1 zero_le_one (2 * (u : ℝ))) := by
      rw [heu, mul_div_cancel₀ _ (by norm_num)]; exact projIcc_of_mem zero_le_one (e₁ _).2
    rw [h2e]; exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
  · have heu : (e u : ℝ) = (1 + (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ)) / 2 := by
      change g u = _; simp only [g]; rw [if_neg hu]
    have hpos : (0 : unitInterval) < projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1) := by
      change (0 : ℝ) < _; rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [u.2.2]⟩]; linarith
    have he2_pos : (0 : ℝ) < (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ) := by
      have := Subtype.coe_lt_coe.2 (e₂.strictMono hpos); rwa [he2_0] at this
    have heu_gt : ¬ (e u : ℝ) ≤ 1 / 2 := by rw [heu]; linarith
    rw [hc1, hc2]
    rw [show N1_1J.concF pa pb u = pb (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) from if_neg hu,
      show N1_1J.concF (a.map f).rep (b.map f).rep (e u) =
        (b.map f).rep (projIcc 0 1 zero_le_one (2 * (e u : ℝ) - 1)) from if_neg heu_gt]
    have h2e : projIcc 0 1 zero_le_one (2 * (e u : ℝ) - 1) = e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) := by
      have : 2 * (e u : ℝ) - 1 = (e₂ (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) : ℝ) := by rw [heu]; ring
      rw [this]; exact projIcc_of_mem zero_le_one (e₂ _).2
    rw [h2e]; exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

theorem isOpen_traceIn {U : Set Sph} (hU : IsOpen U) : IsOpen {c : Curve | c.trace ⊆ U} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  rw [Metric.isOpen_iff]
  intro c hc
  have hcomp : IsCompact c.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)
  by_cases hcompl : Uᶜ = ∅
  · refine ⟨1, one_pos, fun b _ => ?_⟩
    have : U = univ := compl_empty_iff.1 hcompl
    rw [this]; exact subset_univ _
  · have hpos : ∃ ε > 0, ∀ x ∈ c.trace, Metric.ball x ε ⊆ U := by
      have h1 : ∀ x : Sph, ∃ r > 0, x ∈ c.trace → Metric.ball x r ⊆ U := fun x => by
        by_cases hx : x ∈ c.trace
        · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x (hc hx); exact ⟨r, hr, fun _ => h⟩
        · exact ⟨1, one_pos, fun h => absurd h hx⟩
      choose r hr_pos hr_sub using h1
      have hcov : c.trace ⊆ ⋃ x ∈ c.trace, Metric.ball x (r x / 2) := fun x hx =>
        mem_biUnion hx (mem_ball_self (half_pos (hr_pos x)))
      obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hcomp.elim_finite_subcover_image (fun x _ => isOpen_ball) hcov
      let g : Sph → ℝ := fun x => if x ∈ c.trace then r x / 2 else 1
      by_cases hFne : hF_fin.toFinset.Nonempty
      · let ε := (hF_fin.toFinset.image g).min' (hFne.image g)
        have hε : 0 < ε := by
          obtain ⟨x, hxF, hxe⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hFne.image g))
          show 0 < (hF_fin.toFinset.image g).min' (hFne.image g)
          rw [← hxe]; show 0 < if x ∈ c.trace then r x / 2 else 1
          split_ifs
          exacts [half_pos (hr_pos x), one_pos]
        refine ⟨ε, hε, fun y hy z hz => ?_⟩
        obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.1 (hF_cov hy)
        have hxc : x ∈ c.trace := hF_sub hxF
        have hε_le : ε ≤ r x / 2 := by
          have := Finset.min'_le _ (g x) (Finset.mem_image_of_mem g (hF_fin.mem_toFinset.2 hxF))
          exact this.trans_eq (if_pos hxc)
        refine hr_sub x hxc (Metric.mem_ball.2 ?_)
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < ε + r x / 2 := add_lt_add (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hyx)
          _ ≤ r x / 2 + r x / 2 := by linarith
          _ = r x := add_halves _
      · refine ⟨1, one_pos, fun x hx => ?_⟩
        obtain ⟨y, hyF, _⟩ := mem_iUnion₂.1 (hF_cov hx)
        exact (hFne ⟨y, hF_fin.mem_toFinset.2 hyF⟩).elim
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

theorem map_injective_on {K : Set Sph} (hK : IsCompact K) {a b : Curve}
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

theorem eq_of_simple_trace_ends {a b : Curve} (ha : a.Simple) (hb : b.Simple)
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
      ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one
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
  rw [hrep u]
  exact (CurveBorel.sdist_self (b.rep (eH u))).le

theorem mapsTo_translate_closure_half (x : ℝ) :
    MapsTo (translate (x : ℂ)) (closure half) (closure half) :=
  fun _ hz => N5_2L.translate_closure (by simp) hz

theorem cum_const_of_noMarks_Ioc {w : Word} (hw : w.ordered) (s : Side)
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

theorem stripChart_comp_translate_left {f : SphereMap} {U : Region} {x y : Sph}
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

theorem stripChart_comp_translate_right {f : SphereMap} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) (a : ℝ) :
    StripChart (f ∘ translate (a : ℂ)) U (f (translate (a : ℂ) (pt 0))) (f (translate (a : ℂ) pole)) := by
  have htr_im : translate (a : ℂ) '' half = half := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z + (a : ℂ), ?_, rfl⟩
      show (0 : ℝ) < (z + (a : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
    · rintro ⟨z, hz, rfl⟩
      refine ⟨pt (z - (a : ℂ)), ⟨z - (a : ℂ), ?_, rfl⟩, ?_⟩
      · show (0 : ℝ) < (z - (a : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz
      · show pt (z - (a : ℂ) + (a : ℂ)) = pt z
        rw [sub_add_cancel]
  have htr_cl : MapsTo (translate (a : ℂ)) (closure half) (closure half) := mapsTo_translate_closure_half a
  have htr_bij : BijOn (translate (a : ℂ)) half half := by
    have := (N5_2L.translate_injective (a : ℂ)).injOn.bijOn_image (s := half)
    rwa [htr_im] at this
  obtain ⟨⟨⟨⟨hregU, hregV, hbij, hcont, hdiff⟩, hcl⟩, -, -⟩, hinj⟩ := hf
  refine ⟨⟨⟨⟨hregU, hregV, hbij.comp htr_bij,
    hcont.comp (N5_2.continuous_translate _).continuousOn htr_bij.mapsTo, fun z hz hne => ?_⟩,
    hcl.comp (N5_2.continuous_translate _).continuousOn htr_cl⟩, rfl, rfl⟩,
    hinj.comp (N5_2L.translate_injective _).injOn htr_cl⟩
  have hz' : pt (z + (a : ℂ)) ∈ half := htr_bij.mapsTo hz
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w + (a : ℂ)) z := differentiableAt_id.add_const _
  exact DifferentiableAt.comp (f := fun w : ℂ => w + (a : ℂ)) (g := localCoord f) z
    (hdiff (z + (a : ℂ)) hz' hne) h3

theorem linePiece_eq_ofRaw (x y : ℝ) :
    linePiece x y = Curve.ofRaw ⟨fun u => realPt (x + (u : ℝ) * (y - x)),
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
        (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩ :=
  N17_2Chart.ofFun_eq fun _ => rfl

theorem linePiece_trace (a b : ℝ) :
    (linePiece a b).trace = (fun t : ℝ => realPt (a + t * (b - a))) '' unitInterval := by
  let p : RawCurve := ⟨fun u => realPt (a + (u : ℝ) * (b - a)),
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩
  have heq : linePiece a b = Curve.ofRaw p := N17_2Chart.ofFun_eq fun _ => rfl
  rw [heq, N19_2.trace_ofRaw]
  ext w
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, u.2, hu⟩
  · rintro ⟨t, ht, hu⟩; exact ⟨⟨t, ht⟩, hu⟩

theorem between_start_finish {c : Curve} (hcs : c.Simple) (hc0 : c.start = pt 0)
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

/-! #### Elementary curve, translation, pocket, and pass-word helpers -/

theorem translate_comp_neg (a : ℂ) : translate a ∘ translate (-a) = id := by
  funext z; induction z using OnePoint.rec with
  | infty => rfl
  | coe w => show pt ((w + (-a)) + a) = pt w; congr 1; ring

theorem translate_comp_neg_apply (a : ℂ) (z : Sph) : translate a (translate (-a) z) = z :=
  congrFun (translate_comp_neg a) z

theorem linePiece_start (x y : ℝ) : (linePiece x y).start = realPt x := by
  rw [linePiece_eq_ofRaw, N4_3Rep.start_ofRaw]
  show realPt (x + ((0 : unitInterval) : ℝ) * (y - x)) = realPt x
  rw [Set.Icc.coe_zero, zero_mul, add_zero]

theorem linePiece_finish (x y : ℝ) : (linePiece x y).finish = realPt y := by
  rw [linePiece_eq_ofRaw, N4_3Rep.finish_ofRaw]
  show realPt (x + ((1 : unitInterval) : ℝ) * (y - x)) = realPt y
  rw [Set.Icc.coe_one, one_mul, add_sub_cancel]

theorem linePiece_simple {x y : ℝ} (hne : x ≠ y) : (linePiece x y).Simple := by
  rw [linePiece_eq_ofRaw]
  refine N4_5B.simple_ofRaw fun u₁ u₂ he => ?_
  have h1 : x + (u₁ : ℝ) * (y - x) = x + (u₂ : ℝ) * (y - x) := N61_1.realPt_injective he
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h1))

theorem linePiece_trace_sub_closure_half (x y : ℝ) : (linePiece x y).trace ⊆ closure half := by
  rw [linePiece_eq_ofRaw, N19_2.trace_ofRaw]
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
      subst h1; rw [ContinuousAt, show (if ((1 : unitInterval) : ℝ) < 1 then realPt (s.sign * ((1 : unitInterval) : ℝ) / (1 - ((1 : unitInterval) : ℝ))) else pole) = pole from
        if_neg (by rw [Set.Icc.coe_one]; exact lt_irrefl _)]
      show Tendsto _ (𝓝 (1 : unitInterval)) (𝓝 (OnePoint.infty : Sph))
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun S hS => ?_
      obtain ⟨R, hR⟩ := hS.2.isBounded.subset_closedBall (0 : ℂ)
      set M := max R 0 + 1
      have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
      set δ := 1 / (M + 1)
      have hδ : 0 < δ := by positivity
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds (show 1 - δ < ((1 : unitInterval) : ℝ) by simp [hδ])] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1]
        refine Or.inl ⟨((s.sign * (v : ℝ) / (1 - (v : ℝ)) : ℝ) : ℂ), fun hwS => ?_, rfl⟩
        have hnorm_le : ‖((s.sign * (v : ℝ) / (1 - (v : ℝ)) : ℝ) : ℂ)‖ ≤ R := by
          simpa only [mem_closedBall, dist_zero_right] using hR hwS
        have hden : 0 < 1 - (v : ℝ) := sub_pos.2 hv1
        have h1' : M * (1 - (v : ℝ)) < M * δ := mul_lt_mul_of_pos_left (by linarith [show 1 - δ < (v : ℝ) from hv]) hM0
        have h2' : M * δ = 1 - δ := by dsimp [δ]; field_simp [show M + 1 ≠ 0 by linarith]; ring
        have hgt : R < (v : ℝ) / (1 - (v : ℝ)) := by
          have : M < (v : ℝ) / (1 - (v : ℝ)) := by
            rw [lt_div_iff₀ hden]; linarith [show 1 - δ < (v : ℝ) from hv]
          dsimp [M] at this; linarith [le_max_left R 0]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, N14_1.abs_sign, one_mul,
          abs_of_nonneg v.2.1, abs_of_pos hden] at hnorm_le; linarith
      · rw [if_neg hv1]; exact Or.inr rfl
  have heq : alongRay s = Curve.ofRaw ⟨_, hraw⟩ := N17_2Chart.ofFun_eq fun _ => rfl
  rw [heq]
  refine N4_5B.simple_ofRaw fun u₁ u₂ he => ?_
  replace he : (if (u₁ : ℝ) < 1 then realPt (s.sign * (u₁ : ℝ) / (1 - (u₁ : ℝ))) else pole)
      = (if (u₂ : ℝ) < 1 then realPt (s.sign * (u₂ : ℝ) / (1 - (u₂ : ℝ))) else pole) := he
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

end IGBlueprint.Lib.N7_4
