import IGBlueprint.Lib.N15_5Accumulate
import IGBlueprint.Lib.N15_5CriticalExchange
import IGBlueprint.Lib.N15_4Complete
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N4_5D
import IGBlueprint.Lib.N15_3Tip

/-!
# Node 15.5: positive-probability hit transfer for `r < -k/2`

For `narrow K` (`k = dual K ∈ (2, 4)`) and `r ∈ Ioo (-2) (-k/2)`:
1. In the incident left pocket `D₀ = incident R (-1)` of a `FreeLeft` chord `R`, the preimage
   `hitSet R = {x > 0 | D₀.chart (realPt x) ∈ Side.right.physicalRay}` is closed in `(0, ∞)`
   (so its intersection with every compact `[a, b] ⊆ (0, ∞)` is compact).
2. Accumulation of positive real contacts of `L₀.map D₀.chart` transfers to accumulation in
   `hitSet R ∩ L₀.realTrace`.
3. On the canonical field of `Word.adjacent (-k - r) (k - 4)`, the same-angle flow line `γ_x`
   started at a rational `x` between two close visits `v < x < v'` in `hitSet R` merges inside
   the skipped pocket `incident L₀ x` (`n5_2`) and follows `L₀` through `v'` inside a small ball
   `closedBall x ρ`.
4. By local launch equivalence (`n4_1`, `N15_4.local_hit_transfer`) and `n15_4`
   (`N15_4.n15_4_of_launch41`), the positive hit probability transfers to `adjLaw k r (k - 4)`.
5. Integrating over `R` yields `0 < μ {a | (a.1.realTrace ∩ Side.right.ray).Nonempty}`,
   excluding `PlaneArms k r' (μ.map exchangeArms)` whenever `r < -k/2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N15_4
  InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The positive real contact preimage in `incident R (-1)` -/

def hitSet (R : Curve) : Set ℝ :=
  {x : ℝ | 0 < x ∧ (incident R (-1)).chart (realPt x) ∈ Side.right.physicalRay}

theorem isCompact_hitSet_inter_Icc {R : Curve} (hR : FreeLeft R) {a b : ℝ} (ha : 0 < a) :
    IsCompact (hitSet R ∩ Icc a b) := by
  let D₀ := incident R (-1)
  have hpc : ContinuousOn D₀.chart (closure half) := hR.spec.1.2.2.2.2.1.1.1.2
  have hcont : Continuous (fun x : ℝ => D₀.chart (realPt x)) :=
    hpc.comp_continuous N6_6.isEmbedding_realPt.continuous N9_8.realPt_mem_closure_half
  have hcl : IsClosed {x : ℝ | D₀.chart (realPt x) ∈ closure Side.right.physicalRay} :=
    isClosed_closure.preimage hcont
  have heq : hitSet R ∩ Icc a b =
      {x : ℝ | D₀.chart (realPt x) ∈ closure Side.right.physicalRay} ∩ Icc a b := by
    ext x
    simp only [hitSet, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨⟨_, hx⟩, hI⟩
      exact ⟨subset_closure hx, hI⟩
    · rintro ⟨hxcl, hI⟩
      have hx0 : 0 < x := lt_of_lt_of_le ha hI.1
      refine ⟨⟨hx0, ?_⟩, hI⟩
      have hopen : D₀.chart (realPt x) ∈ R.openTrace := by
        rw [← hR.bank_right]
        exact ⟨realPt x, ⟨x, by show 0 < Side.right.sign * x; simp [Side.sign, hx0], rfl⟩, rfl⟩
      rcases N14_1.closure_physicalRay .right hxcl with hpole | ⟨y, hy, he⟩
      · obtain ⟨t, ht, hRt⟩ := hopen
        have := hR.1 (Ioo_subset_Icc_self ht) unitInterval.one_mem
          (hRt.trans (hpole.trans hR.2.1.2.1.symm))
        exact absurd this ht.2.ne
      · have hy0 : 0 ≤ y := by simpa [Side.sign] using hy
        rcases hy0.eq_or_lt with rfl | hypos
        · obtain ⟨t, ht, hRt⟩ := hopen
          have h0 : realPt 0 = pt 0 := by simp [realPt]
          have := hR.1 (Ioo_subset_Icc_self ht) unitInterval.zero_mem
            (hRt.trans (he.symm.trans (h0.trans hR.2.1.1.symm)))
          exact absurd this ht.1.ne'
        · rw [← he]
          exact ⟨y, by show 0 < Side.right.sign * y; simp [Side.sign, hypos], rfl⟩
  rw [heq]
  exact isCompact_Icc.inter_left hcl

theorem accum_in_hitSet_of_map {R L₀ : Curve} (hR : FreeLeft R)
    (hL0h : halfChord L₀)
    (hacc : HasPosRealAccum (L₀.map (incident R (-1)).chart)) :
    ∃ v : ℝ, v ∈ hitSet R ∩ L₀.realTrace ∧
      ∀ ε : ℝ, 0 < ε → ∃ w ∈ hitSet R ∩ L₀.realTrace, w ≠ v ∧ |w - v| < ε := by
  let D₀ := incident R (-1)
  have hp := hR.spec.1
  have hpc : ContinuousOn D₀.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hpi : InjOn D₀.chart (closure half) := hp.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv_cont : ContinuousOn (InverseOn D₀.chart (closure half)) (D₀.chart '' closure half) :=
    N14_1.continuousOn_inverseOn hK hpc hpi
  have htrace_eq : (L₀.map D₀.chart).trace = D₀.chart '' L₀.trace := by
    rw [N17_2Chart.map_eq hK hL0h.2.2 hpc, N19_2.trace_ofRaw]
    ext z
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨L₀.rep u, N17_2Chart.rep_mem_trace L₀ u, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [N7_1C.trace_eq_range] at hw
      obtain ⟨u, rfl⟩ := hw
      exact ⟨u, rfl⟩
  have lift : ∀ y : ℝ, 0 < y → y ∈ (L₀.map D₀.chart).realTrace →
      ∃ x : ℝ, x ∈ hitSet R ∩ L₀.realTrace ∧ D₀.chart (realPt x) = realPt y := by
    intro y hy hmem
    have hmem' : realPt y ∈ D₀.chart '' L₀.trace := by rwa [← htrace_eq]
    obtain ⟨z, hzL, hDz⟩ := hmem'
    have hzcl : z ∈ closure half := hL0h.2.2 hzL
    have hz_not_half : z ∉ half := by
      intro hzH
      have hdom : D₀.chart z ∈ onSphere D₀.dom := by
        rw [← N9_8.image_half hp]; exact mem_image_of_mem _ hzH
      rw [hDz] at hdom
      exact N15_6P.realPt_not_half y (N6_6Region.dom_in hp hdom).1
    have hz_not_pole : z ≠ pole := by
      rintro rfl
      change D₀.exit = realPt y at hDz
      rw [hR.ends.2] at hDz
      exact OnePoint.coe_ne_infty _ hDz.symm
    obtain ⟨x, rfl⟩ := N4_5B.frontier_real ⟨hzcl, hz_not_half⟩ hz_not_pole
    have hx_ne0 : x ≠ 0 := by
      rintro rfl
      have h0 : realPt 0 = pt 0 := by simp [realPt]
      rw [h0] at hDz
      change D₀.entry = realPt y at hDz
      rw [hR.ends.1] at hDz
      exact hy.ne' (by exact_mod_cast (OnePoint.coe_injective hDz).symm)
    have hx_pos : 0 < x := by
      rcases lt_or_gt_of_ne hx_ne0 with hxneg | hxpos
      · exfalso
        have hbase : D₀.chart (realPt x) ∈ D₀.base := by
          refine ⟨realPt x, ⟨x, ?_, rfl⟩, rfl⟩
          rw [hR.side_eq]; show 0 < Side.left.sign * x; simp [Side.sign]; linarith
        rw [hDz, hR.incident_base.2] at hbase
        obtain ⟨u, hu, he⟩ := hbase
        have hu' : u < 0 := by simpa [Side.ray, Side.sign] using hu
        have : u = y := N4_5D.realPt_inj he
        linarith
      · exact hxpos
    refine ⟨x, ⟨⟨hx_pos, ?_⟩, hzL⟩, hDz⟩
    rw [hDz]
    exact ⟨y, by show 0 < Side.right.sign * y; simp [Side.sign, hy], rfl⟩
  obtain ⟨y0, hy0, hy0m, hacc'⟩ := hacc
  obtain ⟨v, hv, hDv⟩ := lift y0 hy0 hy0m
  refine ⟨v, hv, fun ε hε => ?_⟩
  let U : Set Sph := pt '' Metric.ball (v : ℂ) ε
  have hUo : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hvU : realPt v ∈ U := ⟨(v : ℂ), Metric.mem_ball_self hε, rfl⟩
  have hy0_img : realPt y0 ∈ D₀.chart '' closure half :=
    ⟨realPt v, N9_8.realPt_mem_closure_half v, hDv⟩
  have hinv_y0 : InverseOn D₀.chart (closure half) (realPt y0) = realPt v := by
    rw [← hDv]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half v)
  have hpre : InverseOn D₀.chart (closure half) ⁻¹' U ∈ 𝓝[D₀.chart '' closure half] realPt y0 := by
    have hcont := hinv_cont (realPt y0) hy0_img
    rw [ContinuousWithinAt, hinv_y0] at hcont
    exact hcont (hUo.mem_nhds hvU)
  rw [mem_nhdsWithin] at hpre
  obtain ⟨V, hVo, hy0V, hVsub⟩ := hpre
  have hV_real : realPt ⁻¹' V ∈ 𝓝 y0 :=
    N6_6.isEmbedding_realPt.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hy0V)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hV_real
  obtain ⟨y, hym, hyne, hyd⟩ := hacc' (min δ (y0 / 2)) (lt_min hδ (half_pos hy0))
  have hy_pos : 0 < y := by
    have h1 := (abs_lt.1 (hyd.trans_le (min_le_right _ _))).1
    linarith
  have hyV : realPt y ∈ V :=
    hδ_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact hyd.trans_le (min_le_left _ _))
  obtain ⟨w, hw, hDw⟩ := lift y hy_pos hym
  have hy_img : realPt y ∈ D₀.chart '' closure half :=
    ⟨realPt w, N9_8.realPt_mem_closure_half w, hDw⟩
  have hinv_y : InverseOn D₀.chart (closure half) (realPt y) = realPt w := by
    rw [← hDw]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half w)
  have hwU : realPt w ∈ U := by
    rw [← hinv_y]
    exact hVsub ⟨hyV, hy_img⟩
  obtain ⟨z, hzB, hzw⟩ := hwU
  have hzw' : z = (w : ℂ) := OnePoint.coe_injective hzw
  rw [hzw', Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hzB
  refine ⟨w, hw, ?_, hzB⟩
  intro hweq
  subst hweq
  exact hyne (N4_5D.realPt_inj (hDw.symm.trans hDv))

/-! ### Deterministic pocket confinement and hit through `v'` via `n5_2` -/

/-- The complement of a closed ball of radius `ρ ≥ 0` in `ℂ` is connected. -/
theorem isConnected_compl_closedBall_complex (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsConnected (Metric.closedBall x ρ)ᶜ := by
  let f : ℝ × ℝ → ℂ := fun p => x + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have himg : f '' (Ioi ρ ×ˢ (univ : Set ℝ)) = (Metric.closedBall x ρ)ᶜ := by
    ext z
    simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, mem_compl_iff,
      Metric.mem_closedBall, dist_eq_norm, not_le]
    constructor
    · rintro ⟨⟨r, θ⟩, hr, rfl⟩
      simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (lt_of_le_of_lt hρ hr)]
      exact hr
    · intro hz
      refine ⟨(‖z - x‖, (z - x).arg), hz, ?_⟩
      simp only [f, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← himg]
  exact (isConnected_Ioi.prod isConnected_univ).image f hf_cont.continuousOn

/-- An open subset of `H` whose frontier lies in `closedBall x ρ` lies in `closedBall x ρ`. -/
theorem subset_closedBall_of_frontier {U : Set ℂ} (hUo : IsOpen U) (hUH : U ⊆ IGBlueprint.H)
    {x : ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hfr : frontier U ⊆ Metric.closedBall (x : ℂ) ρ) :
    U ⊆ Metric.closedBall (x : ℂ) ρ := by
  have hconn := isConnected_compl_closedBall_complex (x : ℂ) hρ.le
  have hdis : Disjoint (Metric.closedBall (x : ℂ) ρ)ᶜ (frontier U) :=
    disjoint_left.2 fun z hz hzf => hz (hfr hzf)
  -- `x - (ρ + 1) * I ∉ U` (since `U ⊆ H`) and lies in `(closedBall x ρ)ᶜ`
  let p0 : ℂ := (x : ℂ) - ((ρ + 1 : ℝ) : ℂ) * Complex.I
  have hp0_out : p0 ∈ (Metric.closedBall (x : ℂ) ρ)ᶜ := by
    simp only [p0, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
      norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < ρ + 1), not_le]
    linarith
  have hp0_notU : p0 ∉ U := fun h => by
    have him : 0 < p0.im := hUH h
    simp [p0] at him
    linarith
  -- If `U` meets `(closedBall x ρ)ᶜ`, connectedness of `(closedBall x ρ)ᶜ` yields contradiction
  intro z hzU
  by_contra hzout
  have hcl : (Metric.closedBall (x : ℂ) ρ)ᶜ ⊆ U ∪ Uᶜ := fun _ _ => em _
  have hU_compl_open : IsOpen (interior Uᶜ) := isOpen_interior
  have hsub : (Metric.closedBall (x : ℂ) ρ)ᶜ ⊆ U ∪ interior Uᶜ := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact Or.inl hwU
    · right
      have hw_not_cl : w ∉ closure U := fun hclU =>
        disjoint_left.1 hdis hw ⟨hclU, fun hint => hwU (interior_subset hint)⟩
      rwa [interior_compl]
  have hne1 : ((Metric.closedBall (x : ℂ) ρ)ᶜ ∩ U).Nonempty := ⟨z, hzout, hzU⟩
  have hne2 : ((Metric.closedBall (x : ℂ) ρ)ᶜ ∩ interior Uᶜ).Nonempty := by
    refine ⟨p0, hp0_out, ?_⟩
    rcases hsub hp0_out with h | h
    · exact absurd h hp0_notU
    · exact h
  obtain ⟨w, -, hwU, hwI⟩ := hconn.isPreconnected _ _ hUo hU_compl_open hsub hne1 hne2
  exact interior_subset hwI hwU

/-- Equality of simple tails: if `c.Prefix d`, `c.finish = pole = d.finish`, and `d.Simple`,
then `c = d`. -/
theorem eq_of_prefix_of_finish_pole {c d : Curve} (hp : c.Prefix d) (hc : c.finish = pole)
    (hd : d.finish = pole) (hds : d.Simple) : c = d := by
  obtain ⟨t, ht, rfl⟩ := hp
  have ht1 : t = 1 := by
    have hfin : (d.part 0 t).finish = d.run t := N1_1J.part_finish d 0 t
    rw [hfin] at hc
    exact hds ht unitInterval.one_mem (hc.trans hd.symm)
  subst ht1
  exact N1_1.part_zero_one d

/-- A simple curve's `part s 1` is simple. -/
theorem simple_part_one {c : Curve} (hc : c.Simple) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (c.part s 1).Simple := by
  rw [N4_5B.part_eq]
  refine N4_5B.simple_ofRaw fun a b he => ?_
  have h1 : s + (1 - s) * (a : ℝ) ∈ unitInterval :=
    ⟨by nlinarith [hs.1, hs.2, a.2.1], by nlinarith [hs.1, hs.2, a.2.2]⟩
  have h2 : s + (1 - s) * (b : ℝ) ∈ unitInterval :=
    ⟨by nlinarith [hs.1, hs.2, b.2.1], by nlinarith [hs.1, hs.2, b.2.2]⟩
  have heq := hc h1 h2 he
  have hne : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
  exact Subtype.ext (mul_left_cancel₀ hne (by linarith))

/-- Transfer a point along equal simple tails `A.part s₀ 1 = B.part t₀ 1`. -/
theorem tail_hit_transfer {A B : Curve} (hAs : A.Simple) (hBs : B.Simple)
    {s₀ t₀ t_v : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hstv : s₀ ≤ t_v) (htv1 : t_v < 1)
    (heq : A.part s₀ 1 = B.part t₀ 1) :
    ∃ t₁ ∈ Icc t₀ 1, B.run t₁ = A.run t_v ∧
      B.run '' Icc t₀ t₁ ⊆ A.run '' Icc s₀ t_v := by
  -- Use raw curves `pA = partP A s₀ 1` and `pB = partP B t₀ 1`
  have hpA_eq : A.part s₀ 1 = Curve.ofRaw (N4_5B.partP A s₀ 1) := N4_5B.part_eq A s₀ 1
  have hpB_eq : B.part t₀ 1 = Curve.ofRaw (N4_5B.partP B t₀ 1) := N4_5B.part_eq B t₀ 1
  set pA := N4_5B.partP A s₀ 1
  set pB := N4_5B.partP B t₀ 1
  have hpA_inj : Function.Injective pA := N4_5B.partP_inj hAs hs₀.1.le hs₀.2 le_rfl
  have hpB_inj : Function.Injective pB := N4_5B.partP_inj hBs ht₀.1.le ht₀.2 le_rfl
  have hLA : 0 < Curve.clock pA 1 := N6_3.clock_pos_of_ne (u := 1) (hpA_inj.ne one_ne_zero)
  have hLB : 0 < Curve.clock pB 1 := N6_3.clock_pos_of_ne (u := 1) (hpB_inj.ne one_ne_zero)
  have hofEq : Curve.ofRaw pA = Curve.ofRaw pB := by rw [← hpA_eq, ← hpB_eq, heq]
  set uA : unitInterval := ⟨(t_v - s₀) / (1 - s₀),
    div_nonneg (sub_nonneg.2 hstv) (sub_pos.2 hs₀.2).le,
    (div_le_one (sub_pos.2 hs₀.2)).2 (by linarith)⟩
  have huA_val : s₀ + (1 - s₀) * (uA : ℝ) = t_v := by
    show s₀ + (1 - s₀) * ((t_v - s₀) / (1 - s₀)) = t_v
    rw [mul_div_cancel₀ _ (sub_pos.2 hs₀.2).ne']; ring
  set w := N4_3Rep.Phi pA uA
  obtain ⟨uB, huB⟩ := N4_3Rep.Phi_surj pB hLB w
  set t₁ : ℝ := t₀ + (1 - t₀) * (uB : ℝ)
  have ht₁_mem : t₁ ∈ Icc t₀ 1 :=
    ⟨by nlinarith [ht₀.2, uB.2.1], by nlinarith [ht₀.2, uB.2.2]⟩
  have hrun_eq : ∀ (a : unitInterval) (b : unitInterval),
      N4_3Rep.Phi pA a = N4_3Rep.Phi pB b → pA a = pB b := fun a b hab => by
    have h1 := N15_3P.run_ofRaw_eq hLA (N4_3Rep.Phi pA a).2 rfl
    have h2 := N15_3P.run_ofRaw_eq hLB (N4_3Rep.Phi pB b).2 rfl
    rw [← h1, ← h2, hofEq, hab]
  refine ⟨t₁, ht₁_mem, ?_, ?_⟩
  · change pB uB = A.run t_v
    rw [← hrun_eq uA uB huB.symm]
    change A.run (s₀ + (1 - s₀) * (uA : ℝ)) = A.run t_v
    rw [huA_val]
  · rintro _ ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
    set vB : unitInterval := ⟨(t - t₀) / (1 - t₀),
      div_nonneg (sub_nonneg.2 ht_lo) (sub_pos.2 ht₀.2).le,
      (div_le_one (sub_pos.2 ht₀.2)).2 (by linarith [ht₁_mem.2])⟩
    have hvB_val : t₀ + (1 - t₀) * (vB : ℝ) = t := by
      show t₀ + (1 - t₀) * ((t - t₀) / (1 - t₀)) = t
      rw [mul_div_cancel₀ _ (sub_pos.2 ht₀.2).ne']; ring
    have hvB_le : vB ≤ uB := by
      show (t - t₀) / (1 - t₀) ≤ (uB : ℝ)
      rw [div_le_iff₀ (sub_pos.2 ht₀.2)]
      linarith [ht_hi]
    obtain ⟨vA, hvA⟩ := N4_3Rep.Phi_surj pA hLA (N4_3Rep.Phi pB vB)
    have hvA_le : vA ≤ uA := by
      by_contra hlt
      have h1 : N4_3Rep.Phi pA uA ≤ N4_3Rep.Phi pA vA := N4_3Rep.Phi_mono pA (not_le.1 hlt).le
      have h2 : N4_3Rep.Phi pA vA ≤ N4_3Rep.Phi pA uA := by
        rw [hvA]; exact (N4_3Rep.Phi_mono pB hvB_le).trans huB.le
      have h3 := N4_3Rep.eq_of_Phi_eq pA hLA (le_antisymm h1 h2)
      exact (not_le.1 hlt).ne (hpA_inj h3)
    refine ⟨s₀ + (1 - s₀) * (vA : ℝ), ⟨by nlinarith [hs₀.2, vA.2.1], ?_⟩, ?_⟩
    · have hle : (vA : ℝ) ≤ (uA : ℝ) := hvA_le
      nlinarith [hs₀.2, huA_val]
    · have h4 := hrun_eq vA vB hvA
      change A.run (s₀ + (1 - s₀) * (vA : ℝ)) = B.run t
      rw [← hvB_val]
      exact h4

/-- Deterministic pocket-confinement and hit-transfer geometry: if `A` and `B` merge inside the
incident pocket of `A` at `x` (between two positive real visits `v < x < v'` of `A`), and the
intervening subarc of `A` stays inside `closedBall x ρ`, then `B` hits `realPt v'` while staying
inside `closedBall x ρ`. -/
theorem pocket_hit_of_n5_2 {A B : Curve} {x ρ v v' : ℝ}
    (hAs : A.Simple) (hAh : halfChord A)
    (hBs : B.Simple) (hB0 : B.start = realPt x) (hB1 : B.finish = pole)
    (hBtr : B.trace ⊆ closure half)
    (hx : 0 < x) (hρ : 0 < ρ) (hρx : ρ < x)
    (hvx : x - ρ < v) (hvx' : v < x) (hxv' : x < v') (hv'ρ : v' < x + ρ)
    (hvA : v ∈ A.realTrace) (hv'A : v' ∈ A.realTrace)
    (hxA : realPt x ∉ A.trace)
    (harc : (A.part (A.firstTime {realPt v}) (A.firstTime {realPt v'})).trace ⊆
      pt '' Metric.closedBall (x : ℂ) ρ)
    (hjoin1 : NoMeeting A B ∨ FirstJoin A B)
    (hjoin2 : JoinsInside A B (incident A x)) :
    ∃ t ∈ unitInterval, B.run t = realPt v' ∧ B.run '' Icc 0 t ⊆ pt '' Metric.closedBall (x : ℂ) ρ := by
  let p := incident A x
  have hp : N9_8.ispec A x p :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hAs hAh.1 hAh.2.1 hAh.2.2 hxA)
  have hpside : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by show 0 < Side.right.sign * x; simp [Side.sign, hx])
  have hrec := N6_6Rec.rec_of_simple hAs hAh.1 hAh.2.1 hAh.2.2
  -- First visit times of `v` and `v'`
  set tv := A.firstTime {realPt v}
  set tv' := A.firstTime {realPt v'}
  have htv_mem : tv ∈ unitInterval := ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
  have htv'_mem : tv' ∈ unitInterval := ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
  have htv_run : A.run tv = realPt v := by
    obtain ⟨u, hu, huA⟩ := hvA
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton A ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
    have he : u0 = ⟨tv, htv_mem⟩ := Subtype.ext hu0
    rw [N61_1.run_of_mem htv_mem, ← he]
    exact hu0e
  have htv'_run : A.run tv' = realPt v' := by
    obtain ⟨u, hu, huA⟩ := hv'A
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton A ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
    have he : u0 = ⟨tv', htv'_mem⟩ := Subtype.ext hu0
    rw [N61_1.run_of_mem htv'_mem, ← he]
    exact hu0e
  have hv_pos : 0 < v := by linarith
  have hv'_pos : 0 < v' := by linarith
  have htv_lt : tv < tv' :=
    N4_5D.times_lt hAs hAh.1 hAh.2.1 hrec htv_mem htv'_mem htv_run htv'_run
      (by rw [abs_of_pos hv_pos, abs_of_pos hv'_pos]; linarith) (mul_nonneg hv_pos.le hv'_pos.le)
  have htv'_lt1 : tv' < 1 := N4_5D.lt_one_of hAh.2.1 htv'_mem htv'_run
  -- `p.base ⊆ realPt '' Ioo v v'`
  have hbase_sub : p.base ⊆ realPt '' Ioo v v' := by
    have hpc := hp.1.2.2.2.2.1.1.1.2
    have hbase_conn : IsPreconnected p.base := by
      have hray : IsPreconnected (p.side.physicalRay) :=
        (N4_5ZE.convex_ray p.side).isPreconnected.image realPt N6_6.isEmbedding_realPt.continuous.continuousOn
      exact hray.image p.chart (hpc.mono fun _ ⟨y, _, hy⟩ => hy ▸ N9_8.realPt_mem_closure_half y)
    have hpre_conn : IsPreconnected (realPt ⁻¹' p.base) := by
      have h1 : p.base ⊆ range realPt := by
        intro z hz; obtain ⟨y, _, hy⟩ := hp.1.2.2.2.2.2.1 hz; exact ⟨y, hy⟩
      exact (N6_6.isEmbedding_realPt.isPreconnected_image).mp (by
        rw [Set.image_preimage_eq_of_subset h1]; exact hbase_conn)
    have hx_mem : x ∈ realPt ⁻¹' p.base := hp.2.1
    have hno_v : v ∉ realPt ⁻¹' p.base := fun h => disjoint_left.1 hp.1.2.2.2.2.2.2.1 h hvA
    have hno_v' : v' ∉ realPt ⁻¹' p.base := fun h => disjoint_left.1 hp.1.2.2.2.2.2.2.1 h hv'A
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hp.1.2.2.2.2.2.1 hz
    refine ⟨y, ?_, rfl⟩
    have hy_mem : y ∈ realPt ⁻¹' p.base := hz
    have hseg : Icc (min x y) (max x y) ⊆ realPt ⁻¹' p.base :=
      hpre_conn.Icc_subset (by rcases le_total x y with h | h <;> simp [h, hx_mem, hy_mem])
        (by rcases le_total x y with h | h <;> simp [h, hx_mem, hy_mem])
    constructor
    · by_contra hle
      exact hno_v (hseg ⟨min_le_of_right_le (not_lt.1 hle), le_max_of_le_left hvx'.le⟩)
    · by_contra hle
      exact hno_v' (hseg ⟨min_le_of_left_le hxv'.le, le_max_of_le_right (not_lt.1 hle)⟩)
  -- `p.entry` and `p.exit` lie in `realPt '' Icc v v'`, so `tv ≤ p.first < p.last ≤ tv'`
  have hcl_base : closure p.base ⊆ realPt '' Icc v v' :=
    closure_minimal (hbase_sub.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
  have hentry_cl : p.entry ∈ closure p.base := by
    have hpc := hp.1.2.2.2.2.1.1.1.2
    have h0cl : pt 0 ∈ closure p.side.physicalRay := by
      have : pt 0 = realPt 0 := by simp [realPt]
      rw [this]; exact N14_1.zero_mem_closure_ray p.side
    have hsub : p.side.physicalRay ⊆ closure half := fun _ ⟨u, _, hu⟩ => hu ▸ N9_8.realPt_mem_closure_half u
    have h1 : p.chart (pt 0) ∈ closure (p.chart '' p.side.physicalRay) := by
      have hcont := hpc (pt 0) N6_6.pt_zero_mem_closure_half
      haveI : (𝓝[p.side.physicalRay] pt 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0cl
      exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
        (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
    exact h1
  have hexit_cl : p.exit ∈ closure p.base := by
    have hpc := hp.1.2.2.2.2.1.1.1.2
    have h1cl : pole ∈ closure p.side.physicalRay := N14_1.pole_mem_closure_ray p.side
    have hsub : p.side.physicalRay ⊆ closure half := fun _ ⟨u, _, hu⟩ => hu ▸ N9_8.realPt_mem_closure_half u
    have h1 : p.chart pole ∈ closure (p.chart '' p.side.physicalRay) := by
      have hcont := hpc pole N17_2Chart.pole_mem
      haveI : (𝓝[p.side.physicalRay] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1cl
      exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
        (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
    exact h1
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := hcl_base hentry_cl
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := hcl_base hexit_cl
  have hpfirst_run : A.run p.first = realPt y₁ :=
    hp.1.2.2.2.2.1.1.2.1.symm.trans hy₁_eq.symm
  have hplast_run : A.run p.last = realPt y₂ :=
    hp.1.2.2.2.2.1.1.2.2.symm.trans hy₂_eq.symm
  have hpf_mem : p.first ∈ unitInterval := ⟨hp.1.1, hp.1.2.1.le.trans hp.1.2.2.1⟩
  have hpl_mem : p.last ∈ unitInterval := ⟨hp.1.1.trans hp.1.2.1.le, hp.1.2.2.1⟩
  have htv_le_pf : tv ≤ p.first := by
    rcases hy₁.1.eq_or_lt with rfl | hlt
    · exact (hAs htv_mem hpf_mem (htv_run.trans hpfirst_run.symm)).le
    · exact (N4_5D.times_lt hAs hAh.1 hAh.2.1 hrec htv_mem hpf_mem htv_run hpfirst_run
        (by rw [abs_of_pos hv_pos, abs_of_pos (hv_pos.trans hlt)]; exact hlt)
        (mul_nonneg hv_pos.le (hv_pos.trans hlt).le)).le
  have hpl_le_tv' : p.last ≤ tv' := by
    rcases hy₂.2.eq_or_lt with rfl | hlt
    · exact (hAs hpl_mem htv'_mem (hplast_run.trans htv'_run.symm)).le
    · exact (N4_5D.times_lt hAs hAh.1 hAh.2.1 hrec hpl_mem htv'_mem hplast_run htv'_run
        (by rw [abs_of_pos (hv_pos.trans_le hy₂.1), abs_of_pos hv'_pos]; exact hlt)
        (mul_nonneg (hv_pos.trans_le hy₂.1).le hv'_pos.le)).le
  -- Show `closure (onSphere p.dom) ⊆ pt '' Metric.closedBall (x : ℂ) ρ`
  have hdom_sub : closure (onSphere p.dom) ⊆ pt '' Metric.closedBall (x : ℂ) ρ := by
    have hfr : frontier (points p.dom) ⊆ Metric.closedBall (x : ℂ) ρ := by
      intro z ⟨hzcl, hznint⟩
      have hz_not_dom : z ∉ points p.dom := fun h =>
        hznint (mem_interior_iff_mem_nhds.2 (p.dom.isOpen.mem_nhds h))
      have hpt_cl : pt z ∈ closure (onSphere p.dom) :=
        image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩
      rcases N6_6Region.closed_cases hp.1 hpt_cl with hdom | hbase | ⟨u, hu, huA⟩
      · obtain ⟨w, hw, he⟩ := hdom
        exact (hz_not_dom (OnePoint.coe_injective he ▸ hw)).elim
      · obtain ⟨y, hy, he⟩ := hbase_sub hbase
        have hzy : z = (y : ℂ) := OnePoint.coe_injective he.symm
        rw [hzy, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · have hu' : u ∈ Icc tv tv' := ⟨htv_le_pf.trans hu.1, hu.2.trans hpl_le_tv'⟩
        have hmem : pt z ∈ (A.part tv tv').trace := by
          rw [N15_1.trace_part A htv_mem.1 htv_lt.le htv'_mem.2]
          exact ⟨u, hu', huA⟩
        obtain ⟨w, hwB, he⟩ := harc hmem
        exact OnePoint.coe_injective he ▸ hwB
    have hUsub : points p.dom ⊆ Metric.closedBall (x : ℂ) ρ :=
      subset_closedBall_of_frontier p.dom.isOpen (fun z hz => (N9_8.dom_subset hp.1 hz).1) hρ hfr
    have hclB : IsClosed (pt '' Metric.closedBall (x : ℂ) ρ) :=
      (isCompact_closedBall (x : ℂ) ρ |>.image OnePoint.continuous_coe).isClosed
    exact closure_minimal (image_mono hUsub) hclB
  -- Use `JoinsInside A B p` and `NoMeeting A B ∨ FirstJoin A B` to extract `FirstJoin`
  obtain ⟨s, t, hps, hsp, htI, hAsH, hcomp⟩ := hjoin2
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.1.trans_lt hps, hsp.trans_le hp.1.2.2.1⟩
  have htail_eq : A.part s 1 = B.part t 1 := by
    have hAfin : (A.part s 1).finish = pole := by
      rw [N1_1J.part_finish A s 1]; exact hAh.2.1
    have hBfin : (B.part t 1).finish = pole := by
      rw [N1_1J.part_finish B t 1]; exact hB1
    rcases hcomp with h1 | h2
    · exact eq_of_prefix_of_finish_pole h1 hAfin hBfin (simple_part_one hBs htI)
    · exact (eq_of_prefix_of_finish_pole h2 hBfin hAfin (simple_part_one hAs hsI)).symm
  have hmeet_pt : A.run s = B.run t := by
    have h1 : (A.part s 1).start = A.run s := N1_1J.part_start A s 1
    have h2 : (B.part t 1).start = B.run t := N1_1J.part_start B t 1
    rw [← h1, ← h2, htail_eq]
  have hFJ : FirstJoin A B := hjoin1.resolve_left fun hno => by
    obtain ⟨z, _, hz⟩ := hAsH
    have hzA : z ∈ A.finiteTrace := by
      change pt z ∈ A.trace
      rw [hz]; exact N9_8.run_mem_trace A s
    have hzB : z ∈ B.finiteTrace := by
      change pt z ∈ B.trace
      rw [hz, hmeet_pt]; exact N9_8.run_mem_trace B t
    exact disjoint_left.1 hno hzA hzB
  obtain ⟨s₀, t₀, hs₀, ht₀, _, hdis, htail0⟩ := hFJ
  -- `s₀ ≤ s < p.last ≤ tv'`
  have hs₀_le_s : s₀ ≤ s := by
    by_contra hgt
    have hlt : s < s₀ := not_le.1 hgt
    by_cases htlt : t < t₀
    · exact disjoint_left.1 hdis ⟨s, ⟨hsI.1.le, hlt⟩, rfl⟩ ⟨t, ⟨htI.1.le, htlt⟩, hmeet_pt.symm⟩
    · have htge : t₀ ≤ t := not_lt.1 htlt
      have hmem : B.run t ∈ (B.part t₀ 1).trace := by
        rw [N15_1.trace_part B ht₀.1.le ht₀.2.le le_rfl]
        exact ⟨t, ⟨htge, htI.2.le⟩, rfl⟩
      rw [← htail0, N15_1.trace_part A hs₀.1.le hs₀.2.le le_rfl] at hmem
      obtain ⟨s', hs', hs'e⟩ := hmem
      have heq := hAs (Ioo_subset_Icc_self hsI) ⟨hs₀.1.le.trans hs'.1, hs'.2⟩ (hmeet_pt.trans hs'e.symm)
      linarith [hs'.1]
  have hs₀_lt_tv' : s₀ < tv' := lt_of_le_of_lt hs₀_le_s (hsp.trans_le hpl_le_tv')
  -- `B.run '' Ico 0 t₀` is disjoint from `A.trace`
  have hB_off_A : Disjoint (B.run '' Ico 0 t₀) A.trace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v0, hv0, hv0e⟩
    by_cases hvlt : v0 < s₀
    · exact disjoint_left.1 hdis ⟨v0, ⟨hv0.1, hvlt⟩, hv0e⟩ ⟨u, hu, rfl⟩
    · have hvge : s₀ ≤ v0 := not_lt.1 hvlt
      have hmem : A.run v0 ∈ (A.part s₀ 1).trace := by
        rw [N15_1.trace_part A hs₀.1.le hs₀.2.le le_rfl]
        exact ⟨v0, ⟨hvge, hv0.2⟩, rfl⟩
      rw [htail0, N15_1.trace_part B ht₀.1.le ht₀.2.le le_rfl] at hmem
      obtain ⟨u', hu', hu'e⟩ := hmem
      have heq := hBs ⟨hu.1, hu.2.le.trans ht₀.2.le⟩ ⟨ht₀.1.le.trans hu'.1, hu'.2⟩
        (hv0e.symm.trans hu'e.symm)
      linarith [hu.2, hu'.1]
  -- `B.run '' Ico 0 t₀ ⊆ onSphere p.dom ∪ p.base ⊆ closure (onSphere p.dom)`
  have hB_in_dom : B.run '' Icc 0 t₀ ⊆ closure (onSphere p.dom) := by
    let W : Set Sph := onSphere p.dom ∪ p.base
    have hW_sub : W ⊆ closure (onSphere p.dom) :=
      union_subset subset_closure (N6_6Region.base_closure hp.1)
    have hW_open : ∀ z ∈ W, ∃ U : Set Sph, IsOpen U ∧ z ∈ U ∧ U ∩ (closure half \ A.trace) ⊆ W := by
      intro z hz
      rcases hz with hdom | hbase
      · exact ⟨onSphere p.dom, (N6_6Region.dom_region hp.1).1, hdom, fun w hw => Or.inl hw.1⟩
      · obtain ⟨y, _, rfl⟩ := hp.1.2.2.2.2.2.1 hbase
        obtain ⟨U₁, hU₁o, hyU₁, hU₁sub⟩ := N6_6Region.half_near (N6_6Region.dom_region hp.1).1
          (N6_6Region.dom_closed hp.1) (fun h => disjoint_left.1 hp.1.2.2.2.2.2.2.1 hbase h)
          (N6_6Region.base_closure hp.1 hbase) ((N6_6Region.dom_in hp.1).trans sdiff_subset)
        obtain ⟨δ, hδ, hδbase⟩ := Metric.mem_nhds_iff.1 (N6_6.base_nhds hp.1 hbase)
        let U₂ : Set Sph := pt '' Metric.ball (y : ℂ) δ
        have hU₂o : IsOpen U₂ := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
        refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hyU₁, ⟨(y : ℂ), Metric.mem_ball_self hδ, rfl⟩⟩, ?_⟩
        rintro w ⟨⟨hwU₁, hwU₂⟩, hwcl, _⟩
        by_cases hwH : w ∈ half
        · exact Or.inl (hU₁sub ⟨hwU₁, hwH⟩)
        · right
          obtain ⟨c, hcB, rfl⟩ := hwU₂
          have hne : pt c ≠ pole := OnePoint.coe_ne_infty c
          obtain ⟨r, hr⟩ := N4_5B.frontier_real ⟨hwcl, hwH⟩ hne
          have hcr : c = (r : ℂ) := OnePoint.coe_injective hr
          rw [hcr] at hcB ⊢
          have hdist : dist r y < δ := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs] at hcB
            simpa [Real.dist_eq] using hcB
          exact hδbase hdist
    -- Build an open set `O` with `O ∩ (closure half \ A.trace) = W`
    let O : Set Sph := ⋃ z : W, (hW_open z.1 z.2).choose
    have hOo : IsOpen O := isOpen_iUnion fun z => (hW_open z.1 z.2).choose_spec.1
    have hW_eq_O : W ⊆ O ∧ O ∩ (closure half \ A.trace) ⊆ W := by
      refine ⟨fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, (hW_open z hz).choose_spec.2.1⟩, ?_⟩
      rintro w ⟨hwO, hwX⟩
      obtain ⟨z, hwz⟩ := mem_iUnion.1 hwO
      exact (hW_open z.1 z.2).choose_spec.2.2 ⟨hwz, hwX⟩
    have hW_cl : closure W ∩ (closure half \ A.trace) ⊆ W := by
      rintro w ⟨hwcl, _, hwA⟩
      have hwcl' : w ∈ closure (onSphere p.dom) := closure_minimal hW_sub isClosed_closure hwcl
      rcases N6_6Region.closed_cases hp.1 hwcl' with h | h | ⟨u, -, rfl⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hwA (N9_8.run_mem_trace A u)).elim
    have hIco_conn : IsPreconnected (B.run '' Ico 0 t₀) :=
      (isConnected_Ico ht₀.1).isPreconnected.image B.run (N17_2Window.continuous_run B).continuousOn
    have hB0_mem : B.run 0 ∈ B.run '' Ico 0 t₀ ∩ O :=
      ⟨⟨0, ⟨le_rfl, ht₀.1⟩, rfl⟩, hW_eq_O.1 (Or.inr (by rw [show B.run 0 = B.start from rfl, hB0]; exact hp.2.1))⟩
    have hIco_sub_W : B.run '' Ico 0 t₀ ⊆ W := by
      have h1 : B.run '' Ico 0 t₀ ⊆ O := by
        intro z hz
        by_contra hzO
        have hcover : B.run '' Ico 0 t₀ ⊆ O ∪ (closure W)ᶜ := by
          rintro w ⟨u, hu, rfl⟩
          by_cases hcl : B.run u ∈ closure W
          · exact Or.inl (hW_eq_O.1 (hW_cl ⟨hcl, hBtr (N9_8.run_mem_trace B u),
              fun hA => disjoint_left.1 hB_off_A ⟨u, hu, rfl⟩ hA⟩))
          · exact Or.inr hcl
        have hzC : z ∈ (closure W)ᶜ := (hcover hz).resolve_left hzO
        obtain ⟨w, hwI, hwO, hwC⟩ :=
          hIco_conn O (closure W)ᶜ hOo isClosed_closure.isOpen_compl hcover ⟨B.run 0, hB0_mem⟩ ⟨z, hz, hzC⟩
        obtain ⟨u, hu, rfl⟩ := hwI
        exact hwC (subset_closure (hW_eq_O.2 ⟨hwO, hBtr (N9_8.run_mem_trace B u),
          fun hA => disjoint_left.1 hB_off_A ⟨u, hu, rfl⟩ hA⟩))
      rintro z ⟨u, hu, rfl⟩
      exact hW_eq_O.2 ⟨h1 ⟨u, hu, rfl⟩, hBtr (N9_8.run_mem_trace B u),
        fun hA => disjoint_left.1 hB_off_A ⟨u, hu, rfl⟩ hA⟩
    have hIco_sub_cl : B.run '' Ico 0 t₀ ⊆ closure (onSphere p.dom) := hIco_sub_W.trans hW_sub
    have hcl_Ico : Icc 0 t₀ ⊆ closure (Ico 0 t₀) := by
      rw [closure_Ico ht₀.1.ne]
    exact (image_mono hcl_Ico).trans ((image_closure_subset_closure_image
      (N17_2Window.continuous_run B)).trans (closure_minimal hIco_sub_cl isClosed_closure))
  -- From `A.run s₀ = B.run t₀ ∈ closure (onSphere p.dom)` and `run_mem`, we get `p.first ≤ s₀`
  have hBt0_eq : B.run t₀ = A.run s₀ := by
    have h1 : (A.part s₀ 1).start = A.run s₀ := N1_1J.part_start A s₀ 1
    have h2 : (B.part t₀ 1).start = B.run t₀ := N1_1J.part_start B t₀ 1
    rw [← h1, ← h2, htail0]
  have hpf_le_s₀ : p.first ≤ s₀ := by
    have hmem : A.run s₀ ∈ closure (onSphere p.dom) := by
      rw [← hBt0_eq]; exact hB_in_dom ⟨t₀, ⟨ht₀.1.le, le_rfl⟩, rfl⟩
    exact ((N6_6Region.run_mem hp.1 hAs (Ioo_subset_Icc_self hs₀)).1 hmem).1
  -- Transfer `tv'` along `A.part s₀ 1 = B.part t₀ 1`
  obtain ⟨t₁, ht₁_mem, ht₁_run, ht₁_sub⟩ :=
    tail_hit_transfer hAs hBs hs₀ ht₀ hs₀_lt_tv'.le htv'_lt1 htail0
  refine ⟨t₁, ⟨ht₀.1.le.trans ht₁_mem.1, ht₁_mem.2⟩, ht₁_run.trans htv'_run, ?_⟩
  rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
  by_cases hut0 : u ≤ t₀
  · exact hdom_sub (hB_in_dom ⟨u, ⟨hu0, hut0⟩, rfl⟩)
  · have hmem : B.run u ∈ A.run '' Icc s₀ tv' := ht₁_sub ⟨u, ⟨(not_le.1 hut0).le, hu1⟩, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hmem
    have hw' : w ∈ Icc tv tv' := ⟨htv_le_pf.trans (hpf_le_s₀.trans hw.1), hw.2⟩
    rw [← hwe]
    refine harc ?_
    rw [N15_1.trace_part A htv_mem.1 htv_lt.le htv'_mem.2]
    exact ⟨w, hw', rfl⟩

/-! ### Local launch comparison in reverse (from `D.word k x 0` to `adjLaw k (-2 - m) m`) -/

theorem positive_adjacent_test_of_local {k x b ρ S : ℝ} (hk : flowing k)
    {D : Steps} (hD : D.valid) (hb : b ∈ Ioo 0 (2 * lam k)) (hρ : 0 < ρ) (hS : ρ < S)
    (hh : ∀ y ∈ Ioo (x - S) (x + S), D.value y = b - lam k) {E : Set ℝ} (he : IsCompact E)
    (hpos : 0 < chordal k (D.word k x 0)
      {c | ∃ t ∈ unitInterval, c.run t ∈ (translate (x : ℂ)) ⁻¹' (realPt '' E) ∧
        c.run '' Icc 0 t ⊆ (translate (x : ℂ)) ⁻¹' (pt '' Metric.closedBall (x : ℂ) ρ)}) :
    0 < inChart (translate (x : ℂ)) (adjLaw k (-b / lam k) (b / lam k - 2))
      {c | ∃ t ∈ unitInterval, c.run t ∈ realPt '' E ∧ c.run '' Icc 0 t ⊆ pt '' Metric.closedBall (x : ℂ) ρ} := by
  let r1 := ρ + (S - ρ) / 3
  let r2 := ρ + 2 * (S - ρ) / 3
  have hr1 : ρ < r1 := by dsimp [r1]; linarith
  have hr2 : r1 < r2 := by dsimp [r1, r2]; linarith
  have hrS : r2 < S := by dsimp [r2]; linarith
  let N : Nest := ⟨N6_3Nest.semiCap r1, N6_3Nest.semiCap r2, N6_3Nest.semiCap S⟩
  have hN : N.valid := cap_nest_valid (hρ.trans hr1) hr2 hrS
  have hLam : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hv : (Word.adjacent (-b / lam k) (b / lam k - 2)).ready :=
    N37_3.adjacent_ready (by rw [lt_div_iff₀ hLam]; linarith [hb.2]) (by linarith [div_pos hb.1 hLam])
  have hw : (D.word k x 0).ready := local_seed_ready hk.1 hD hb ⟨by linarith, by linarith⟩ hh
  have hm := local_matches (x := x) (b := b) (a := x - S) (d := x + S) hk.1 hD hh (N := N)
    (fun t ht => by change t ∈ Ioo (-S) S at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hE := N4_1.experiment_equiv_actual_record hk.1 hN
    (N4_6.idLaunch_valid hN hw) (N4_6.idLaunch_valid hN hv) hm
  have hEsym : Equivalent ((N4_6.idLaunch (Word.adjacent (-b / lam k) (b / lam k - 2))).experiment N k)
      ((N4_6.idLaunch (D.word k x 0)).experiment N k) := ⟨hE.2, hE.1⟩
  have hK : IsClosed ((translate (x : ℂ)) ⁻¹' (realPt '' E)) :=
    (he.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.preimage
      (continuous_translate _)
  have hT : IsClosed ((translate (x : ℂ)) ⁻¹' (pt '' Metric.closedBall (x : ℂ) ρ)) :=
    (isCompact_closedBall _ _ |>.image OnePoint.continuous_coe).isClosed.preimage
      (continuous_translate _)
  have hdis : Disjoint ((translate (x : ℂ)) ⁻¹' (pt '' Metric.closedBall (x : ℂ) ρ)) N.inner.edge.trace := by
    apply disjoint_left.2
    intro z hz hez
    obtain ⟨t, _, rfl⟩ := N6_3Nest.mem_arc_trace hez
    obtain ⟨v, hvB, hve⟩ := hz
    change pt v = pt (N6_3Nest.arcF r1 t + (x : ℂ)) at hve
    have he := OnePoint.coe_injective hve
    rw [Metric.mem_closedBall, dist_eq_norm, he, add_sub_cancel_right,
      N6_3Nest.norm_arcF (hρ.trans hr1).le] at hvB
    exact not_le_of_gt hr1 hvB
  rw [translated_test_measure hk hb he]
  exact local_hit_transfer hk.1 hN hv hw hEsym hK hT hdis hpos

/-! ### Legality of `D.word k x 0` for `D = wordSteps k (Word.adjacent a m)` and `x > 0` -/

theorem wordSteps_adj_heights {k a m : ℝ} :
    ∀ y : ℝ, y ≠ 0 →
      (wordSteps k (Word.adjacent a m)).value y =
        if y < 0 then -(lam k * (1 + a)) else lam k * (1 + m) := by
  intro y hy
  change (Word.adjacent a m).heights k y = _
  rw [N6_3Nest.adj_heights]
  split_ifs <;> simp only [lam, sleLambda] <;> ring

theorem wordSteps_adj_x_legal {k a m x : ℝ} (hk : flowing k) (ha : -2 < a)
    (hm1 : -2 < m) (hm2 : m < 0) (hx : 0 < x) :
    ((wordSteps k (Word.adjacent a m)).word k x 0).legal := by
  let D := wordSteps k (Word.adjacent a m)
  have hD : D.valid := wordSteps_valid k (Word.adjacent a m)
  have hLam : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  refine ⟨word_ordered D k x 0, fun s t ht => ?_⟩
  cases s with
  | right =>
    rw [right_cum_height hk.1 hD x 0 ht]
    have hR : InteractingSLE.PiecewiseConstantBoundaryData.rightLim D.value (x + t) =
        lam k * (1 + m) :=
      Sec4.rightLim_eq_of_forall (by linarith : x + t < x + t + 1) fun y hy => by
        rw [wordSteps_adj_heights y (by linarith [hy.1]), if_neg (by linarith [hy.1])]
    simp only [zero_mul, add_zero, hR, Sec4.cumWeightRight]
    change -2 < lam k * (1 + m) / lam k - 1
    have : lam k * (1 + m) / lam k - 1 = m := by field_simp [hLam.ne']; ring
    linarith
  | left =>
    rw [left_cum_height hk.1 hD x 0 ht]
    by_cases htx : t < x
    · have hL : InteractingSLE.PiecewiseConstantBoundaryData.leftLim D.value (x - t) =
          lam k * (1 + m) :=
        Sec4.leftLim_eq_of_forall (by linarith : (0 : ℝ) < x - t) fun y hy => by
          rw [wordSteps_adj_heights y hy.1.ne', if_neg (not_lt.2 hy.1.le)]
      simp only [zero_mul, add_zero, hL, Sec4.cumWeightLeft]
      change -2 < -(lam k * (1 + m)) / lam k - 1
      have : -(lam k * (1 + m)) / lam k - 1 = -2 - m := by field_simp [hLam.ne']; ring
      linarith
    · have hL : InteractingSLE.PiecewiseConstantBoundaryData.leftLim D.value (x - t) =
          -(lam k * (1 + a)) :=
        Sec4.leftLim_eq_of_forall (by linarith : x - t - 1 < x - t) fun y hy => by
          rw [wordSteps_adj_heights y (by linarith [hy.2]), if_pos (by linarith [hy.2])]
      simp only [zero_mul, add_zero, hL, Sec4.cumWeightLeft]
      change -2 < -(-(lam k * (1 + a))) / lam k - 1
      have : -(-(lam k * (1 + a))) / lam k - 1 = a := by field_simp [hLam.ne']; ring
      linarith

/-! ### Fixed-`R` hit positivity for `adjLaw k r (k - 4)` -/

theorem positive_hit_fixed_R {K r : ℝ} (hK : narrow K) (hr1 : -2 < r) (hr2 : r < -dual K / 2)
    {R : Curve} (hR : FreeLeft R)
    (hacc : ∀ᵐ L₀ ∂adjLaw (dual K) (-dual K - r) (dual K - 4),
      HasPosRealAccum (L₀.map (incident R (-1)).chart)) :
    0 < adjLaw (dual K) r (dual K - 4) {c : Curve | ∃ u ∈ hitSet R, u ∈ c.realTrace} := by
  set k := dual K
  set m := k - 4
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hm1 : -2 < m := neg_two_lt_m hK
  have hm2 : m < 0 := m_lt_zero hK
  have ha : -2 < -k - r := neg_two_lt_neg_k_sub hK hr2.le
  let w0 : Word := Word.adjacent (-k - r) m
  have hw0 : w0.legal := legal_adjacent ha hm1
  let D : Steps := wordSteps k w0
  have hD : D.valid := wordSteps_valid k w0
  let P : Measure HField := w0.field k
  haveI hP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w0.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 hw0.1
    rw [← N4_1.paired_snd' hk.1 hw0.1]
    infer_instance
  have hG : IsGFFWithBoundaryData P id D.value D.changes :=
    gff_wordSteps hk.1 hw0.1 measurable_id Measure.map_id
  obtain ⟨hord0, hcum0, hlaw0⟩ := wordSteps_normalized hk.1 hw0.1
  have hleg0 : (D.word k 0 0).legal := ⟨hord0, fun s t ht => by rw [hcum0]; exact hw0.2 s t ht⟩
  obtain ⟨A, hA_bl, -, hA_law0⟩ := N7_1L.boundaryLine_of hk.1 hD hleg0 hG
  have hA_law : P.map A = adjLaw k (-k - r) m := hA_law0.trans hlaw0
  -- Simultaneously construct `B q` for every positive rational `q`
  let Qpos := {q : ℚ // (0 : ℚ) < q}
  have hexB : ∀ q : Qpos, ∃ B : HField → Curve, BoundaryLine k D (q.1 : ℝ) 0 P id B := fun q => by
    obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hD (x := (q.1 : ℝ)) (θ := 0) hG
    exact ⟨fun H => completedTrace (η H) (ζ H),
      aemeasurable_boundary_completion hk.1 hF, η, ζ, hF, Eventually.of_forall fun _ => rfl⟩
  choose B hB_bl using hexB
  have hB_law : ∀ q : Qpos, P.map (fun H => (B q H).map (translate (-(q.1 : ℝ) : ℂ))) =
      chordal k (D.word k (q.1 : ℝ) 0) := fun q => by
    have hlegq : (D.word k (q.1 : ℝ) 0).legal :=
      wordSteps_adj_x_legal hk ha hm1 hm2 (by exact_mod_cast q.2)
    obtain ⟨H', -, hpath⟩ := pathOf_boundary' hk.1 hlegq (hB_bl q)
    unfold PathOf at hpath
    rw [← N4_5ZT.paired_fst hk.1 hlegq.1, ← hpath.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
    rfl
  -- Almost sure properties of `A` and all `B q` simultaneously
  have hA_good : ∀ᵐ H ∂P, (A H).Simple ∧ halfChord (A H) := by
    have h := good_adjacent hko ha hm1
    rw [← hA_law] at h
    exact ae_of_ae_map hA_bl.1 h
  have hA_acc : ∀ᵐ H ∂P, HasPosRealAccum ((A H).map (incident R (-1)).chart) := by
    rw [← hA_law] at hacc
    exact ae_of_ae_map hA_bl.1 hacc
  have hA_polar : ∀ᵐ H ∂P, ∀ q : Qpos, realPt (q.1 : ℝ) ∉ (A H).trace := by
    refine ae_all_iff.2 fun q => ?_
    have h : ∀ᵐ c ∂adjLaw k (-k - r) m, realPt (q.1 : ℝ) ∉ c.trace :=
      N5_3.ae_ordinary_word_polar hko hw0 (side := .right)
        (by show 0 < Side.right.sign * (q.1 : ℝ); simp [Side.sign]; exact_mod_cast q.2)
    rw [← hA_law] at h
    exact ae_of_ae_map hA_bl.1 h
  have h41 : ∀ q, flowing q → N4_6.Launch41 q := fun q hq N A1 B1 hN hA1 hB1 hAB => by
    have hE := N4_1.experiment_equiv_actual_record hq.1 hN hA1 hB1 hAB
    exact ⟨hE, N4_1.agreement_common hq.1 hN hA1 hB1 hE⟩
  have hB_good : ∀ᵐ H ∂P, ∀ q : Qpos,
      let C := (B q H).map (translate (-(q.1 : ℝ) : ℂ))
      C.Simple ∧ halfChord C := by
    refine ae_all_iff.2 fun q => ?_
    have hlegq := wordSteps_adj_x_legal hk ha hm1 hm2 (show (0 : ℝ) < (q.1 : ℝ) by exact_mod_cast q.2)
    have h := N4_5I.C3a k (D.word k (q.1 : ℝ) 0) hko (ready_of_legal hlegq) hlegq
    rw [← hB_law q] at h
    have hm : AEMeasurable (fun H => (B q H).map (translate (-(q.1 : ℝ) : ℂ))) P :=
      (N17_2Chart.continuous_mapCurve (continuous_translate _)).measurable.comp_aemeasurable (hB_bl q).1
    exact (ae_of_ae_map hm h).mono fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  have h52 : ∀ᵐ H ∂P, ∀ q : Qpos,
      (NoMeeting (A H) (B q H) ∨ FirstJoin (A H) (B q H)) ∧
      (∀ p : Pocket, StrictBase (A H) p 0 (q.1 : ℝ) (D.word k (q.1 : ℝ) 0) →
        JoinsInside ((A H).map (translate (-0))) ((B q H).map (translate (-0))) p) := by
    refine ae_all_iff.2 fun q => ?_
    have hq0 : (0 : ℝ) ≠ (q.1 : ℝ) := (show (0 : ℝ) < (q.1 : ℝ) by exact_mod_cast q.2).ne
    have hlegq := wordSteps_adj_x_legal hk ha hm1 hm2 (show (0 : ℝ) < (q.1 : ℝ) by exact_mod_cast q.2)
    have h := n5_2_of_launch41 P hP k 0 (q.1 : ℝ) 0 hk (h41 k hk) hq0 D hD id hG A (B q) hA_bl (hB_bl q)
    exact (h.1 hleg0 hlegq).and h.2
  -- Define the countable family of rational tuples `(q, ρ, a, b)`
  let Tup := {t : Qpos × ℚ × ℚ × ℚ //
    0 < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (t.1.1 : ℝ) ∧
    (t.1.1 : ℝ) < (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) < (t.2.2.2 : ℝ) ∧
    (t.2.2.2 : ℝ) < (t.1.1 : ℝ) + (t.2.1 : ℝ)}
  let ev : Tup → Set HField := fun t =>
    let q := t.1.1
    let ρ := (t.1.2.1 : ℝ)
    let a := (t.1.2.2.1 : ℝ)
    let b := (t.1.2.2.2 : ℝ)
    {H : HField | ∃ s ∈ unitInterval, (B q H).run s ∈ realPt '' (hitSet R ∩ Icc a b) ∧
      (B q H).run '' Icc 0 s ⊆ pt '' Metric.closedBall ((q.1 : ℝ) : ℂ) ρ}
  -- Show the union over `Tup` has full `P`-measure
  have hunion : ∀ᵐ H ∂P, ∃ t : Tup, H ∈ ev t := by
    filter_upwards [hA_good, hA_acc, hA_polar, hB_good, h52] with H hAg hAa hAp hBg h52H
    obtain ⟨v0, ⟨hv0_hit, hv0_A⟩, hacc0⟩ := accum_in_hitSet_of_map hR hAg.2 hAa
    have hv0_pos : 0 < v0 := hv0_hit.1
    -- `A H` is a homeomorphism on `unitInterval` onto its trace; pick a ball radius `ρ_0 < v0 / 2`
    set t0 := (A H).firstTime {realPt v0}
    have ht0_mem : t0 ∈ unitInterval := ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
    have ht0_run : (A H).run t0 = realPt v0 := by
      obtain ⟨u, hu, huA⟩ := hv0_A
      obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton (A H)
        ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
      have he : u0 = ⟨t0, ht0_mem⟩ := Subtype.ext hu0
      rw [N61_1.run_of_mem ht0_mem, ← he]
      exact hu0e
    -- Pick a rational `ρ` with `0 < ρ < v0 / 4`
    obtain ⟨ρq, hρq1, hρq2⟩ := exists_rat_btwn (show (0 : ℝ) < v0 / 4 by linarith)
    set ρ : ℝ := (ρq : ℝ)
    -- By continuity of `A H` at `t0`, pick `δ_t > 0` so `|s - t0| < δ_t → (A H).run s ∈ pt '' ball v0 (ρ/2)`
    have hball_open : IsOpen (pt '' Metric.ball (v0 : ℂ) (ρ / 2)) :=
      OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hpre_t : (A H).run ⁻¹' (pt '' Metric.ball (v0 : ℂ) (ρ / 2)) ∈ 𝓝 t0 :=
      (N17_2Window.continuous_run (A H)).continuousAt.preimage_mem_nhds
        (hball_open.mem_nhds ⟨(v0 : ℂ), Metric.mem_ball_self (half_pos hρq1), ht0_run.symm⟩)
    obtain ⟨δt, hδt, hδt_sub⟩ := Metric.mem_nhds_iff.1 hpre_t
    -- By compactness of `unitInterval`, `((A H).run ⁻¹' {z}) → t0` as `z → realPt v0` on `(A H).trace`
    have hnear_time : ∃ ε_v : ℝ, 0 < ε_v ∧ ε_v < ρ / 4 ∧
        ∀ w ∈ (A H).realTrace, |w - v0| < ε_v → |(A H).firstTime {realPt w} - t0| < δt := by
      by_contra hno
      push_neg at hno
      have hex : ∀ n : ℕ, ∃ w ∈ (A H).realTrace,
          |w - v0| < min (ρ / 8) (1 / ((n : ℝ) + 1)) ∧
          δt ≤ |(A H).firstTime {realPt w} - t0| := fun n =>
        hno (min (ρ / 8) (1 / ((n : ℝ) + 1))) (lt_min (by positivity) (by positivity))
          ((min_le_left _ _).trans_lt (by linarith))
      choose w hwA hwd hwfar using hex
      set sseq : ℕ → ℝ := fun n => (A H).firstTime {realPt (w n)}
      have hs_mem : ∀ n, sseq n ∈ unitInterval := fun n =>
        ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
      obtain ⟨s_lim, hs_lim, φ, hφ, hslim⟩ := isCompact_Icc.tendsto_subseq hs_mem
      have hwlim : Tendsto (fun n => w (φ n)) atTop (𝓝 v0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 := (hwd (φ n)).trans_le (min_le_right _ _)
        have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hn.trans (hφ.id_le n)) 1)
        exact h1.trans_le (h2.trans hN.le)
      have hrun_lim : Tendsto (fun n => (A H).run (sseq (φ n))) atTop (𝓝 ((A H).run s_lim)) :=
        ((N17_2Window.continuous_run (A H)).tendsto s_lim).comp hslim
      have hrun_eq : ∀ n, (A H).run (sseq n) = realPt (w n) := fun n => by
        obtain ⟨u, hu, huA⟩ := hwA n
        obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton (A H)
          ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
        have he : u0 = ⟨sseq n, hs_mem n⟩ := Subtype.ext hu0
        rw [N61_1.run_of_mem (hs_mem n), ← he]
        exact hu0e
      have hrun_lim2 : Tendsto (fun n => (A H).run (sseq (φ n))) atTop (𝓝 (realPt v0)) := by
        simp_rw [hrun_eq]
        exact (N6_6.isEmbedding_realPt.continuous.tendsto v0).comp hwlim
      have heq_pt : (A H).run s_lim = realPt v0 := tendsto_nhds_unique hrun_lim hrun_lim2
      have heq_t : s_lim = t0 := hAg.1 hs_lim ht0_mem (heq_pt.trans ht0_run.symm)
      rw [heq_t] at hslim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hslim δt hδt
      have hn := hN N le_rfl
      rw [Real.dist_eq] at hn
      exact not_le.2 hn (hwfar (φ N))
    obtain ⟨εv, hεv0, hεvρ, hnear⟩ := hnear_time
    obtain ⟨w, ⟨hw_hit, hw_A⟩, hwne, hwd⟩ := hacc0 εv hεv0
    set v := min v0 w
    set v' := max v0 w
    have hv_lt_v' : v < v' := by
      rcases lt_or_gt_of_ne hwne with h | h
      · simp [v, v', min_eq_right h.le, max_eq_left h.le, h]
      · simp [v, v', min_eq_left h.le, max_eq_right h.le, h]
    have hv_hit : v ∈ hitSet R ∧ v ∈ (A H).realTrace := by
      dsimp only [v]
      rcases min_cases v0 w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ⟨‹_›, ‹_›⟩
    have hv'_hit : v' ∈ hitSet R ∧ v' ∈ (A H).realTrace := by
      dsimp only [v']
      rcases max_cases v0 w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ⟨‹_›, ‹_›⟩
    have hv_near : |v - v0| < εv := by
      dsimp only [v]
      rcases min_cases v0 w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · simpa using hεv0
      · exact hwd
    have hv'_near : |v' - v0| < εv := by
      dsimp only [v']
      rcases max_cases v0 w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · simpa using hεv0
      · exact hwd
    -- Pick rationals `q, a, b` with `v < q < a < v' < b < q + ρ`
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hv_lt_v'
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := by linarith [(abs_lt.1 hv_near).1, hεvρ, hρq2]
      exact_mod_cast this
    let qp : Qpos := ⟨q, hq_pos⟩
    obtain ⟨aq, haq1, haq2⟩ := exists_rat_btwn hq2
    obtain ⟨bq, hbq1, hbq2⟩ := exists_rat_btwn (show v' < (q : ℝ) + ρ by
      have h1 : |v' - v0| < ρ / 4 := hv'_near.trans hεvρ
      have h2 : |v - v0| < ρ / 4 := hv_near.trans hεvρ
      linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1, hq1])
    have hρ_lt_q : ρ < (q : ℝ) := by
      have h2 : |v - v0| < ρ / 4 := hv_near.trans hεvρ
      linarith [(abs_lt.1 h2).1, hρq2, hq1]
    let tup : Tup := ⟨(qp, ρq, aq, bq), ⟨hρq1, hρ_lt_q, haq1, haq2.trans hbq1, hbq2⟩⟩
    refine ⟨tup, ?_⟩
    -- Verify the hypotheses of `pocket_hit_of_n5_2`
    have harc : ((A H).part ((A H).firstTime {realPt v}) ((A H).firstTime {realPt v'})).trace ⊆
        pt '' Metric.closedBall ((q : ℝ) : ℂ) ρ := by
      have htv_near := hnear v hv_hit.2 hv_near
      have htv'_near := hnear v' hv'_hit.2 hv'_near
      have htv_mem : (A H).firstTime {realPt v} ∈ unitInterval :=
        ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
      have htv'_mem : (A H).firstTime {realPt v'} ∈ unitInterval :=
        ⟨N6_1C.firstTime_nonneg _ _, N6_1C.firstTime_le_one _ _⟩
      have hrec := N6_6Rec.rec_of_simple hAg.1 hAg.2.1 hAg.2.2.1 hAg.2.2.2
      have htv_run : (A H).run ((A H).firstTime {realPt v}) = realPt v := by
        obtain ⟨u, hu, huA⟩ := hv_hit.2
        obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton (A H)
          ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
        have he : u0 = ⟨(A H).firstTime {realPt v}, htv_mem⟩ := Subtype.ext hu0
        rw [N61_1.run_of_mem htv_mem, ← he]; exact hu0e
      have htv'_run : (A H).run ((A H).firstTime {realPt v'}) = realPt v' := by
        obtain ⟨u, hu, huA⟩ := hv'_hit.2
        obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton (A H)
          ⟨⟨u, hu⟩, by rwa [← N61_1.run_of_mem hu]⟩
        have he : u0 = ⟨(A H).firstTime {realPt v'}, htv'_mem⟩ := Subtype.ext hu0
        rw [N61_1.run_of_mem htv'_mem, ← he]; exact hu0e
      have hv_pos' : 0 < v := hv_hit.1.1
      have hv'_pos' : 0 < v' := hv'_hit.1.1
      have hle : (A H).firstTime {realPt v} ≤ (A H).firstTime {realPt v'} :=
        (N4_5D.times_lt hAg.1 hAg.2.1 hAg.2.2.1 hrec htv_mem htv'_mem htv_run htv'_run
          (by rw [abs_of_pos hv_pos', abs_of_pos hv'_pos']; exact hv_lt_v')
          (mul_nonneg hv_pos'.le hv'_pos'.le)).le
      rw [N15_1.trace_part (A H) htv_mem.1 hle htv'_mem.2]
      rintro _ ⟨u, hu, rfl⟩
      have hu_near : dist u t0 < δt := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(abs_lt.1 htv_near).1, hu.1], by linarith [(abs_lt.1 htv'_near).2, hu.2]⟩
      obtain ⟨z, hzB, hze⟩ := hδt_sub hu_near
      refine ⟨z, ?_, hze⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖z - (v0 : ℂ)‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
      have h2 : ‖(v0 : ℂ) - ((q : ℝ) : ℂ)‖ < ρ / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        have h3 := abs_lt.1 (hv_near.trans hεvρ)
        have h4 := abs_lt.1 (hv'_near.trans hεvρ)
        exact ⟨by linarith [hq2], by linarith [hq1]⟩
      calc ‖z - ((q : ℝ) : ℂ)‖ = ‖(z - (v0 : ℂ)) + ((v0 : ℂ) - ((q : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (v0 : ℂ)‖ + ‖(v0 : ℂ) - ((q : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    -- Recover `B qp H` geometry from `(B qp H).map (translate (-q))`
    obtain ⟨hBs', hBh'⟩ := hBg qp
    have hBq_eq : B qp H = ((B qp H).map (translate (-(q : ℝ) : ℂ))).map (translate ((q : ℝ) : ℂ)) := by
      rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
        (continuous_translate _).continuousOn (mapsTo_univ _ _) (continuous_translate _).continuousOn]
      have hid : translate ((q : ℝ) : ℂ) ∘ translate (-(q : ℝ) : ℂ) = id := by
        funext z
        induction z using OnePoint.rec with
        | infty => rfl
        | coe w => show pt ((w + (-(q : ℝ) : ℂ)) + ((q : ℝ) : ℂ)) = pt w; congr 1; ring
      rw [hid, N1_1.map_id]
    have hBs : (B qp H).Simple := by
      rw [hBq_eq, N17_2Chart.map_eq isCompact_univ (subset_univ _) (continuous_translate _).continuousOn]
      exact N4_5B.simple_ofRaw fun u1 u2 he =>
        N7_1C.injective_rep hBs' (N5_2L.translate_injective _ he)
    have hB0 : (B qp H).start = realPt (q : ℝ) := by
      rw [hBq_eq, N17_2Chart.map_eq isCompact_univ (subset_univ _) (continuous_translate _).continuousOn,
        N4_3Rep.start_ofRaw]
      change translate ((q : ℝ) : ℂ) (((B qp H).map (translate (-(q : ℝ) : ℂ))).rep 0) = _
      rw [N7_1C.rep_zero]
      have hst' : ((B qp H).map (translate (-(q : ℝ) : ℂ))).run 0 = pt 0 := hBh'.1
      rw [hst']
      show pt ((0 : ℂ) + ((q : ℝ) : ℂ)) = pt ((q : ℝ) : ℂ); simp
    have hB1 : (B qp H).finish = pole := by
      rw [hBq_eq, N17_2Chart.map_eq isCompact_univ (subset_univ _) (continuous_translate _).continuousOn,
        N4_3Rep.finish_ofRaw]
      change translate ((q : ℝ) : ℂ) (((B qp H).map (translate (-(q : ℝ) : ℂ))).rep 1) = _
      rw [N7_1C.rep_one]
      have hfn' : ((B qp H).map (translate (-(q : ℝ) : ℂ))).run 1 = pole := hBh'.2.1
      rw [hfn']; rfl
    have hBtr : (B qp H).trace ⊆ closure half := by
      rw [hBq_eq, N17_2Chart.map_eq isCompact_univ (subset_univ _) (continuous_translate _).continuousOn,
        N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      have hu : ((B qp H).map (translate (-(q : ℝ) : ℂ))).rep u ∈ closure half :=
        hBh'.2.2 (N17_2Chart.rep_mem_trace _ u)
      change translate ((q : ℝ) : ℂ) (((B qp H).map (translate (-(q : ℝ) : ℂ))).rep u) ∈ closure half
      rcases N1_1.mem_cl_cases hu with heq | ⟨w, hw, heq⟩
      · rw [heq]; exact N17_2Chart.pole_mem
      · rw [heq]; exact N1_1.pt_mem_cl (by simpa using hw)
    -- Apply `h52H qp` to `p = incident (A H) q`
    have hq_off : realPt (q : ℝ) ∉ (A H).trace := hAp qp
    have hp_spec : N9_8.ispec (A H) (q : ℝ) (incident (A H) (q : ℝ)) :=
      N9_8.incident_spec (N6_6Pocket.exists_ispec hAg.1 hAg.2.1 hAg.2.2.1 hAg.2.2.2 hq_off)
    have hplast_lt1 : (incident (A H) (q : ℝ)).last < 1 := by
      -- Since `v' > q` is in `(A H).realTrace`, `p.exit` cannot be `pole`
      have hbase_sub : (incident (A H) (q : ℝ)).base ⊆ realPt '' Ioo v v' := by
        have hpc := hp_spec.1.2.2.2.2.1.1.1.2
        have hbase_conn : IsPreconnected (incident (A H) (q : ℝ)).base := by
          have hray : IsPreconnected (incident (A H) (q : ℝ)).side.physicalRay :=
            (N4_5ZE.convex_ray _).isPreconnected.image realPt N6_6.isEmbedding_realPt.continuous.continuousOn
          exact hray.image _ (hpc.mono fun _ ⟨y, _, hy⟩ => hy ▸ N9_8.realPt_mem_closure_half y)
        have hpre_conn : IsPreconnected (realPt ⁻¹' (incident (A H) (q : ℝ)).base) := by
          have h1 : (incident (A H) (q : ℝ)).base ⊆ range realPt := by
            intro z hz; obtain ⟨y, _, hy⟩ := hp_spec.1.2.2.2.2.2.1 hz; exact ⟨y, hy⟩
          exact (N6_6.isEmbedding_realPt.isPreconnected_image).mp (by
            rw [Set.image_preimage_eq_of_subset h1]; exact hbase_conn)
        intro z hz
        obtain ⟨y, _, rfl⟩ := hp_spec.1.2.2.2.2.2.1 hz
        have hseg : Icc (min (q : ℝ) y) (max (q : ℝ) y) ⊆ realPt ⁻¹' (incident (A H) (q : ℝ)).base :=
          hpre_conn.Icc_subset (by rcases le_total (q : ℝ) y with h | h <;> simp [h, hp_spec.2.1, hz])
            (by rcases le_total (q : ℝ) y with h | h <;> simp [h, hp_spec.2.1, hz])
        refine ⟨y, ⟨?_, ?_⟩, rfl⟩
        · by_contra hle
          exact disjoint_left.1 hp_spec.1.2.2.2.2.2.2.1
            (hseg ⟨min_le_of_right_le (not_lt.1 hle), le_max_of_le_left hq1.le⟩) hv_hit.2
        · by_contra hle
          exact disjoint_left.1 hp_spec.1.2.2.2.2.2.2.1
            (hseg ⟨min_le_of_left_le hq2.le, le_max_of_le_right (not_lt.1 hle)⟩) hv'_hit.2
      have hcl_base : closure (incident (A H) (q : ℝ)).base ⊆ realPt '' Icc v v' :=
        closure_minimal (hbase_sub.trans (image_mono Ioo_subset_Icc_self))
          (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
      have hexit_cl : (incident (A H) (q : ℝ)).exit ∈ closure (incident (A H) (q : ℝ)).base := by
        have hpc := hp_spec.1.2.2.2.2.1.1.1.2
        have h1cl : pole ∈ closure (incident (A H) (q : ℝ)).side.physicalRay :=
          N14_1.pole_mem_closure_ray _
        have hsub : (incident (A H) (q : ℝ)).side.physicalRay ⊆ closure half :=
          fun _ ⟨u, _, hu⟩ => hu ▸ N9_8.realPt_mem_closure_half u
        have hcont := hpc pole N17_2Chart.pole_mem
        haveI : (𝓝[(incident (A H) (q : ℝ)).side.physicalRay] pole).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 h1cl
        exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
          (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
      obtain ⟨y₂, _, hy₂_eq⟩ := hcl_base hexit_cl
      refine lt_of_le_of_ne hp_spec.1.2.2.1 fun heq => ?_
      have h1 : (incident (A H) (q : ℝ)).exit = pole := by
        unfold Pocket.exit
        rw [hp_spec.1.2.2.2.2.1.1.2.2, heq]
        exact hAg.2.2.1
      rw [h1] at hy₂_eq
      exact OnePoint.coe_ne_infty _ hy₂_eq
    have hlegq := wordSteps_adj_x_legal hk ha hm1 hm2 (show (0 : ℝ) < (q : ℝ) by exact_mod_cast qp.2)
    have hSB : StrictBase (A H) (incident (A H) (q : ℝ)) 0 (q : ℝ) (D.word k (q : ℝ) 0) := by
      refine ⟨by rw [show (-(0 : ℝ) : ℂ) = -((0 : ℝ) : ℂ) by simp, N7_1L.map_translate_zero]; exact hp_spec.1,
        hplast_lt1, by simpa using hp_spec.2.1, fun s z _ _ => hlegq.2 s |z| (abs_nonneg z)⟩
    have hJ := (h52H qp).2 (incident (A H) (q : ℝ)) hSB
    rw [show (-0 : ℂ) = -((0 : ℝ) : ℂ) by simp, N7_1L.map_translate_zero,
      N7_1L.map_translate_zero] at hJ
    obtain ⟨s, hs, hsrun, hstube⟩ :=
      pocket_hit_of_n5_2 hAg.1 hAg.2 hBs hB0 hB1 hBtr (show (0 : ℝ) < (q : ℝ) by exact_mod_cast qp.2) hρq1 hρ_lt_q
        (by linarith [(abs_lt.1 (hv_near.trans hεvρ)).1, (abs_lt.1 (hv'_near.trans hεvρ)).2, hq2, hρq1]) hq1 hq2
        (by linarith [hbq1, hbq2]) hv_hit.2 hv'_hit.2 hq_off harc (h52H qp).1 hJ
    refine ⟨s, hs, ⟨v', ⟨hv'_hit.1, haq2.le, hbq1.le⟩, hsrun.symm⟩, hstube⟩
  -- Since `Tup` is countable and `P (⋃ t, ev t) = 1 > 0`, some `t : Tup` has `0 < P (ev t)`
  have hpos_exists : ∃ t : Tup, 0 < P (ev t) := by
    by_contra hnone
    push_neg at hnone
    have hzero : P (⋃ t : Tup, ev t) = 0 :=
      measure_iUnion_null fun t => nonpos_iff_eq_zero.1 (hnone t)
    have hone : P (⋃ t : Tup, ev t) = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (ae_eq_univ.2 (ae_iff.1 (hunion.mono fun _ h => mem_iUnion.2 h)))
    rw [hone] at hzero
    exact one_ne_zero hzero
  obtain ⟨t, hPt⟩ := hpos_exists
  set q := t.1.1
  set x : ℝ := (q.1 : ℝ)
  set ρ : ℝ := (t.1.2.1 : ℝ)
  set a : ℝ := (t.1.2.2.1 : ℝ)
  set b_hi : ℝ := (t.1.2.2.2 : ℝ)
  have hx0 : 0 < x := by dsimp [x]; exact_mod_cast q.2
  have hρ0 : 0 < ρ := t.2.1
  have hρx : ρ < x := t.2.2.1
  have hxa : x < a := t.2.2.2.1
  have hab : a < b_hi := t.2.2.2.2.1
  have hb_hi : b_hi < x + ρ := t.2.2.2.2.2
  set E : Set ℝ := hitSet R ∩ Icc a b_hi
  have hE_cpt : IsCompact E := isCompact_hitSet_inter_Icc hR (hx0.trans hxa)
  have hE_sub : E ⊆ Ioo x (x + ρ) := fun y hy => ⟨hxa.trans_le hy.2.1, hy.2.2.trans_lt hb_hi⟩
  -- Transfer `0 < P (ev t)` to `chordal k (D.word k x 0)`
  let S' : Set Curve := {c | ∃ s ∈ unitInterval,
    c.run s ∈ (translate (x : ℂ)) ⁻¹' (realPt '' E) ∧
    c.run '' Icc 0 s ⊆ (translate (x : ℂ)) ⁻¹' (pt '' Metric.closedBall (x : ℂ) ρ)}
  have hK' : IsClosed ((translate (x : ℂ)) ⁻¹' (realPt '' E)) :=
    (hE_cpt.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.preimage
      (continuous_translate _)
  have hT' : IsClosed ((translate (x : ℂ)) ⁻¹' (pt '' Metric.closedBall (x : ℂ) ρ)) :=
    (isCompact_closedBall _ _ |>.image OnePoint.continuous_coe).isClosed.preimage
      (continuous_translate _)
  have hS'_meas : MeasurableSet S' := measurable_hit_prefix hK' hT'
  have hchord_pos : 0 < chordal k (D.word k x 0) S' := by
    rw [← hB_law q]
    have hm : AEMeasurable (fun H => (B q H).map (translate (-x : ℂ))) P :=
      (N17_2Chart.continuous_mapCurve (continuous_translate _)).measurable.comp_aemeasurable (hB_bl q).1
    rw [Measure.map_apply_of_aemeasurable hm hS'_meas]
    refine hPt.trans_le (measure_mono_ae ?_)
    filter_upwards [hB_good] with H hBgH hHev
    obtain ⟨hBs', _⟩ := hBgH q
    have hBq_eq : B q H = ((B q H).map (translate (-x : ℂ))).map (translate (x : ℂ)) := by
      rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
        (continuous_translate _).continuousOn (mapsTo_univ _ _) (continuous_translate _).continuousOn]
      have hid : translate (x : ℂ) ∘ translate (-x : ℂ) = id := by
        funext z
        induction z using OnePoint.rec with
        | infty => rfl
        | coe w => show pt ((w + (-x : ℂ)) + (x : ℂ)) = pt w; congr 1; ring
      rw [hid, N1_1.map_id]
    have hne : ¬ ((B q H).map (translate (-x : ℂ))).trace.Subsingleton := fun hsub =>
      zero_ne_one (hBs' unitInterval.zero_mem unitInterval.one_mem
        (hsub (N9_8.run_mem_trace _ 0) (N9_8.run_mem_trace _ 1)))
    have hiff := hit_map_iff (c := (B q H).map (translate (-x : ℂ))) (continuous_translate (x : ℂ))
      (N5_2L.translate_injective _) hne (K := realPt '' E) (T := pt '' Metric.closedBall (x : ℂ) ρ)
    rw [← hBq_eq] at hiff
    exact hiff.1 hHev
  -- Transfer to `inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2))` with `b = (m + 2) * lam k`
  set b_h : ℝ := (m + 2) * lam k
  have hLam : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hb_mem : b_h ∈ Ioo 0 (2 * lam k) := ⟨mul_pos (by linarith) hLam, by nlinarith⟩
  have hS_mid : ρ < (ρ + x) / 2 := by linarith
  have hflat : ∀ y ∈ Ioo (x - (ρ + x) / 2) (x + (ρ + x) / 2), D.value y = b_h - lam k := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [wordSteps_adj_heights y hy0.ne', if_neg (not_lt.2 hy0.le)]
    dsimp [b_h]; ring
  have htest_pos := positive_adjacent_test_of_local hk hD hb_mem hρ0 hS_mid hflat hE_cpt hchord_pos
  -- Apply `n15_4` to `Word.adjacent r m`!
  let w_tgt : Word := Word.adjacent r m
  have hw_tgt : w_tgt.legal := legal_adjacent hr1 hm1
  have hdis_tgt : Disjoint (Icc (x - ρ) (x + ρ)) (insert 0 w_tgt.marks) := by
    rw [N6_3Nest.adj_marks, insert_eq_of_mem (mem_singleton 0)]
    refine disjoint_singleton_right.2 fun h0 => by linarith [h0.1]
  have hh_tgt : ∀ y ∈ Icc (x - ρ) (x + ρ), w_tgt.heights k y = b_h - lam k := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [N6_3Nest.adj_heights, if_neg (not_lt.2 hy0.le)]
    dsimp [b_h, lam, sleLambda]; ring
  have hn154 := n15_4_of_launch41 k b_h x ρ hk hx0 hρ0 w_tgt hw_tgt hb_mem hdis_tgt hh_tgt E
    hE_cpt hE_sub htest_pos h41 (ρ + 1) (by linarith)
  refine hn154.trans_le (measure_mono ?_)
  rintro c ⟨s, hs, ⟨u, huE, hrun⟩, _⟩
  exact ⟨u, huE.1, s, hs, hrun.symm⟩

/-! ### Integration over `R`: positive probability that `a.1` hits `Side.right.ray` when `r < -k/2` -/

theorem positive_hit_right_of_lt {K r : ℝ} (hK : narrow K) (hr1 : -2 < r) (hr2 : r < -dual K / 2)
    (hrev : (adjLaw (dual K) (dual K - 4) r).map Curve.rev =
      inChart exchange (adjLaw (dual K) r (dual K - 4)))
    (hrect : AdjPairRect (dual K) (-dual K - r) r (dual K - 4))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) r μ) :
    0 < μ {a : Arms | (a.1.realTrace ∩ Side.right.ray).Nonempty} := by
  set k := dual K
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hr : r ∈ Ioc (-2) (-k / 2) := ⟨hr1, hr2.le⟩
  -- Measurability of `S_hit = {c | (c.realTrace ∩ Side.right.ray).Nonempty}`
  let S_hit : Set Curve := {c | (c.realTrace ∩ Side.right.ray).Nonempty}
  have hS_meas : MeasurableSet S_hit := by
    have heq : S_hit = ⋃ M : ℕ, {c : Curve | ∃ x ∈ Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1), x ∈ c.realTrace} := by
      ext c
      simp only [S_hit, mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨x, hx, hxr⟩
        have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hxr
        obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hx0
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt x
        refine ⟨max M₁ M₂, x, ⟨?_, ?_⟩, hx⟩
        · exact (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left M₁ M₂) 1)).trans hM₁.le
        · have : (M₂ : ℝ) ≤ (max M₁ M₂ : ℕ) := by exact_mod_cast le_max_right M₁ M₂
          linarith
      · rintro ⟨M, x, hxI, hx⟩
        exact ⟨x, hx, by show 0 < Side.right.sign * x; simp [Side.sign]; exact lt_of_lt_of_le (by positivity) hxI.1⟩
    rw [heq]
    exact MeasurableSet.iUnion fun M => measurableSet_hits_Icc _ _
  -- Almost every `R ~ adjLaw k (-2 - r) r` has a.e. `HasPosRealAccum (L₀.map D₀.chart)` under `adjLaw k (-k - r) (k - 4)`
  have hfst : (tildeArmsLaw k r).map Prod.fst = adjLaw k (-k - r) (r + k - 2) :=
    tildeArmsLaw_fst hK hr hrect
  have haccum_fst : ∀ᵐ c ∂(tildeArmsLaw k r).map Prod.fst, HasPosRealAccum c := by
    rw [hfst]
    exact ae_pos_real_accum hk (neg_two_lt_neg_k_sub hK hr2.le)
      (neg_two_lt_r_add_k_sub_two hK hr1) (r_add_k_sub_two_lt_avoid hr2)
  have haccum_tilde : ∀ᵐ a ∂tildeArmsLaw k r, HasPosRealAccum a.1 :=
    ae_of_ae_map measurable_fst.aemeasurable haccum_fst
  -- Disintegrate `tildeArmsLaw k r` to get a.e. `R` having a.e. `HasPosRealAccum (L₀.map (incident R (-1)).chart)`
  have hI_prod : IsProbabilityMeasure (adjLaw k (-2 - r) r) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hI_tilde : IsProbabilityMeasure (adjLaw k (-k - r) (k - 4)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have haccum_prod : ∀ᵐ p ∂(adjLaw k (-2 - r) r).prod (adjLaw k (-k - r) (k - 4)),
      HasPosRealAccum (joinLeft p) := by
    have hF : Measurable (fun p : Curve × Curve => (joinLeft p, p.1)) :=
      measurable_joinLeft.prodMk measurable_fst
    exact ae_of_ae_map hF.aemeasurable haccum_tilde
  have haccum_R : ∀ᵐ R ∂adjLaw k (-2 - r) r,
      ∀ᵐ L₀ ∂adjLaw k (-k - r) (k - 4), HasPosRealAccum (L₀.map (incident R (-1)).chart) := by
    have hcurry := Measure.ae_ae_of_ae_prod haccum_prod
    filter_upwards [hcurry, ae_freeLeft_adj hko (avoid_le_neg_two_sub hr2.le) hr1] with R hRacc hRfl
    filter_upwards [hRacc, ae_trace hk.1 (ordered_adj (-k - r) (k - 4))] with L₀ hLacc hLtr
    rwa [joinLeft_eq hRfl.spec hLtr] at hLacc
  -- Use `planeArms_given_reversed` on `A = univ`, `B = S_hit`
  have hG := planeArms_given_reversed hK hr hrev hμ
  have heq_set : {a : Arms | (a.1.realTrace ∩ Side.right.ray).Nonempty} =
      {a : Arms | a.2 ∈ (univ : Set Curve) ∧ a.1 ∈ S_hit} := by
    ext ⟨a, b⟩; simp [S_hit]
  rw [heq_set, hG.2.2.2.2 univ S_hit MeasurableSet.univ hS_meas]
  have hKm : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k r (k - 4)) S_hit)
      (μ.map Prod.snd) :=
    (Measure.measurable_coe hS_meas).comp_aemeasurable hG.2.2.1
  rw [← setLIntegral_map_ae MeasurableSet.univ hKm measurable_snd, hμ.2.1.2,
    Measure.restrict_univ]
  -- Every good `R` has `0 < inChart (incident R (-1)).chart (adjLaw k r (k - 4)) S_hit`
  have hpos_R : ∀ᵐ R ∂adjLaw k (-2 - r) r,
      0 < inChart (incident R (-1)).chart (adjLaw k r (k - 4)) S_hit := by
    filter_upwards [ae_freeLeft_adj hko (avoid_le_neg_two_sub hr2.le) hr1, haccum_R] with R hR hRa
    have h1 := positive_hit_fixed_R hK hr1 hr2 hR hRa
    have hpc := hR.spec.1.2.2.2.2.1.1.1.2
    have htr := ae_trace hk.1 (ordered_adj r (k - 4))
    have hm : AEMeasurable (fun c : Curve => c.map (incident R (-1)).chart) (adjLaw k r (k - 4)) :=
      N17_2Chart.aemeasurable_map isClosed_closure.isCompact hpc htr
    unfold inChart
    rw [Measure.map_apply_of_aemeasurable hm hS_meas]
    refine h1.trans_le (measure_mono_ae ?_)
    filter_upwards [htr] with c hc ⟨u, hu, t, ht, hrun⟩
    have htrace_eq : (c.map (incident R (-1)).chart).trace = (incident R (-1)).chart '' c.trace := by
      rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hpc, N19_2.trace_ofRaw]
      ext z; simp only [mem_range, mem_image]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨c.rep w, N17_2Chart.rep_mem_trace c w, rfl⟩
      · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
    obtain ⟨y, hy, hDy⟩ := hu.2
    refine ⟨y, ?_, hy⟩
    change realPt y ∈ (c.map (incident R (-1)).chart).trace
    rw [htrace_eq, hDy]
    exact ⟨realPt u, ⟨t, ht, hrun⟩, rfl⟩
  by_contra hzero
  have h0 : ∫⁻ R, inChart (incident R (-1)).chart (adjLaw k r (k - 4)) S_hit
      ∂adjLaw k (-2 - r) r = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hzero)
  have hKm' : AEMeasurable
      (fun R => inChart (incident R (-1)).chart (adjLaw k r (k - 4)) S_hit)
      (adjLaw k (-2 - r) r) := by rwa [← hμ.2.1.2]
  have hae0 := (lintegral_eq_zero_iff' hKm').1 h0
  have hcontra : ∀ᵐ R ∂adjLaw k (-2 - r) r, False := by
    filter_upwards [hpos_R, hae0] with R hp hz
    exact hp.ne' hz
  have huniv0 : adjLaw k (-2 - r) r univ = 0 := by
    simpa using ae_iff.1 hcontra
  have huniv1 : adjLaw k (-2 - r) r univ = 1 := measure_univ
  rw [huniv1] at huniv0
  exact one_ne_zero huniv0

end IGBlueprint.Lib.N15_5
