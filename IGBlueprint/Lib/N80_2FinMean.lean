import IGBlueprint.Lib.N80_2FinMeanC

/-!
# Node 80.2: `pieceMean`, part 4: the circle average

The proofs are those of the other group (`80.2/P25_pieceMean.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

section MeanEnd
open IGBlueprint.Lib.N79_2

/-- The edge angle takes every value of one turn. -/
lemma edge_onto {J : AnnularCut} (hJ : J.marked) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ∃ y ∈ Icc 0 (2 * π), J.edgeAngle y = θ := by
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have h := intermediate_value_Icc (a := (0:ℝ)) (b := 2 * π) (by positivity) hec.continuousOn
  rw [he0, edge_two_pi J hJ] at h
  exact h hθ

/-- Everything just left of the imaginary axis is reached from the collar of the outer edge. -/
lemma lift_surj {J : AnnularCut} (hJ : J.marked) {x1 : ℝ} (hx1 : x1 ∈ Ioo 0 J.modulus) :
    ∃ ε > 0, ∀ v : ℂ, -ε < v.re → v.re < 0 →
      ∃ w ∈ strip J.modulus, x1 < w.re ∧ J.diskLift w = v := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hlocal : ∀ y : ℝ, ∃ ρ > 0, ∀ v ∈ ball ((J.edgeAngle y : ℂ) * Complex.I) ρ, v.re < 0 →
      ∃ w ∈ strip m, x1 < w.re ∧ J.diskLift w = v := by
    intro y
    obtain ⟨δ, hδ, E, hEd, hEq, hsign, hEc, -, hpos⟩ := edge_reflect J hJ y
    rw [← hmdef] at hEd hEq hsign hEc hpos
    set c : ℂ := (m:ℂ) + y * Complex.I with hc
    have han : AnalyticAt ℂ E c := hEd.analyticAt (ball_mem_nhds c hδ)
    have hne : deriv E c ≠ 0 := by
      intro h; rw [h] at hpos; simp at hpos
    have hmap := (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).map_nhds_eq_of_equiv
    have hN : ball c (min δ (m - x1)) ∈ 𝓝 c :=
      ball_mem_nhds c (lt_min hδ (by linarith [hx1.2]))
    have himg : E '' ball c (min δ (m - x1)) ∈ 𝓝 (E c) := by
      rw [← hmap]; exact image_mem_map hN
    rw [hEc] at himg
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 himg
    refine ⟨ρ, hρ, fun v hv hre => ?_⟩
    obtain ⟨w, hw, hwv⟩ := hsub hv
    have hwδ : w ∈ ball c δ := ball_subset_ball (min_le_left _ _) hw
    have hwm : w.re < m := by
      by_contra h
      have := hsign w hwδ (not_lt.1 h)
      rw [hwv] at this
      linarith
    have hwx : x1 < w.re := by
      have h1 : |(w - c).re| < m - x1 := by
        refine (Complex.abs_re_le_norm _).trans_lt ?_
        rw [← dist_eq_norm]
        exact (mem_ball.1 hw).trans_le (min_le_right _ _)
      have h2 : (w - c).re = w.re - m := by simp [hc]
      rw [h2] at h1
      linarith [(abs_lt.1 h1).1]
    have hws : w ∈ strip m := ⟨hx1.1.trans hwx, hwm⟩
    refine ⟨w, hws, hwx, ?_⟩
    rw [← hwv]; exact (hEq ⟨hwδ, hws⟩).symm
  choose ρ hρ hρs using hlocal
  set K : Set ℂ := (fun t : ℝ => (t:ℂ) * Complex.I) '' Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  set O : Set ℂ := ⋃ y : ℝ, ball ((J.edgeAngle y : ℂ) * Complex.I) (ρ y) with hO
  have hOo : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  have hKO : K ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, -, hy⟩ := edge_onto hJ hs
    refine mem_iUnion.2 ⟨y, ?_⟩
    show (s:ℂ) * Complex.I ∈ _
    rw [hy]
    exact mem_ball_self (hρ y)
  obtain ⟨ε, hε, hεO⟩ := hKc.exists_thickening_subset_open hOo hKO
  refine ⟨ε, hε, fun v h1 h2 => ?_⟩
  have h2π : (0:ℝ) < 2 * π := by positivity
  set n : ℤ := ⌊v.im / (2 * π)⌋ with hn
  set v' := v - ((2 * π * n : ℝ) : ℂ) * Complex.I with hv'
  have hre : v'.re = v.re := by simp [hv']
  have him : v'.im = v.im - 2 * π * n := by
    simp [hv']
  have him' : v'.im ∈ Icc 0 (2 * π) := by
    have a1 := Int.floor_le (v.im / (2 * π))
    have b1 := Int.lt_floor_add_one (v.im / (2 * π))
    rw [← hn] at a1 b1
    rw [le_div_iff₀ h2π] at a1
    rw [div_lt_iff₀ h2π] at b1
    rw [him]
    exact ⟨by linarith, by linarith⟩
  have hvO : v' ∈ O := by
    refine hεO (Metric.mem_thickening_iff.2 ⟨(v'.im:ℂ) * Complex.I, ⟨v'.im, him', rfl⟩, ?_⟩)
    have e : v' - (v'.im:ℂ) * Complex.I = ((v'.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, hre, abs_of_neg h2]
    linarith
  rw [hO, mem_iUnion] at hvO
  obtain ⟨y, hy⟩ := hvO
  obtain ⟨w, hws, hwx, hwv⟩ := hρs y v' hy (by rw [hre]; exact h2)
  refine ⟨w + ((2 * π * n : ℝ) : ℂ) * Complex.I, strip_shift hws _, by simpa using hwx, ?_⟩
  have h := per_int (m := m) (f := fun v => ((J.diskLift v - v).re)) (fun v hv => by
    try simp only
    rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hws n
  have h' := per_int (m := m) (f := fun v => ((J.diskLift v - v).im)) (fun v hv => by
    try simp only
    rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hws n
  have h3 := Complex.ext (z := J.diskLift (w + ((2 * π * n : ℝ) : ℂ) * Complex.I) -
    (w + ((2 * π * n : ℝ) : ℂ) * Complex.I)) (w := J.diskLift w - w) h h'
  rw [hwv, hv'] at h3
  linear_combination h3

/-- Points of the strip over `a' < re < 0` are sent into the annulus. -/
lemma exp_annulus {a' : ℝ} (ha' : 0 < a') {v : ℂ} (hv : v.re ∈ Ioo (Real.log a') 0) :
    a' < ‖Complex.exp v‖ ∧ ‖Complex.exp v‖ < 1 := by
  rw [Complex.norm_exp]
  refine ⟨?_, Real.exp_lt_one_iff.2 hv.2⟩
  have := Real.exp_lt_exp.2 hv.1
  rwa [Real.exp_log ha'] at this

/-- The value of the mean at the outer circle: the constant of the mean over a vertical segment is the integral of the outer data. -/
lemma disk_value (p : PairParameters) {J : AnnularCut} (hJ : J.marked) {a' : ℝ} (hla : Real.log a' < 0) {V R M G : ℂ → ℝ} {L : ℂ → ℂ}
    {αV κV C x1 B : ℝ} (hVc : ContinuousOn V {z : ℂ | z.re ∈ Ioo (Real.log a') 0})
    (hVI : ∀ x ∈ Ioo (Real.log a') 0, ∫ y in (0:ℝ)..2 * π, V (x + y * Complex.I) = αV + κV * x)
    (hRC : ∀ w ∈ strip J.modulus, |R w| ≤ C)
    (hright : ∀ y ∈ Ioo 0 (2 * π), y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes →
      Tendsto R (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (AnnularCut.rightHeight p J y + AnnularCut.γ p * y)))
    (hMdef : ∀ w, M w = R w + AnnularCut.γ p * ((J.diskLift w).im - w.im) + chi p.q * J.diskTurn w)
    (hVM : ∀ w ∈ strip J.modulus, V (J.diskLift w) = M w) (hx1 : x1 ∈ Ioo 0 J.modulus)
    (hcol : ∀ w ∈ strip J.modulus, x1 < w.re →
      Real.log a' < (J.diskLift w).re ∧ |(J.diskLift w).im - w.im| ≤ B ∧ |(L w).im| ≤ B)
    (hLt : ∀ y : ℝ, ∃ t : ℝ, Tendsto L (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (t:ℂ)))
    (hturn : ∀ w ∈ strip J.modulus, J.diskTurn w = (L w).im)
    (hGs : ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes →
      ContinuousAt G (cis y) ∧ G (cis y) = J.outer.boundary.value y + AnnularCut.γ p * y) :
    αV = ∫ θ in (0:ℝ)..2 * π, G (cis θ) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  obtain ⟨-, -, -, -, -, hec, hem, he0, heI, -⟩ := edge_facts J hJ
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m := J.modulus with hmdef
  obtain ⟨ε, hε, hsurj⟩ := lift_surj hJ (x1 := x1) hx1
  have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo (max (Real.log a') (-ε)) 0 :=
    Ioo_mem_nhdsLT (max_lt hla (neg_lt_zero.2 hε))
  have hlim : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, V (t + θ * Complex.I)) (𝓝[<] 0)
      (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C + |AnnularCut.γ p| * B + |chi p.q| * B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with t ht
      have htm : t ∈ Ioo (Real.log a') 0 := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
      have hc : Continuous fun θ : ℝ => V (t + θ * Complex.I) := by
        refine hVc.comp_continuous (by fun_prop) fun θ => ?_
        show ((t:ℂ) + θ * Complex.I).re ∈ Ioo (Real.log a') 0
        simpa using htm
      exact hc.aestronglyMeasurable
    · filter_upwards [hev] with t ht
      refine Eventually.of_forall fun θ _ => ?_
      obtain ⟨w, hw, hx, hwv⟩ := hsurj (t + θ * Complex.I)
        (by simpa using (le_max_right _ _).trans_lt ht.1) (by simpa using ht.2)
      rw [← hwv, hVM w hw, hMdef, Real.norm_eq_abs]
      obtain ⟨-, hb1, hb2⟩ := hcol w hw hx
      rw [← hturn w hw] at hb2
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hRC w hw) ?_)) ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
    · set E : Set ℝ := J.edgeAngle '' (J.rightBank.changes : Set ℝ) with hE
      have hEc : E.Countable := J.rightBank.changes.countable_toSet.image _
      filter_upwards [ae_good J.outer, hEc.ae_notMem volume] with θ hθ hθE hmem
      obtain ⟨hθI, hθc⟩ := hθ hmem
      have hθI' : θ ∈ Ioo 0 (2 * π) := hθI
      obtain ⟨y, hy, hyθ⟩ := edge_onto hJ ⟨hθI'.1.le, hθI'.2.le⟩
      have hy0 : y ≠ 0 := by
        intro h; rw [h, he0] at hyθ; linarith [hθI'.1]
      have hy1 : y ≠ 2 * π := by
        intro h; rw [h, edge_two_pi J hJ] at hyθ; linarith [hθI'.2]
      have hyI : y ∈ Ioo 0 (2 * π) :=
        ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
      have hfl : ⌊y / (2 * π)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg hy.1 h2π.le, (div_lt_one h2π).2 hyI.2⟩
      have hyc : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes := by
        rw [hfl, Int.cast_zero, mul_zero, sub_zero]
        exact fun h => hθE ⟨y, h, hyθ⟩
      have hRlim := hright y hyI hyc
      have hrh : AnnularCut.rightHeight p J y = J.outer.boundary.value θ := by
        have h1 : AnnularCut.rightHeight p J y =
            J.rightBank.value (y - fullTurn * (⌊y / fullTurn⌋ : ℤ)) -
              (⌊y / fullTurn⌋ : ℤ) * p.r := rfl
        have h2 : J.rightBank.value y = if y ∈ Ioo 0 fullTurn then
            J.outer.boundary.value (J.edgeAngle y) else 0 := rfl
        rw [h1, show ⌊y / fullTurn⌋ = 0 from hfl, Int.cast_zero, mul_zero, sub_zero,
          zero_mul, sub_zero, h2, if_pos (show y ∈ Ioo 0 fullTurn from hyI), hyθ]
      obtain ⟨δ, hδ, F, hFd, hFq, hsign, hFc, -, hpos⟩ := edge_reflect J hJ y
      rw [← hmdef] at hFd hFq hsign hFc hpos
      set c : ℂ := (m:ℂ) + y * Complex.I with hc
      have han : AnalyticAt ℂ F c := hFd.analyticAt (ball_mem_nhds c hδ)
      have hne : deriv F c ≠ 0 := by
        intro h; rw [h] at hpos; simp at hpos
      have hstr := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hne
      set e := hstr.toOpenPartialHomeomorph F with he
      have hec' : (e : ℂ → ℂ) = F := hstr.toOpenPartialHomeomorph_coe
      have hcs : c ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
      have hFcθ : F c = (θ:ℂ) * Complex.I := by rw [hFc, hyθ]
      have hct : (θ:ℂ) * Complex.I ∈ e.target := by
        have := e.map_source hcs
        rwa [hec', hFcθ] at this
      have hsymm : e.symm ((θ:ℂ) * Complex.I) = c := by
        have := e.left_inv hcs
        rwa [hec', hFcθ] at this
      have hpath : Tendsto (fun t : ℝ => (t:ℂ) + θ * Complex.I) (𝓝[<] 0)
          (𝓝 ((θ:ℂ) * Complex.I)) := by
        have hcp : Continuous fun t : ℝ => (t:ℂ) + θ * Complex.I := by fun_prop
        have h := hcp.tendsto 0
        rw [Complex.ofReal_zero, zero_add] at h
        exact h.mono_left nhdsWithin_le_nhds
      set ws : ℝ → ℂ := fun t => e.symm ((t:ℂ) + θ * Complex.I) with hws
      have hws0 : Tendsto ws (𝓝[<] 0) (𝓝 c) := by
        have h := (e.continuousAt_symm hct).tendsto
        rw [hsymm] at h
        exact h.comp hpath
      have hwsp : ∀ᶠ t in 𝓝[<] (0:ℝ), ws t ∈ strip m ∧
          J.diskLift (ws t) = (t:ℂ) + θ * Complex.I := by
        have h1 : ∀ᶠ t in 𝓝[<] (0:ℝ), ws t ∈ ball c (min δ m) :=
          hws0.eventually (ball_mem_nhds c (lt_min hδ hm))
        have h2 : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), (t:ℂ) + θ * Complex.I ∈ e.target :=
          hpath.eventually (e.open_target.mem_nhds hct)
        filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 h3
        have hF : F (ws t) = (t:ℂ) + θ * Complex.I := by
          have := e.right_inv h2
          rwa [hec'] at this
        have hδ' : ws t ∈ ball c δ := ball_subset_ball (min_le_left _ _) h1
        have hlt : (ws t).re < m := by
          by_contra h
          have := hsign _ hδ' (not_lt.1 h)
          rw [hF] at this
          have h3' : t < 0 := h3
          simp at this
          linarith
        have hgt : 0 < (ws t).re := by
          have h4 : |(ws t - c).re| < m := by
            refine (Complex.abs_re_le_norm _).trans_lt ?_
            rw [← dist_eq_norm]
            exact (mem_ball.1 h1).trans_le (min_le_right _ _)
          have h5 : (ws t - c).re = (ws t).re - m := by simp [hc]
          rw [h5] at h4
          linarith [(abs_lt.1 h4).1]
        have hs : ws t ∈ strip m := ⟨hgt, hlt⟩
        exact ⟨hs, (hFq ⟨hδ', hs⟩).symm.trans hF⟩
      have hwsw : Tendsto ws (𝓝[<] 0) (𝓝[strip m] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hws0, hwsp.mono fun t h => h.1⟩
      have hA : Tendsto (fun t => R (ws t)) (𝓝[<] 0)
          (𝓝 (AnnularCut.rightHeight p J y + AnnularCut.γ p * y)) := hRlim.comp hwsw
      have hBt : Tendsto (fun t => (J.diskLift (ws t)).im - (ws t).im) (𝓝[<] 0)
          (𝓝 (θ - y)) := by
        have h := (tendsto_const_nhds (x := θ) (f := 𝓝[<] (0:ℝ))).sub
          ((Complex.continuous_im.tendsto c).comp hws0)
        have e1 : c.im = y := by simp [hc]
        rw [e1] at h
        refine h.congr' ?_
        filter_upwards [hwsp] with t ht
        simp only [Function.comp, ht.2]
        simp
      have hCt : Tendsto (fun t => J.diskTurn (ws t)) (𝓝[<] 0) (𝓝 0) := by
        obtain ⟨s, hs⟩ := hLt y
        have h := (Complex.continuous_im.tendsto _).comp (hs.comp hwsw)
        rw [Complex.ofReal_im] at h
        refine h.congr' ?_
        filter_upwards [hwsp] with t ht
        exact (hturn _ ht.1).symm
      have hAll := (hA.add (hBt.const_mul (AnnularCut.γ p))).add (hCt.const_mul (chi p.q))
      have hval : AnnularCut.rightHeight p J y + AnnularCut.γ p * y +
          AnnularCut.γ p * (θ - y) + chi p.q * 0 = G (cis θ) := by
        rw [(hGs θ hθI hθc).2, hrh]; ring
      rw [hval] at hAll
      refine hAll.congr' ?_
      filter_upwards [hwsp, hev] with t ht ht'
      have htm : t ∈ Ioo (Real.log a') 0 := ⟨(le_max_left _ _).trans_lt ht'.1, ht'.2⟩
      have h1 : V ((t:ℂ) + θ * Complex.I) = M (ws t) := by
        rw [← ht.2]
        exact hVM _ ht.1
      rw [h1, hMdef]
  have h : Tendsto (fun t : ℝ => αV + κV * t) (𝓝[<] 0)
      (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hla] with t ht using hVI t ht
  have h' : Tendsto (fun t : ℝ => αV + κV * t) (𝓝[<] 0) (𝓝 (αV + κV * 0)) := by
    have hc : Continuous fun t : ℝ => αV + κV * t := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h' h
  rwa [mul_zero, add_zero] at this

theorem pieceMean_aux (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ)
    (ha : a ∈ Ioo (0:ℝ) 1) (htc : testCircle J a) :
    ContinuousOn (fun z => J.physicalMean p (localCoord J.outer.diskChart z))
      (points (diskWin J)) ∧
    Real.circleAverage (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) 0 a =
      J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p := by
  set H : ℂ → ℝ := fun z => J.physicalMean p (localCoord J.outer.diskChart z) with hH
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m := J.modulus with hmdef
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hcontH : ContinuousOn H (points (diskWin J)) := by
    intro u hu
    obtain ⟨G, hG, he⟩ := mean_local p hJ hu
    have h : ContinuousAt (fun z => (G z).re) u :=
      Complex.continuous_re.continuousAt.comp hG.continuousAt
    exact (h.congr he.symm).continuousWithinAt
  refine ⟨hcontH, ?_⟩
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨M, hHM, hMdef, hMh, hMp⟩ := mean_data p hJ
  obtain ⟨L, d0, hd0, hLd, hLe, hLp, hLt, hturn⟩ := log_deriv J hJ
  rw [← hmdef] at hdd hld hle het hHM hMh hMp hLd hLe hLp hLt hturn
  obtain ⟨hreg, hright⟩ := regular_spec p hJ
  set R := J.regularMean p with hR
  obtain ⟨C, hRC⟩ := hreg.2.2.1
  rw [← hmdef] at hRC
  -- the function in the logarithmic coordinate of the disk
  obtain ⟨a', ha', hann⟩ := annulus_sub hJ ha htc
  have hla : Real.log a' < 0 := Real.log_neg ha'.1 (ha'.2.trans ha.2)
  have hlaa : Real.log a' < Real.log a := Real.log_lt_log ha'.1 ha'.2
  have hloga : Real.log a < 0 := Real.log_neg ha.1 ha.2
  set V : ℂ → ℝ := fun v => H (Complex.exp v) with hV
  have hVh : InnerProductSpace.HarmonicOnNhd V {z : ℂ | z.re ∈ Ioo (Real.log a') 0} := by
    intro v hv
    obtain ⟨h1, h2⟩ := exp_annulus ha'.1 hv
    obtain ⟨G, hG, he⟩ := mean_local p hJ (hann _ h1 h2)
    have h : InnerProductSpace.HarmonicAt (fun v => (G (Complex.exp v)).re) v :=
      (AnalyticAt.comp (g := G) (f := Complex.exp) hG analyticAt_cexp).harmonicAt_re
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    have h3 : Tendsto Complex.exp (𝓝 v) (𝓝 (Complex.exp v)) := Complex.continuous_exp.tendsto v
    filter_upwards [h3.eventually he] with w hw
    exact hw.symm
  have hVp : ∀ z ∈ {z : ℂ | z.re ∈ Ioo (Real.log a') 0},
      V (z + (2 * π : ℝ) * Complex.I) = V z := by
    intro z _
    simp only [hV]
    rw [show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_periodic z]
  obtain ⟨FV, κV, hFVd, hFVv, hFVp⟩ := holo_of_harmonic hla hVh hVp
  obtain ⟨αV, hVm⟩ := mean_of_holo hla hFVd hFVp
  have hVI : ∀ x ∈ Ioo (Real.log a') 0,
      ∫ y in (0:ℝ)..2 * π, V (x + y * Complex.I) = αV + κV * x := by
    intro x hx
    rw [← hVm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFVv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo (Real.log a') 0
    simpa using hx
  -- the mean in the annulus
  obtain ⟨FM, κM, hFMd, hFMv, hFMp⟩ := holo_of_harmonic hm hMh hMp
  obtain ⟨αM, hMm⟩ := mean_of_holo hm hFMd hFMp
  have hMI : ∀ x ∈ Ioo 0 m, ∫ y in (0:ℝ)..2 * π, M (x + y * Complex.I) = αM + κM * x := by
    intro x hx
    rw [← hMm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFMv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  -- the collar
  obtain ⟨x1, hx1, B, hcol⟩ := collar hJ hLp hLt hla
  rw [← hmdef] at hx1 hcol
  have hVM : ∀ w ∈ strip m, x1 < w.re →
      (J.diskLift w).re ∈ Ioo (Real.log a') 0 ∧ V (J.diskLift w) = M w := by
    intro w hw hx
    have h1 := (hcol w hw hx).1
    have h2 : (J.diskLift w).re < 0 := by
      have h := (cut_read J hJ (w := w) hw).1
      have h' : ‖J.diskLog w‖ < 1 := by
        have h'' : J.diskLog w ∈ Metric.ball (0:ℂ) 1 := h
        rwa [mem_ball_zero_iff] at h''
      rw [← hle w hw, Complex.norm_exp] at h'
      exact Real.exp_lt_one_iff.1 h'
    refine ⟨⟨h1, h2⟩, ?_⟩
    show H (Complex.exp (J.diskLift w)) = M w
    rw [hle w hw]
    exact hHM w hw
  have hκ1 : κM = κV := by
    set S : Set ℂ := {z : ℂ | z.re ∈ Ioo x1 m} with hS
    have hSs : S ⊆ strip m := fun z hz => ⟨hx1.1.trans hz.1, hz.2⟩
    have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
    have hSc : Convex ℝ S := (convex_Ioo x1 m).linear_preimage Complex.reLm
    have hD : DifferentiableOn ℂ (fun w => FM w - FV (J.diskLift w)) S := by
      refine (hFMd.mono hSs).sub (hFVd.comp (hld.mono hSs) fun w hw => ?_)
      exact (hVM w (hSs hw) hw.1).1
    have hre : ∀ z ∈ S, (FM z - FV (J.diskLift z)).re = 0 := by
      intro z hz
      obtain ⟨h1, h2⟩ := hVM z (hSs hz) hz.1
      rw [Complex.sub_re, ← hFMv z (hSs hz), ← hFVv _ h1, h2, sub_self]
    set w0 : ℂ := (((x1 + m) / 2 : ℝ) : ℂ) with hw0
    have hw0S : w0 ∈ S := by
      show w0.re ∈ Ioo x1 m
      rw [hw0, Complex.ofReal_re]
      exact ⟨by linarith [hx1.2], by linarith [hx1.2]⟩
    have hw1S : w0 + ((2 * π : ℝ) : ℂ) * Complex.I ∈ S := by
      show (w0 + ((2 * π : ℝ) : ℂ) * Complex.I).re ∈ Ioo x1 m
      have : (w0 + ((2 * π : ℝ) : ℂ) * Complex.I).re = w0.re := by simp
      rw [this]; exact hw0S
    have h := const_of_re_const hSo hSc hD hre _ hw1S _ hw0S
    have h1 := hFMp w0 (hSs hw0S)
    have h2 := hFVp (J.diskLift w0) (hVM w0 (hSs hw0S) hw0S.1).1
    rw [lift_add J hJ (hSs hw0S)] at h
    rw [h1, h2] at h
    have h3 : Complex.I * (κM:ℂ) = Complex.I * (κV:ℂ) := by linear_combination h
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h3
  -- the three parts of the mean on a vertical segment
  obtain ⟨FR, κR, hFRd, hFRv, hFRp⟩ := holo_of_harmonic hm hreg.1 (fun z hz => by
    have h := hreg.2.1 z hz
    have hd : deck 1 z = z + ((2 * π : ℝ) : ℂ) * Complex.I := by simp [deck, fullTurn]
    rwa [hd] at h)
  obtain ⟨αR, hRm⟩ := mean_of_holo hm hFRd hFRp
  have hRI : ∀ x ∈ Ioo 0 m, ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I) = αR + κR * x := by
    intro x hx
    rw [← hRm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFRv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  have hsmem (x : ℝ) (hx : x ∈ Ioo 0 m) (y : ℝ) : (x:ℂ) + y * Complex.I ∈ strip m := by
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  have hscont (f : ℂ → ℝ) (hf : ContinuousOn f (strip m)) (x : ℝ) (hx : x ∈ Ioo 0 m) :
      IntervalIntegrable (fun y : ℝ => f (x + y * Complex.I)) volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact hf.comp_continuous (by fun_prop) (hsmem x hx)
  have hζ : DifferentiableOn ℂ (fun w => -Complex.I * (J.diskLift w - w)) (strip m) :=
    (differentiableOn_const _).mul (hld.sub differentiableOn_id)
  obtain ⟨α1, h1m⟩ := mean_of_holo hm hζ (κ := 0) (fun z hz => by
    have h := lift_add J hJ hz
    try simp only
    rw [h, Complex.ofReal_zero, mul_zero, add_zero]
    ring)
  have hLi : DifferentiableOn ℂ (fun w => -Complex.I * L w) (strip m) :=
    (differentiableOn_const _).mul hLd
  obtain ⟨α2, h2m⟩ := mean_of_holo hm hLi (κ := 0) (fun z hz => by
    try simp only
    rw [hLp z hz, Complex.ofReal_zero, mul_zero, add_zero])
  have hsum : ∀ x ∈ Ioo 0 m, αM + κM * x =
      (αR + κR * x) + AnnularCut.γ p * α1 + chi p.q * α2 := by
    intro x hx
    have e1 : ∫ y in (0:ℝ)..2 * π, ((J.diskLift (x + y * Complex.I)).im - y) = α1 := by
      have h := h1m x hx
      rw [zero_mul, add_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp
    have e2 : ∫ y in (0:ℝ)..2 * π, (L (x + y * Complex.I)).im = α2 := by
      have h := h2m x hx
      rw [zero_mul, add_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp
    have i1 : IntervalIntegrable (fun y : ℝ => R (x + y * Complex.I)) volume 0 (2 * π) :=
      hscont R (fun z hz => (hreg.1 z hz).1.continuousAt.continuousWithinAt) x hx
    have i2 : IntervalIntegrable (fun y : ℝ => (J.diskLift (x + y * Complex.I)).im - y)
        volume 0 (2 * π) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      have h : Continuous fun y : ℝ => J.diskLift (x + y * Complex.I) :=
        hld.continuousOn.comp_continuous (by fun_prop) (hsmem x hx)
      exact (Complex.continuous_im.comp h).sub continuous_id
    have i3 : IntervalIntegrable (fun y : ℝ => (L (x + y * Complex.I)).im) volume 0 (2 * π) :=
      hscont (fun w => (L w).im)
        (Complex.continuous_im.comp_continuousOn hLd.continuousOn) x hx
    rw [← hMI x hx, ← hRI x hx, ← e1, ← e2,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i1 (i2.const_mul _),
      ← intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    try simp only
    rw [hMdef, hturn _ (hsmem x hx y)]
    have : ((x:ℂ) + y * Complex.I).im = y := by simp
    rw [this]
  have hκ2 : κM = κR := by
    have h1 := hsum (m / 3) ⟨by linarith, by linarith⟩
    have h2 := hsum (2 * m / 3) ⟨by linarith, by linarith⟩
    have h3 : (κM - κR) * (m / 3) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  -- the slope from the data on the two edges
  set IL : ℝ := ∫ y in (0:ℝ)..2 * π, (AnnularCut.leftHeight p J y + AnnularCut.γ p * y) with hIL
  set IR : ℝ := ∫ y in (0:ℝ)..2 * π, (AnnularCut.rightHeight p J y + AnnularCut.γ p * y) with hIR
  have haesm (x : ℝ) (hx : x ∈ Ioo 0 m) : AEStronglyMeasurable
      (fun y : ℝ => R (x + y * Complex.I)) (volume.restrict (uIoc 0 (2 * π))) :=
    ((hscont R (fun z hz => (hreg.1 z hz).1.continuousAt.continuousWithinAt) x hx).def'
      ).aestronglyMeasurable
  have hL0 : Tendsto (fun x : ℝ => ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I)) (𝓝[>] 0)
      (𝓝 IL) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx using haesm x hx
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      exact Eventually.of_forall fun y _ => hRC _ (hsmem x hx y)
    · set E : Set ℝ := (range fun j : ℤ => J.driver + fullTurn * j) ∪
        (range fun j : ℤ => J.force + fullTurn * j) with hE
      have hEc : E.Countable := (countable_range _).union (countable_range _)
      filter_upwards [hEc.ae_notMem volume] with y hy _
      exact hreg.2.2.2.1 y fun j =>
        ⟨fun h => hy (Or.inl ⟨j, h.symm⟩), fun h => hy (Or.inr ⟨j, h.symm⟩)⟩
  have hRm' : Tendsto (fun x : ℝ => ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I)) (𝓝[<] m)
      (𝓝 IR) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx using haesm x hx
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      exact Eventually.of_forall fun y _ => hRC _ (hsmem x hx y)
    · set E : Set ℝ := ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (J.rightBank.changes : Set ℝ)
        with hE
      have hEc : E.Countable :=
        countable_iUnion fun _ => J.rightBank.changes.countable_toSet.image _
      filter_upwards [hEc.ae_notMem volume] with y hy _
      exact hreg.2.2.2.2 y fun h =>
        hy (mem_iUnion.2 ⟨⌊y / (2 * π)⌋, _, h, by simp only [fullTurn]; ring⟩)
  have hR0 : αR = IL := by
    have h : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[>] 0) (𝓝 IL) := by
      refine hL0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx using hRI x hx
    have h' : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[>] 0) (𝓝 (αR + κR * 0)) := by
      have hc : Continuous fun x : ℝ => αR + κR * x := by fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique h' h
    rwa [mul_zero, add_zero] at this
  have hR1 : αR + κR * m = IR := by
    have h : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[<] m) (𝓝 IR) := by
      refine hRm'.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hm] with x hx using hRI x hx
    have h' : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[<] m) (𝓝 (αR + κR * m)) := by
      have hc : Continuous fun x : ℝ => αR + κR * x := by fun_prop
      exact (hc.tendsto m).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h' h
  have hslope : J.slope p = (IL / (2 * π) - IR / (2 * π)) / m := rfl
  have hκR : κR = -(2 * π) * J.slope p := by
    rw [hslope]
    have h : κR * m = IR - IL := by linear_combination hR1 - hR0
    have h2 : κR = (IR - IL) / m := by
      rw [eq_div_iff hm.ne']; exact h
    rw [h2]
    field_simp
    ring
  -- the value of the disk function
  obtain ⟨G, hGm, ⟨CG, hGC⟩, hGs⟩ := disk_data p (J := J)
  have hVG : αV = ∫ θ in (0:ℝ)..2 * π, G (cis θ) :=
    disk_value p hJ hla (fun z hz => (hVh z hz).1.continuousAt.continuousWithinAt) hVI hRC hright hMdef
      (fun w hw => by simp only [hV]; rw [hle w hw]; exact hHM w hw) hx1 hcol hLt hturn hGs
  have hcirc : ∫ θ in (0:ℝ)..2 * π, H (circleMap 0 a θ) = αV + κV * Real.log a := by
    rw [← hVI _ ⟨hlaa, hloga⟩]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hV, circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log ha.1]
  rw [Real.circleAverage_def, smul_eq_mul, hcirc, diskMean_eq p hGm hGC hGs, ← hVG, Real.log_inv,
    ← hκ1, hκ2, hκR]
  field_simp

end MeanEnd

theorem pieceMean : PieceMean := by
  intro p _ J hJ _ a ha htc
  exact pieceMean_aux p J hJ a ha htc

end IGBlueprint.Root802
