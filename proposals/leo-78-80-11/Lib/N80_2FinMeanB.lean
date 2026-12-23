import IGBlueprint.Lib.N80_2FinMeanA

/-!
# Node 80.2: `pieceMean`, part 2: geometry of the map of a marked cut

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

section MeanGeo
open IGBlueprint.Lib.N79_2

/-! ### Geometry of a marked cut -/

alias mean_chart := chart

lemma strip_shift {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (c : ℝ) :
    w + (c:ℂ) * Complex.I ∈ strip m := by
  have : (w + (c:ℂ) * Complex.I).re = w.re := by simp
  show (w + (c:ℂ) * Complex.I).re ∈ Ioo 0 m
  rw [this]; exact hw

/-- Moving the base point of the strip along the edge. -/
lemma tendsto_shift {m c y : ℝ} :
    Tendsto (fun w : ℂ => w + (c:ℂ) * Complex.I) (𝓝[strip m] ((m:ℂ) + y * Complex.I))
      (𝓝[strip m] ((m:ℂ) + (y + c : ℝ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun w : ℂ => w + (c:ℂ) * Complex.I := by fun_prop
    have h : Tendsto (fun w : ℂ => w + (c:ℂ) * Complex.I) (𝓝 ((m:ℂ) + y * Complex.I))
        (𝓝 ((m:ℂ) + y * Complex.I + c * Complex.I)) := hc.tendsto _
    have e : (m:ℂ) + y * Complex.I + c * Complex.I = (m:ℂ) + (y + c : ℝ) * Complex.I := by
      push_cast; ring
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact strip_shift hw c

variable (J : AnnularCut)

lemma cut_read (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    J.diskLog w ∈ D ∧ J.outer.diskChart (pt (J.diskLog w)) = J.logPoint w ∧
      J.logPoint w ∈ J.region := by
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  have h1 : pt (Complex.exp (w - (J.modulus:ℂ))) ∈ pt '' AnnularCut.ring J.modulus :=
    mem_image_of_mem _ (exp_mem_ringSet hw)
  have h2 : J.logPoint w ∈ J.region := hbij.mapsTo h1
  have hc : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have h3 : ∃ x, x ∈ disc ∧ J.outer.diskChart x = J.logPoint w := hc.surjOn h2.1
  have h4 := Classical.epsilon_spec h3
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hJ.1.1⟩)
  have h5 : pt (value (J.logPoint w)) = J.logPoint w :=
    IGBlueprint.Lib.N79_2.pt_value (fun h => hpole (h ▸ h2.1))
  obtain ⟨u, hu, hx⟩ := h4.1
  have h6 : J.diskLog w = u := by
    show value (InverseOn J.outer.diskChart disc (pt (value (J.logPoint w)))) = u
    rw [h5]
    unfold InverseOn
    rw [← hx]
    rfl
  refine ⟨h6 ▸ hu, ?_, h2⟩
  rw [h6, hx]
  exact h4.2

lemma diskLog_inj (hJ : J.marked) {w w' : ℂ} (hw : w ∈ strip J.modulus)
    (hw' : w' ∈ strip J.modulus) (h : J.diskLog w = J.diskLog w') :
    ∃ j : ℤ, w' = w + ((2 * π * j : ℝ) : ℂ) * Complex.I := by
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  have h1 : J.logPoint w' = J.logPoint w := by
    rw [← (cut_read J hJ hw).2.1, ← (cut_read J hJ hw').2.1, h]
  have h2 := hbij.injOn (mem_image_of_mem _ (exp_mem_ringSet hw'))
    (mem_image_of_mem _ (exp_mem_ringSet hw)) h1
  have h3 : Complex.exp (w' - (J.modulus:ℂ)) = Complex.exp (w - (J.modulus:ℂ)) :=
    OnePoint.coe_injective h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  push_cast
  linear_combination hn

lemma diskLog_periodic (w : ℂ) (j : ℤ) :
    J.diskLog (w + ((2 * π * j : ℝ) : ℂ) * Complex.I) = J.diskLog w := by
  have h : Complex.exp (w + ((2 * π * j : ℝ) : ℂ) * Complex.I - (J.modulus:ℂ)) =
      Complex.exp (w - (J.modulus:ℂ)) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    push_cast; ring
  unfold AnnularCut.diskLog AnnularCut.logPoint
  rw [h]

lemma diskLog_add (w : ℂ) :
    J.diskLog (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.diskLog w := by
  have := diskLog_periodic J w 1
  simpa using this

lemma diskLog_surj (hJ : J.marked) {u : ℂ} (hu : u ∈ points (diskWin J)) :
    ∃ w ∈ strip J.modulus, J.diskLog w = u := by
  have h1 := ((mean_chart J hJ).1 u).1 hu
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  obtain ⟨z', ⟨z, hz, rfl⟩, hz'⟩ := hbij.surjOn h1.2
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
  set w : ℂ := (J.modulus:ℂ) + Complex.log z with hwdef
  have hw : w ∈ strip J.modulus := by
    have hre : w.re = J.modulus + Real.log ‖z‖ := by
      simp [hwdef, Complex.log_re]
    have h2 : -J.modulus < Real.log ‖z‖ := by
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rwa [Real.log_exp] at this
    have h3 : Real.log ‖z‖ < 0 := Real.log_neg hz0 hz.2
    show w.re ∈ Ioo 0 J.modulus
    rw [hre]
    exact ⟨by linarith, by linarith⟩
  have he : Complex.exp (w - (J.modulus:ℂ)) = z := by
    rw [hwdef, add_sub_cancel_left, Complex.exp_log (norm_pos_iff.1 hz0)]
  have hl : J.logPoint w = J.outer.diskChart (pt u) := by
    unfold AnnularCut.logPoint
    rw [he]; exact hz'
  refine ⟨w, hw, ?_⟩
  have h4 := cut_read J hJ hw
  have hc : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have h5 := hc.injOn (show pt (J.diskLog w) ∈ disc from ⟨_, h4.1, rfl⟩)
    (show pt u ∈ disc from ⟨_, h1.1, rfl⟩) (h4.2.1.trans hl)
  exact OnePoint.coe_injective h5

lemma edge_facts (hJ : J.marked) :
    DifferentiableOn ℂ J.diskLog (strip J.modulus) ∧
    (∀ w ∈ strip J.modulus, J.diskLog w ≠ 0 ∧ ‖J.diskLog w‖ < 1) ∧
    DifferentiableOn ℂ J.diskLift (strip J.modulus) ∧
    (∀ w ∈ strip J.modulus, Complex.exp (J.diskLift w) = J.diskLog w) ∧
    Tendsto J.diskLift (𝓝[strip J.modulus] (J.modulus:ℂ)) (𝓝 0) ∧
    Continuous J.edgeAngle ∧ StrictMono J.edgeAngle ∧ J.edgeAngle 0 = 0 ∧
    (∀ y ∈ Ioo 0 (2 * π), J.edgeAngle y ∈ Ioo 0 (2 * π)) ∧
    ∀ y : ℝ, Tendsto J.diskLog (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
      (𝓝 (Complex.exp ((J.edgeAngle y : ℂ) * Complex.I))) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have ho := hJ.1
  have hc : Extended J.outer.diskChart disc J.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hJ.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ J.fill := by
    have h := pt_zero_mem_fill hg J.time
    rw [← hs.1] at h
    exact h
  have h0' : J.outer.diskChart (pt 0) ∉ J.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have hp := pole_not_mem_region (d := J.outer.paths.2) ho.1 (pt 0)
  have hA := stripDisk_props hJ.2.2.2.2.1 hc (show J.region ⊆ J.outer.region from sdiff_subset)
    h0' hp
  have hB := stripDisk_edge hm hJ.2.2.2.2.1 hc (show J.region ⊆ J.outer.region from sdiff_subset)
    h0' hp hJ.2.2.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2.2.2 _ rfl
  have hC := hB.2 J.edgeAngle rfl
  exact ⟨hA.1, fun w hw => ⟨hA.2.1 w hw, hA.2.2 w hw⟩, hB.1.1, hB.1.2.1, hB.1.2.2,
    hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

/-- The reflection of the logarithm of the disk coordinate at the outer edge. -/
lemma edge_reflect (hJ : J.marked) (y : ℝ) :
    ∃ δ > 0, ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball ((J.modulus:ℂ) + y * Complex.I) δ) ∧
      EqOn E J.diskLift (ball ((J.modulus:ℂ) + y * Complex.I) δ ∩ strip J.modulus) ∧
      (∀ v ∈ ball ((J.modulus:ℂ) + y * Complex.I) δ, J.modulus ≤ v.re → 0 ≤ (E v).re) ∧
      E ((J.modulus:ℂ) + y * Complex.I) = (J.edgeAngle y : ℂ) * Complex.I ∧
      (deriv E ((J.modulus:ℂ) + y * Complex.I)).im = 0 ∧
      0 < (deriv E ((J.modulus:ℂ) + y * Complex.I)).re := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hrm {w : ℂ} (hw : w ∈ strip m) : (m:ℂ) - w ∈ strip m := by
    have h1 : ((m:ℂ) - w).re = m - w.re := by simp
    show ((m:ℂ) - w).re ∈ Ioo 0 m
    rw [h1]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hmod (t : ℝ) : Tendsto (fun w => ‖J.diskLog ((m:ℂ) - w)‖)
      (𝓝[strip m] ((t:ℂ) * Complex.I)) (𝓝 1) := by
    have h1 : Tendsto (fun w : ℂ => (m:ℂ) - w) (𝓝[strip m] ((t:ℂ) * Complex.I))
        (𝓝[strip m] ((m:ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_const.sub continuous_id : Continuous fun w : ℂ => (m:ℂ) - w).tendsto
          ((t:ℂ) * Complex.I)
        have e : (m:ℂ) - (t:ℂ) * Complex.I = (m:ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [Pi.sub_apply, id_eq, e] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact hrm hw
    have h2 := ((het (-t)).comp h1).norm
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    exact h2
  have hLd : DifferentiableOn ℂ (fun w => J.diskLift ((m:ℂ) - w)) (strip m) :=
    hld.comp (differentiableOn_id.const_sub _) fun w hw => hrm hw
  obtain ⟨δ, hδ, H, hHd, hHe, hHs, hHb⟩ := left_reflect hm (G := fun w => J.diskLog ((m:ℂ) - w))
    (L := fun w => J.diskLift ((m:ℂ) - w)) hLd (fun w hw => hle _ (hrm hw))
    (fun w hw => (hdn _ (hrm hw)).2) hmod (-y)
  set c : ℂ := (m:ℂ) + y * Complex.I with hc
  have hball {v : ℂ} (hv : v ∈ ball c δ) : (m:ℂ) - v ∈ ball (((-y : ℝ) : ℂ) * Complex.I) δ := by
    rw [mem_ball, dist_eq_norm] at hv ⊢
    have : (m:ℂ) - v - ((-y : ℝ) : ℂ) * Complex.I = -(v - c) := by rw [hc]; push_cast; ring
    rw [this, norm_neg]; exact hv
  set E : ℂ → ℂ := fun v => H ((m:ℂ) - v) with hE
  have hEd : DifferentiableOn ℂ E (ball c δ) :=
    hHd.comp (differentiableOn_id.const_sub _) fun v hv => hball hv
  have hEe : EqOn E J.diskLift (ball c δ ∩ strip m) := by
    intro v hv
    have := hHe ⟨hball hv.1, hrm hv.2⟩
    simp only [sub_sub_cancel] at this
    exact this
  have hcc : (m:ℂ) - c = ((-y : ℝ) : ℂ) * Complex.I := by rw [hc]; push_cast; ring
  have hcb : c ∈ ball c δ := mem_ball_self hδ
  have hHc := hHb (-y) (mem_ball_self hδ)
  have hEc : DifferentiableAt ℂ E c := hEd.differentiableAt (isOpen_ball.mem_nhds hcb)
  have hne : (𝓝[strip m] c).NeBot := neBot_edge hm y
  have hlim : Tendsto J.diskLift (𝓝[strip m] c) (𝓝 (E c)) := by
    refine (hEc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
      with v h1 h2
    exact hEe ⟨h2, h1⟩
  have hea : J.edgeAngle y = (E c).im := by
    show (limUnder (𝓝[strip m] c) J.diskLift).im = _
    rw [hlim.limUnder_eq]
  have hEre : (E c).re = 0 := by
    simp only [hE, hcc]; exact hHc.1
  have hder : deriv E c = -deriv H (((-y : ℝ) : ℂ) * Complex.I) := by
    have := deriv_comp_const_sub H (m:ℂ) c
    rw [hcc] at this
    exact this
  refine ⟨δ, hδ, E, hEd, hEe, fun v hv hvm => ?_, ?_, ?_, ?_⟩
  · refine hHs _ (hball hv) ?_
    have : ((m:ℂ) - v).re = m - v.re := by simp
    rw [this]; linarith
  · apply Complex.ext
    · simp [hEre]
    · simp [hea]
  · rw [hder, Complex.neg_im, hHc.2.1, neg_zero]
  · rw [hder, Complex.neg_re]
    linarith [hHc.2.2]

lemma lift_edge (hJ : J.marked) (y : ℝ) :
    Tendsto J.diskLift (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
      (𝓝 ((J.edgeAngle y : ℂ) * Complex.I)) := by
  obtain ⟨δ, hδ, E, hEd, hEe, -, hEc, -, -⟩ := edge_reflect J hJ y
  have hcb := mem_ball_self (x := (J.modulus:ℂ) + y * Complex.I) hδ
  have h := (hEd.differentiableAt (isOpen_ball.mem_nhds hcb)).continuousAt.tendsto
  rw [hEc] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
    with v h1 h2
  exact hEe ⟨h2, h1⟩

lemma edge_two_pi (hJ : J.marked) : J.edgeAngle (2 * π) = 2 * π := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have h1 : Tendsto J.diskLog (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (Complex.exp ((J.edgeAngle (2 * π) : ℂ) * Complex.I))) := by
    have h := (het (0 + 2 * π)).comp (tendsto_shift (m := J.modulus) (c := 2 * π) (y := 0))
    rw [zero_add] at h
    exact h.congr fun w => diskLog_add J w
  have hne := neBot_edge hm 0
  have h2 := tendsto_nhds_unique h1 (het 0)
  rw [he0, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have h3 : J.edgeAngle (2 * π) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hπ := Real.pi_pos
  have h4 : 0 < J.edgeAngle (2 * π) := by
    have := hem (show (0:ℝ) < 2 * π by positivity)
    rwa [he0] at this
  have h5 : J.edgeAngle (2 * π) ≤ 2 * π := by
    have hclos : (2 * π) ∈ closure (Ioo 0 (2 * π)) := by
      rw [closure_Ioo (by positivity)]
      exact ⟨by positivity, le_refl _⟩
    have hsub : Ioo (0:ℝ) (2 * π) ⊆ J.edgeAngle ⁻¹' Iic (2 * π) := fun y hy => (heI y hy).2.le
    exact closure_minimal hsub (isClosed_Iic.preimage hec) hclos
  have h6 : (0:ℝ) < n := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  have h7 : (n:ℝ) ≤ 1 := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) (show (0:ℝ) < 2 * π by positivity)
    linarith
  have h8 : n = 1 := by
    have a : 0 < n := by exact_mod_cast h6
    have b : n ≤ 1 := by exact_mod_cast h7
    omega
  rw [h3, h8]; simp

/-- Two branches of the logarithm on the strip differ by a constant. -/
lemma log_const {m : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip m))
    (hg : DifferentiableOn ℂ g (strip m))
    (h : ∀ w ∈ strip m, Complex.exp (f w) = Complex.exp (g w)) :
    ∀ w ∈ strip m, ∀ w' ∈ strip m, f w - g w = f w' - g w' := by
  have hd := hf.sub hg
  have hre : ∀ w ∈ strip m, (f w - g w).re = 0 := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h w hw)
    rw [hn]
    simp
  have him : ∀ w ∈ strip m, ∃ k : ℤ, (f w - g w).im = k * (2 * π) := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h w hw)
    refine ⟨n, ?_⟩
    rw [hn]
    simp
  intro w hw w' hw'
  exact const_of_re_const (isOpen_strip m) (convex_strip m) hd hre w hw w' hw'

lemma lift_add (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) =
      J.diskLift w + ((2 * π : ℝ) : ℂ) * Complex.I := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set f : ℂ → ℂ := fun w => J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) with hf
  have hfd : DifferentiableOn ℂ f (strip J.modulus) :=
    hld.comp (differentiableOn_id.add_const _) fun w hw => strip_shift hw _
  have he : ∀ w ∈ strip J.modulus, Complex.exp (f w) = Complex.exp (J.diskLift w) := by
    intro w hw
    rw [hle w hw, hf]
    simp only
    rw [hle _ (strip_shift hw _), diskLog_add]
  have hne := neBot_edge hm 0
  have h1 : Tendsto (fun w => f w - J.diskLift w)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (((2 * π : ℝ) : ℂ) * Complex.I - 0)) := by
    have h2 := (lift_edge J hJ (0 + 2 * π)).comp
      (tendsto_shift (m := J.modulus) (c := 2 * π) (y := 0))
    rw [zero_add, edge_two_pi J hJ] at h2
    refine h2.sub ?_
    simpa using hl0
  have h3 : Tendsto (fun w => f w - J.diskLift w)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (f w - J.diskLift w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact log_const hfd hld he w hw v hv
  have h4 := tendsto_nhds_unique h3 h1
  rw [sub_zero] at h4
  simp only [hf] at h4
  linear_combination h4

lemma lift_deriv_ne (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    deriv J.diskLift w ≠ 0 := by
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_strip J.modulus) w hw
  have hπ := Real.pi_gt_three
  refine QuantumZipper.CA.deriv_ne_zero_of_injOn (U := ball w (min r 1)) isOpen_ball
    (hld.mono ((ball_subset_ball (min_le_left _ _)).trans hsub)) ?_
    (mem_ball_self (lt_min hr one_pos))
  intro a ha b hb hab
  have has := (ball_subset_ball (min_le_left _ _)).trans hsub ha
  have hbs := (ball_subset_ball (min_le_left _ _)).trans hsub hb
  have h1 : J.diskLog a = J.diskLog b := by rw [← hle a has, ← hle b hbs, hab]
  obtain ⟨j, hj⟩ := diskLog_inj J hJ has hbs h1
  have h2 : dist b a < 2 := by
    have h3 := dist_triangle b w a
    have h4 := (mem_ball.1 ha).trans_le (min_le_right r 1)
    have h5 := (mem_ball.1 hb).trans_le (min_le_right r 1)
    rw [dist_comm w a] at h3
    linarith
  have h6 : j = 0 := by
    by_contra h0
    have h7 : (1:ℝ) ≤ |(j:ℝ)| := by
      have := Int.one_le_abs h0
      exact_mod_cast this
    rw [dist_eq_norm, hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h2
    have := mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  rw [h6] at hj
  simpa using hj.symm

lemma lift_deriv_add (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    deriv J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) = deriv J.diskLift w := by
  have h : (fun v => J.diskLift (v + ((2 * π : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝 w]
      fun v => J.diskLift v + ((2 * π : ℝ) : ℂ) * Complex.I := by
    filter_upwards [(isOpen_strip J.modulus).mem_nhds hw] with v hv
    exact lift_add J hJ hv
  have h1 := h.deriv_eq
  rwa [deriv_comp_add_const, deriv_add_const] at h1

/-- At every height of the outer edge the derivative of the logarithm has a positive limit. -/
lemma deriv_edge (hJ : J.marked) (y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (deriv J.diskLift)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (d:ℂ)) := by
  obtain ⟨δ, hδ, E, hEd, hEe, -, -, him, hre⟩ := edge_reflect J hJ y
  set c : ℂ := (J.modulus:ℂ) + y * Complex.I with hc
  have hcb : c ∈ ball c δ := mem_ball_self hδ
  refine ⟨(deriv E c).re, hre, ?_⟩
  have h0 : ((deriv E c).re : ℂ) = deriv E c :=
    Complex.ext (by simp) (by simp [him])
  rw [h0]
  have h1 : ContinuousAt (deriv E) c :=
    ((hEd.analyticOnNhd isOpen_ball).deriv c hcb).continuousAt
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
    with v h2 h3
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_ball.inter (isOpen_strip J.modulus)).mem_nhds ⟨h3, h2⟩] with u hu
  exact hEe hu

/-- A continuous logarithm of the derivative, real on the outer edge. -/
lemma log_deriv (hJ : J.marked) :
    ∃ (L : ℂ → ℂ) (d0 : ℝ), 0 < d0 ∧ DifferentiableOn ℂ L (strip J.modulus) ∧
      (∀ w ∈ strip J.modulus, Complex.exp (L w) * d0 = deriv J.diskLift w) ∧
      (∀ w ∈ strip J.modulus, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w) ∧
      (∀ y : ℝ, ∃ t : ℝ, Tendsto L
        (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (t:ℂ))) ∧
      ∀ w ∈ strip J.modulus, J.diskTurn w = (L w).im := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hdiffd : DifferentiableOn ℂ (deriv J.diskLift) (strip m) := hld.deriv (isOpen_strip m)
  obtain ⟨d0, hd0, hd0t⟩ := deriv_edge J hJ 0
  have hm0 : ((m:ℂ) + (0:ℝ) * Complex.I) = (m:ℂ) := by simp
  rw [← hmdef, hm0] at hd0t
  have hd0' : (d0:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set g : ℂ → ℂ := fun w => deriv J.diskLift w / d0 with hg
  have hgd : DifferentiableOn ℂ g (strip m) := hdiffd.div_const _
  have hg0 : ∀ w ∈ strip m, g w ≠ 0 := fun w hw => div_ne_zero (lift_deriv_ne J hJ hw) hd0'
  have hg1 : Tendsto g (𝓝[strip m] (m:ℂ)) (𝓝 1) := by
    have := hd0t.div_const (d0:ℂ)
    rwa [div_self hd0'] at this
  obtain ⟨L, hLd, hLe, hL0⟩ := exists_strip_lift hm hgd hg0 hg1
  have hLder : ∀ w ∈ strip m, Complex.exp (L w) * d0 = deriv J.diskLift w := by
    intro w hw
    rw [hLe w hw]
    exact div_mul_cancel₀ _ hd0'
  -- the limits on the edge
  have hE : ∀ y : ℝ, ∃ δ > 0, ∃ κ : ℝ, ∀ y' : ℝ, |y' - y| < δ →
      ∃ t : ℝ, Tendsto L (𝓝[strip m] ((m:ℂ) + y' * Complex.I)) (𝓝 ((t:ℂ) + κ * Complex.I)) := by
    intro y
    obtain ⟨δ, hδ, E, hEd, hEe, -, -, him, hre⟩ := edge_reflect J hJ y
    rw [← hmdef] at hEd hEe him hre
    set c : ℂ := (m:ℂ) + y * Complex.I with hc
    have hcb : c ∈ ball c δ := mem_ball_self hδ
    have hEa := hEd.analyticOnNhd isOpen_ball
    have h1 : ContinuousAt (deriv E) c := (hEa.deriv c hcb).continuousAt
    have h2 : ∀ᶠ v in 𝓝 c, v ∈ ball c δ ∧ 0 < (deriv E v).re := by
      refine Filter.Eventually.and (isOpen_ball.mem_nhds hcb) ?_
      exact (Complex.continuous_re.continuousAt.comp h1).eventually (eventually_gt_nhds hre)
    obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.1 h2
    set S : Set ℂ := ball c r ∩ strip m with hS
    have hSo : IsOpen S := isOpen_ball.inter (isOpen_strip m)
    have hSc : Convex ℝ S := (convex_ball c r).inter (convex_strip m)
    set ℓ : ℂ → ℂ := fun v => Complex.log (deriv E v / d0) with hℓ
    have hslit {v : ℂ} (hv : v ∈ ball c r) : deriv E v / d0 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      rw [Complex.div_ofReal_re]
      exact div_pos (hrsub v hv).2 hd0
    have hℓd : DifferentiableOn ℂ ℓ S := fun v hv =>
      (((hEa.deriv v (hrsub v hv.1).1).differentiableAt.div_const _).clog
        (hslit hv.1)).differentiableWithinAt
    have hderiv : ∀ v ∈ S, deriv J.diskLift v = deriv E v := by
      intro v hv
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_ball.inter (isOpen_strip m)).mem_nhds
        ⟨(hrsub v hv.1).1, hv.2⟩] with u hu
      exact (hEe hu).symm
    have hexp : ∀ v ∈ S, Complex.exp (L v) = Complex.exp (ℓ v) := by
      intro v hv
      rw [hLe v hv.2, hℓ]
      simp only
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit hv.1)), hg]
      simp only
      rw [hderiv v hv]
    have hsre : ∀ v ∈ S, (L v - ℓ v).re = 0 := by
      intro v hv
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp v hv)
      rw [hn]
      simp
    have hcS : ∃ v0, v0 ∈ S := by
      have := neBot_edge hm y
      have h3 : S ∈ 𝓝[strip m] c :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)) self_mem_nhdsWithin
      exact Filter.nonempty_of_mem h3
    obtain ⟨v0, hv0⟩ := hcS
    have hconst : ∀ v ∈ S, L v - ℓ v = L v0 - ℓ v0 := fun v hv =>
      const_of_re_const hSo hSc ((hLd.mono inter_subset_right).sub hℓd) hsre v hv v0 hv0
    refine ⟨r, hr, (L v0 - ℓ v0).im, fun y' hy' => ?_⟩
    set c' : ℂ := (m:ℂ) + y' * Complex.I with hc'
    have hc'b : c' ∈ ball c r := by
      rw [mem_ball, dist_eq_norm]
      have : c' - c = ((y' - y : ℝ) : ℂ) * Complex.I := by rw [hc, hc']; push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hy'
    have hne := neBot_edge hm y'
    have hSn : S ∈ 𝓝[strip m] c' :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hc'b)) self_mem_nhdsWithin
    have hEc' : ContinuousAt (deriv E) c' := (hEa.deriv c' (hrsub c' hc'b).1).continuousAt
    obtain ⟨d', hd', hd't⟩ := deriv_edge J hJ y'
    rw [← hmdef, ← hc'] at hd't
    have h4 : Tendsto (deriv J.diskLift) (𝓝[strip m] c') (𝓝 (deriv E c')) := by
      refine (hEc'.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hSn] with v hv
      exact (hderiv v hv).symm
    have h5 : deriv E c' = (d':ℂ) := tendsto_nhds_unique h4 hd't
    have hℓc : ContinuousAt ℓ c' :=
      ((hEc'.div_const _).clog (hslit hc'b))
    have h6 : ℓ c' = (Real.log (d' / d0) : ℂ) := by
      simp only [hℓ, h5]
      rw [← Complex.ofReal_div, Complex.ofReal_log (div_nonneg hd'.le hd0.le)]
    refine ⟨Real.log (d' / d0), ?_⟩
    have h7 : L v0 - ℓ v0 = ((L v0 - ℓ v0).im : ℂ) * Complex.I := by
      apply Complex.ext
      · have := hsre v0 hv0
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self]
        exact this
      · simp
    have h8 := (hℓc.tendsto.mono_left (nhdsWithin_le_nhds (s := strip m))).add_const
      (L v0 - ℓ v0)
    rw [h6] at h8
    rw [← h7]
    refine h8.congr' ?_
    filter_upwards [hSn] with v hv
    rw [← hconst v hv]; ring
  choose δ hδ κ hκ using hE
  have hκlc : IsLocallyConstant κ := by
    refine (IsLocallyConstant.iff_eventually_eq κ).2 fun y => ?_
    filter_upwards [Metric.ball_mem_nhds y (hδ y)] with y' hy'
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have hne := neBot_edge hm y'
    obtain ⟨t1, h1⟩ := hκ y y' hy'
    obtain ⟨t2, h2⟩ := hκ y' y' (by rw [sub_self, abs_zero]; exact hδ y')
    have h3 := congrArg Complex.im (tendsto_nhds_unique h1 h2)
    simpa using h3.symm
  have hκ0 : κ 0 = 0 := by
    have hne := neBot_edge hm 0
    obtain ⟨t1, h1⟩ := hκ 0 0 (by rw [sub_self, abs_zero]; exact hδ 0)
    rw [hm0] at h1 hne
    have h3 := congrArg Complex.im (tendsto_nhds_unique h1 hL0)
    simpa using h3
  have hLt : ∀ y : ℝ, ∃ t : ℝ, Tendsto L (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 (t:ℂ)) := by
    intro y
    obtain ⟨t, ht⟩ := hκ y y (by rw [sub_self, abs_zero]; exact hδ y)
    rw [hκlc.apply_eq_of_preconnectedSpace y 0, hκ0, Complex.ofReal_zero, zero_mul, add_zero] at ht
    exact ⟨t, ht⟩
  have hLper : ∀ w ∈ strip m, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w := by
    intro w hw
    set f : ℂ → ℂ := fun w => L (w + ((2 * π : ℝ) : ℂ) * Complex.I) with hf
    have hfd : DifferentiableOn ℂ f (strip m) :=
      hLd.comp (differentiableOn_id.add_const _) fun w hw => strip_shift hw _
    have he : ∀ w ∈ strip m, Complex.exp (f w) = Complex.exp (L w) := by
      intro w hw
      simp only [hf]
      rw [hLe w hw, hLe _ (strip_shift hw _), hg]
      simp only
      rw [lift_deriv_add J hJ hw]
    have hne := neBot_edge hm 0
    obtain ⟨t, ht⟩ := hLt (0 + 2 * π)
    have h1 : Tendsto (fun w => f w - L w) (𝓝[strip m] ((m:ℂ) + (0:ℝ) * Complex.I))
        (𝓝 ((t:ℂ) - 0)) := by
      refine (ht.comp (tendsto_shift (m := m) (c := 2 * π) (y := 0))).sub ?_
      rw [hm0]; exact hL0
    have h3 : Tendsto (fun w => f w - L w) (𝓝[strip m] ((m:ℂ) + (0:ℝ) * Complex.I))
        (𝓝 (f w - L w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact log_const hfd hLd he w hw v hv
    have h4 := tendsto_nhds_unique h3 h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he w hw)
    have h5 : f w - L w = 0 := by
      have h6 : (f w - L w).re = 0 := by rw [hn]; simp
      have h7 : (f w - L w).im = 0 := by rw [h4]; simp
      exact Complex.ext h6 h7
    exact sub_eq_zero.1 h5
  -- the turn is the imaginary part
  have hturn : ∀ w ∈ strip m, J.diskTurn w = (L w).im := by
    set a : ℂ → ℝ := fun w => (L w).im with ha
    set P : (ℂ → ℝ) → Prop := fun a => Lift J.openStrip J.diskLift a ∧
      Tendsto a (𝓝[J.openStrip] (m:ℂ)) (𝓝 0) with hP
    have hPa : P a := by
      refine ⟨⟨Complex.continuous_im.comp_continuousOn hLd.continuousOn, fun w hw => ?_⟩, ?_⟩
      · have h1 : Complex.exp (L w + (Real.log d0 : ℂ)) = deriv J.diskLift w := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hd0]
          exact hLder w hw
        exact argOf_of_exp (k := 0) h1 (by simp [ha])
      · have := (Complex.continuous_im.tendsto 0).comp hL0
        exact this
    have hPt : P J.diskTurn := Classical.epsilon_spec (p := P) ⟨a, hPa⟩
    have hk : ∀ w ∈ strip m, ∃ k : ℤ, J.diskTurn w - a w = k * (2 * π) := fun w hw =>
      argOf_sub (hPt.1.2 w hw) (hPa.1.2 w hw)
    have hc := const_of_two_pi (convex_strip m).isPreconnected (hPt.1.1.sub hPa.1.1) hk
    intro w hw
    have hne : (𝓝[strip m] (m:ℂ)).NeBot := by
      have := neBot_edge hm 0
      rwa [hm0] at this
    have h1 : Tendsto (fun v => J.diskTurn v - a v) (𝓝[strip m] (m:ℂ)) (𝓝 (0 - 0)) :=
      hPt.2.sub hPa.2
    have h2 : Tendsto (fun v => J.diskTurn v - a v) (𝓝[strip m] (m:ℂ))
        (𝓝 (J.diskTurn w - a w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hc w hw v hv
    have h3 := tendsto_nhds_unique h2 h1
    rw [sub_zero] at h3
    exact sub_eq_zero.1 h3
  exact ⟨L, d0, hd0, hLd, hLder, hLper, hLt, hturn⟩

end MeanGeo

end IGBlueprint.Root802
