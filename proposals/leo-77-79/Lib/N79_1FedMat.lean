import IGBlueprint.Lib.N79_1FedSid

/-!
# `follows_edge` of node 79.1: the data match at a fresh contact

`cht_val`: the boundary values of the chart. `const_near`: near a real point of the cap which is not read into the earlier path, the data of
the word of the opening and the data of the inner edge are one constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

variable {p : PairParameters} {I : AnnularCut} {r : Radial} {s : ℝ≥0} {o : Opening} {Υ : ℂ → ℂ} {x₀ x₁ δ : ℝ} {α : ℝ → ℝ}

theorem offT_iff (hx : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) (b : ℂ) :
    OffT r s b ↔ ∀ u ≤ s, Complex.exp (Complex.I * b) ≠ radialTip r.W u := by
  refine ⟨fun h u hu e => ?_, fun h u hu k e => h u hu ?_⟩
  · rw [← hx] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine h u hu n (mul_left_cancel₀ Complex.I_ne_zero ?_)
    rw [hn]; ring
  · rw [e, ← hx, mul_add, Complex.exp_add, show Complex.I * (k * (2 * π)) = k * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem capT_cont (hv : o.valid) : ContinuousOn (capT o) (ball (0 : ℂ) (3 * o.R)) :=
  continuousOn_const.mul (N24_1.opening_log_specs o hv.2.1 hv.2.2.1).1.1.continuousOn

theorem capT_exp (hv : o.valid) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 * o.R)) : Complex.exp (Complex.I * capT o z) = o.f z := by
  unfold capT
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  exact (N24_1.opening_log_specs o hv.2.1 hv.2.2.1).1.2.2 z hz

theorem capT_real (hv : o.valid) {x : ℝ} (hx : |x| < 3 * o.R) : capT o x = ((o.lift x).im : ℂ) := by
  have h := (N24_1.opening_real_arguments o hv.2.1 hv.2.2.1 x (abs_lt.1 hx)).1
  unfold capT
  refine Complex.ext ?_ ?_ <;> simp [h]

theorem capT_im (hv : o.valid) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 * o.R)) (h0 : 0 < z.im) : 0 ≤ (capT o z).im := by
  have hzp : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have h1 : o.f z ∈ points dWin := (N24_1.opening_full_disk o hzp).2.1 h0
  have h2 : ‖o.f z‖ < 1 := by
    have : o.f z ∈ interior (ball (0 : ℂ) 1) := h1
    rw [isOpen_ball.interior_eq] at this; exact mem_ball_zero_iff.1 this
  rw [← capT_exp hv hz, Complex.norm_exp] at h2
  have h3 : (Complex.I * capT o z).re = -(capT o z).im := by simp
  rw [h3] at h2
  by_contra h
  exact absurd h2 (not_lt.2 (by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)))

/-- **The boundary values of the chart.** -/
theorem cht_val (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hv : o.valid) (hc : IsCht p I r s o Υ x₀ δ)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) {x : ℝ} (hx : |x - x₀| < δ) :
    radialCoverInv r.W s (capT o x) = α (-(Υ x).re) := by
  have hxb : (x : ℂ) ∈ ball (x₀ : ℂ) δ := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx
  have hR := hv.2.1
  have hsub : ball (x₀ : ℂ) δ ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hc.sub z hz]
  have hne : (𝓝[H ∩ ball (x₀ : ℂ) δ] (x : ℂ)).NeBot := by
    rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)), ← mem_closure_iff_nhdsWithin_neBot]
    show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  set l := 𝓝[H ∩ ball (x₀ : ℂ) δ] (x : ℂ) with hl
  have hmem : ∀ᶠ z in l, 0 < z.im ∧ z ∈ ball (x₀ : ℂ) δ := self_mem_nhdsWithin
  have h1 : Tendsto (fun z => -Complex.I * Υ z) l (𝓝[I.openStrip] (((-(Υ x).re : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun z hz => (hc.read z hz.2 hz.1).1⟩
    have e : (((-(Υ x).re : ℝ) : ℂ) * Complex.I) = -Complex.I * Υ x := by
      have := hc.cht.real x hx
      refine Complex.ext ?_ ?_ <;> simp [this]
    rw [e]
    exact (continuousOn_const.mul hc.cht.diff.continuousOn x hxb).mono_left (nhdsWithin_mono _ inter_subset_right)
  obtain ⟨hcI, -, hmI, -, -, heI, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 s)
  have hcl : ContinuousOn (fun z => radialCoverInv r.W s (capT o z)) ({z | 0 ≤ (capT o z).im} ∩ ball (0 : ℂ) (3 * o.R)) :=
    hcI.comp ((capT_cont hv).mono inter_subset_right) fun z hz => hz.1
  have hxim : (capT o x).im = 0 := by
    rw [capT_real hv (by have := hc.sub x hxb; rw [Complex.norm_real] at this; exact lt_trans this (by linarith)), Complex.ofReal_im]
  have h2 : Tendsto (fun z => radialCoverInv r.W s (capT o z)) l (𝓝 (radialCoverInv r.W s (capT o x))) := by
    refine (hcl x ⟨hxim.ge, hsub hxb⟩).mono_left (nhdsWithin_mono _ fun z hz => ⟨capT_im hv (hsub hz.2) hz.1, hsub hz.2⟩)
  have h3 : Tendsto (fun z => (radialCoverInv r.W s (capT o z)).re) l (𝓝 (α (-(Υ x).re))) :=
    ((hα _).comp h1).congr' (hmem.mono fun z hz => (hc.read z hz.2 hz.1).2.2)
  have h4 : Tendsto (fun z => Real.exp (-(radialCoverInv r.W s (capT o z)).im)) l (𝓝 1) := by
    refine (((ref_read I hI ht).2.2.2.2.2.2.1 _).comp h1).congr' (hmem.mono fun z hz => ?_)
    show ‖stubMap I (-Complex.I * Υ z)‖ = _
    rw [(hc.read z hz.2 hz.1).2.1, ← capT_exp hv (hsub hz.2)]
    show ‖radialInv r.W s _‖ = _
    rw [← heI _ (capT_im hv (hsub hz.2) hz.1), Complex.norm_exp]
    simp
  have h5 : Tendsto (fun z => Real.exp (-(radialCoverInv r.W s (capT o z)).im)) l (𝓝 (Real.exp (-(radialCoverInv r.W s (capT o x)).im))) :=
    (Real.continuous_exp.tendsto _).comp (((Complex.continuous_im.tendsto _).comp h2).neg)
  have h6 := tendsto_nhds_unique h5 h4
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]; exact tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp h2) h3
  · rw [Complex.ofReal_im]
    have := Real.exp_eq_one_iff _ |>.1 h6
    linarith

/-- An injective real function whose values are angles of one closed arc has its middle value inside. -/
theorem arc_open {f : ℝ → ℝ} (hanti : StrictAnti α) {l u : ℝ} (hd : 0 < δ) (hf : ContinuousOn f {x | |x - x₁| < δ})
    (hi : InjOn f {x | |x - x₁| < δ}) (h : ∀ᶠ x in 𝓝 x₁, α (-f x) ∈ Icc l u) :
    ∃ η > 0, ∀ y, |y + f x₁| < η → α y ∈ Ioo l u := by
  obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 h
  set a := min (e/2) (δ/2) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have hsub : Icc (x₁ - a) (x₁ + a) ⊆ {x | |x - x₁| < δ} := fun x hx => by
    show |x - x₁| < δ
    have := min_le_right (e/2) (δ/2)
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hin : ∀ x ∈ Icc (x₁ - a) (x₁ + a), α (-f x) ∈ Icc l u := fun x hx => hes (by
    have := min_le_left (e/2) (δ/2)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have m1 : x₁ - a ∈ Icc (x₁ - a) (x₁ + a) := ⟨le_rfl, by linarith⟩
  have m2 : x₁ + a ∈ Icc (x₁ - a) (x₁ + a) := ⟨by linarith, le_rfl⟩
  have m0 : x₁ ∈ Icc (x₁ - a) (x₁ + a) := ⟨by linarith, by linarith⟩
  have key : ∀ c d : ℝ, c < f x₁ → f x₁ < d → α (-c) ∈ Icc l u → α (-d) ∈ Icc l u → ∃ η > 0, ∀ y, |y + f x₁| < η → α y ∈ Ioo l u := by
    intro c d hc hd h1 h2
    refine ⟨min (f x₁ - c) (d - f x₁), lt_min (by linarith) (by linarith), fun y hy => ?_⟩
    have a1 := (abs_lt.1 (hy.trans_le (min_le_left _ _)))
    have a2 := (abs_lt.1 (hy.trans_le (min_le_right _ _)))
    exact ⟨h1.1.trans_lt (hanti (by linarith [a1.2])), (hanti (by linarith [a2.1])).trans_le h2.2⟩
  rcases (hf.mono hsub).strictMonoOn_of_injOn_Icc' (by linarith) (hi.mono hsub) with hm | hm
  · exact key _ _ (hm m1 m0 (by linarith)) (hm m0 m2 (by linarith)) (hin _ m1) (hin _ m2)
  · exact key _ _ (hm m0 m2 (by linarith)) (hm m1 m0 (by linarith)) (hin _ m2) (hin _ m1)

end IGBlueprint.Lib.N79_1Fed
