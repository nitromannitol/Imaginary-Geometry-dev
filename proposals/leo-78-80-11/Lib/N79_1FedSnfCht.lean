import IGBlueprint.Lib.N79_1FedCod
import IGBlueprint.Lib.N79_1FedCha
import IGBlueprint.Lib.N79_1FedZcp

/-!
# Second line of node 79.1: the chart for the constant `refC p + p.d`

`IsChS`: `N79_1Fed.IsCht` with the constant of the second line. `chart_two`: `N79_1Fed.chartStep` for this constant. The other lemmas are those of the first line which use the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N24_2Fin (rechart_congr)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- `Υ` reads the cap of the opening `o` at the time `s` of the radial driver `r.W` near the real point `x₀` in the coordinate of the edge:
the point `z` of the cap is the point `-iΥ(z)` of the strip. The last clause is the change of the field. -/
structure IsChS (p : PairParameters) (I : AnnularCut) (r : Radial) (s : ℝ≥0) (o : Opening) (Υ : ℂ → ℂ) (x₀ δ : ℝ) : Prop where
  cht : Cht Υ x₀ δ
  sub : ∀ z ∈ ball (x₀ : ℂ) δ, ‖z‖ < o.R
  read : ∀ z ∈ ball (x₀ : ℂ) δ, 0 < z.im → -Complex.I * Υ z ∈ I.openStrip ∧ stubMap I (-Complex.I * Υ z) = r.inv s (o.f z) ∧
    refArg I (-Complex.I * Υ z) = (radialCoverInv r.W s (capT o z)).re
  field : ∀ c ε : ℝ, 0 < ε → 2*ε < min π I.modulus → (∀ ζ : ℂ, ‖ζ + c‖ < 2*ε → ζ ∈ Υ '' ball (x₀ : ℂ) δ) →
    ∃ (Φ : ℂ → ℂ) (a : ℂ → ℝ), Back Υ Φ a x₀ δ c ε ∧ ∀ φ : DiskField, readHalf p I c ε φ =
      coordField (halfDisc c ε) Φ a (chi p.q) (o.localField p.q 0 (refC p + p.d) (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ))

section Field

variable {p : PairParameters} {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d C : ℝ} {o : Opening} {r : Radial} {s : ℝ≥0} {Υ : ℂ → ℂ}
  {x₁ δ c ε : ℝ} {A : ℂ → ℝ}

/-- `Lk.field` for any constant. -/
theorem lk_field (L : Lk I J N α d o r.W s Υ x₁ δ) (hs : o.a.strength p.q = (refWord p I).strength p.q)
    (hcal : o.calibration p.q 0 C = 0) (a1 : ContinuousOn A (ball (x₁ : ℂ) δ)) (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Υ z))
    (a3 : ∀ t : ℝ, |t - x₁| < δ → A t = 0) (hε : 0 < ε) (hc : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x₁ : ℂ) δ) (φ : DiskField) :
    readHalf p I c ε φ = coordField (halfDisc c ε) (bk Υ x₁ δ) (fun ζ => -A (bk Υ x₁ δ ζ)) (chi p.q)
      (o.localField p.q 0 C (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ)) := by
  have hR := L.val.2.1
  have hW := RadSew.contW L.gen.cont s
  have hlt : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ => ⟨(mem_hd.1 hζ).1, by linarith [(mem_hd.1 hζ).2]⟩
  have hin : ∀ ζ ∈ points (halfDisc c ε), bk Υ x₁ δ ζ ∈ ball (x₁ : ℂ) δ ∧ 0 < (bk Υ x₁ δ ζ).im ∧ Υ (bk Υ x₁ δ ζ) = ζ := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := bk_spec L.good hc (hlt ζ hζ).2
    exact ⟨h1, L.good.low _ h1 (by rw [h2]; exact (hlt ζ hζ).1), h2⟩
  -- the inverse of the chart
  have f1 : DifferentiableOn ℂ (bk Υ x₁ δ) (points (halfDisc c ε)) := fun ζ hζ =>
    (bk_spec L.good hc (hlt ζ hζ).2).2.2.differentiableAt.differentiableWithinAt
  have f2 : InjOn (bk Υ x₁ δ) (points (halfDisc c ε)) := fun a ha b hb e => by rw [← (hin a ha).2.2, ← (hin b hb).2.2, e]
  have f3 : MapsTo (bk Υ x₁ δ) (points (halfDisc c ε)) (points (hCap (2 * o.R))) := fun ζ hζ =>
    cap_pts.2 ⟨(hin ζ hζ).2.1, by linarith [L.sub _ (hin ζ hζ).1]⟩
  have f4 : ContinuousOn (fun ζ => -chi p.q * -A (bk Υ x₁ δ ζ)) (points (halfDisc c ε)) :=
    continuousOn_const.mul (a1.comp f1.continuousOn fun ζ hζ => (hin ζ hζ).1).neg
  -- the opening
  have hcapB : points (hCap (2 * o.R)) ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => mem_ball_zero_iff.2 (by linarith [(cap_pts.1 hz).2])
  have hconf := N24_1.opening_full_disk o (im_pos L.val)
  have hcapH : points (hCap (2 * o.R)) ⊆ points hWin := fun z hz => (cap_pts.1 hz).1
  have g1 : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := hconf.1.mono hcapH
  have g2 : InjOn o.f (points (hCap (2 * o.R))) := hconf.2.injOn.mono hcapH
  have g3 : MapsTo o.f (points (hCap (2 * o.R))) (points dWin) := hconf.2.mapsTo.mono_left hcapH
  have g4 : ContinuousOn (fun z => o.correction p.q 0 z - o.calibration p.q 0 C) (points (hCap (2 * o.R))) :=
    ((N24_1.continuousOn_correction o hR L.val.2.2.1 p.q 0).mono hcapB).sub continuousOn_const
  -- the inverse radial map
  obtain ⟨l1, -, -⟩ := N21_1Pair.radialInv_logDeriv_spec hW
  obtain ⟨m1, -, -⟩ := logRatio_radialInv hW
  have h1 : DifferentiableOn ℂ (r.inv s) (points dWin) := by rw [disk_pts]; exact radialInv_differentiableOn hW
  have h2 : InjOn (r.inv s) (points dWin) := by rw [disk_pts]; exact RadGen.injOn_radialInv hW
  have h3 : MapsTo (r.inv s) (points dWin) (points dWin) := by
    rw [disk_pts]
    intro z hz
    have h5 := (L.gen.gen0 s).2.2.1.mapsTo hz
    rw [(L.gen.gen0 s).2.2.2.2.2] at h5
    exact (connectedComponentIn_subset _ _ h5).1
  have h4 : ContinuousOn (fun z => (refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) z).im -
      chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) z).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) z).re) (points dWin) := by
    rw [disk_pts]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn m1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn m1.continuousOn))
  have e1 := N4_6FieldCompose.pullAdd_comp h1 h2 h3 h4 g1 g2 g3 g4 φ
  have e2 := N4_6FieldCompose.pullAdd_comp (h1.comp g1 g3) (h2.comp g2 g3) (h3.comp g3)
    ((h4.comp g1.continuousOn g3).add g4) f1 f2 f3 f4 φ
  unfold readHalf coordField Opening.localField Radial.rechart
  simp only at e1 e2 ⊢
  rw [e1]
  refine Eq.trans ?_ e2.symm
  refine N79_1PosSta.pull_congr (fun ζ hζ => ?_) (fun ζ hζ => ?_) φ
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    have h5 := (L.read b1 b2).2.2.1
    rw [b3] at h5; exact h5
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    have h5 := (L.read b1 b2).2.2.2
    have h6 := L.turning a1 a2 (a3 x₁ (by simpa using L.good.cht.pos)) b1 b2
    rw [b3] at h5 h6
    set z := bk Υ x₁ δ ζ with hz
    have hfD := f_disc L.val b2
    have h7 : (radialCoverInv r.W s (capT o z)).re = (o.lift z).im + (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).im := by
      have h8 : logRatio D (r.inv s) (-(s : ℝ)) (o.f z) = radialCoverLog r.W s (o.f z) := N45_1Fin.logRatio_cover L.gen s hfD
      rw [h8, ← cap_re]
      unfold radialCoverInv
      rw [cap_exp L.val (L.ball3 b1)]
      simp
    have h9 : (logDeriv D (r.inv s) (-(s : ℝ)) (o.f z)).im = (logDeriv D (radialInv r.W s) (-(s : ℝ)) (o.f z)).im := rfl
    show (refWord p I).strength p.q * refArg I (-Complex.I * ζ) - chi p.q * refTurn I (-Complex.I * ζ) + π * chi p.q / 2 =
      ((refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).im -
        chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) (o.f z)).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).re +
        (o.correction p.q 0 z - o.calibration p.q 0 C)) + -chi p.q * -A z
    rw [hcal, h5, h7, h9]
    unfold Opening.correction
    rw [hs]
    linear_combination (-chi p.q) * h6

end Field

/-- **The chart between a cap and a half disc of the edge.** -/
theorem chart_two {p : PairParameters} {I : AnnularCut} (hI : I.marked) (ht : TipRead I) {r : Radial} {s : ℝ≥0} {o : Opening} (hA : AllGen r.W) (hv : o.valid)
    (hs : o.a.strength p.q = (refWord p I).strength p.q) (hcal : o.calibration p.q 0 (refC p + p.d) = 0) {x₁ : ℝ} (hx : |x₁| < o.R)
    (hr : ∀ᶠ x : ℝ in 𝓝 x₁, (radialCoverInv r.W s (capT o x)).im = 0) : ∃ (Υ : ℂ → ℂ) (δ : ℝ), IsChS p I r s o Υ x₁ δ := by
  obtain ⟨J, N, α, d, Υ, δ, L⟩ := exists_link hI ht hA hv hx hr
  obtain ⟨A, a1, a2, a3⟩ := exists_turn L.good
  exact ⟨Υ, δ, L.good.cht, L.sub, fun z hz h => (L.read hz h).2, fun c ε hε _ hc =>
    ⟨_, _, exists_back L.good a1 a2 a3 hε hc, lk_field L hs hcal a1 a2 a3 hε hc⟩⟩

variable {p : PairParameters} {I : AnnularCut} {r r' : Radial} {s D τ : ℝ≥0} {o : Opening} {Υ Φ : ℂ → ℂ} {x x' x₀ x₁ δ δ' ε T t₁ t₂ : ℝ} {α : ℝ → ℝ}
  {A : Curve} {Pt : ℝ≥0 → ℂ} {a : ℂ → ℝ}

/-- **The boundary values of the chart.** -/
theorem cht_valS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hv : o.valid) (hc : IsChS p I r s o Υ x₀ δ)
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

/-- A chart on a smaller disc. -/
theorem IsChS.shrink (h : IsChS p I r s o Υ x₀ δ) (h0 : 0 < δ') (hd : |x₁ - x₀| + δ' ≤ δ) : IsChS p I r s o Υ x₁ δ' where
  cht := ⟨h0, h.cht.diff.mono (ball_sub hd), h.cht.inj.mono (ball_sub hd),
    fun x hx => h.cht.real x (by have := abs_sub_le x x₁ x₀; linarith), fun z hz => h.cht.up z (ball_sub hd hz)⟩
  sub z hz := h.sub z (ball_sub hd hz)
  read z hz := h.read z (ball_sub hd hz)
  field c ε h1 h2 h3 := by
    obtain ⟨Φ, a, hB, hf⟩ := h.field c ε h1 h2 fun ζ hζ => image_mono (ball_sub hd) (h3 ζ hζ)
    exact ⟨Φ, a, ⟨h1, h3, fun z hz => hB.left z (ball_sub hd hz), hB.lift, hB.zero⟩, hf⟩

/-- **The chart reads the path.** -/
theorem chart_pathS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hz : 0 < o.z.im) (hP : Rp I x r A τ Pt) (hn : NearAll o r s D)
    (hc : IsChS p I r s o Υ x' δ') (hT : 0 < T) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (hD : T * t₂ ≤ D) (hτ : s + T * t₂ ≤ τ)
    (hin : ∀ u ∈ Icc t₁ t₂, zP o r s (T * u).toNNReal ∈ ball (x' : ℂ) δ') (hcont : ContinuousOn (fun u : ℝ => zP o r s (T * u).toNNReal) (Icc t₁ t₂)) :
    EqOn (fun u : ℝ => -Complex.I * Υ (zP o r s (T * u).toNNReal)) (fun u : ℝ => Pt (s + (T * u).toNNReal)) (Icc t₁ t₂) := by
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  have htimes : ∀ u ∈ Icc t₁ t₂, 0 ≤ T * u ∧ (T * u).toNNReal ≤ D ∧ s + (T * u).toNNReal ≤ τ := fun u hu => by
    have a : 0 ≤ T * u := mul_nonneg hT.le (h0.trans hu.1)
    have b : T * u ≤ T * t₂ := mul_le_mul_of_nonneg_left hu.2 hT.le
    refine ⟨a, Real.toNNReal_le_iff_le_coe.2 (b.trans hD), ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ a]; linarith
  set E : Set ℝ := {u | u ∈ Icc t₁ t₂ ∧ ‖radialTip (r.rest s).W (T * u).toNNReal‖ < 1} with hE
  have h1 : EqOn (fun u : ℝ => -Complex.I * Υ (zP o r s (T * u).toNNReal)) (fun u : ℝ => Pt (s + (T * u).toNNReal)) E := by
    rintro u ⟨hu, hu1⟩
    obtain ⟨a1, a2, a3⟩ := htimes u hu
    set v := (T * u).toNNReal
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hn v a2
    have him : 0 < (radialCoverTip (r.rest s).W v).im := by
      rw [tip_norm (fun t => N23_1.radialCoverTip_exp hS.cont (hS.gen0 t))] at hu1
      by_contra h
      have := Real.one_le_exp (show 0 ≤ -(radialCoverTip (r.rest s).W v).im by linarith)
      linarith
    obtain ⟨c1, c2⟩ := tip_after hA (s := s) v
    have hzim : 0 < (zP o r s v).im := by
      refine (norm_f_iff hz (fun h => ?_)).1 (by rw [b4]; exact hu1)
      have h3 : zP o r s v = star o.z := sub_eq_zero.1 h
      have h4 : (zP o r s v).im = -o.z.im := by rw [h3]; exact Complex.conj_im _
      linarith
    obtain ⟨d1, d2, d3⟩ := hc.read _ (hin u hu) hzim
    have hn1 : ‖radialTip r.W (s + v)‖ < 1 := by
      rw [tip_norm (fun t => N23_1.radialCoverTip_exp hA.cont (hA.gen0 t))]
      exact Real.exp_lt_one_iff.2 (by linarith [c2 him])
    obtain ⟨e1, e2, e3⟩ := hP.ins _ a3 (hP.bd _ a3 hn1)
    refine strip_point hI ht d1 e1 ?_ ?_
    · rw [d2, b4, c1, e2]
    · rw [d3, b5, ← tip_step hA, e3]
  refine h1.of_subset_closure ?_ ?_ (fun u hu => hu.1) ?_
  · exact continuousOn_const.mul (hc.cht.diff.continuousOn.comp hcont hin)
  · refine hP.cont.comp (f := fun u : ℝ => s + (T * u).toNNReal) (by fun_prop) fun u hu => ⟨zero_le, (htimes u hu).2.2⟩
  · have hD0 : 0 < D := by
      have : 0 < T * t₂ := mul_pos hT (h0.trans_lt h12)
      exact_mod_cast this.trans_le hD
    rw [← closure_Ioo h12.ne]
    refine closure_minimal (fun u hu => ?_) isClosed_closure
    obtain ⟨a1, a2, a3⟩ := htimes u (Ioo_subset_Icc_self hu)
    set k : ℝ≥0 → ℝ := fun v => (v : ℝ) / T with hk
    have hkc : Continuous k := NNReal.continuous_coe.div_const _
    have hku : k (T * u).toNNReal = u := by
      show ((T * u).toNNReal : ℝ) / T = u
      rw [Real.coe_toNNReal _ a1]; field_simp
    have hd := dense_in hS hD0 (⟨zero_le, a2⟩ : (T * u).toNNReal ∈ Icc 0 D)
    have hO : IsOpen (k ⁻¹' Ioo t₁ t₂) := isOpen_Ioo.preimage hkc
    have h2 := hO.inter_closure ⟨show k _ ∈ Ioo t₁ t₂ by rw [hku]; exact hu, hd⟩
    rw [← hku]
    refine map_mem_closure hkc h2 ?_
    rintro v ⟨hv1, -, hv2⟩
    refine ⟨Ioo_subset_Icc_self hv1, ?_⟩
    have : (T * k v).toNNReal = v := by
      show (T * ((v : ℝ) / T)).toNNReal = v
      rw [mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]
    rw [this]; exact hv2

/-- The field in the coordinate of the edge is read in the cap. -/
theorem coord_restS (hv : o.valid) (hc : IsChS p I r s o Υ x₀ δ) {c σ : ℝ} (hB : Back Υ Φ a x₀ δ c ε) (g : HField) :
    coordField (halfDisc c ε) Φ a σ (restrictField (hCap (2*o.R)) g) = coordField (halfDisc c ε) Φ a σ g := by
  obtain ⟨g1, g2, g3⟩ := N79_1FedCon.back_conf hc.cht hB
  have hsub : ∀ ζ ∈ points (halfDisc c ε), ‖ζ + c‖ < 2 * ε ∧ 0 < ζ.im := fun ζ hζ => by
    have := N79_1FedCon.mem_disc.1 hζ
    exact ⟨by linarith [this.2, hB.pos], this.1⟩
  have hR := hv.2.1
  have hmap : MapsTo Φ (points (halfDisc c ε)) (points (hCap (2*o.R))) := fun ζ hζ => by
    obtain ⟨z, hz, e⟩ := hB.cov ζ (hsub ζ hζ).1
    have h4 : Φ ζ = z := by rw [← e]; exact hB.left z hz
    have h5 := hc.sub z hz
    refine N24_1Fin.mem_hCap.2 ⟨g3 ζ (hsub ζ hζ).1 (hsub ζ hζ).2, ?_⟩
    rw [h4]; linarith
  have hac : ContinuousOn (fun ζ => -σ * a ζ) (points (halfDisc c ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => N79_1FedCon.mem_disc.2 ⟨(hsub ζ hζ).2, (hsub ζ hζ).1⟩)
  exact N27_1.pullAdd_restrict_input (fun z hz => (N24_1Fin.mem_hCap.1 hz).1) (g1.mono fun ζ hζ => (hsub ζ hζ).1)
      (g2.mono fun ζ hζ => (hsub ζ hζ).1) hmap hac g

theorem same_chart (h : Same r r' s) (hc : IsChS p I r s o Υ x δ) : IsChS p I r' s o Υ x δ where
  cht := hc.cht
  sub := hc.sub
  read z hz h0 := by rw [← h.inv, ← h.cover]; exact hc.read z hz h0
  field c ε h1 h2 h3 := by
    obtain ⟨Φ, a, hB, hf⟩ := hc.field c ε h1 h2 h3
    exact ⟨Φ, a, hB, fun φ => by rw [← rechart_congr h.inv]; exact hf φ⟩

end IGBlueprint.Lib.N79_1FedSnf
