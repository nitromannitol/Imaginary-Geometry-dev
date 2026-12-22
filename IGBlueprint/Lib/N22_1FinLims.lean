import IGBlueprint.Lib.N22_1FinPick

/-!
# Node 22.1, uniqueness: the limits along the splittings

`Pick.chi_lim`: under an exit law the proper field at the tests `χ` approaches its conditional
mean. `Pick.xi_lim`: the flat field at the tests `ξ` tends to zero, uniformly in the index.
`Pick.mean_lim`: the proper mean of `χ` tends to the plane mean of `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {e : PlaneRay} {t : ℝ} {φ : TestC}

theorem Adm.admissibleTo_le (h : Adm p V e) {s : ℝ} (hs : s ≤ e.exitTime V) : e.admissibleTo s :=
  ⟨h.geometricTo_le hs, fun a b hab hb => h.2.1.2 a b hab (hb.trans hs)⟩

theorem summ_quarter : ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) < ⊤ :=
  (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tsum_ofReal_lt_top

/-- the index at the record -/
def Pick.i (P : Pick p V O t φ) (k : ℕ) (e : PlaneRay) : ℕ := P.ι k (capRec V t e)

/-- The Green norm in `U` off the trace is at most the one off the trace. -/
theorem green_toW_le (hU : properData U m) (hV : exitWindow V U) (h : Adm p V e) (t : ℝ)
    {χ : TestC} (hχ : tsupport χ ⊆ points U) :
    greenCov (slitU U V t e) (toW U χ) (toW U χ) ≤ greenCov (e.outside (cap V t e)) χ χ := by
  have hA := h.pit (cap_le V t e)
  obtain ⟨A, hA1, hAn, hAne⟩ := h.slit hU hV t
  rw [coe_toW hχ, ← hA1]
  refine gc_mono (A := hA.op) hA.anch hA.ne hAn (fun z hz => ?_) hAne χ
  have hz' : z ∈ slitU U V t e := hA1 ▸ hz
  exact hz'.2

/-- **The proper mean along a splitting tends to the plane mean.** -/
theorem Pick.mean_lim (P : Pick p V O t φ) (hd : MeanDual p) (c : Cuts O U) (hU : properData U m)
    (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O) (h : Adm p V e)
    {M : Fld U} (hM : e.grounded p m (cap V t e) M) :
    Tendsto (fun k => M (toW U (P.χ k (P.i k e)))) atTop
      (𝓝 (c.pm e p (cap V t e) m M φ)) := by
  have hc := cap_le V t e
  have hK : IsClosed (e.trace (cap V t e)) := (h.compact_trace _).isClosed
  have hKF : e.trace (cap V t e) ⊆ closure (points V) := h.trace_subset hV.1 hc
  have hKO : e.trace (cap V t e) ⊆ points O := hKF.trans hVO.2
  have hOU : points O ⊆ points U := subset_closure.trans hO.2.2.2
  obtain ⟨C, hC⟩ := hd hVO.1 (h.admissibleTo_le hc) hKF P.opn P.sub
  obtain ⟨S, hS⟩ := N26_1Fin.exists_source hK hU.2.2.2.2 hM.1.1 (c.plate hKO)
  have hSf : (S : ℂ → ℝ) = e.sourceTerm p (cap V t e) m c.ψ := funext hS
  set L := c.pm e p (cap V t e) m M φ with hL
  have hoff : ∀ k j, tsupport (P.ξ k j) ⊆ e.outside (cap V t e) := fun k j z hz hzK => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [P.opn.mem_nhds (P.sub (hKF hzK))] with w hw using P.zξ k j w hw
  have key : ∀ k, M (toW U (P.χ k (P.i k e))) = L +
      greenCov (points U \ e.trace (cap V t e)) S (toW U (P.χ k (P.i k e))) -
        ∫ z, e.mean p (cap V t e) z * P.ξ k (P.i k e) z := fun k => by
    have h1 := Cuts.pm_split (c := c) hU.1.2 hK hU.2.2.2.2 hKO hM (P.sum k (P.i k e))
      (P.sχ k _) (hoff k _) (P.good e h k).1
    rw [hL, h1, hSf]; ring
  have l1 : Tendsto (fun k => greenCov (points U \ e.trace (cap V t e)) S
      (toW U (P.χ k (P.i k e)))) atTop (𝓝 0) := by
    have hs := N26_1Fin.sv_le (U := U) hK
    have h2 : Tendsto (fun k : ℕ => √(greenCov (points (N26_1Fin.sv U _ hK)) S S) *
        √((1 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).sqrt).const_mul (√(greenCov (points (N26_1Fin.sv U _ hK)) S S))
      rwa [Real.sqrt_zero, mul_zero] at this
    refine squeeze_zero_norm (fun k => ?_) h2
    refine (cs_green hU.1.2 hs S (toW U (P.χ k (P.i k e)))).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact (green_toW_le hU hV h t ((P.sχ k _).trans hOU)).trans (P.good e h k).2.1
  have l2 : Tendsto (fun k => ∫ z, e.mean p (cap V t e) z * P.ξ k (P.i k e) z) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => √(|C| * (1 / 8 : ℝ) ^ k)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)).const_mul |C|).sqrt
      rwa [mul_zero, Real.sqrt_zero] at this
    refine squeeze_zero_norm (fun k => ?_) h2
    refine Real.abs_le_sqrt ((hC _ (P.zξ k (P.i k e))).trans ?_)
    have h3 := P.gξ k (P.i k e)
    have h4 : 0 ≤ greenCov (closure (points V))ᶜ (P.ξ k (P.i k e)) (P.ξ k (P.i k e)) := by
      have hF := h.pit (cap_le V t e)
      have hAn : Anch ⟨(closure (points V))ᶜ, isClosed_closure.isOpen_compl⟩ :=
        hF.anch.mono fun z hz hzK => hz (hKF hzK)
      refine gc_nonneg (A := ⟨(closure (points V))ᶜ, isClosed_closure.isOpen_compl⟩) hAn ?_ _
      by_contra hh
      have h1 : (closure (points V))ᶜ = ∅ := not_nonempty_iff_eq_empty.1 hh
      exact noncompact_univ ℂ (compl_empty_iff.1 h1 ▸ hVO.1)
    have h5 : ((1 : ℝ) / 8) ^ (k + P.i k e) ≤ (1 / 8) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    calc C * _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) h4
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h5) (abs_nonneg _)
  have h5 := (l1.const_add L).sub l2
  rw [add_zero, sub_zero] at h5
  exact h5.congr fun k => (key k).symm

/-- **The proper field approaches its conditional mean along a splitting.** -/
theorem Pick.chi_lim (P : Pick p V O t φ) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {g : ℝ × PlaneRay → Fld U}
    (hg : ∀ φ : Test U, CG J (Rec J V t) (fun x => x.2 φ - g (capRec V t x.1) φ)
        fun x => greenCov (slitU U V t x.1) φ φ) :
    ∀ᵐ x ∂J, Tendsto (fun k => x.2 (toW U (P.χ k (P.i k x.1))) -
      g (capRec V t x.1) (toW U (P.χ k (P.i k x.1)))) atTop (𝓝 0) := by
  have := hJ.1.1
  have hG := rec_le J V t
  have hOU : points O ⊆ points U := subset_closure.trans hO.2.2.2
  have hι : ∀ k, ∃ ι' : ExitPair U → ℕ, Measurable[Rec J V t] ι' ∧
      (fun x => P.i k x.1) =ᵐ[J] ι' := fun k => by
    obtain ⟨f, hf, h⟩ := aesm_rec hJ t (P.mι k)
    exact ⟨f, hf.measurable, h⟩
  choose ι' hι' he using hι
  have h1 := CG.tendsto_zero hG (fun k => CG.glue hG (fun j => hg (toW U (P.χ k j))) (hι' k)) (by
    filter_upwards [ae_all_iff.2 he, ae_adm hJ] with x h1 h2
    refine (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_).trans_lt summ_quarter
    rw [← h1 k]
    exact (green_toW_le hU hV h2 t ((P.sχ k _).trans hOU)).trans (P.good x.1 h2 k).2.1)
  filter_upwards [h1, ae_all_iff.2 he] with x h1 h2
  refine h1.congr fun k => ?_
  rw [← h2 k]

theorem lintegral_flat_zero {Z : Fld ⊤ → ℝ≥0∞} (hZ : Measurable Z)
    (h : ∀ x c, Z (shift x c) = Z x) (hf : ∫⁻ x, Z x ∂wpLaw < ⊤) : ∀ᵐ x ∂flat, Z x < ⊤ := by
  have h1 := ae_lt_top hZ hf.ne
  have hs : MeasurableSet {x | Z x < ⊤} := measurableSet_lt hZ measurable_const
  unfold flat
  rw [ae_map_iff measurable_shift2.aemeasurable hs]
  have h2 : ∀ᵐ y ∂wpLaw.prod (volume : Measure ℝ), Z y.1 < ⊤ := by
    have h3 : ∀ᵐ x ∂(wpLaw.prod (volume : Measure ℝ)).map Prod.fst, Z x < ⊤ :=
      (Measure.quasiMeasurePreserving_fst (μ := wpLaw) (ν := (volume : Measure ℝ))).2.ae_le h1
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [h2] with y hy
  show Z (shift y.1 y.2) < ⊤
  rwa [h]

/-- **Small tests vanish for the flat field, uniformly in the index.** -/
theorem Pick.xi_lim (P : Pick p V O t φ) :
    ∀ᵐ x ∂flat, ∀ ι : ℕ → ℕ, Tendsto (fun k => x (P.ξ k (ι k))) atTop (𝓝 0) := by
  let ζ : ℕ → ℕ → TestC := fun k j => P.ξ k j - mass (P.ξ k j) • unitT
  have hζ : ∀ k j, mass (ζ k j) = 0 := fun k j => (part0 (P.ξ k j)).2
  let Z : ℕ → ℕ → Fld ⊤ → ℝ := fun k j x => x (ζ k j)
  have hZm : ∀ k j, Measurable (Z k j) := fun k j => measurable_distOn_apply _
  have h2 : ∀ k j, ∫⁻ x, ENNReal.ofReal (Z k j x ^ 2) ∂wpLaw ≤
      ENNReal.ofReal ((1 / 8) ^ k * (1 / 8) ^ j) := fun k j => by
    have hh := wpLaw_spec.2
    have hL : HasGaussianLaw (Z k j) wpLaw :=
      hh.gaussian.hasGaussianLaw_eval ⟨ζ k j, hζ k j⟩
    have hvar : Var[Z k j; wpLaw] = planeCov (ζ k j) (ζ k j) := by
      rw [← covariance_self hL.aemeasurable]
      refine (hh.covariance_eq ⟨ζ k j, hζ k j⟩ ⟨ζ k j, hζ k j⟩).trans ?_
      unfold planeCov logCov
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show _ = _
      ring
    have h0 : ∫ x, Z k j x ∂wpLaw = 0 := hh.centered ⟨ζ k j, hζ k j⟩
    rw [variance_of_integral_eq_zero hL.aemeasurable h0] at hvar
    rw [← ofReal_integral_eq_lintegral_ofReal hL.memLp_two.integrable_sq
      (Eventually.of_forall fun g => sq_nonneg _), ← pow_add]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_) (P.vξ k j)
    rw [← hvar]
  have hs : Summable fun k : ℕ => ((1 : ℝ) / 8) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hm2 : ∀ k j, Measurable (fun g => ENNReal.ofReal (Z k j g ^ 2)) := fun k j =>
    ((hZm k j).pow_const 2).ennreal_ofReal
  have h3 : ∫⁻ x, ∑' k, ∑' j, ENNReal.ofReal (Z k j x ^ 2) ∂wpLaw < ⊤ := by
    rw [lintegral_tsum fun k => (Measurable.ennreal_tsum (hm2 k)).aemeasurable]
    simp_rw [lintegral_tsum fun j => (hm2 _ j).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun j => h2 k j).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 8) ^ _ by positivity), ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hs.tsum_ofReal_lt_top hs.tsum_ofReal_lt_top
  have h4 := lintegral_flat_zero (Measurable.ennreal_tsum fun k => Measurable.ennreal_tsum (hm2 k))
    (fun x c => by
      have : ∀ k j, Z k j (shift x c) = Z k j x := fun k j => by
        show shift x c (ζ k j) = x (ζ k j)
        rw [N21_2.shift_apply, hζ, mul_zero, add_zero]
      simp only [this]) h3
  filter_upwards [h4] with x hx ι
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h6 : Tendsto (fun k => ENNReal.ofReal (Z k (ι k) x ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun k => bot_le)
      fun k => ENNReal.le_tsum (f := fun j => ENNReal.ofReal (Z k j x ^ 2)) (ι k)
  have h7 : Tendsto (fun k => Z k (ι k) x ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
    refine this.congr fun k => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h8 := h7.sqrt
  rw [Real.sqrt_zero] at h8
  have h9 : Tendsto (fun k => Z k (ι k) x) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 (h8.congr fun k => Real.sqrt_sq_eq_abs _)
  have h10 : Tendsto (fun k => mass (P.ξ k (ι k))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)).sqrt
    rw [Real.sqrt_zero] at this
    refine squeeze_zero_norm (fun k => ?_) this
    exact Real.abs_le_sqrt ((P.mξ k _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)))
  have h11 := h9.add (h10.mul_const (x unitT))
  rw [zero_mul, add_zero] at h11
  refine h11.congr fun k => ?_
  show x (P.ξ k (ι k) - mass (P.ξ k (ι k)) • unitT) + _ = _
  rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]

end IGBlueprint.Lib.N22_1Fin
