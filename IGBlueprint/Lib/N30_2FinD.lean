import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N25_1FinCutK
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N25_3FinHarm
import IGBlueprint.Lib.N25_5FinMoment

/-!
# Node 30.2, step D: finite sets are removable for the mean

`seeds_removable`: a test function `f` is approximated in energy by test functions which vanish near the finite set.
On the Laplacians of the differences the field and the residual field both have small second moments, so the mean
kills the Laplacian of `f` whenever the support of `f` is covered by the unseen set and the finite set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2FinD
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm

/-! ### Variances -/

theorem rv_sub {W : Opens ℂ} (hW : ZBAdmissible W) (φ ψ : TestC) : rv W (φ - ψ) = rv W φ - rv W ψ := by
  have h : φ - ψ = φ + (-1 : ℝ) • ψ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, rv_add hW, rv_smul hW, neg_one_smul, sub_eq_add_neg]

/-- The Riesz vector of a difference of Laplacians is at most the energy norm of the difference. -/
theorem norm_rv_lap_sub {W : Opens ℂ} (hW : ZBAdmissible W) (f g : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ‖rv W (cmTest (zsTest f.2) - cmTest (zsTest g.2))‖ ≤ ‖gd f - gd g‖ := by
  set v := rv W (cmTest (zsTest f.2) - cmTest (zsTest g.2)) with hv
  have hvm : v ∈ rg W := rv_mem _ _
  have h1 : ∀ e : zsSub ((⊤ : Opens ℂ) : Set ℂ), ⟪gd e, v⟫ = ⟪rv W (cmTest (zsTest e.2)), v⟫ := fun e => by
    rw [← pr_lap e]; exact inner_pr_of_mem hW _ hvm
  have h2 : ⟪v, v⟫ = ⟪gd f - gd g, v⟫ := by
    rw [inner_sub_left, h1, h1, ← inner_sub_left, ← rv_sub hW]
  have h3 : ‖v‖ * ‖v‖ ≤ ‖gd f - gd g‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, h2]; exact real_inner_le_norm _ _
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h3 h0

variable {U : Window}

/-- The test on which the energy is small. -/
def dif (f g : zsSub (U : Set ℂ)) : Test U := cmTestOn f - cmTestOn g

theorem cov_dif_le {W : Window} (hW : ZBAdmissible W) (f g : zsSub (U : Set ℂ)) (t : ℝ) :
    greenCov (points W) (t • dif f g : Test U) (t • dif f g : Test U) ≤ t ^ 2 * ‖gd (up f) - gd (up g)‖ ^ 2 := by
  have e : extC U (t • dif f g : Test U) = t • (cmTest (zsTest (up f).2) - cmTest (zsTest (up g).2)) := by
    rw [extC_smul]; unfold dif; rw [extC_sub, toTest_eq, toTest_eq]; rfl
  have h1 := norm_rv_sq hW (extC U (t • dif f g : Test U))
  have h2 : greenCov (points W) (t • dif f g : Test U) (t • dif f g : Test U) =
      ‖rv W (extC U (t • dif f g : Test U))‖ ^ 2 := by
    have h3 : ((extC U (t • dif f g : Test U) : TestC) : ℂ → ℝ) = (t • dif f g : Test U) :=
      coe_extC _
    rw [h1, h3]; rfl
  rw [h2, e, rv_smul hW, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rv_lap_sub hW _ _) 2) (sq_nonneg t)

/-! ### Limits -/

/-- Second moments which are summable give almost sure convergence to zero. -/
theorem ae_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, AEMeasurable (Y n) P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ∫⁻ x, ENNReal.ofReal (Y n x ^ 2) ∂P ≤ ENNReal.ofReal (C * (1/4) ^ n)) :
    ∀ᵐ x ∂P, Tendsto (fun n => Y n x) atTop (𝓝 0) := by
  have hs : Summable fun n : ℕ => C * (1/4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (Y n x ^ 2)) P := fun n => ((hY n).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ x, ∑' n, ENNReal.ofReal (Y n x ^ 2) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with x hx
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h3 : Tendsto (fun n => Y n x ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    refine this.congr fun n => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h4.congr fun n => ?_)
  exact Real.sqrt_sq_eq_abs _

/-- A harmonic distribution kills the Laplacians of the tests of its set. -/
theorem harm_kills {T : Fld U} {A : Window} (hT : HarmonicDist T (points A)) (f : zsSub (U : Set ℂ))
    (hf : tsupport f.1 ⊆ points A) : T (cmTestOn f) = 0 := by
  obtain ⟨g, hg, hr⟩ := hT
  have h1 : tsupport (cmTestOn f : ℂ → ℝ) ⊆ points A := (tsupport_cmTest_subset f.2).trans hf
  rw [hr _ h1]
  exact HarmLoc.integral_mul_cmTest_of_harmonic A.isOpen hg (zsTest f.2) hf

/-! ### One test -/

section One

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {p : Seed} {h M : Ω → Fld b.U} {A : Ω → Window}

theorem kills_one (hp : p.good) (hb : b.fits p) (hG : G ≤ mΩ) (hh : HasLawOn P h b.law)
    (hA : ∀ᵐ x ∂P, A x ≤ b.U ∧ ZBAdmissible (A x)) (hs : SplitMean b P G h A M) {F : Set ℂ} (hF : F.Finite)
    (f : zsSub (b.U : Set ℂ)) :
    ∀ᵐ x ∂P, tsupport f.1 ⊆ points (A x) ∪ F → M x (cmTestOn f) = 0 := by
  obtain ⟨-, hMm, -, hH, hgr⟩ := hs
  -- the approximating tests
  have hc : ∀ n : ℕ, ∃ f' : zsSub (b.U : Set ℂ), tsupport f'.1 ⊆ tsupport f.1 ∧ Disjoint F (tsupport f'.1) ∧
      ‖gd (up f) - gd (up f')‖ ≤ (1/2) ^ n := fun n => by
    obtain ⟨f', h1, h2, h3, -⟩ := cut_finite (U := b.U) 0 hF f (ε := (1/2) ^ n) (by positivity)
    exact ⟨f', h1, h2, h3⟩
  choose g hg1 hg2 hg3 using hc
  have hsq : ∀ n, ‖gd (up f) - gd (up (g n))‖ ^ 2 ≤ (1/4) ^ n := fun n => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hg3 n) 2).trans_eq ?_
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- the residual field
  have h1 : ∀ᵐ x ∂P, Tendsto (fun n => (h x - M x) (dif f (g n))) atTop (𝓝 0) := by
    refine ae_zero (fun n => N25_5Fin.aemeasurable_apply hgr _) zero_le_one fun n => ?_
    have h2 := N25_5Fin.lintegral_sq_le hG hgr (dif f (g n)) (S := univ) (@MeasurableSet.univ _ G)
      (C := (1/4) ^ n) (by positivity) (hA.mono fun x hx _ t =>
        (cov_dif_le hx.2 f (g n) t).trans (mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg t)))
    rw [Measure.restrict_univ, measure_univ, mul_one] at h2
    rwa [one_mul]
  -- the field
  have h2 : ∀ᵐ x ∂P, Tendsto (fun n => h x (dif f (g n))) atTop (𝓝 0) := by
    obtain ⟨r, ⟨Fd⟩, -⟩ := exists_fd hp hb hh.1.measurable_mk
      ((Measure.map_congr hh.1.ae_eq_mk).symm.trans hh.2)
    have h3 : ∀ n, (Fd.iso.L (gd (up f) - gd (up (g n))) : Ω → ℝ) =ᵐ[P] fun x => h x (dif f (g n)) := fun n => by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (Fd.iso.L (gd (up f))) (Fd.iso.L (gd (up (g n)))), Fd.iso.lap f, Fd.iso.lap (g n),
        hh.1.ae_eq_mk] with x a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a3, ← a4]
      exact (map_sub (h x) _ _).symm
    refine ae_zero (C := ‖Fd.iso.L‖ ^ 2) (fun n => ?_) (sq_nonneg _) fun n => ?_
    · exact (Lp.aestronglyMeasurable _).aemeasurable.congr (h3 n)
    · set w := Fd.iso.L (gd (up f) - gd (up (g n))) with hw
      have h4 : ∫⁻ x, ENNReal.ofReal (h x (dif f (g n)) ^ 2) ∂P = ENNReal.ofReal (‖w‖ ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ofReal_integral_eq_lintegral_ofReal
          (L2.integrable_inner w w) (ae_of_all _ fun x => real_inner_self_nonneg)]
        refine lintegral_congr_ae ((h3 n).mono fun x hx => ?_)
        show ENNReal.ofReal (h x (dif f (g n)) ^ 2) = ENNReal.ofReal (inner ℝ (w x) (w x))
        rw [show w x = h x (dif f (g n)) from hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h4]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (Fd.iso.L.le_opNorm _) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg _)
  filter_upwards [h1, h2, hH] with x h3 h4 h5 h6
  have h7 : ∀ n, M x (dif f (g n)) = M x (cmTestOn f) := fun n => by
    have : M x (cmTestOn (g n)) = 0 := harm_kills h5 (g n) fun z hz =>
      (h6 (hg1 n hz)).resolve_right fun hzF => Set.disjoint_left.1 (hg2 n) hzF hz
    unfold dif
    rw [map_sub, this, sub_zero]
  have h8 := h4.sub h3
  rw [sub_zero] at h8
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h8
  show M x (cmTestOn f) = h x (dif f (g n)) - (h x (dif f (g n)) - M x (dif f (g n)))
  rw [h7 n, sub_sub_cancel]

end One

/-- **Finite sets are removable for the mean.** -/
theorem seeds_removable : N30_2Fin.SeedsRemovable := by
  intro Ω G mΩ P _ b p h M A hp hb hG hh hA hs F hF
  have h1 : ∀ᵐ x ∂P, ∀ (s : Finset ℕ) (hs : N2_3.oWin s ≤ b.U) (j : ℕ × ℕ),
      N2_3.kSet s ⊆ points (A x) ∪ F →
        M x (cmTestOn (N25_3Fin.incl hs (toZs (distGen (N2_3.oWin s) j)))) = 0 := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun hs' => ae_all_iff.2 fun j => ?_
    let f := N25_3Fin.incl hs' (toZs (distGen (N2_3.oWin s) j))
    have hf : tsupport f.1 ⊆ N2_3.kSet s :=
      (toZs (distGen (N2_3.oWin s) j)).2.2.2.trans (N2_3.oSet_subset_kSet s)
    exact (kills_one hp hb hG hh hA hs hF f).mono fun x hx hk => hx (hf.trans hk)
  filter_upwards [h1] with x hx K hK hw
  let V : Window := ⟨points b.U \ K, b.U.isOpen.sdiff hK⟩
  refine N25_3Fin.harmonic_of_count (V := V) (fun z hz => hz.1) (M x) fun s hs' j hk => hx s hs' j fun z hz => ?_
  obtain ⟨h2, h3⟩ : z ∈ points b.U \ K := hk hz
  by_cases h4 : z ∈ points (A x)
  · exact Or.inl h4
  · exact Or.inr ((hw ⟨h2, h4⟩).resolve_left h3)

end IGBlueprint.Lib.N30_2FinD
