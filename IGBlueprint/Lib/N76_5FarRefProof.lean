import IGBlueprint.Lib.N76_5FarCut
import IGBlueprint.Lib.N76_5FarRef
import IGBlueprint.Lib.N76_5Glued
import IGBlueprint.Lib.N76_5Loops
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N59_2FinBVa

/-!
# Lemma 76.5, far field: one measurable number for the reference surface

For a good bead the shore points, the radius of the overlap loop, the logarithms of the radius and
of the left length, a late time of the seam and the supremum of the field over a countable family
of test functions are measurable in the sample. Their sum is the number `V`. The countable family
is dense, for the derivatives up to order three, among the test functions of the annulus and the
Sobolev ball, so the local `H^{-1/8}` bound of the field gives the estimate for all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal Real ContDiff Classical

namespace IGBlueprint.N765

open IGBlueprint
open IGBlueprint.Lib.N76_4Rigid (edge sgn)
open IGBlueprint.Lib.N76_5Tail
open IGBlueprint.Lib.CurveBorel
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### A countable family of test functions -/

private lemma farRef_integrable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ s *
      ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im))‖ ^ 2 := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have he : ∀ ξ : ℂ, ∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im)) =
      FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) :=
    fun ξ => Lib.N4_7.inner_eq_fourier φ ξ
  simp only [he]
  have h := ((Lib.N4_7Reg.integrable_weight hφ hs hs0).comp_smul (inv_ne_zero hπ.ne')).const_mul
    ((4 * π ^ 2) ^ s)
  have hc : Continuous fun ξ : ℂ =>
      FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) :=
    (InteractingSLE.Sobolev.continuous_fourier_cplx hφ hs).comp (continuous_const_smul _)
  refine h.mono' (((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun _ => Or.inr hs0).mul (hc.norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hπ.le), mul_pow]
  have h1 : (4 * π ^ 2) * ((2 * π)⁻¹ ^ 2 * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
    field_simp; ring
  have h2 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [mul_add, h1, mul_one]
  linarith

private lemma farRef_mono (φ : PlaneTest) :
    IGBlueprint.sobolevSq (1 / 8) φ ≤ IGBlueprint.sobolevSq 3 φ := by
  unfold IGBlueprint.sobolevSq
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
    (farRef_integrable φ.contDiff φ.hasCompactSupport (by norm_num))
    (Eventually.of_forall fun ξ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)

/-- A field with the local `H^{-1/8}` bound off the origin has it for plane tests. -/
private lemma farRef_bound {h : PlaneField}
    (hh : NegSobolev (1 / 8) (restrictField (win {z : ℂ | z ≠ 0}) h)) {A : Set ℂ}
    (hA : IsCompact A) (h0 : (0 : ℂ) ∉ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : PlaneTest, tsupport χ ⊆ A →
      (h χ) ^ 2 ≤ C * IGBlueprint.sobolevSq (1 / 8) χ := by
  have hW : (points (win {z : ℂ | z ≠ 0})) = {z : ℂ | z ≠ 0} := (isOpen_ne).interior_eq
  have hAW : A ⊆ points (win {z : ℂ | z ≠ 0}) := by
    rw [hW]
    exact fun z hz h => h0 (h ▸ hz)
  obtain ⟨C, hC, hb⟩ := hh A hAW hA
  refine ⟨C, hC, fun χ hχ => ?_⟩
  set φ : Test (win {z : ℂ | z ≠ 0}) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ.trans hAW⟩ with hφ
  have e : restrictField (win {z : ℂ | z ≠ 0}) h φ = h χ := by
    rw [Lib.N4_7.restrictField_apply le_top]
    congr 1
    exact TestFunction.ext fun z => Lib.N4_7.asTest_apply le_top φ z
  have := hb φ hχ
  rwa [e] at this

/-- A countable family of the test functions of an annulus and a Sobolev ball which controls the
field on all of them. -/
private lemma farRef_dense (A : Set ℂ) (hA : IsCompact A) (h0 : (0 : ℂ) ∉ A) (B : ℝ) :
    ∃ S : Set PlaneTest, S.Countable ∧ ∀ h : PlaneField,
      NegSobolev (1 / 8) (restrictField (win {z : ℂ | z ≠ 0}) h) →
      (⨆ φ ∈ S, ‖h φ‖ₑ) < ⊤ ∧ ∀ ψ : PlaneTest, tsupport ψ ⊆ A →
        IGBlueprint.sobolevSq (1 / 8) ψ ≤ B → ‖h ψ‖ₑ ≤ ⨆ φ ∈ S, ‖h φ‖ₑ := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA
  set X : Set PlaneTest := {ψ | tsupport ψ ⊆ A ∧ IGBlueprint.sobolevSq (1 / 8) ψ ≤ B} with hX
  let J : PlaneTest → ∀ i : Fin 4, C(A, ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => ℂ) ℝ) :=
    fun ψ i => ⟨fun x => iteratedFDeriv ℝ i ψ x,
      (ψ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        continuous_subtype_val⟩
  obtain ⟨c, hcX, hcc, hcd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (J '' X)).exists_countable_dense_subset
  have hpre : ∀ y : c, ∃ φ, φ ∈ X ∧ J φ = y.1 := fun y => hcX y.2
  choose g hgX hgJ using hpre
  haveI := hcc.to_subtype
  refine ⟨range g, countable_range g, fun h hh => ?_⟩
  obtain ⟨C, hC, hb⟩ := farRef_bound hh hA h0
  constructor
  · refine lt_of_le_of_lt (iSup₂_le fun φ hφ => ?_)
      (ENNReal.ofReal_lt_top (r := Real.sqrt (C * B)))
    obtain ⟨y, rfl⟩ := hφ
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
    exact (hb _ (hgX y).1).trans (mul_le_mul_of_nonneg_left (hgX y).2 hC.le)
  · intro ψ hψA hψB
    have hψ : J ψ ∈ closure c := hcd ⟨ψ, ⟨hψA, hψB⟩, rfl⟩
    obtain ⟨y, hyc, hy⟩ := mem_closure_iff_seq_limit.1 hψ
    set φ : ℕ → PlaneTest := fun m => g ⟨y m, hyc m⟩ with hφ
    have hJ : Tendsto (fun m => J (φ m)) atTop (𝓝 (J ψ)) :=
      hy.congr fun m => (hgJ ⟨y m, hyc m⟩).symm
    set ε : ℕ → ℝ := fun m => ∑ i : Fin 4, dist (J (φ m) i) (J ψ i) with hε
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have : Tendsto ε atTop (𝓝 (∑ _i : Fin 4, (0 : ℝ))) :=
        tendsto_finsetSum _ fun i _ => tendsto_iff_dist_tendsto_zero.1 (tendsto_pi_nhds.1 hJ i)
      simpa using this
    have hεnn : ∀ m, 0 ≤ ε m := fun m => Finset.sum_nonneg fun _ _ => dist_nonneg
    obtain ⟨A0, hA0⟩ := Lib.N59_2Fin.sob_ge_ofReal
    have hsupp : ∀ m, tsupport (φ m - ψ : PlaneTest) ⊆ A := by
      intro m
      rw [TestFunction.coe_sub]
      exact (tsupport_sub _ _).trans (union_subset (hgX ⟨y m, hyc m⟩).1 hψA)
    have hjet : ∀ m x, ∀ i < 4, ‖iteratedFDeriv ℝ i (φ m - ψ : PlaneTest) x‖ ≤ ε m := by
      intro m x i hi
      by_cases hx : x ∈ A
      · have h1 : ∀ χ : PlaneTest, ContDiffAt ℝ (i : ℕ) χ x := fun χ =>
          (χ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
        rw [TestFunction.coe_sub, iteratedFDeriv_sub_apply (h1 _) (h1 _), ← dist_eq_norm]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun j : Fin 4 => dist (J (φ m) j) (J ψ j)) (fun _ _ => dist_nonneg)
          (Finset.mem_univ (⟨i, hi⟩ : Fin 4)))
        exact ContinuousMap.dist_apply_le_dist (f := J (φ m) ⟨i, hi⟩) (g := J ψ ⟨i, hi⟩) ⟨x, hx⟩
      · have h1 : iteratedFDeriv ℝ i (φ m - ψ : PlaneTest) x = 0 := by
          by_contra hc
          exact hx (hsupp m (support_iteratedFDeriv_subset i (mem_support.2 hc)))
        rw [h1, norm_zero]
        exact hεnn m
    set b : ℕ → ℝ := fun m => C * (A0 * (27 * ((4 * ε m) ^ 2 * volume.real A))) with hbdef
    have hsq : ∀ m, (h (φ m) - h ψ) ^ 2 ≤ b m := by
      intro m
      set χ : PlaneTest := φ m - ψ with hχ
      have hD : ∀ x, ENNReal.ofReal (Lib.N59_2Fin.D3 χ x ^ 2) ≤
          A.indicator (fun _ => ENNReal.ofReal ((4 * ε m) ^ 2)) x := by
        intro x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Lib.N59_2Fin.D3_nonneg _ _) ?_ 2)
          refine (Finset.sum_le_sum fun i hi => hjet m x i (Finset.mem_range.1 hi)).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
        · have h1 : Lib.N59_2Fin.D3 χ x = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have h2 : iteratedFDeriv ℝ i χ x = 0 := by
              by_contra hc
              exact hx (hsupp m (support_iteratedFDeriv_subset i (mem_support.2 hc)))
            rw [h2, norm_zero]
          rw [h1]
          simp
      have hv : volume A ≠ ⊤ := hA.measure_lt_top.ne
      have hI : InteractingSLE.Sobolev.sobolevSq 3 χ ≤
          ENNReal.ofReal (27 * ((4 * ε m) ^ 2 * volume.real A)) := by
        refine (Lib.N59_2Fin.sobolevSq_le χ.contDiff χ.hasCompactSupport).trans ?_
        refine (mul_le_mul_right (lintegral_mono hD) 27).trans_eq ?_
        rw [lintegral_indicator_const hA.measurableSet, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (sq_nonneg _), measureReal_def, ENNReal.ofReal_toReal hv]
        norm_num
      have h27 : 0 ≤ 27 * ((4 * ε m) ^ 2 * volume.real A) :=
        mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
      have h3 := hA0 χ χ.contDiff χ.hasCompactSupport
        (Real.toNNReal (27 * ((4 * ε m) ^ 2 * volume.real A))) hI
      rw [Real.coe_toNNReal _ h27] at h3
      have h4 := hb χ (hsupp m)
      rw [hχ, map_sub] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left ((farRef_mono _).trans h3) hC.le)
    have hb0 : Tendsto b atTop (𝓝 0) := by
      have := ((((hε0.const_mul 4).pow 2).mul_const (volume.real A)).const_mul 27).const_mul
        (A0 : ℝ) |>.const_mul C
      simpa using this
    have hlim : Tendsto (fun m => h (φ m)) atTop (𝓝 (h ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hs : Tendsto (fun m => Real.sqrt (b m)) atTop (𝓝 0) := by
        simpa using hb0.sqrt
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hs
      exact Real.abs_le_sqrt (hsq m)
    exact le_of_tendsto' hlim.enorm fun m =>
      le_iSup₂ (f := fun (χ : PlaneTest) (_ : χ ∈ range g) => ‖h χ‖ₑ) (φ m)
        (mem_range_self (⟨y m, hyc m⟩ : c))

/-! ### The measurable readings of a bead -/

/-- The point of the left shore of the bead `n` at the meeting clock. -/
def farRefYL (γ : ℝ) (D : BeadSequence) (n : ℕ) : ℝ := farYL γ (3 * farLen γ D n / 4) (D n).2

/-- The point of the right shore of the bead `n` at the meeting clock. -/
def farRefYR (γ : ℝ) (D : BeadSequence) (n : ℕ) : ℝ :=
  farYR γ (farMeet γ D n - (beadTotals γ D (Ioo 0 (D n).1)).2) (D n).2

/-- The radius of the overlap loop. -/
def farRefR (γ : ℝ) (D : BeadSequence) (n : ℕ) : ℝ :=
  (farRad (D n).2 (farRefYL γ D n) (farRefYR γ D n)).toReal

/-- The time after the meeting clock at which the seam is seen at modulus `K₁ * R`. -/
def farRefTime (γ K₁ : ℝ) (D : BeadSequence) (A : Curve) (n : ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ K₁ * farRefR γ D n ≤ ‖value (A.run q)‖ ∧
      farMeet γ D n < farClock γ q D
    then ENNReal.ofReal (farClock γ q D - farMeet γ D n) else ⊤

private lemma farRef_measurable_fst (m : ℕ) : Measurable fun D : BeadSequence => (D m).1 :=
  (measurable_pi_apply m).fst

private lemma farRef_measurable_total (γ : ℝ) (s : Side) (n : ℕ) :
    Measurable fun D : BeadSequence => (sideMass γ D s (Ioo 0 (D n).1)).toReal := by
  refine Measurable.ennreal_toReal ?_
  unfold sideMass
  refine Measurable.tsum fun m => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const (farRef_measurable_fst m)).inter
      (measurableSet_lt (farRef_measurable_fst m) (farRef_measurable_fst n))
  · exact (measurable_beadShore_apply γ s MeasurableSet.univ).comp (measurable_beadOf m)

private lemma farRef_measurable_len (γ : ℝ) (s : Side) (n : ℕ) :
    Measurable fun D : BeadSequence => ((D n).2.length γ s univ).toReal :=
  ((measurable_beadShore_apply γ s MeasurableSet.univ).comp
    (measurable_beadOf n)).ennreal_toReal

private lemma farRef_measurable_meet (γ : ℝ) (n : ℕ) :
    Measurable fun D : BeadSequence => farMeet γ D n :=
  (farRef_measurable_total γ .left n).add
    (((farRef_measurable_len γ .left n).const_mul 3).div_const 4)

private lemma farRef_measurable_good (γ : ℝ) (n : ℕ) :
    MeasurableSet {D : BeadSequence | farGood γ D n} :=
  (measurableSet_lt measurable_const (farRef_measurable_len γ .left n)).inter
    ((measurableSet_lt (farRef_measurable_total γ .right n) (farRef_measurable_meet γ n)).inter
      (measurableSet_lt (farRef_measurable_meet γ n)
        ((farRef_measurable_total γ .right n).add (farRef_measurable_len γ .right n))))

private lemma farRef_measurable_R (γ : ℝ) (n : ℕ) :
    Measurable fun D : BeadSequence => farRefR γ D n := by
  have hYL : Measurable fun D : BeadSequence => farRefYL γ D n :=
    (measurable_farYL γ (u := fun B => 3 * (B.length γ .left univ).toReal / 4)
      ((((measurable_beadShore_apply γ .left MeasurableSet.univ).ennreal_toReal).const_mul
        3).div_const 4)).comp (measurable_beadOf n)
  have hYR : Measurable fun D : BeadSequence => farRefYR γ D n := by
    unfold farRefYR farYR
    refine (Measurable.iInf fun q => ?_).ereal_toReal
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt
      ((farRef_measurable_meet γ n).sub (farRef_measurable_total γ .right n)).ennreal_ofReal
      ((measurable_beadShore_apply γ .right measurableSet_Iio).comp (measurable_beadOf n))
  exact (measurable_farRad (measurable_beadOf n) hYL hYR).ennreal_toReal

/-! ### A good bead of a welded surface -/

private lemma farRef_loop {γ : ℝ} {D : BeadSequence} {A : Curve} (C : IGBlueprint.Lib.N76_5Tail.Chain γ D A) {n : ℕ}
    (hg : farGood γ D n) :
    OverlapAt γ D n (farMeet γ D n) (farRefYL γ D n) (farRefYR γ D n) ∧ 0 < farRefR γ D n ∧
      (∀ z : ℂ, pt z ∈ overlapLoop (D n).2 (farRefYL γ D n) (farRefYR γ D n) →
        ‖z‖ ≤ farRefR γ D n) ∧
      (∃ z : ℂ, pt z ∈ overlapLoop (D n).2 (farRefYL γ D n) (farRefYR γ D n) ∧
        ‖z‖ = farRefR γ D n) := by
  obtain ⟨M⟩ := maps_exist C
  obtain ⟨hlen, hR1, hR2⟩ := hg
  have hfin : ∀ s, IsFiniteMeasure ((D n).2.length γ s) := fun s => ⟨whole_lt_top C M n s⟩
  haveI := hfin .left
  haveI := hfin .right
  have hatom : ∀ s, NullSingletonClass ((D n).2.length γ s) := fun s =>
    ⟨fun y => length_singleton C M n s y⟩
  haveI := hatom .left
  haveI := hatom .right
  set μ := (D n).2.length γ .left with hμ
  set ν := (D n).2.length γ .right with hν
  have hlenμ : farLen γ D n = μ.real univ := rfl
  set uR : ℝ := farMeet γ D n - (beadTotals γ D (Ioo 0 (D n).1)).2 with huR
  have huR0 : 0 < uR := by rw [huR]; linarith
  have huR1 : uR < ν.real univ := by
    have : farMeet γ D n < (beadTotals γ D (Ioo 0 (D n).1)).2 + ν.real univ := hR2
    rw [huR]; linarith
  obtain ⟨yL, hyL⟩ := IGBlueprint.N765.exists_Iic_eq μ (v := farLen γ D n / 4)
    (by linarith) (by rw [← hlenμ]; linarith)
  obtain ⟨yR, hyR⟩ := IGBlueprint.N765.exists_Iic_eq ν (v := uR) huR0 huR1
  have hL : μ.real (Ioi yL) = 3 * farLen γ D n / 4 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, hyL, ← hlenμ]
    ring
  have hRm : ν.real (Iio yR) = uR := by
    rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def, hyR]
  -- the shore lengths as functions of the point
  have hupL : ∀ q : ℝ, μ (Ioi q) = upto γ D n .left (-q) := by
    intro q
    have e : {y | sgn .left y ≤ -q} = Ici q := by
      ext y
      simp [IGBlueprint.Lib.N76_4Rigid.sgn]
    unfold upto
    rw [e]
    exact measure_congr Ioi_ae_eq_Ici
  have hupR : ∀ q : ℝ, ν (Iio q) = upto γ D n .right q := by
    intro q
    have e : {y | sgn .right y ≤ q} = Iic q := by
      ext y
      simp [IGBlueprint.Lib.N76_4Rigid.sgn]
    unfold upto
    rw [e]
    exact measure_congr Iio_ae_eq_Iic
  have hYL : farRefYL γ D n = yL := by
    refine farYL_eq (by linarith) fun q => ?_
    have hm := upto_strictMono C M n .left
    rw [show (D n).2.length γ .left (Ioi q) = μ (Ioi q) from rfl,
      ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _), ← hL,
      measureReal_def, hupL, hupL]
    exact hm.lt_iff_lt.trans neg_lt_neg_iff
  have hYR : farRefYR γ D n = yR := by
    refine farYR_eq huR0.le fun q => ?_
    have hm := upto_strictMono C M n .right
    rw [show (D n).2.length γ .right (Iio q) = ν (Iio q) from rfl,
      ENNReal.ofReal_lt_iff_lt_toReal huR0.le (measure_ne_top _ _), ← hRm,
      measureReal_def, hupR, hupR]
    exact hm.lt_iff_lt
  have hov : OverlapAt γ D n (farMeet γ D n) yL yR := by
    refine ⟨?_, ?_⟩
    · show farMeet γ D n = _ + μ.real (Ioi yL)
      rw [hL]; rfl
    · show farMeet γ D n = _ + ν.real (Iio yR)
      rw [hRm, huR]; ring
  -- the loop
  have hmeet := meet_of_overlap C M hov
  have hcl : closure stripArea = Complex.im ⁻¹' Icc 0 π := by
    have e : stripArea = Complex.im ⁻¹' Ioo 0 π := rfl
    rw [e, Complex.closure_preimage_im, closure_Ioo Real.pi_ne_zero.symm]
  have hcont : ContinuousOn (fun z => (D n).2.strip (pt z)) (closure stripArea) := by
    refine ContinuousOn.congr ?_ fun z hz => M.strip n z hz
    refine (M.cont n).comp
      ((OnePoint.continuous_coe : Continuous (pt : ℂ → Sph)).comp Complex.continuous_exp).continuousOn
      fun z hz => ?_
    refine IGBlueprint.Lib.N76_4Rigid.pt_closure_half ?_
    rw [hcl] at hz
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hz)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, farSeg yL yR r ∈ closure stripArea := by
    intro r hr
    rw [hcl, mem_preimage, farSeg_im]
    exact ⟨mul_nonneg hr.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hr.2⟩
  have hloopmem : ∀ r ∈ Icc (0 : ℝ) 1,
      (D n).2.strip (pt (farSeg yL yR r)) ∈ overlapLoop (D n).2 yL yR :=
    fun r hr => ⟨r, hr, rfl⟩
  have htrace1 : (pole : Sph) ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, run_one C⟩
  have htrace0 : (pt 0 : Sph) ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, C.start⟩
  have hdisk : (D n).2.openDisk ⊆ A.traceᶜ := by
    obtain ⟨x, hx, e⟩ := M.comp n
    rw [e]
    exact connectedComponentIn_subset _ _
  have hinner : ∀ θ ∈ Ioo 0 π, loopPt M n (ends yL yR) θ ≠ pole ∧
      loopPt M n (ends yL yR) θ ≠ pt 0 := by
    intro θ hθ
    have h := hdisk (loop_in_disk (n₀ := n) (xs := ends yL yR) M hθ).2.2
    exact ⟨fun e => h (e ▸ htrace1), fun e => h (e ▸ htrace0)⟩
  have hnp : ∀ θ ∈ Icc 0 π, loopPt M n (ends yL yR) θ ≠ pole := by
    intro θ hθ
    have ht := run_ne_pole C (tmeet_mem (n₀ := n) (xs := ends yL yR) M)
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · rw [← h0, loopPt_zero C M hmeet]; exact ht
    rcases eq_or_lt_of_le hθ.2 with h1 | h1
    · rw [h1, loopPt_pi M]; exact ht
    exact (hinner θ ⟨h0, h1⟩).1
  have hloop := overlapLoop_eq (n₀ := n) (yL := yL) (yR := yR) M
  have hpole : ∀ r ∈ Icc (0 : ℝ) 1, (D n).2.strip (pt (farSeg yL yR r)) ≠ pole := by
    intro r hr
    have h := hloopmem r hr
    rw [hloop] at h
    obtain ⟨θ, hθ, e⟩ := h
    rw [← e]
    exact hnp θ hθ
  set w : ℝ → ℝ := fun r => ‖value ((D n).2.strip (pt (farSeg yL yR r)))‖ with hw
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro r hr
    have h1 : ContinuousAt value ((D n).2.strip (pt (farSeg yL yR r))) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpole r hr)
      rw [← hz, OnePoint.continuousAt_coe]
      exact continuousAt_id
    have h2 : ContinuousWithinAt (fun r => (D n).2.strip (pt (farSeg yL yR r))) (Icc 0 1) r :=
      (hcont _ (hmem r hr)).comp (f := farSeg yL yR)
        (farSeg_continuous yL yR).continuousWithinAt hmem
    exact (ContinuousAt.comp_continuousWithinAt
      (f := fun r => (D n).2.strip (pt (farSeg yL yR r))) h1 h2).norm
  obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hwc
  have hRe : farRefR γ D n = w r0 := by
    unfold farRefR
    rw [hYL, hYR, farRad_eq (R := w r0) hcont hpole (fun r hr => hmax hr) ⟨r0, hr0, rfl⟩,
      ENNReal.toReal_ofReal (by positivity)]
  have hle : ∀ z : ℂ, pt z ∈ overlapLoop (D n).2 yL yR → ‖z‖ ≤ w r0 := by
    rintro z ⟨r, hr, e⟩
    have h := hmax hr
    change w r ≤ w r0 at h
    have e' : (D n).2.strip (pt (farSeg yL yR r)) = pt z := e
    have h2 : w r = ‖z‖ := by simp only [hw, e']; rfl
    rwa [h2] at h
  have hpos : 0 < w r0 := by
    have hθ : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hp : loopPt M n (ends yL yR) (π / 2) ∈ overlapLoop (D n).2 yL yR := by
      rw [hloop]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self hθ)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hinner _ hθ).1
    have hz0 : z ≠ 0 := fun h => (hinner _ hθ).2 (by rw [← hz, h]; rfl)
    exact lt_of_lt_of_le (norm_pos_iff.2 hz0) (hle z (by
      rw [show (pt z : Sph) = loopPt M n (ends yL yR) (π / 2) from hz]; exact hp))
  refine ⟨by rw [hYL, hYR]; exact hov, by rw [hRe]; exact hpos, ?_, ?_⟩
  · rw [hYL, hYR, hRe]
    exact hle
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpole r0 hr0)
    refine ⟨z, ?_, ?_⟩
    · rw [hYL, hYR, show (pt z : Sph) = (D n).2.strip (pt (farSeg yL yR r0)) from hz]
      exact hloopmem r0 hr0
    · rw [hRe]
      simp only [hw, ← hz]
      rfl

private lemma farRef_late {γ : ℝ} {D : BeadSequence} {A : Curve} (C : IGBlueprint.Lib.N76_5Tail.Chain γ D A) (K x : ℝ) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ K ≤ ‖value (A.run q)‖ ∧ x < farClock γ q D := by
  obtain ⟨M⟩ := maps_exist C
  have hrun : ContinuousOn A.run (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (Icc (0 : ℝ) 1).domRestrict A.run = fun u => A.rep u := by
      funext u
      show A.run u.1 = _
      unfold Curve.run
      rw [dif_pos u.2]
    rw [e]
    exact A.rep.continuous
  have hU : (pt '' closedBall (0 : ℂ) K)ᶜ ∈ 𝓝 (A.run 1) := by
    rw [run_one C]
    refine (((isCompact_closedBall (0 : ℂ) K).image
      (OnePoint.continuous_coe : Continuous (pt : ℂ → Sph))).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), A.run t ∈ (pt '' closedBall (0 : ℂ) K)ᶜ := by
    have h2 : Tendsto A.run (𝓝[<] (1 : ℝ)) (𝓝 (A.run 1)) :=
      (hrun 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (by rw [← nhdsWithin_Ico_eq_nhdsLT zero_lt_one]; exact nhdsWithin_mono _ Ico_subset_Icc_self)
    exact h2.eventually hU
  have h3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), x < clk γ D t :=
    ((C.seam.1 .left).2.2.2.2).eventually (eventually_gt_atTop x)
  have h4 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h1.and (h3.and h4))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < 1 from hl)
  obtain ⟨hq3, hq4, hq5⟩ := hsub ⟨hq1, hq2⟩
  refine ⟨q, hq5, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole C hq5)
    have hz' : A.run q = pt z := hz.symm
    rw [hz'] at hq3 ⊢
    change K ≤ ‖z‖
    by_contra hc
    exact hq3 ⟨z, mem_closedBall_zero_iff.2 (not_le.1 hc).le, rfl⟩
  · rw [farClock_eq C M hq5]
    exact hq4

/-! ### The number `V` -/

theorem far_ref : FarRefStmt := by
  intro γ _ K₁ _ B c₁ c₂ hc₁ Ω _ D A h hD hA hh
  set Ann : ℤ → Set ℂ := fun k => {w | c₁ k ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ k} with hAnn
  have hAc : ∀ k, IsCompact (Ann k) := by
    intro k
    have e : Ann k = closedBall 0 (c₂ k) ∩ {w | c₁ k ≤ ‖w‖} := by
      ext w
      simp [hAnn, and_comm]
    rw [e]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA0 : ∀ k, (0 : ℂ) ∉ Ann k := fun k h0 => by
    have := h0.1
    rw [norm_zero] at this
    exact absurd (hc₁ k) (not_lt.2 this)
  have hfam := fun k => farRef_dense (Ann k) (hAc k) (hA0 k) (B k)
  choose S hSc hS using hfam
  set G : ℤ → Ω → ℝ≥0∞ := fun k o => ⨆ φ ∈ S k, ‖h o φ‖ₑ with hG
  set k : ℕ → Ω → ℤ := fun n o => ⌈Real.logb 2 (farRefR γ (D o) n)⌉ with hk
  set V : Ω → ℕ → ℝ≥0∞ := fun o n =>
    if farGood γ (D o) n then
      ENNReal.ofReal |Real.log (farRefR γ (D o) n)| +
        ENNReal.ofReal |Real.log (farLen γ (D o) n)| +
        (farRefTime γ K₁ (D o) (A o) n + 1) +
        ∑' j : ℤ, if k n o = j then G j o else 0
    else 0 with hV
  have hsum : ∀ n o, (∑' j : ℤ, if k n o = j then G j o else 0) = G (k n o) o := by
    intro n o
    rw [tsum_eq_single (k n o) fun j hj => if_neg (Ne.symm hj), if_pos rfl]
  refine ⟨V, fun n => ?_, fun o C hN n => ?_⟩
  · have hR : Measurable fun o => farRefR γ (D o) n := (farRef_measurable_R γ n).comp hD
    have hlen : Measurable fun o => farLen γ (D o) n :=
      (farRef_measurable_len γ .left n).comp hD
    have hmeet : Measurable fun o => farMeet γ (D o) n := (farRef_measurable_meet γ n).comp hD
    have hT : Measurable fun o => farRefTime γ K₁ (D o) (A o) n := by
      refine Measurable.iInf fun q => ?_
      have hclk : Measurable fun o => farClock γ q (D o) := (measurable_farClock γ q).comp hD
      have hval : Measurable fun o => ‖value ((A o).run q)‖ :=
        (IGBlueprint.Lib.N76_5Seam.measurable_value_sph.comp
          ((IGBlueprint.Lib.N1_1.measurable_run (q : ℝ)).comp hA)).norm
      exact Measurable.ite ((MeasurableSet.const _).inter
        ((measurableSet_le (hR.const_mul K₁) hval).inter (measurableSet_lt hmeet hclk)))
        (hclk.sub hmeet).ennreal_ofReal measurable_const
    have hkm : Measurable (k n) :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp hR).div_const _)
    have hGm : ∀ j, Measurable (G j) := fun j =>
      Measurable.biSup (S j) (hSc j) fun φ _ =>
        ((LQGMetric.measurable_distOn_apply φ).comp hh).enorm
    refine Measurable.ite (hD (farRef_measurable_good γ n)) ?_ measurable_const
    exact (((Real.measurable_log.comp hR).abs.ennreal_ofReal.add
      (Real.measurable_log.comp hlen).abs.ennreal_ofReal).add (hT.add_const 1)).add
      (Measurable.tsum fun j =>
        Measurable.ite (hkm (measurableSet_singleton j)) (hGm j) measurable_const)
  · by_cases hg : farGood γ (D o) n
    swap
    · exact ⟨by simp [hV, hg], fun h' => absurd h' hg⟩
    obtain ⟨hov, hR0, hle, hmax⟩ := farRef_loop C hg
    obtain ⟨q, hq, hqK, hqx⟩ :=
      farRef_late C (K₁ * farRefR γ (D o) n) (farMeet γ (D o) n)
    have hT : farRefTime γ K₁ (D o) (A o) n < ⊤ := by
      refine lt_of_le_of_lt (iInf_le _ q) ?_
      rw [if_pos ⟨hq, hqK, hqx⟩]
      exact ENNReal.ofReal_lt_top
    have hGfin : G (k n o) o < ⊤ := (hS _ (h o) hN).1
    have hVe : V o n = ENNReal.ofReal |Real.log (farRefR γ (D o) n)| +
        ENNReal.ofReal |Real.log (farLen γ (D o) n)| +
        (farRefTime γ K₁ (D o) (A o) n + 1) + G (k n o) o := by
      simp only [hV, if_pos hg, hsum]
    refine ⟨?_, fun _ M hM => ?_⟩
    · rw [hVe]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
        ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
          ENNReal.add_lt_top.2 ⟨hT, ENNReal.one_lt_top⟩⟩, hGfin⟩
    rw [hVe] at hM
    have h3 := le_trans le_self_add hM
    have hsumG : G (k n o) o ≤ ENNReal.ofReal M := le_trans le_add_self hM
    have hTM : farRefTime γ K₁ (D o) (A o) n + 1 ≤ ENNReal.ofReal M := le_trans le_add_self h3
    have h4 := le_trans le_self_add h3
    have hlR : ENNReal.ofReal |Real.log (farRefR γ (D o) n)| ≤ ENNReal.ofReal M :=
      le_trans le_self_add h4
    have hll : ENNReal.ofReal |Real.log (farLen γ (D o) n)| ≤ ENNReal.ofReal M :=
      le_trans le_add_self h4
    have hM0 : 0 ≤ M := by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := le_trans le_add_self hTM
      exact zero_le_one.trans (ENNReal.one_le_ofReal.1 h1)
    have hTlt : farRefTime γ K₁ (D o) (A o) n < ENNReal.ofReal M :=
      lt_of_lt_of_le (ENNReal.lt_add_right hT.ne one_ne_zero) hTM
    obtain ⟨p, hp⟩ := iInf_lt_iff.1 hTlt
    split at hp
    swap
    · exact absurd hp not_top_lt
    rename_i hcond
    obtain ⟨hp1, hp2, hp3⟩ := hcond
    obtain ⟨Mp⟩ := maps_exist C
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole C hp1)
    have hw' : (A o).run p = pt w := hw.symm
    refine ⟨farRefYL γ (D o) n, farRefYR γ (D o) n, farRefR γ (D o) n, hov, hR0, hle, hmax,
      (ENNReal.ofReal_le_ofReal_iff hM0).1 hlR, (ENNReal.ofReal_le_ofReal_iff hM0).1 hll,
      ⟨p, ⟨hp1.1.le, hp1.2⟩, w, hw', ?_, ?_, ?_⟩, fun ψ hψ hψB => ?_⟩
    · rw [hw'] at hp2
      exact hp2
    · rw [← farClock_eq C Mp hp1]
      exact hp3
    · rw [← farClock_eq C Mp hp1]
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.2 hp3.le)).1 hp
      linarith
    · have h1 := ((hS _ (h o) hN).2 ψ hψ hψB).trans hsumG
      rw [Real.enorm_eq_ofReal_abs] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hM0).1 h1

end IGBlueprint.N765
