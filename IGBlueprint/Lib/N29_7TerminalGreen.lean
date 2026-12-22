import IGBlueprint.Lib.N4_5Q
import IGBlueprint.Lib.N24_4Nested
import IGBlueprint.Lib.N27_1_CutPlane

/-! The Green variances of the complements of the initial pieces of a ray from the origin to
infinity converge to the variance of the complement of the whole ray. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology Metric Real QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N29_7.Green

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5P

/-- The part of a vector of the plane gradient space over a set. -/
def ind {S : Set ℂ} (hS : MeasurableSet S) (x : GradSpace univ) : GradSpace univ :=
  ((Lp.memLp x).indicator (hS.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Fin 2))))).toLp _

theorem coeFn_ind {S : Set ℂ} (hS : MeasurableSet S) (x : GradSpace univ) :
    ind hS x =ᵐ[gradMeasure univ] (S ×ˢ (univ : Set (Fin 2))).indicator x :=
  MemLp.coeFn_toLp _

theorem norm_ind_le {S : Set ℂ} (hS : MeasurableSet S) (x : GradSpace univ) : ‖ind hS x‖ ≤ ‖x‖ := by
  rw [ind, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) (eLpNorm_indicator_le _)

theorem ind_add {S : Set ℂ} (hS : MeasurableSet S) (x y : GradSpace univ) :
    ind hS (x + y) = ind hS x + ind hS y := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ind hS (x + y), coeFn_ind hS x, coeFn_ind hS y,
    Lp.coeFn_add (ind hS x) (ind hS y), Lp.coeFn_add x y] with q h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3]
  by_cases hq : q ∈ S ×ˢ (univ : Set (Fin 2))
  · simp only [indicator_of_mem hq, h5, Pi.add_apply]
  · simp only [indicator_of_notMem hq, add_zero]

theorem norm_ind_sq {S : Set ℂ} (hS : MeasurableSet S) (x : GradSpace univ) :
    ‖ind hS x‖ ^ 2 = ∫ q in S ×ˢ (univ : Set (Fin 2)), x q ^ 2 ∂gradMeasure univ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_indicator (hS.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Fin 2))))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ind hS x] with q hq
  rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  by_cases h : q ∈ S ×ˢ (univ : Set (Fin 2))
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h]; norm_num

theorem tail_small (x : GradSpace univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ hS : MeasurableSet {z : ℂ | (m : ℝ) ≤ ‖z‖}, ‖ind hS x‖ ≤ ε := by
  have hm (k : ℕ) : MeasurableSet {z : ℂ | (k : ℝ) ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hint : Integrable (fun q => x q ^ 2) (gradMeasure univ) := (Lp.memLp x).integrable_sq
  have hlim := tendsto_setIntegral_of_antitone (μ := gradMeasure univ) (f := fun q => x q ^ 2)
    (s := fun k : ℕ => {z : ℂ | (k : ℝ) ≤ ‖z‖} ×ˢ (univ : Set (Fin 2)))
    (fun k => (hm k).prod MeasurableSet.univ)
    (fun i j h => prod_mono (fun z (hz : (j : ℝ) ≤ ‖z‖) =>
      le_trans (show (i : ℝ) ≤ j by exact_mod_cast h) hz) subset_rfl) ⟨0, hint.integrableOn⟩
  have e : (⋂ k : ℕ, {z : ℂ | (k : ℝ) ≤ ‖z‖} ×ˢ (univ : Set (Fin 2))) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖q.1‖
    exact absurd ((mem_iInter.1 hq k).1 : (k : ℝ) ≤ ‖q.1‖) (not_le.2 hk)
  rw [e, setIntegral_empty] at hlim
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim) (ε ^ 2) (by positivity)
  refine ⟨k, fun hS => ?_⟩
  have := hk k le_rfl
  rw [Real.dist_eq, sub_zero, ← norm_ind_sq (hm k)] at this
  have h2 : ‖ind hS x‖ ^ 2 < ε ^ 2 := (le_abs_self _).trans_lt this
  nlinarith [norm_nonneg (ind hS x)]

theorem coeFn_plane {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) :
    gradFeat univ f =ᵐ[gradMeasure univ] gradVal f :=
  N4_5O.coeFn_gradFeat ((N24_4.ground_space univ).smooth f hf)
    ((N24_4.ground_space univ).energy f hf)

theorem norm_plane_sq {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) :
    ‖gradFeat univ f‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  rw [norm_gradFeat_sq ((N24_4.ground_space univ).smooth f hf)
    ((N24_4.ground_space univ).energy f hf), dirichletEnergyOn, setIntegral_univ]

theorem norm_ind_gradFeat_sq {S : Set ℂ} (hS : MeasurableSet S) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace univ) :
    ‖ind hS (gradFeat univ f)‖ ^ 2 = (2 * π)⁻¹ * ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 := by
  have hf1 := (N24_4.ground_space univ).smooth f hf
  have hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
    ((N24_4.ground_space univ).energy f hf).mono_set (subset_univ _)
  have e : (gradMeasure univ).restrict (S ×ˢ (univ : Set (Fin 2))) = gradMeasure S := by
    rw [gradMeasure, gradMeasure, Measure.restrict_univ, ← Measure.restrict_univ
      (μ := (Measure.count : Measure (Fin 2))), Measure.prod_restrict, Measure.restrict_univ]
  have h2 : ‖gradFeat S f‖ ^ 2 = (2 * π)⁻¹ * ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 := by
    rw [norm_gradFeat_sq hf1 hE, dirichletEnergyOn]
  rw [← h2, norm_ind_sq hS, ← real_inner_self_eq_norm_sq, L2.inner_def, e]
  refine integral_congr_ae ?_
  have ha : gradFeat univ f =ᵐ[gradMeasure S] gradVal f := by
    rw [← e]
    exact ae_restrict_of_ae (coeFn_plane hf)
  filter_upwards [ha, N4_5O.coeFn_gradFeat (D := S) hf1 hE] with q h1 h3
  rw [h1, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A pairing with a gradient supported in `S` only sees the part over `S`. -/
theorem inner_ind {S : Set ℂ} (hS : MeasurableSet S) (x : GradSpace univ) {u : ℂ → ℝ}
    (hu : u ∈ zeroSpace univ) (hloc : ∀ z ∉ S, fderiv ℝ u z = 0) :
    ⟪x, gradFeat univ u⟫ = ⟪ind hS x, gradFeat univ u⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ind hS x, coeFn_plane hu] with q h1 h2
  by_cases hq : q ∈ S ×ˢ (univ : Set (Fin 2))
  · rw [h1, indicator_of_mem hq]
  · have hz : q.1 ∉ S := fun h => hq ⟨h, mem_univ _⟩
    rw [h2, N4_5O.gradVal_eq_zero (hloc _ hz), inner_zero_right, inner_zero_right]

/-- **Synthesis on the whole ray**: a vector of all the complements of the initial pieces belongs
to the complement of the whole ray. -/
theorem synth {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hinf : Tendsto (fun t => ‖e.η t‖) atTop atTop) {x : GradSpace univ}
    (hx : ∀ n : ℕ, x ∈ gradClosure univ (zeroSpace (e.outside n))) :
    x ∈ gradClosure univ (zeroSpace (insert 0 (range e.η))ᶜ) := by
  set W : Set ℂ := (insert 0 (range e.η))ᶜ with hW
  set K := gradClosure univ (zeroSpace W) with hK
  have hKc : IsClosed (K : Set (GradSpace univ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKc.completeSpace_coe
  set y := x - K.starProjection x with hy
  have hyK : ∀ v ∈ K, ⟪y, v⟫ = 0 := fun v hv => by
    exact Submodule.starProjection_inner_eq_zero x v hv
  have hsubW (n : ℕ) : W ⊆ e.outside n :=
    compl_subset_compl.2 (insert_subset_insert (image_subset_range _ _))
  have hyn (n : ℕ) : y ∈ gradClosure univ (zeroSpace (e.outside n)) :=
    sub_mem (hx n) (N24_4.ground_mono (hsubW n) (Submodule.starProjection_apply_mem K x))
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_cut
  set C : ℝ := 2 + 8 * π ^ 2 * (2 * M) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ ε > 0, ‖y‖ ^ 2 ≤ ε * (‖y‖ + 2 * √C * ε) := by
    intro ε hε
    obtain ⟨m, hm⟩ := tail_small y hε
    set R : ℝ := m + 1 with hR
    have hR0 : 0 < R := by positivity
    set S : Set ℂ := {z | R ≤ ‖z‖} with hSdef
    have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
    have htail : ‖ind hS y‖ ≤ ε := by
      have hm' : MeasurableSet {z : ℂ | (m : ℝ) ≤ ‖z‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      refine le_trans ?_ (hm hm')
      have e1 : ind hS y = ind hS (ind hm' y) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_ind hS y, coeFn_ind hS (ind hm' y), coeFn_ind hm' y]
          with q h1 h2 h3
        rw [h1, h2]
        by_cases hq : q ∈ S ×ˢ (univ : Set (Fin 2))
        · have hq' : q ∈ {z : ℂ | (m : ℝ) ≤ ‖z‖} ×ˢ (univ : Set (Fin 2)) :=
            ⟨show (m : ℝ) ≤ ‖q.1‖ from le_trans (by linarith) (show R ≤ ‖q.1‖ from hq.1),
              mem_univ _⟩
          rw [indicator_of_mem hq, indicator_of_mem hq, h3, indicator_of_mem hq']
        · rw [indicator_of_notMem hq, indicator_of_notMem hq]
      rw [e1]
      exact norm_ind_le hS _
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop (2 * R))
    obtain ⟨N, hN⟩ := exists_nat_ge T
    obtain ⟨g0, hg0, hlim⟩ : ∃ g0 ∈ gradFeat univ '' zeroSpace (e.outside N),
        dist y g0 < ε := Metric.mem_closure_iff.1 (N24_4.ground_dense (hyn N)) ε hε
    obtain ⟨f, hf, rfl⟩ := hg0
    have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
    set w : ℂ → ℝ := fun z => 1 - bump 0 (2 * R) z with hwdef
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_const.sub (contDiff_bump 0 _)
    have hfw : f * w ∈ zeroSpace univ := N4_5Q.mem_zeroSpace_mul hfu hw
    have hg : f * (fun z => 1 - w z) ∈ zeroSpace univ :=
      N4_5Q.mem_zeroSpace_mul hfu (contDiff_const.sub hw)
    have hgW : f * (fun z => 1 - w z) ∈ zeroSpace W := by
      refine ⟨hg.1, hg.2.1, fun z hz => ?_⟩
      have h1 : z ∈ tsupport f := tsupport_mul_subset_left hz
      have h2 : z ∈ tsupport (bump 0 (2 * R)) := by
        have h3 : z ∈ tsupport (fun z => 1 - w z) := tsupport_mul_subset_right hz
        have e2 : (fun z => 1 - w z) = bump 0 (2 * R) := by
          funext a; simp [hwdef]
        rwa [e2] at h3
      have h4 : ‖z‖ ≤ 2 * R := by
        have : tsupport (bump 0 (2 * R)) ⊆ closedBall 0 (2 * R) := by
          refine closure_minimal (fun a ha => ?_) isClosed_closedBall
          rw [mem_closedBall_zero_iff]
          by_contra hc
          exact ha (bump_of_ge (by positivity) (by rw [sub_zero]; exact (not_le.1 hc).le))
        exact mem_closedBall_zero_iff.1 (this h2)
      have h5 := hf.2.2 h1
      rintro (hz0 | ⟨t, ht⟩)
      · exact h5 (mem_insert_iff.2 (Or.inl hz0))
      · rcases le_or_gt t (N : ℝ) with htN | htN
        · exact h5 (mem_insert_of_mem _ ⟨t, htN, ht⟩)
        · exact absurd h4 (not_le.2 (ht ▸ hT t (hN.trans htN.le)))
    have hz : ∀ r ∈ Icc R (2 * R), ∃ z, ‖z - 0‖ = r ∧ f z = 0 := by
      intro r hr
      have hr0 : 0 < r := hR0.trans_le hr.1
      obtain ⟨s, hs⟩ := eventually_atBot.1
        ((h0.norm.congr fun _ => rfl).eventually_lt_const (show ‖(0:ℂ)‖ < r by simpa using hr0))
      have hsN : min s (N : ℝ) ≤ N := min_le_right _ _
      have hlo : ‖e.η (min s N)‖ ≤ r := (hs _ (min_le_left _ _)).le
      have hhi : r ≤ ‖e.η N‖ := hr.2.trans (hT _ hN).le
      obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hsN
        (hη.norm.continuousOn) ⟨hlo, hhi⟩
      refine ⟨e.η t, by rw [sub_zero]; exact htr, ?_⟩
      exact image_eq_zero_of_notMem_tsupport fun hc =>
        hf.2.2 hc (mem_insert_of_mem _ ⟨t, ht.2, rfl⟩)
    have hfd : ∀ z ∉ S, fderiv ℝ (f * w) z = 0 := by
      intro z hzS
      have hlt : ‖z‖ < R := not_le.1 hzS
      refine N4_5Q.fderiv_mul_eq_zero ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with a ha
      have : bump 0 (2 * R) a = 1 := bump_of_le (by positivity)
        (by rw [sub_zero]; have ha' : ‖a‖ < R := ha; linarith)
      simp [hwdef, this]
    have hbd : ‖gradFeat univ (f * w)‖ ≤ √C * ‖ind hS (gradFeat univ f)‖ := by
      have hb0 : (0 : ℝ) < 2 * R := by positivity
      have hL := lintegral_energy_mul (f := f) (w := w) ((N24_4.ground_space univ).smooth f hfu)
        (hw.of_le (by simp)) hS (p := 0) (a := R) (b := 2 * R) (K := M / R) hR0
        (fun z => by
          have h1 := bump_nonneg 0 (2 * R) z
          have h2 := bump_le_one 0 (2 * R) z
          rw [hwdef]; dsimp only; rw [abs_le]; constructor <;> linarith)
        (fun z hz => by
          by_contra hc
          have : bump 0 (2 * R) z = 1 := bump_of_le hb0
            (by rw [sub_zero]; have : ‖z‖ < R := not_le.1 hc; linarith)
          exact hz (by simp [hwdef, this]))
        (fun z => by
          have h1 : fderiv ℝ w z = -fderiv ℝ (bump 0 (2 * R)) z := fderiv_const_sub 1
          rw [h1, norm_neg]
          refine (norm_fderiv_bump_le hb0 hM z).trans (le_of_eq ?_)
          field_simp)
        (fun z hz => by
          have h1 : fderiv ℝ w z = -fderiv ℝ (bump 0 (2 * R)) z := fderiv_const_sub 1
          rw [h1, neg_ne_zero] at hz
          have h2 := mt (fderiv_bump_eq_zero (p := 0) (z := z) hb0) hz
          rw [not_or, not_lt, not_lt, sub_zero] at h2
          exact ⟨by rw [sub_zero]; linarith [h2.1], by rw [sub_zero]; exact h2.2⟩)
        (fun z hz => by
          have := hz.1
          rw [sub_zero] at this
          exact this)
        hz
      have e3 : 2 + 8 * π ^ 2 * (M / R) ^ 2 * (2 * R) ^ 2 = 2 + 8 * π ^ 2 * (2 * M) ^ 2 := by
        field_simp
      have i1 : Integrable fun z => ‖fderiv ℝ (f * w) z‖ ^ 2 := by
        have := (N24_4.ground_space univ).energy _ hfw
        rwa [integrableOn_univ] at this
      have i2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
        ((N24_4.ground_space univ).energy f hfu).mono_set (subset_univ _)
      rw [e3, ← hC, ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hC0 (setIntegral_nonneg hS fun _ _ => sq_nonneg _))] at hL
      have h2 : ‖gradFeat univ (f * w)‖ ^ 2 ≤ C * ‖ind hS (gradFeat univ f)‖ ^ 2 := by
        rw [norm_plane_sq hfw, norm_ind_gradFeat_sq hS hfu, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hL (by positivity)
      refine le_of_sq_le_sq (h2.trans_eq ?_) (by positivity)
      rw [mul_pow, sq_sqrt hC0]
    have hind : ‖ind hS (gradFeat univ f)‖ ≤ 2 * ε := by
      have e4 : gradFeat univ f = y + (gradFeat univ f - y) := by abel
      rw [e4, ind_add]
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_ind_le hS (gradFeat univ f - y)
      have h2 : ‖gradFeat univ f - y‖ < ε := by rw [← dist_eq_norm, dist_comm]; exact hlim
      linarith
    have hcut : |⟪y, gradFeat univ (f * w)⟫| ≤ 2 * √C * ε * ε := by
      rw [inner_ind hS y hfw hfd]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖gradFeat univ (f * w)‖ ≤ √C * (2 * ε) :=
        hbd.trans (mul_le_mul_of_nonneg_left hind (sqrt_nonneg _))
      calc ‖ind hS y‖ * ‖gradFeat univ (f * w)‖ ≤ ε * (√C * (2 * ε)) :=
            mul_le_mul htail this (norm_nonneg _) hε.le
        _ = 2 * √C * ε * ε := by ring
    have hsplit : gradFeat univ f = gradFeat univ (f * fun z => 1 - w z) + gradFeat univ (f * w) := by
      have hV := N24_4.ground_space (univ : Set ℂ)
      have e5 : f = f * (fun z => 1 - w z) + f * w := by
        funext z; simp only [Pi.add_apply, Pi.mul_apply]; ring
      conv_lhs => rw [e5]
      exact gradFeat_add hV hg hfw
    have h0g : ⟪y, gradFeat univ (f * fun z => 1 - w z)⟫ = 0 :=
      hyK _ (gradFeat_mem_gradClosure hgW)
    have h6 : ⟪y, gradFeat univ f⟫ = ⟪y, gradFeat univ (f * w)⟫ := by
      rw [hsplit, inner_add_right, h0g, zero_add]
    have h7 : ‖y‖ ^ 2 = ⟪y, y - gradFeat univ f⟫ + ⟪y, gradFeat univ (f * w)⟫ := by
      rw [← h6, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h8 : ⟪y, y - gradFeat univ f⟫ ≤ ‖y‖ * ε := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← dist_eq_norm]; exact hlim.le
    have h9 := (le_abs_self _).trans hcut
    rw [h7]
    nlinarith
  have hlim : Tendsto (fun ε : ℝ => ε * (‖y‖ + 2 * √C * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => ε * (‖y‖ + 2 * √C * ε) := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h0y : ‖y‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  have hy0 : y = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0y (sq_nonneg _))
  rw [hy, sub_eq_zero] at hy0
  rw [hy0]
  exact Submodule.starProjection_apply_mem K x

theorem isClosed_whole {e : PlaneRay} (hη : Continuous e.η)
    (hinf : Tendsto (fun t => ‖e.η t‖) atTop atTop) (hcl : ∀ n : ℕ, IsOpen (e.outside n)) :
    IsClosed (insert 0 (range e.η)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop (‖z‖ + 1))
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hc : IsClosed (e.trace N) := by
    have := (hcl N).isClosed_compl
    rwa [PlaneRay.outside, compl_compl] at this
  have h1 : z ∈ closure (e.trace N) := by
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨a, ha, haz⟩ := Metric.mem_closure_iff.1 hz (min r 1) (lt_min hr one_pos)
    refine ⟨a, ?_, haz.trans_le (min_le_left _ _)⟩
    rcases ha with ha | ⟨t, rfl⟩
    · exact Or.inl ha
    refine Or.inr ⟨t, ?_, rfl⟩
    by_contra htN
    have h2 := hT t (hN.trans (not_le.1 htN).le)
    have h3 : ‖e.η t‖ ≤ ‖z‖ + ‖e.η t - z‖ := norm_le_insert' _ _
    rw [← dist_eq_norm, dist_comm] at h3
    linarith [haz.trans_le (min_le_right r 1)]
  rw [hc.closure_eq] at h1
  exact insert_subset_insert (image_subset_range _ _) h1

/-- **The Green variances converge** along the initial pieces of a ray. -/
theorem greenCov_tendsto {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hinf : Tendsto (fun t => ‖e.η t‖) atTop atTop) (hgeo : ∀ n : ℕ, e.geometricTo n)
    (φ : PlaneTest) :
    Tendsto (fun n : ℕ => greenCov (e.outside n) φ φ) atTop
      (𝓝 (greenCov (insert 0 (range e.η))ᶜ φ φ)) := by
  have hopen (n : ℕ) : IsOpen (e.outside n) :=
    (N21_3.isClosed_trace e n (hgeo n).1 (hgeo n).2.2.1).isOpen_compl
  set W : Set ℂ := (insert 0 (range e.η))ᶜ with hW
  have hWo : IsOpen W := (isClosed_whole hη hinf hopen).isOpen_compl
  set U : ℕ → Set ℂ := fun n => e.outside n with hU
  have hUa : Antitone U := fun m n h => compl_subset_compl.2
    (insert_subset_insert (image_mono (Iic_subset_Iic.2 (by exact_mod_cast h))))
  have hWU (n : ℕ) : W ⊆ U n :=
    compl_subset_compl.2 (insert_subset_insert (image_subset_range _ _))
  have hfin : IsFiniteMeasure (testMeasPos φ) ∧ IsFiniteMeasure (testMeasNeg φ) :=
    ⟨(isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1,
      (isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1⟩
  have := hfin.1
  have := hfin.2
  set μ := (testMeasPos φ).restrict (U 0)
  set ν := (testMeasNeg φ).restrict (U 0)
  have up {m : Measure ℂ} (h : IsAdmissibleDual (U 0) (zeroSpace (U 0)) m) :
      IsAdmissibleDual univ (zeroSpace (U 0)) m := by
    obtain ⟨h1, ⟨K, hK, _, hK0⟩, h3⟩ := h
    exact ⟨h1, ⟨K, hK, by simp, hK0⟩, by rw [← N24_4.ground_dual]; exact h3⟩
  have hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ :=
    up (N22_1.trace_positive_admissible_to (hgeo 0) φ)
  have hν : IsAdmissibleDual univ (zeroSpace (U 0)) ν :=
    up (N22_1.trace_negative_admissible_to (hgeo 0) φ)
  have form (V : Set ℂ) (hV : IsOpen V) (hsub : V ⊆ U 0) :
      greenCov V φ φ = ‖rieszVec univ (zeroSpace V) μ - rieszVec univ (zeroSpace V) ν‖ ^ 2 := by
    have hμV := N24_4.ground_bound hsub hμ
    have hνV := N24_4.ground_bound hsub hν
    have tr (a b : Measure ℂ) [IsFiniteMeasure a] [IsFiniteMeasure b] :
        dualCov V (zeroSpace V) a b =
          dualCov V (zeroSpace V) (a.restrict (U 0)) (b.restrict (U 0)) := by
      rw [dualCov_zeroSpace_restrict hV, dualCov_zeroSpace_restrict hV (μ := a.restrict (U 0))
        (ν := b.restrict (U 0)), Measure.restrict_restrict_of_subset hsub,
        Measure.restrict_restrict_of_subset hsub]
    unfold greenCov zeroGFFTestCov
    rw [tr (testMeasPos φ) (testMeasPos φ), tr (testMeasPos φ) (testMeasNeg φ),
      tr (testMeasNeg φ) (testMeasPos φ), tr (testMeasNeg φ) (testMeasNeg φ),
      N24_4.ground_cov hμV hμV, N24_4.ground_cov hμV hνV, N24_4.ground_cov hνV hμV,
      N24_4.ground_cov hνV hνV, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have lim (m : Measure ℂ) (hm : IsAdmissibleDual univ (zeroSpace (U 0)) m) :
      Tendsto (fun n => rieszVec univ (zeroSpace (U n)) m) atTop
        (𝓝 (rieszVec univ (zeroSpace W) m)) := by
    obtain ⟨x, _, hx⟩ := N24_4.ground_limit hUa hm
    have hcl (n : ℕ) : IsClosed (gradClosure univ (zeroSpace (U n)) : Set (GradSpace univ)) :=
      Submodule.isClosed_topologicalClosure _
    have hxn (n : ℕ) : x ∈ gradClosure univ (zeroSpace (U n)) := by
      refine (hcl n).mem_of_tendsto hx (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      exact N24_4.ground_mono (hUa hk) rieszVec_mem
    have hxW := synth hη h0 hinf hxn
    have hP : (gradClosure univ (zeroSpace W)).starProjection
        (rieszVec univ (zeroSpace (U 0)) m) = rieszVec univ (zeroSpace W) m :=
      N24_4.ground_project (hWU 0) hm
    have hc : Continuous (gradClosure univ (zeroSpace W)).starProjection :=
      ContinuousLinearMap.continuous _
    have ht := (hc.tendsto x).comp hx
    have e1 : (fun n => (gradClosure univ (zeroSpace W)).starProjection
        (rieszVec univ (zeroSpace (U n)) m)) = fun _ => rieszVec univ (zeroSpace W) m := by
      funext n
      have h1 := N24_4.ground_project (hWU n) (N24_4.ground_bound (hUa (Nat.zero_le n)) hm)
      exact h1
    rw [Function.comp_def, e1, (Submodule.starProjection_eq_self_iff).2 hxW] at ht
    rw [tendsto_nhds_unique tendsto_const_nhds ht]
    exact hx
  have hmain := ((lim μ hμ).sub (lim ν hν)).norm.pow 2
  rw [form W hWo (hWU 0)]
  exact hmain.congr fun n => (form (U n) (hopen n) (hUa (Nat.zero_le n))).symm

end IGBlueprint.Lib.N29_7.Green
