import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N35_1ReadTools
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N11_4TwoGates
import IGBlueprint.Lib.N27_5FinLRRead

/-!
Imaginary Geometry IV, Theorem 1.10 at kappa = 2: a domain with one point removed. The field, the
mean and the flow lines of the domain are those of the domain with the point put back, so
determination on the larger domain gives determination on the punctured one. The complement of the
larger domain contains a continuum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

namespace Point

/-! ### The mean -/

/-- A bounded harmonic function extends harmonically over an isolated singularity. -/
theorem ext_bounded {u : ℂ → ℝ} {r C : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (ball (0:ℂ) r \ {0})) (hb : ∀ y ∈ ball (0:ℂ) r \ {0}, |u y| ≤ C) :
    ∃ Q : ℂ → ℝ, HarmonicOnNhd Q (ball 0 r) ∧ ∀ y ∈ ball (0:ℂ) r \ {0}, Q y = u y := by
  obtain ⟨L, hL⟩ := HarmRemovable.exists_tendsto_of_bounded hr hu hb
  have hQh : HarmonicOnNhd (Function.update u 0 L) (ball 0 r \ {0}) := fun y hy => by
    refine (harmonicAt_congr_nhds ?_).2 (hu y hy)
    filter_upwards [isOpen_compl_singleton.mem_nhds hy.2] with t ht
    exact Function.update_of_ne ht _ _
  refine ⟨Function.update u 0 L, fun y hy => ?_, fun y hy => Function.update_of_ne hy.2 _ _⟩
  by_cases h : y = 0
  · subst h
    exact N80GreenDisk.harmonicAt_removable hr hQh (continuousAt_update_same.2 hL)
  · exact hQh y ⟨hy, h⟩

/-! ### The domain with the point put back -/

variable {U U' : Window} {a : ℂ}

theorem mem_of_ne (hU' : points U' = points U ∪ {a}) {v : ℂ} (hv : v ∈ points U') (h : v ≠ a) :
    v ∈ points U := by
  rw [hU'] at hv
  exact hv.resolve_right h

theorem sub_points (hU' : points U' = points U ∪ {a}) : points U ⊆ points U' := by
  rw [hU']; exact subset_union_left

theorem point_mem (hU' : points U' = points U ∪ {a}) : a ∈ points U' := by
  rw [hU']; exact Or.inr rfl

theorem mem_closure_of (hU' : points U' = points U ∪ {a}) : a ∈ closure (points U) := by
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 U'.isOpen a (point_mem hU')
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set t : ℝ := min ε R / 2 with ht
  have ht0 : 0 < t := by positivity
  have htR : t < R := by have := min_le_right ε R; rw [ht]; linarith
  have htε : t < ε := by have := min_le_left ε R; rw [ht]; linarith
  have hd : dist (a + (t:ℂ)) a = t := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  refine ⟨a + t, mem_of_ne hU' (hb (mem_ball.2 (by rw [hd]; exact htR))) ?_, by rw [dist_comm, hd]; exact htε⟩
  intro h
  rw [h, dist_self] at hd
  exact ht0.ne hd

theorem mean_ext (ha : a ∉ points U) (hU' : points U' = points U ∪ {a})
    (m : ℂ → ℝ) (hm : Harmonic (points U) m)
    (hbd : ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C) :
    ∃ m' : ℂ → ℝ, Harmonic (points U') m' ∧ ∀ v ∈ points U, m' v = m v := by
  classical
  obtain ⟨r, C, hr, hC⟩ := hbd
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 U'.isOpen a (point_mem hU')
  set ρ : ℝ := min R r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := by have := min_le_left R r; rw [hρ]; linarith
  have hρr : ρ < r := by have := min_le_right R r; rw [hρ]; linarith
  have hin : ∀ y ∈ ball (0:ℂ) ρ \ {0}, a + y ∈ points U ∧ ‖a + y - a‖ < r := by
    intro y hy
    have hy1 : ‖y‖ < ρ := mem_ball_zero_iff.1 hy.1
    have hn : ‖a + y - a‖ = ‖y‖ := by rw [add_sub_cancel_left]
    refine ⟨mem_of_ne hU' (hb ?_) ?_, by rw [hn]; exact hy1.trans hρr⟩
    · rw [mem_ball, dist_eq_norm, hn]; exact hy1.trans hρR
    · intro h
      exact hy.2 (by simpa using h)
  obtain ⟨Q, hQ, hQu⟩ := ext_bounded (u := fun y => m (a + y)) (C := C) hρ0
    (fun y hy => N80GreenDisk.harmonicAt_comp (T := fun t => a + t) (hm _ (hin y hy).1)
      (analyticAt_const.add analyticAt_id))
    (fun y hy => hC _ (hin y hy).1 (hin y hy).2)
  refine ⟨fun v => if v = a then Q 0 else m v, fun v hv => ?_, fun v hv => if_neg (show v ≠ a from fun h => ha (h ▸ hv))⟩
  by_cases hva : v = a
  · subst hva
    have h1 : HarmonicAt (fun t => Q (t - v)) v := by
      refine N80GreenDisk.harmonicAt_comp (T := fun t => t - v) (u := Q) ?_
        (analyticAt_id.sub analyticAt_const)
      rw [sub_self]
      exact hQ 0 (mem_ball_self hρ0)
    refine (harmonicAt_congr_nhds ?_).1 h1
    filter_upwards [ball_mem_nhds v hρ0] with t ht
    by_cases h : t = v
    · simp [h]
    · have h2 : t - v ∈ ball (0:ℂ) ρ \ {0} := by
        refine ⟨?_, fun h0 => h (sub_eq_zero.1 h0)⟩
        rw [mem_ball_zero_iff, ← dist_eq_norm]; exact ht
      rw [if_neg h, hQu _ h2]
      show m (v + (t - v)) = m t
      rw [add_sub_cancel]
  · refine (harmonicAt_congr_nhds ?_).1 (hm v (mem_of_ne hU' hv hva))
    filter_upwards [isOpen_compl_singleton.mem_nhds hva] with t ht
    exact (if_neg ht).symm

theorem adm_of_continuum (V : Window) (K : Set ℂ) (hK : K ⊆ (points V)ᶜ) (hc : IsConnected K)
    (hn : K.Nontrivial) : ZBAdmissible V := by
  obtain ⟨z₀, h0, w, hw, hne⟩ := hn
  have hr : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  refine N79_1Cut.zbAdmissible_of_circles (z₀ := z₀) hr fun ρ hρ hρr => ?_
  have h := hc.isPreconnected.intermediate_value h0 hw
    (f := fun x => ‖x - z₀‖) (by fun_prop)
  have hmem : ρ ∈ Icc ‖z₀ - z₀‖ ‖w - z₀‖ := by
    rw [sub_self, norm_zero]; exact ⟨hρ.le, hρr.le⟩
  obtain ⟨x, hx, hxρ⟩ := h hmem
  exact ⟨x, hK hx, hxρ⟩

/-- The mean, the points and the hypotheses on the larger domain. -/
theorem proper_ext (ha : a ∉ points U) (hU' : points U' = points U ∪ {a})
    (m : ℂ → ℝ) (hm : properMean U m)
    (hbd : ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C)
    (hK : ∃ K : Set ℂ, K ⊆ (points U')ᶜ ∧ IsConnected K ∧ K.Nontrivial) :
    ∃ m' : ℂ → ℝ, properMean U' m' ∧ ∀ v ∈ points U, m' v = m v := by
  obtain ⟨hG, _, hc, hh⟩ := hm
  obtain ⟨m', hm', he⟩ := mean_ext ha hU' m hh hbd
  obtain ⟨K, hK1, hK2, hK3⟩ := hK
  refine ⟨m', ⟨⟨⟨a, point_mem hU'⟩, adm_of_continuum U' K hK1 hK2 hK3⟩, ?_, ?_, hm'⟩, he⟩
  · intro h
    obtain ⟨x, hx⟩ := hK2.nonempty
    exact hK1 hx (by rw [h]; trivial)
  · refine hc.subset_closure (sub_points hU') ?_
    rw [hU']
    exact union_subset subset_closure (singleton_subset_iff.2 (mem_closure_of hU'))

theorem dense_ext (hU' : points U' = points U ∪ {a}) {z : ℕ → ℂ} (hz : denseList U z) :
    denseList U' z := by
  refine ⟨hz.1.trans (sub_points hU'), ?_⟩
  have h1 : a ∈ closure (range z) :=
    closure_minimal hz.2 isClosed_closure (mem_closure_of hU')
  rw [hU']
  exact union_subset hz.2 (singleton_subset_iff.2 h1)

/-- The plane with finitely many points removed is not admissible. -/
theorem not_adm_compl (V : Window) (F : Finset ℂ) (hV : points V = univ \ ↑F) :
    ¬ ZBAdmissible V := by
  intro hA
  refine N25_3Fin.not_adm_top (N25_3Fin.adm_of_anch ?_)
  obtain ⟨R, hR⟩ := F.finite_toSet.isBounded.subset_closedBall (0:ℂ)
  set c : ℂ := ((|R| + 2 : ℝ) : ℂ) with hc
  have hfarF : ∀ b ∈ F, 1 ≤ dist c b := by
    intro b hb
    have h1 := mem_closedBall_zero_iff.1 (hR hb)
    have h2 : ‖c‖ = |R| + 2 := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le c b, le_abs_self R]
  let β : ContDiffBump c := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hfar : ∀ b ∈ F, ∀ x ∈ ball b (1/4), β.normed volume x = 0 := by
    intro b hb x hx
    have h1 : x ∉ closedBall c (1/2) := by
      rw [mem_closedBall, not_le]
      have h2 := dist_triangle c x b
      have h3 := hfarF b hb
      rw [mem_ball] at hx
      rw [dist_comm x]
      linarith
    have h2 : x ∉ tsupport (β.normed volume) := by rw [β.tsupport_normed_eq]; exact h1
    exact image_eq_zero_of_notMem_tsupport h2
  have hsupp : tsupport (β.normed volume) ⊆ (V : Set ℂ) := by
    intro x hx
    change x ∈ points V
    rw [hV]
    refine ⟨mem_univ _, fun h => ?_⟩
    rw [β.tsupport_normed_eq, mem_closedBall] at hx
    change dist x c ≤ 1/2 at hx
    rw [dist_comm] at hx
    linarith [hfarF x h]
  let ζ : TestOn V := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hsupp⟩
  have hfin := (hA ζ).1.2.2
  set μ := testMeasPos ζ with hμ
  have hμ0 : ∀ b ∈ F, μ (ball b (1/4)) = 0 := by
    intro b hb
    rw [hμ, testMeasPos, withDensity_apply _ measurableSet_ball]
    refine setLIntegral_eq_zero measurableSet_ball fun x hx => ?_
    change ENNReal.ofReal (β.normed volume x) = 0
    rw [hfar b hb x hx, ENNReal.ofReal_zero]
  have hred : ∀ G : Finset ℂ, G ⊆ F → dualNormSq (univ \ ↑G) (zeroSpace (univ \ ↑G)) μ
      = dualNormSq univ (zeroSpace univ) μ := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; rw [Finset.coe_empty, sdiff_empty]
    | insert b G _ ih =>
      intro hG
      have e : (univ : Set ℂ) \ ↑(insert b G) = (univ \ ↑G) \ {b} := by
        ext v
        simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]
        exact and_comm
      rw [e, N21_2Fin.dualNormSq_puncture (isOpen_univ.sdiff G.finite_toSet.isClosed) b
        (by norm_num : (0:ℝ) < 1/4) (hμ0 b (hG (Finset.mem_insert_self _ _))),
        ih ((Finset.subset_insert _ _).trans hG)]
  have hVs : (V : Set ℂ) = univ \ ↑F := hV
  rw [hVs, hred F subset_rfl] at hfin
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, subset_univ _⟩,
    (dualNormSq univ (zeroSpace univ) μ).toReal, ENNReal.toReal_nonneg, ?_, fun f hf => ?_⟩
  · exact β.integral_normed
  change (∫ z, f z * β.normed volume z) ^ 2 ≤ _ * dirichletEnergyOn univ f
  have hint : ∫ z, f z * β.normed volume z = ∫ z, f z ∂μ := by
    rw [hμ, testMeasPos, integral_withDensity_eq_integral_toReal_smul
      (by exact (ENNReal.measurable_ofReal.comp β.continuous_normed.measurable))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change f x * β.normed volume x = (ENNReal.ofReal (β.normed volume x)).toReal • f x
    rw [ENNReal.toReal_ofReal (β.nonneg_normed x), smul_eq_mul, mul_comm]
  have hf' : f ∈ zeroSpace (univ : Set ℂ) := hf
  have he0 : 0 ≤ dirichletEnergyOn univ f := by unfold dirichletEnergyOn; positivity
  rcases he0.lt_or_eq with he | he
  · have h1 : ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn univ f)
        ≤ dualNormSq univ (zeroSpace univ) μ :=
      le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace (univ : Set ℂ) | 0 < dirichletEnergyOn univ g}) =>
        ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn univ g)) f ⟨hf', he⟩
    have h2 := ENNReal.toReal_mono hfin.ne h1
    rw [ENNReal.toReal_ofReal (by positivity), div_le_iff₀ he] at h2
    rw [hint]; exact h2
  · have hf0 : f = 0 := by
      have hfc : Continuous (fderiv ℝ f) := hf'.1.continuous_fderiv (by simp)
      have hsq : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 := by fun_prop
      have hcs : HasCompactSupport fun z => ‖fderiv ℝ f z‖ ^ 2 :=
        (hf'.2.1.fderiv ℝ).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
      have h1 : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 0 := by
        unfold dirichletEnergyOn at he
        rw [Measure.restrict_univ] at he
        have : (2 * π)⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.1 he.symm).resolve_left this
      have h2 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
        (hsq.integrable_of_hasCompactSupport hcs)).1 h1
      have h3 := (hsq.ae_eq_iff_eq volume continuous_const).1 h2
      have h4 : ∀ z, fderiv ℝ f z = 0 := fun z => by
        have : ‖fderiv ℝ f z‖ ^ 2 = 0 := congrFun h3 z
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
      have h5 := is_const_of_fderiv_eq_zero (hf'.1.differentiable (by simp)) h4
      obtain ⟨R, hR⟩ := hf'.2.1.isCompact.isBounded.subset_closedBall (0:ℂ)
      funext z
      have h6 : ((|R| + 1 : ℝ) : ℂ) ∉ tsupport f := fun h => by
        have := mem_closedBall_zero_iff.1 (hR h)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        linarith [le_abs_self R]
      rw [h5 z ((|R| + 1 : ℝ) : ℂ), image_eq_zero_of_notMem_tsupport h6]
      rfl
    rw [hf0]
    simp [dirichletEnergyOn]

/-- A continuum in the complement of a larger domain which is not the plane. -/
theorem continuum_of_sub (hsub : points U ⊆ points U') (h : ∃ x, x ∉ points U')
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U')ᶜ A → pole ∉ A → A.Nontrivial) :
    ∃ K : Set ℂ, K ⊆ (points U')ᶜ ∧ IsConnected K ∧ K.Nontrivial := by
  obtain ⟨x, hx⟩ := h
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  have hmem : ∀ y, pt y ∈ (onSphere U')ᶜ ↔ y ∉ points U' := fun y =>
    not_congr ⟨fun ⟨v, hv, he⟩ => hptinj he ▸ hv, fun hy => ⟨y, hy, rfl⟩⟩
  set A := connectedComponentIn (onSphere U')ᶜ (pt x) with hA
  have hxA : pt x ∈ A := mem_connectedComponentIn ((hmem x).2 hx)
  have hAs : A ⊆ (onSphere U')ᶜ := connectedComponentIn_subset _ _
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hcomp : IsCompact ((points U')ᶜ) := by
    obtain ⟨R, hR⟩ := hK
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset U'.isOpen.isClosed_compl fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h1
    exact hv (hsub (hR v (not_le.1 h1)))
  have hT : IsClosed (pt '' (points U')ᶜ) :=
    (hcomp.image OnePoint.continuous_coe).isClosed
  have hcover : A ⊆ pt '' (points U')ᶜ ∪ {pole} := by
    intro q hq
    have h1 := hAs hq
    induction q using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe y => exact Or.inl ⟨y, (hmem y).1 h1, rfl⟩
  have hpole : pole ∉ A := by
    intro hp
    obtain ⟨q, _, h1, h2⟩ := isPreconnected_closed_iff.1 hAc _ _ hT isClosed_singleton hcover
      ⟨pt x, hxA, x, hx, rfl⟩ ⟨pole, hp, rfl⟩
    rw [mem_singleton_iff] at h2
    obtain ⟨y, _, hy⟩ := h1
    rw [h2] at hy
    exact OnePoint.coe_ne_infty y hy
  have hrange : A ⊆ range pt := fun q hq => by
    rcases hcover hq with ⟨y, _, hy⟩ | h1
    · exact ⟨y, hy⟩
    · exact absurd (mem_singleton_iff.1 h1 ▸ hq) hpole
  have himg : pt '' (pt ⁻¹' A) = A := image_preimage_eq_of_subset hrange
  refine ⟨pt ⁻¹' A, fun y hy => (hmem y).1 (hAs hy), ⟨⟨x, hxA⟩, ?_⟩, ?_⟩
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    change IsPreconnected (pt '' (pt ⁻¹' A))
    rw [himg]; exact hAc
  · obtain ⟨p, hp, q, hq, hpq⟩ := hc A ⟨pt x, (hmem x).2 hx, hA⟩ hpole
    obtain ⟨y, rfl⟩ := hrange hp
    obtain ⟨y', rfl⟩ := hrange hq
    exact ⟨y, hp, y', hq, fun h => hpq (by rw [h])⟩

/-! ### The field -/


/-- A continuum in the complement of the larger domain, from the hypotheses of the theorem. -/
theorem continuum_of (ha : a ∉ points U) (hU' : points U' = points U ∪ {a}) (hG : Greenian U)
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U')ᶜ A → pole ∉ A → A.Nontrivial) :
    ∃ K : Set ℂ, K ⊆ (points U')ᶜ ∧ IsConnected K ∧ K.Nontrivial := by
  refine continuum_of_sub (sub_points hU') ?_ hK hc
  by_contra h
  push Not at h
  refine not_adm_compl U {a} ?_ hG.2
  rw [Finset.coe_singleton]
  ext v
  refine ⟨fun hv => ⟨mem_univ _, fun h0 => ha ?_⟩, fun hv => mem_of_ne hU' (h v) hv.2⟩
  rw [mem_singleton_iff] at h0
  exact h0 ▸ hv
variable {V V' : Window} {b : ℂ}

/-- `V'` is `V` with the point `b` put back. -/
structure Punct (V V' : Window) (b : ℂ) : Prop where
  not_mem : b ∉ points V
  eq : points V' = points V ∪ {b}

theorem vanish_near (h : b ∉ points V) (φ : Test V) : ∃ ε > 0, ∀ y ∈ ball b ε, φ y = 0 := by
  have h1 : b ∉ tsupport φ := fun hb => h (φ.tsupport_subset hb)
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl b h1
  exact ⟨ε, hε, fun y hy => image_eq_zero_of_notMem_tsupport (hs hy)⟩

/-- A point does not change the covariance of functions which vanish near it. -/
theorem cov_punct {W : Set ℂ} (hW : IsOpen W) (b : ℂ) {ρ σ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : ∀ y ∈ ball b ε, ρ y = 0) (hσ : ∀ y ∈ ball b ε, σ y = 0) :
    zeroGFFTestCov (W \ {b}) ρ σ = zeroGFFTestCov W ρ σ := by
  have h0 : ∀ τ : ℂ → ℝ, (∀ y ∈ ball b ε, τ y = 0) →
      testMeasPos τ (ball b ε) = 0 ∧ testMeasNeg τ (ball b ε) = 0 := by
    intro τ hτ
    constructor <;>
    · simp only [testMeasPos, testMeasNeg]
      rw [withDensity_apply _ measurableSet_ball]
      exact setLIntegral_eq_zero measurableSet_ball fun y hy => by simp [hτ y hy]
  have hd : ∀ μ ν : Measure ℂ, μ (ball b ε) = 0 → ν (ball b ε) = 0 →
      dualCov (W \ {b}) (zeroSpace (W \ {b})) μ ν = dualCov W (zeroSpace W) μ ν := by
    intro μ ν hμ hν
    have hs : (μ + ν) (ball b ε) = 0 := by rw [Measure.add_apply, hμ, hν, add_zero]
    unfold dualCov
    rw [N21_2Fin.dualNormSq_puncture hW b hε hs, N21_2Fin.dualNormSq_puncture hW b hε hμ,
      N21_2Fin.dualNormSq_puncture hW b hε hν]
  unfold zeroGFFTestCov
  rw [hd _ _ (h0 ρ hρ).1 (h0 σ hσ).1, hd _ _ (h0 ρ hρ).1 (h0 σ hσ).2,
    hd _ _ (h0 ρ hρ).2 (h0 σ hσ).1, hd _ _ (h0 ρ hρ).2 (h0 σ hσ).2]

theorem Punct.le (h : Punct V V' b) : V ≤ V' := sub_points h.eq

theorem Punct.diff (h : Punct V V' b) : points V = points V' \ {b} := by
  ext v
  exact ⟨fun hv => ⟨sub_points h.eq hv, fun h0 => h.not_mem (mem_singleton_iff.1 h0 ▸ hv)⟩,
    fun hv => mem_of_ne h.eq hv.1 hv.2⟩

theorem incl_apply (h : V ≤ V') (φ : Test V) (z : ℂ) : N2_3R.incl V V' φ z = φ z := by
  simp [N2_3R.incl, TestFunction.monoCLM_apply, h]

theorem restrict_incl (h : V ≤ V') (T : Fld V') (φ : Test V) :
    restrictField V T φ = T (N2_3R.incl V V' φ) := by
  rw [N2_3R.restrictField_apply h, N2_3R.asTest_eq h]

theorem gff_restrict (h : Punct V V' b) {m m' : ℂ → ℝ} (he : ∀ v ∈ points V, m' v = m v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Fld V'} (hG : GFF P T m') :
    GFF P (fun ω => restrictField V (T ω)) m := by
  refine ⟨hG.1, (N2_3R.measurable_restrictField h.le).comp hG.2.1, ?_⟩
  have hX : (fun (φ : Test V) ω => restrictField V (T ω) φ - ∫ z, m z * φ z) =
      fun φ ω => T ω (N2_3R.incl V V' φ) - ∫ z, m' z * N2_3R.incl V V' φ z := by
    funext φ ω
    rw [restrict_incl h.le]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [incl_apply h.le]
    by_cases hz : z ∈ points V
    · rw [he z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (φ.tsupport_subset hh), mul_zero, mul_zero]
  rw [hX]
  refine ⟨fun φ => hG.2.2.measurable _, hG.2.2.gaussian.comp_right _,
    fun φ => hG.2.2.centered _, fun φ ψ => (hG.2.2.covariance_eq _ _).trans ?_⟩
  have hf : ∀ χ : Test V, (N2_3R.incl V V' χ : ℂ → ℝ) = χ := fun χ => funext (incl_apply h.le χ)
  rw [hf, hf]
  obtain ⟨ε, hε, h1⟩ := vanish_near h.not_mem φ
  obtain ⟨δ, hδ, h2⟩ := vanish_near h.not_mem ψ
  change zeroGFFTestCov (points V') φ ψ = zeroGFFTestCov (points V) φ ψ
  rw [h.diff]
  exact (cov_punct V'.isOpen b (lt_min hε hδ)
    (fun y hy => h1 y (ball_subset_ball (min_le_left _ _) hy))
    (fun y hy => h2 y (ball_subset_ball (min_le_right _ _) hy))).symm

theorem map_of_gff {m : ℂ → ℝ} (hA : ZBAdmissible V) (hm : LocallyIntegrableOn m (points V))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Fld V} (hG : GFF P T m) :
    P.map T = gffLaw V m := by
  have h2 := N25_2.gff_gffLaw hA hm
  have : IsProbabilityMeasure P := hG.1
  have : IsProbabilityMeasure (gffLaw V m) := h2.1
  refine N21_2Fin.finite_law_fld fun φ => ?_
  rw [integral_map hG.2.1.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
    N26_1Fin.gff_char hA hG φ]
  exact (N26_1Fin.gff_char hA h2 φ).symm

/-- The `L²` norm controls the covariance of densities supported in a disk. -/
theorem cov_le {A : Opens ℂ} (hA : N22_1Fin.Anch A) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℂ → ℝ, Continuous ρ → (∀ z ∉ closedBall (0:ℂ) R, ρ z = 0) →
      zeroGFFTestCov A ρ ρ ≤ C * ∫ z in closedBall (0:ℂ) R, ρ z ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hA.local_bound R
  set B := closedBall (0 : ℂ) R
  have hB : IsCompact B := isCompact_closedBall 0 R
  refine ⟨12 * C, by positivity, fun ρ hρ hρ0 => ?_⟩
  set I := ∫ z in B, ρ z ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have key : ∀ σ : ℂ → ℝ, Continuous σ → (∀ z, 0 ≤ σ z) → (∀ z ∉ B, σ z = 0) → ∀ k : ℝ,
      (∀ z, σ z ^ 2 ≤ k * ρ z ^ 2) →
      (dualNormSq A (zeroSpace A)
        (volume.withDensity fun z => ENNReal.ofReal (σ z))).toReal ≤ (k * I) * C := by
    intro σ hσ hσ0 hσB k hk
    have hk0 : 0 ≤ k * I := by
      have : ∫ z in B, σ z ^ 2 ≤ ∫ z in B, k * ρ z ^ 2 :=
        integral_mono ((hσ.pow 2).continuousOn.integrableOn_compact hB)
          (((continuous_const.mul (hρ.pow 2))).continuousOn.integrableOn_compact hB) hk
      rw [integral_const_mul] at this
      exact (integral_nonneg fun _ => sq_nonneg _).trans this
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk0 hC) (iSup₂_le fun f hf => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hf, hpos⟩ := hf
    have hfc : Continuous f := hf.1.continuous
    rw [div_le_iff₀ hpos]
    have e1 : ∫ x, f x ∂(volume.withDensity fun z => ENNReal.ofReal (σ z)) =
        ∫ x in B, σ x * f x := by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [hσB z hz, zero_mul]).symm
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (ENNReal.ofReal (σ x)).toReal • f x = _
      rw [ENNReal.toReal_ofReal (hσ0 x), smul_eq_mul]
    rw [e1]
    have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict B) (ρ := σ) (f := f)
      ((hσ.pow 2).continuousOn.integrableOn_compact hB)
      ((hfc.pow 2).continuousOn.integrableOn_compact hB)
      ((hσ.mul hfc).continuousOn.integrableOn_compact hB)
    refine h2.trans ?_
    have h3 : ∫ z in B, σ z ^ 2 ≤ k * I := by
      rw [hI, ← integral_const_mul]
      exact integral_mono ((hσ.pow 2).continuousOn.integrableOn_compact hB)
        (((continuous_const.mul (hρ.pow 2))).continuousOn.integrableOn_compact hB) hk
    rw [mul_assoc (k * I)]
    exact mul_le_mul h3 (hb f hf) (integral_nonneg fun _ => sq_nonneg _) hk0
  set p : ℂ → ℝ := fun z => max (ρ z) 0 with hp
  set n : ℂ → ℝ := fun z => max (-ρ z) 0 with hn
  have hpc : Continuous p := hρ.max continuous_const
  have hnc : Continuous n := hρ.neg.max continuous_const
  have hmp : testMeasPos ρ = volume.withDensity fun z => ENNReal.ofReal (p z) := by
    unfold testMeasPos; congr 1; funext z; simp [hp]
  have hmn : testMeasNeg ρ = volume.withDensity fun z => ENNReal.ofReal (n z) := by
    unfold testMeasNeg; congr 1; funext z; simp [hn]
  have hbound : ∀ σ ∈ ({p, n} : Set (ℂ → ℝ)), Continuous σ ∧ (∀ z, 0 ≤ σ z) ∧
      (∀ z ∉ B, σ z = 0) ∧ ∀ z, σ z ≤ |ρ z| := by
    rintro σ (rfl | rfl)
    · exact ⟨hpc, fun z => le_max_right _ _, fun z hz => by simp [hp, hρ0 z hz],
        fun z => max_le (le_abs_self _) (abs_nonneg _)⟩
    · exact ⟨hnc, fun z => le_max_right _ _, fun z hz => by simp [hn, hρ0 z hz],
        fun z => max_le (neg_le_abs _) (abs_nonneg _)⟩
  have hcov : ∀ σ ∈ ({p, n} : Set (ℂ → ℝ)), ∀ τ ∈ ({p, n} : Set (ℂ → ℝ)),
      |dualCov A (zeroSpace A) (volume.withDensity fun z => ENNReal.ofReal (σ z))
        (volume.withDensity fun z => ENNReal.ofReal (τ z))| ≤ 3 * C * I := by
    intro σ hσ τ hτ
    obtain ⟨s1, s2, s3, s4⟩ := hbound σ hσ
    obtain ⟨t1, t2, t3, t4⟩ := hbound τ hτ
    have hsq : ∀ (x y k : ℝ), 0 ≤ x → x ≤ k * |y| → x ^ 2 ≤ k ^ 2 * y ^ 2 := fun x y k h0 h1 => by
      rw [← sq_abs y, ← mul_pow]; exact pow_le_pow_left₀ h0 h1 2
    have hadd : (volume.withDensity fun z => ENNReal.ofReal (σ z)) +
        (volume.withDensity fun z => ENNReal.ofReal (τ z)) =
        volume.withDensity fun z => ENNReal.ofReal (σ z + τ z) := by
      rw [← withDensity_add_left (by fun_prop)]
      congr 1; funext z
      exact (ENNReal.ofReal_add (s2 z) (t2 z)).symm
    have a1 := key σ s1 s2 s3 (1 ^ 2) fun z => hsq _ _ 1 (s2 z) (by rw [one_mul]; exact s4 z)
    have a2 := key τ t1 t2 t3 (1 ^ 2) fun z => hsq _ _ 1 (t2 z) (by rw [one_mul]; exact t4 z)
    have a3 := key (fun z => σ z + τ z) (s1.add t1) (fun z => add_nonneg (s2 z) (t2 z))
      (fun z hz => by rw [s3 z hz, t3 z hz, add_zero]) (2 ^ 2)
      fun z => hsq _ _ 2 (add_nonneg (s2 z) (t2 z)) (by rw [two_mul]; exact add_le_add (s4 z) (t4 z))
    unfold dualCov
    rw [hadd, abs_le]
    constructor <;>
    · have b1 := ENNReal.toReal_nonneg (a := dualNormSq A (zeroSpace A)
        (volume.withDensity fun z => ENNReal.ofReal (σ z)))
      have b2 := ENNReal.toReal_nonneg (a := dualNormSq A (zeroSpace A)
        (volume.withDensity fun z => ENNReal.ofReal (τ z)))
      have b3 := ENNReal.toReal_nonneg (a := dualNormSq A (zeroSpace A)
        (volume.withDensity fun z => ENNReal.ofReal (σ z + τ z)))
      nlinarith [mul_nonneg hC hI0]
  have mp : p ∈ ({p, n} : Set (ℂ → ℝ)) := Or.inl rfl
  have mn : n ∈ ({p, n} : Set (ℂ → ℝ)) := Or.inr rfl
  unfold zeroGFFTestCov
  rw [hmp, hmn]
  have c1 := abs_le.1 (hcov p mp p mp)
  have c2 := abs_le.1 (hcov p mp n mn)
  have c3 := abs_le.1 (hcov n mn p mp)
  have c4 := abs_le.1 (hcov n mn n mn)
  linarith [c1.2, c2.1, c3.1, c4.2]

theorem int_ball_le {f : ℂ → ℝ} {c : ℂ} {r K : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ z ∉ closedBall c r, f z = 0) (hK : ∀ z ∈ closedBall c r, |f z| ≤ K) :
    |∫ z, f z| ≤ K * (π * r ^ 2) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall c r) (C := K)
    measure_closedBall_lt_top (fun z hz => by rw [Real.norm_eq_abs]; exact hK z hz)
  have h2 : volume.real (closedBall c r) = π * r ^ 2 := by
    simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr, mul_comm]
  rwa [Real.norm_eq_abs, h2] at h1

/-- **The field on the larger domain is a measurable function of the field on the punctured one.** -/
theorem exists_inverse (h : Punct V V' b) (hA : ZBAdmissible V') {m' : ℂ → ℝ}
    (hm' : ContinuousOn m' (points V')) :
    ∃ G : Fld V → Fld V', Measurable G ∧ ∀ᵐ T ∂gffLaw V' m', G (restrictField V T) = T := by
  classical
  have hbV : b ∈ points V' := point_mem h.eq
  obtain ⟨e₀, he₀, hb0⟩ := Metric.isOpen_iff.1 V'.isOpen b hbV
  set e := e₀ / 2 with he_def
  have he : 0 < e := by positivity
  have heV : closedBall b e ⊆ points V' :=
    (closedBall_subset_ball (by rw [he_def]; linarith)).trans hb0
  let β : ℕ → ContDiffBump b := fun n =>
    ⟨e / 2 ^ (n + 2), e / 2 ^ (n + 1), by positivity,
      div_lt_div_of_pos_left he (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))⟩
  have hβr : ∀ n, (β n).rOut ≤ e := fun n => div_le_self he.le (one_le_pow₀ one_le_two)
  let χ : ℕ → Test V' → Test V' := fun n g =>
    ⟨fun z => β n z * g z, (β n).contDiff.mul g.contDiff, g.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans g.tsupport_subset⟩
  have hχ : ∀ n g z, χ n g z = β n z * g z := fun _ _ _ => rfl
  set g : ℕ × ℕ → Test V' := fun j => distGen V' j
  set S : Set (Fld V') := {T | ∀ j, Tendsto (fun n => T (χ n (g j))) atTop (𝓝 0)} with hS
  have hSm : MeasurableSet S := by
    rw [hS, setOf_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_tendsto (𝓝 0) fun n => measurable_distOn_apply _
  have hinj : Function.Injective fun T : S => restrictField V T.1 := by
    intro T1 T2 h12
    have hg : ∀ j, T1.1 (g j) = T2.1 (g j) := by
      intro j
      have hd : ∀ n, T1.1 (g j) - T2.1 (g j) = T1.1 (χ n (g j)) - T2.1 (χ n (g j)) := by
        intro n
        have hs : tsupport (fun z => (1 - β n z) * g j z) ⊆ points V := by
          intro z hz
          refine mem_of_ne h.eq ((g j).tsupport_subset (tsupport_mul_subset_right hz)) fun h0 => ?_
          have h1 : (fun z => (1 - β n z) * g j z) =ᶠ[𝓝 b] 0 := by
            filter_upwards [(β n).eventuallyEq_one] with t ht
            simp [ht]
          exact (notMem_tsupport_iff_eventuallyEq.2 h1) (h0 ▸ hz)
        let ψ : Test V := ⟨fun z => (1 - β n z) * g j z,
          (contDiff_const.sub (β n).contDiff).mul (g j).contDiff,
          (g j).hasCompactSupport.mul_left, hs⟩
        have hsum : g j = N2_3R.incl V V' ψ + χ n (g j) := by
          ext z
          change g j z = N2_3R.incl V V' ψ z + β n z * g j z
          rw [incl_apply h.le]
          change g j z = (1 - β n z) * g j z + β n z * g j z
          ring
        have h3 : T1.1 (N2_3R.incl V V' ψ) = T2.1 (N2_3R.incl V V' ψ) := by
          rw [← restrict_incl h.le, ← restrict_incl h.le]
          exact DFunLike.congr_fun h12 ψ
        conv_lhs => rw [hsum]
        rw [map_add, map_add, h3]
        ring
      have h4 := ((T1.2 j).sub (T2.2 j)).congr fun n => (hd n).symm
      rw [sub_zero] at h4
      exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h4)
    refine Subtype.ext ((measurableEmbedding_pairJ V').injective (funext fun c => ?_))
    have h5 : ((T1.1 : Test V' →ₗ[ℝ] ℝ).toAddMonoidHom.comp (comb V')) =
        (T2.1 : Test V' →ₗ[ℝ] ℝ).toAddMonoidHom.comp (comb V') := by
      refine Finsupp.addHom_ext fun j n => ?_
      have : comb V' (Finsupp.single j n) = n • g j := by
        simp [comb, g]
      simp [this, hg j]
    exact DFunLike.congr_fun h5 c
  have hP := N25_2.gff_gffLaw hA (hm'.locallyIntegrableOn V'.isOpen.measurableSet)
  have : IsProbabilityMeasure (gffLaw V' m') := hP.1
  have hae : ∀ᵐ T ∂gffLaw V' m', T ∈ S := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨M, hM⟩ := (g j).hasCompactSupport.exists_bound_of_continuous (g j).contDiff.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    obtain ⟨B, hB⟩ := (isCompact_closedBall b e).exists_bound_of_continuousOn (hm'.mono heV)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB b (mem_closedBall_self he.le))
    obtain ⟨C, hC, hcov⟩ := cov_le (N22_1Fin.anch_of_adm hA ⟨b, hbV⟩) (‖b‖ + e)
    have hsmall : ∀ n, ∀ z ∉ closedBall b (β n).rOut, β n z = 0 := fun n z hz => by
      refine image_eq_zero_of_notMem_tsupport fun hh => hz ?_
      rwa [(β n).tsupport_eq] at hh
    have hbnd : ∀ n z, |χ n (g j) z| ≤ M := fun n z => by
      rw [hχ, abs_mul, abs_of_nonneg (β n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (β n).le_one).trans (hM z)
    have hsq : ∀ n, π * (β n).rOut ^ 2 ≤ π * e ^ 2 * (1 / 4) ^ n := fun n => by
      have h1 : (β n).rOut ≤ e * (1 / 2) ^ n := by
        rw [one_div_pow, mul_one_div]
        exact div_le_div_of_nonneg_left he.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (β n).rOut_pos.le h1 2)
        Real.pi_nonneg).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
      norm_num [mul_assoc]
    have hgeo : Summable fun n : ℕ => π * e ^ 2 * (1 / 4 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hgeo0 : Tendsto (fun n : ℕ => B * M * (π * e ^ 2 * (1 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using hgeo.tendsto_atTop_zero.const_mul (B * M)
    have hmean : Tendsto (fun n => ∫ z, m' z * χ n (g j) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hgeo0
      refine (int_ball_le (c := b) (β n).rOut_pos.le (K := B * M) (fun z hz => ?_)
        (fun z hz => ?_)).trans (mul_le_mul_of_nonneg_left (hsq n) (mul_nonneg hB0 hM0))
      · rw [hχ, hsmall n z hz, zero_mul, mul_zero]
      · rw [abs_mul]
        exact mul_le_mul (hB z (closedBall_subset_closedBall (hβr n) hz)) (hbnd n z)
          (abs_nonneg _) hB0
    set X : ℕ → Fld V' → ℝ := fun n T => T (χ n (g j)) - ∫ z, m' z * χ n (g j) z with hX
    have hXm : ∀ n, Measurable (X n) := fun n => (measurable_distOn_apply _).sub_const _
    have hint : ∀ n, Integrable (fun T => X n T ^ 2) (gffLaw V' m') := fun n =>
      (hP.2.2.gaussian.hasGaussianLaw_eval (χ n (g j))).memLp_two.integrable_sq
    have hvar : ∀ n, ∫ T, X n T ^ 2 ∂gffLaw V' m' ≤ C * (M ^ 2 * (π * e ^ 2 * (1 / 4) ^ n)) := by
      intro n
      have h1 : ∫ T, X n T ^ 2 ∂gffLaw V' m' = zeroGFFTestCov V' (χ n (g j)) (χ n (g j)) := by
        refine Eq.trans ?_ (hP.2.2.covariance_eq _ _)
        have h0 : ∫ T, X n T ∂gffLaw V' m' = 0 := hP.2.2.centered (χ n (g j))
        rw [covariance]
        refine integral_congr_ae (Eventually.of_forall fun T => ?_)
        change X n T ^ 2 = (X n T - ∫ T, X n T ∂gffLaw V' m') * (X n T - ∫ T, X n T ∂gffLaw V' m')
        rw [h0, sub_zero, sq]
      have h2 : ∀ z ∉ closedBall b (β n).rOut, χ n (g j) z = 0 := fun z hz => by
        rw [hχ, hsmall n z hz, zero_mul]
      have h3 : ∀ z ∉ closedBall (0:ℂ) (‖b‖ + e), χ n (g j) z = 0 := fun z hz => by
        refine h2 z fun hh => hz ?_
        refine closedBall_subset_closedBall' ?_ (closedBall_subset_closedBall (hβr n) hh)
        rw [dist_zero_right, add_comm]
      rw [h1]
      refine (hcov _ (χ n (g j)).contDiff.continuous h3).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h3 z hz, zero_pow two_ne_zero]]
      refine (le_abs_self _).trans ((int_ball_le (c := b) (β n).rOut_pos.le (K := M ^ 2)
        (fun z hz => by rw [h2 z hz, zero_pow two_ne_zero]) (fun z _ => ?_)).trans
        (mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg M)))
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbnd n z) 2
    have hsum : ∫⁻ T, ∑' n, ENNReal.ofReal (X n T ^ 2) ∂gffLaw V' m' ≠ ⊤ := by
      rw [lintegral_tsum fun n => ((hXm n).pow_const 2).ennreal_ofReal.aemeasurable]
      refine ne_top_of_le_ne_top (((hgeo.mul_left (M ^ 2)).mul_left C).tsum_ofReal_ne_top)
        (ENNReal.tsum_le_tsum fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hvar n)
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun n => ((hXm n).pow_const 2).ennreal_ofReal)
      hsum] with T hT
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT.ne)
    have h2 := h1.sqrt
    simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs,
      ENNReal.toReal_zero, Real.sqrt_zero] at h2
    have h3 := ((tendsto_zero_iff_abs_tendsto_zero _).2 h2).add hmean
    rw [add_zero] at h3
    exact h3.congr fun n => sub_add_cancel _ _
  have : StandardBorelSpace S := hSm.standardBorel
  have hf : Measurable fun T : S => restrictField V T.1 :=
    (N2_3R.measurable_restrictField h.le).comp measurable_subtype_coe
  obtain ⟨G, hG, hGe⟩ := (hf.measurableEmbedding hinj).exists_measurable_extend
    (g := Subtype.val) measurable_subtype_coe (fun _ => ⟨0⟩)
  exact ⟨G, hG, hae.mono fun T hT => congrFun hGe ⟨T, hT⟩⟩

end Point

end IGBlueprint.Lib.P6b
