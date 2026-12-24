import IGBlueprint.Lib.PrintedP5A3ClosedEne

/-!
# The multiplier followed by the projection off the energy near a set is Hilbert-Schmidt

From the subharmonicity of the squares (`sub_of_orth`): mean value bound, then a bound for the sum of squares of an
orthonormal family, then the Hilbert-Schmidt bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.PrintedP5.Ene

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint.Lib IGBlueprint.Lib.N30_2MultiplierRiesz IGBlueprint.Lib.N30_2CompletedMultiplier
open IGBlueprint.Lib.N30_4FinEne IGBlueprint.Lib.N30_2LocalEnergySpace IGBlueprint.Lib.N30_2PlanarSquare
open IGBlueprint.Lib.N30_2EnergyLocalRep IGBlueprint.Lib.N30_2BoundaryGaussian
open IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

variable {U : Window}

/-- The mass of the annular kernel. -/
def mass : ℝ := ∫ x : ℂ, bmp (Complex.normSq x)

theorem scaled (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℂ, bmp (Complex.normSq (x - z) / ε ^ 2) = ε ^ 2 * mass := by
  rw [integral_sub_right_eq_self (fun x : ℂ => bmp (Complex.normSq x / ε ^ 2)) z]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun x : ℂ => bmp (Complex.normSq x)) hε.le
  rw [Complex.finrank_real_complex, smul_eq_mul] at h
  rw [mass, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show bmp _ = bmp _
  rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
  congr 1
  field_simp

theorem cont_kern (z : ℂ) (ε : ℝ) : Continuous fun x : ℂ => bmp (Complex.normSq (x - z) / ε ^ 2) :=
  bmp.continuous.comp ((Complex.continuous_normSq.comp (continuous_id.sub continuous_const)).div_const _)

theorem kern_out {z x : ℂ} {ε : ℝ} (hε : 0 < ε) (hx : x ∉ closedBall z ε) :
    bmp (Complex.normSq (x - z) / ε ^ 2) = 0 := by
  refine bmp_zero (Or.inr ?_)
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  rw [le_div_iff₀ (by positivity), one_mul, Complex.normSq_eq_norm_sq]
  gcongr

theorem mass_pos : 0 < mass := by
  have hc : HasCompactSupport fun x : ℂ => bmp (Complex.normSq x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun x hx => ?_
    simpa using kern_out (z := 0) one_pos hx
  have hcont : Continuous fun x : ℂ => bmp (Complex.normSq x) := bmp.continuous.comp Complex.continuous_normSq
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun _ => bmp.nonneg)
    (x := ((Real.sqrt (5 / 8) : ℝ) : ℂ)) ?_
  have h : Complex.normSq ((Real.sqrt (5 / 8) : ℝ) : ℂ) = 5 / 8 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  rw [h, bmp.one_of_mem_closedBall (mem_closedBall_self bmp.rIn_pos.le)]
  exact one_ne_zero

theorem lap_sub_const {f : ℂ → ℝ} (z x : ℂ) : lap (fun y => f (y - z)) x = lap f (x - z) := by
  have h (g : ℂ → ℝ) (v : ℂ) : (fun w => fderiv ℝ (fun y => g (y - z)) w v) = fun w => fderiv ℝ g (w - z) v := by
    funext w
    rw [fderiv_comp_sub]
  have key (v : ℂ) : d2 (fun y => f (y - z)) v x = d2 f v (x - z) := by
    show fderiv ℝ (fun w => fderiv ℝ (fun y => f (y - z)) w v) x v = _
    rw [h f v, fderiv_comp_sub (f := fun w => fderiv ℝ f w v)]
    rfl
  unfold lap
  rw [key, key]

/-- The mean value bound, inside the window or across its boundary. -/
theorem val_bound (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {O : Opens ℂ} {a c l : ℝ} (hl : 0 < l)
    (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφ1 : ∫ z, φ z = 1) {b : H U}
    (hb : b ∈ (supportedEnergy U O)ᗮ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z : ℂ, closedBall z R ⊆ O → closedBall z R ⊆ openSquare a c l →
      (localSquareL2 U a c l b z) ^ 2 ≤ ‖localSquareL2 U a c l b‖ ^ 2 / (mass * R ^ 2) := by
  set v := localSquareL2 U a c l b with hv
  set w : ℂ → ℝ := (meshSquare a c l).indicator fun x => (v x) ^ 2 with hw
  have hwi : Integrable w :=
    IntegrableOn.integrable_indicator (Lp.memLp v).integrable_sq (measurableSet_meshSquare a c l)
  have hw0 : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hwtot : ∫ x, w x = ‖v‖ ^ 2 := by
    rw [hw, integral_indicator (measurableSet_meshSquare a c l), ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (v x) ^ 2 = ⟪v x, v x⟫
    rw [RCLike.inner_apply, conj_trivial, pow_two]
  have hik (z : ℂ) (ε : ℝ) : Integrable fun x => w x * bmp (Complex.normSq (x - z) / ε ^ 2) :=
    (hwi.bdd_mul (cont_kern z ε).aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg bmp.nonneg]; exact bmp.le_one)).congr
      (ae_of_all _ fun x => mul_comm _ _)
  have hm := mass_pos
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hwi.locallyIntegrable 1]
    with z hz hzO hzQ
  set ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hε
  have hε0 : ∀ j, 0 < ε j := fun j => by positivity
  have hεt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε0⟩
  have hlim := hz (fun _ => z) ε hεt (Eventually.of_forall fun j => mem_closedBall_self (by simpa using (hε0 j).le))
  have hzw : w z = (v z) ^ 2 := by
    rw [hw, indicator_of_mem (openSquare_subset_mesh a c l (hzQ (mem_closedBall_self hR.le)))]
  -- the kernel averages
  set A : ℕ → ℝ := fun j => (∫ x, w x * bmp (Complex.normSq (x - z) / ε j ^ 2)) / (mass * ε j ^ 2) with hA
  have hAlim : Tendsto A atTop (𝓝 (w z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun j => π / mass * ⨍ y in closedBall z (ε j), ‖w y - w z‖) (fun j => ?_) ?_)
    · have e := hε0 j
      have hb : IntegrableOn (fun y => ‖w y - w z‖) (closedBall z (ε j)) :=
        (hwi.integrableOn.sub (integrableOn_const (measure_closedBall_lt_top).ne)).norm
      have hk : Integrable fun x => bmp (Complex.normSq (x - z) / ε j ^ 2) := by
        refine (cont_kern z (ε j)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall z (ε j)) fun x hx => kern_out e hx)
      have i2 : A j - w z
          = (∫ x, (w x - w z) * bmp (Complex.normSq (x - z) / ε j ^ 2)) / (mass * ε j ^ 2) := by
        have : (fun x => (w x - w z) * bmp (Complex.normSq (x - z) / ε j ^ 2))
            = fun x => w x * bmp (Complex.normSq (x - z) / ε j ^ 2)
              - w z * bmp (Complex.normSq (x - z) / ε j ^ 2) := funext fun x => sub_mul _ _ _
        rw [this, integral_sub (hik _ _) (hk.const_mul _), integral_const_mul, scaled z e, hA]
        field_simp
      have i3 : ‖∫ x, (w x - w z) * bmp (Complex.normSq (x - z) / ε j ^ 2)‖
          ≤ ∫ x in closedBall z (ε j), ‖w x - w z‖ := by
        rw [← integral_indicator measurableSet_closedBall]
        refine norm_integral_le_of_norm_le (hb.integrable_indicator measurableSet_closedBall)
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ closedBall z (ε j)
        · rw [indicator_of_mem hx, norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [Real.norm_eq_abs, abs_of_nonneg bmp.nonneg]
          exact bmp.le_one
        · rw [indicator_of_notMem hx, kern_out e hx, mul_zero, norm_zero]
      have i4 : ∫ x in closedBall z (ε j), ‖w x - w z‖
          = π * ε j ^ 2 * ⨍ y in closedBall z (ε j), ‖w y - w z‖ := by
        have vol : volume.real (closedBall z (ε j)) = π * ε j ^ 2 := by
          rw [Measure.real, Complex.volume_closedBall]
          simp [ENNReal.toReal_ofReal e.le, mul_comm]
        have := measure_smul_setAverage (μ := volume) (fun y => ‖w y - w z‖) (s := closedBall z (ε j))
          measure_closedBall_lt_top.ne
        rw [vol, smul_eq_mul] at this
        exact this.symm
      rw [i2, norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ mass * ε j ^ 2), div_le_iff₀ (by positivity)]
      refine i3.trans (le_of_eq ?_)
      rw [i4]
      field_simp
    · simpa using hlim.const_mul (π / mass)
  have hsmall : ∀ᶠ j in atTop, A j ≤ ‖v‖ ^ 2 / (mass * R ^ 2) := by
    have : ∀ᶠ j in atTop, ε j ≤ R :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hR)
    filter_upwards [this] with j hj
    have e := hε0 j
    obtain ⟨ψ, sψ, p0, ps, pl⟩ := exists_radial e hj
    set ψz : ℂ → ℝ := fun x => ψ (x - z) with hψz
    have hsupp : tsupport ψz ⊆ closedBall z R := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      have : x - z ∈ closedBall (0 : ℂ) R := ps (subset_tsupport _ hx)
      rw [mem_closedBall, dist_zero_right] at this
      rwa [mem_closedBall, dist_eq_norm]
    have h := sub_of_orth hne hU hl φ hφK hφ1 hb (ψ := ψz) (sψ.comp (contDiff_id.sub contDiff_const))
      ((isCompact_closedBall z R).of_isClosed_subset (isClosed_tsupport _) hsupp) (fun x => p0 _)
      (hsupp.trans hzO) (hsupp.trans (hzQ.trans (openSquare_subset_mesh a c l)))
    have e2 : ∫ x in meshSquare a c l, lap ψz x * (v x) ^ 2
        = (∫ x, w x * bmp (Complex.normSq (x - z) / R ^ 2)) / R ^ 2
          - (∫ x, w x * bmp (Complex.normSq (x - z) / ε j ^ 2)) / ε j ^ 2 := by
      rw [← integral_indicator (measurableSet_meshSquare a c l), ← integral_div, ← integral_div,
        ← integral_sub ((hik z R).div_const _) ((hik z (ε j)).div_const _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have l1 : lap ψz x = lap ψ (x - z) := lap_sub_const z x
      by_cases hx : x ∈ meshSquare a c l
      · rw [indicator_of_mem hx, l1, pl]
        simp only [hw, indicator_of_mem hx]
        ring
      · rw [indicator_of_notMem hx]
        simp only [hw, indicator_of_notMem hx]
        ring
    rw [e2, sub_nonneg] at h
    have h2 : ∫ x, w x * bmp (Complex.normSq (x - z) / R ^ 2) ≤ ‖v‖ ^ 2 := by
      rw [← hwtot]
      exact integral_mono (hik z R) hwi fun x => mul_le_of_le_one_right (hw0 x) bmp.le_one
    have h3 := h.trans (div_le_div_of_nonneg_right h2 (by positivity))
    calc A j = (∫ x, w x * bmp (Complex.normSq (x - z) / ε j ^ 2)) / ε j ^ 2 / mass := by
          rw [hA]; field_simp
      _ ≤ ‖v‖ ^ 2 / R ^ 2 / mass := div_le_div_of_nonneg_right h3 hm.le
      _ = ‖v‖ ^ 2 / (mass * R ^ 2) := by field_simp
  rw [← hzw]
  exact le_of_tendsto hAlim hsmall

/-- Sum of squares of an orthonormal family orthogonal to the energy near `O`. -/
theorem sum_bound (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {O : Opens ℂ} {a c l : ℝ} (hl : 0 < l)
    (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφ1 : ∫ z, φ z = 1) {R : ℝ} (hR : 0 < R)
    {ι : Type} [Fintype ι] {b : ι → H U} (hb : ∀ i, b i ∈ (supportedEnergy U O)ᗮ) (ho : Orthonormal ℝ b) :
    ∀ᵐ z : ℂ, closedBall z R ⊆ O → closedBall z R ⊆ openSquare a c l →
      ∑ i, (localSquareL2 U a c l (b i) z) ^ 2 ≤ ‖localSquareL2 U a c l‖ ^ 2 / (mass * R ^ 2) := by
  classical
  set L := localSquareL2 U a c l with hL
  set K : ℝ := ‖L‖ ^ 2 / (mass * R ^ 2) with hK
  have hm := mass_pos
  have one : ∀ q : ι → ℚ, ∀ᵐ z : ℂ, closedBall z R ⊆ O → closedBall z R ⊆ openSquare a c l →
      (∑ i, (q i : ℝ) * L (b i) z) ^ 2 ≤ K * ∑ i, (q i : ℝ) ^ 2 := by
    intro q
    set β : H U := ∑ i, (q i : ℝ) • b i with hβ
    have hβm : β ∈ (supportedEnergy U O)ᗮ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)
    have hβn : ‖β‖ ^ 2 = ∑ i, (q i : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hβ, ho.inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [conj_trivial, pow_two]
    have hLβ : ∀ᵐ z ∂volume.restrict (meshSquare a c l), L β z = ∑ i, (q i : ℝ) * L (b i) z := by
      have e : L β = ∑ i, (q i : ℝ) • L (b i) := by
        rw [hβ, map_sum]; simp only [map_smul]
      have hs (s : Finset ι) : ⇑(∑ i ∈ s, (q i : ℝ) • L (b i)) =ᵐ[volume.restrict (meshSquare a c l)]
          fun z => ∑ i ∈ s, (q i : ℝ) * L (b i) z := by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          filter_upwards [Lp.coeFn_add ((q i : ℝ) • L (b i)) (∑ j ∈ s, (q j : ℝ) • L (b j)),
            Lp.coeFn_smul (q i : ℝ) (L (b i)), ih] with z h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
      rw [e]
      exact hs Finset.univ
    filter_upwards [val_bound hne hU hl φ hφK hφ1 hβm hR, (ae_restrict_iff' (measurableSet_meshSquare a c l)).1 hLβ]
      with z h1 h2 hzO hzQ
    have hzm := openSquare_subset_mesh a c l (hzQ (mem_closedBall_self hR.le))
    rw [← h2 hzm]
    refine (h1 hzO hzQ).trans ?_
    rw [hK, ← hβn, div_mul_eq_mul_div, ← mul_pow]
    gcongr
    exact L.le_opNorm β
  filter_upwards [ae_all_iff.2 one] with z hz hzO hzQ
  set t : ι → ℝ := fun i => L (b i) z with ht
  have hall : ∀ q : ι → ℝ, (∑ i, q i * t i) ^ 2 ≤ K * ∑ i, q i ^ 2 := by
    have hd : DenseRange (Pi.map fun _ : ι => ((↑) : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    intro q
    refine hd.induction_on q (isClosed_le ?_ ?_) fun p => hz p hzO hzQ
    · exact (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).pow 2
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  have h := hall t
  have e : ∑ i, t i * t i = ∑ i, t i ^ 2 := Finset.sum_congr rfl fun i _ => (pow_two _).symm
  rw [e] at h
  have K0 : 0 ≤ K := by positivity
  have S0 : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  show ∑ i, t i ^ 2 ≤ K
  rcases S0.eq_or_lt with h0 | h0
  · rw [← h0]; exact K0
  · exact le_of_mul_le_mul_right (by rwa [pow_two] at h) h0

theorem gam_out {c : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport (fderiv ℝ c)) : gam c c z = 0 := by
  have h : fderiv ℝ c z = 0 := image_eq_zero_of_notMem_tsupport hz
  simp [gam, h]

theorem cpt_gam {c : ℂ → ℝ} (hc : HasCompactSupport (fderiv ℝ c)) : HasCompactSupport (gam c c) :=
  HasCompactSupport.intro hc.isCompact fun _ hz => gam_out hz

/-- Bessel's inequality twice: the projected adjoint on an orthonormal family is bounded by the
operator on orthonormal families of the subspace. -/
theorem sum_proj_adj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : E →L[ℝ] E) (S : Submodule ℝ E) [S.HasOrthogonalProjection] (C : ℝ)
    (h : ∀ (n : ℕ) (b : Fin n → E), (∀ i, b i ∈ S) → Orthonormal ℝ b → ∑ i, ‖M (b i)‖ ^ 2 ≤ C)
    (e : ℕ → E) (he1 : ∀ k, e k ≠ 0 → ‖e k‖ = 1) (heo : Pairwise (fun i j => ⟪e i, e j⟫ = 0))
    (s : Finset ℕ) : ∑ k ∈ s, ‖S.starProjection (M.adjoint (e k))‖ ^ 2 ≤ C := by
  classical
  set u : ℕ → E := fun k => S.starProjection (M.adjoint (e k)) with hu
  set W : Submodule ℝ E := Submodule.span ℝ (u '' (s : Set ℕ)) with hW
  have hWS : W ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, -, rfl⟩
    exact Submodule.starProjection_apply_mem _ _
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image u)
  set β := stdOrthonormalBasis ℝ W with hβ
  set b : Fin (Module.finrank ℝ W) → E := fun i => (β i : E) with hbdef
  have hbS : ∀ i, b i ∈ S := fun i => hWS (β i).2
  have hbo : Orthonormal ℝ b := β.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have step1 : ∀ k ∈ s, ‖u k‖ ^ 2 = ∑ i, ⟪e k, M (b i)⟫ ^ 2 := by
    intro k hk
    have huk : u k ∈ W := Submodule.subset_span ⟨k, hk, rfl⟩
    have h := β.sum_sq_inner_right ⟨u k, huk⟩
    rw [Submodule.coe_norm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    show ⟪b i, u k⟫ = ⟪e k, M (b i)⟫
    rw [hu, ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hbS i),
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have bessel : ∀ y : E, ∑ k ∈ s, ⟪e k, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    intro y
    have ho : Orthonormal ℝ fun k : { k // e k ≠ 0 } => e k :=
      ⟨fun k => he1 _ k.2, fun i j hij => heo fun h => hij (Subtype.ext h)⟩
    have h := ho.sum_inner_products_le y (s := s.subtype fun k => e k ≠ 0)
    have eq : ∑ k ∈ s.subtype (fun k => e k ≠ 0), ‖⟪e k, y⟫‖ ^ 2 = ∑ k ∈ s, ⟪e k, y⟫ ^ 2 := by
      rw [Finset.sum_subtype_eq_sum_filter (f := fun k => ‖⟪e k, y⟫‖ ^ 2), Finset.sum_filter_of_ne]
      · exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
      · intro k _ hk h0
        rw [h0, inner_zero_left, norm_zero] at hk
        exact hk (zero_pow two_ne_zero)
    exact eq ▸ h
  calc ∑ k ∈ s, ‖u k‖ ^ 2 = ∑ k ∈ s, ∑ i, ⟪e k, M (b i)⟫ ^ 2 := Finset.sum_congr rfl step1
    _ = ∑ i, ∑ k ∈ s, ⟪e k, M (b i)⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, ‖M (b i)‖ ^ 2 := Finset.sum_le_sum fun i _ => bessel _
    _ ≤ C := h _ b hbS hbo

set_option maxHeartbeats 800000 in
/-- The energy of a cut element: the cut by the square, and the weighted mass of the element. -/
theorem energy_cut (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {θ : ℂ → ℝ} (hθ : Sm θ)
    (hθg : HasCompactSupport (fderiv ℝ θ)) (hθ1 : ∀ z, |θ z| ≤ 1) (hθθ : Sm fun z => θ z * θ z)
    (hθθg : HasCompactSupport (fderiv ℝ fun z => θ z * θ z)) (hθθ1 : ∀ z, |θ z * θ z| ≤ 1) {a c l R : ℝ}
    (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφ1 : ∫ z, φ z = 1)
    (hR : 0 < R) (hgQ : ∀ z ∈ tsupport (fderiv ℝ θ), closedBall z R ⊆ openSquare a c l) (b : H U) :
    ‖mulGrad U θ hθ b‖ ^ 2 = ⟪mulGrad U _ hθθ b, b⟫
      + (2 * π)⁻¹ * ∫ x in meshSquare a c l, gam θ θ x * (localSquareL2 U a c l b x) ^ 2 := by
  set L := localSquareL2 U a c l with hL
  have gc : Continuous (gam θ θ) := cont_gam hθ hθ
  obtain ⟨M, hM⟩ := gc.bounded_above_of_compact_support (cpt_gam hθg)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → zsSub (U : Set ℂ), Tendsto (fun n => gradLin U (f n)) atTop (𝓝 b) := by
    have h : b ∈ closure (range (gradLin U)) := by
      rw [(denseRange_gradLin U).closure_range]; trivial
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 h
    choose f hf using hx
    exact ⟨f, by simpa only [hf] using hxt⟩
  have h1 : Tendsto (fun n => ‖mulGrad U θ hθ (gradLin U (f n))‖ ^ 2) atTop (𝓝 (‖mulGrad U θ hθ b‖ ^ 2)) :=
    ((((mulGrad U θ hθ).continuous.tendsto b).comp hf).norm).pow 2
  have h2 := (((mulGrad U _ hθθ).continuous.tendsto b).comp hf).inner (𝕜 := ℝ) hf
  have h3 := tendsto_weighted_sq ((L.continuous.tendsto b).comp hf) gc.aestronglyMeasurable.restrict
    ((norm_nonneg _).trans (hM 0)) (fun x => hM x)
  refine tendsto_nhds_unique h1 ((h2.add (h3.const_mul (2 * π)⁻¹)).congr fun n => ?_)
  set g := f n with hg
  have e1 : ∫ x in meshSquare a c l, gam θ θ x * (L (gradLin U g) x) ^ 2
      = ∫ x, g.1 x * g.1 x * gam θ θ x := by
    rw [hL, localSquareL2_gradLin hU hl φ hφK hφ1]
    have ae : ∫ x in meshSquare a c l, gam θ θ x * (testSquareLin U a c l g x) ^ 2
        = ∫ x in meshSquare a c l, g.1 x * g.1 x * gam θ θ x := by
      refine integral_congr_ae ?_
      filter_upwards [(test_memLp_square g a c l).coeFn_toLp] with x hx
      change gam θ θ x * ((test_memLp_square g a c l).toLp _ x) ^ 2 = _
      rw [hx]; ring
    rw [ae]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [gam_out fun h => hx (openSquare_subset_mesh a c l (hgQ x h (mem_closedBall_self hR.le))), mul_zero]
  have e2 : ‖mulGrad U θ hθ (gradLin U g)‖ ^ 2
      = -(2 * π)⁻¹ * ∫ z, θ z * g.1 z * lap (fun y => θ y * g.1 y) z := by
    rw [actual_mulGrad_test hne hU hθ hθg zero_le_one hθ1, ← real_inner_self_eq_norm_sq, inner_grad hne hU]
    rfl
  have e3 : ⟪mulGrad U _ hθθ (gradLin U g), gradLin U g⟫
      = -(2 * π)⁻¹ * ∫ z, θ z * θ z * g.1 z * lap g.1 z := by
    rw [actual_mulGrad_test hne hU hθθ hθθg zero_le_one hθθ1, real_inner_comm, inner_grad hne hU]
    rfl
  show ⟪mulGrad U _ hθθ (gradLin U g), gradLin U g⟫
      + (2 * π)⁻¹ * ∫ x in meshSquare a c l, gam θ θ x * (L (gradLin U g) x) ^ 2
      = ‖mulGrad U θ hθ (gradLin U g)‖ ^ 2
  rw [e1, e2, e3, cut_energy hθ (sm_zs g) (cpt_zs g)]
  ring

set_option maxHeartbeats 800000 in
/-- **The Hilbert-Schmidt bound.** -/
theorem hs_bound (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {O : Opens ℂ} {θ : ℂ → ℝ} (hθ : Sm θ)
    (hθg : HasCompactSupport (fderiv ℝ θ)) (hθ1 : ∀ z, |θ z| ≤ 1) (hθO : tsupport θ ⊆ O) {R : ℝ} (hR : 0 < R)
    (hRO : ∀ z ∈ tsupport (fderiv ℝ θ), closedBall z R ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℕ → H U, (∀ k, e k ≠ 0 → ‖e k‖ = 1) → Pairwise (fun i j => ⟪e i, e j⟫ = 0) →
      ∀ s : Finset ℕ,
        ∑ k ∈ s, ‖(supportedEnergy U O)ᗮ.starProjection ((mulGrad U θ hθ).adjoint (e k))‖ ^ 2 ≤ C := by
  classical
  obtain ⟨φ, hφ1⟩ := exists_unit_anchor hne
  obtain ⟨a, c, l, hl, hbig⟩ := exists_interior_square
    ((hθg.isCompact.cthickening (r := R)).union φ.hasCompactSupport.isCompact)
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l :=
    fun z hz => openSquare_subset_mesh a c l (hbig (Or.inr hz))
  have hgQ : ∀ z ∈ tsupport (fderiv ℝ θ), closedBall z R ⊆ openSquare a c l := fun z hz y hy =>
    hbig (Or.inl (mem_cthickening_of_dist_le y z R _ hz hy))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖localSquareL2 U a c l‖ ^ 2 / (mass * R ^ 2) := ⟨_, rfl⟩
  have hm := mass_pos
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have gc : Continuous (gam θ θ) := cont_gam hθ hθ
  have g0 : ∀ z, 0 ≤ gam θ θ z := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have gi : Integrable (gam θ θ) := gc.integrable_of_hasCompactSupport (cpt_gam hθg)
  obtain ⟨M, hM⟩ := gc.bounded_above_of_compact_support (cpt_gam hθg)
  have hθθ : Sm fun z => θ z * θ z := hθ.mul hθ
  have hθθg : HasCompactSupport (fderiv ℝ fun z => θ z * θ z) := by
    refine HasCompactSupport.intro hθg.isCompact fun z hz => ?_
    have h : fderiv ℝ θ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [fderiv_fun_mul (diff_sm hθ z) (diff_sm hθ z), h]
    simp
  have hθθ1 : ∀ z, |θ z * θ z| ≤ 1 := fun z => by
    rw [abs_mul]; exact mul_le_one₀ (hθ1 z) (abs_nonneg _) (hθ1 z)
  -- the energy of the cut element
  have energy (b : H U) : ‖mulGrad U θ hθ b‖ ^ 2
      = ⟪mulGrad U _ hθθ b, b⟫ + (2 * π)⁻¹ * ∫ x in meshSquare a c l, gam θ θ x * (localSquareL2 U a c l b x) ^ 2 := by
    exact energy_cut hne hU hθ hθg hθ1 hθθ hθθg hθθ1 hl φ hφK hφ1 hR hgQ b
  refine ⟨(2 * π)⁻¹ * (K * ∫ z, gam θ θ z), mul_nonneg (by positivity)
    (mul_nonneg K0 (integral_nonneg g0)), fun e he1 heo s => ?_⟩
  refine sum_proj_adj_le (mulGrad U θ hθ) (supportedEnergy U O)ᗮ _ (fun n b hbS hbo => ?_) e he1 heo s
  have step2 : ∀ i, ‖mulGrad U θ hθ (b i)‖ ^ 2 = (2 * π)⁻¹ * ∫ x in meshSquare a c l, gam θ θ x * (localSquareL2 U a c l (b i) x) ^ 2 := by
    intro i
    have h0 : ⟪mulGrad U _ hθθ (b i), b i⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (cutoff_range_supported (B := O) hne hU hθθ
        (tsupport_mul_subset_right.trans hθO) hθθg zero_le_one hθθ1 (b i)) (hbS i)
    rw [energy, h0, zero_add]
  have hint : ∀ i, Integrable (fun x => gam θ θ x * (localSquareL2 U a c l (b i) x) ^ 2) (volume.restrict (meshSquare a c l)) :=
    fun i => (Lp.memLp (localSquareL2 U a c l (b i))).integrable_sq.bdd_mul gc.aestronglyMeasurable.restrict
      (ae_of_all _ fun x => hM x)
  have step3 : ∑ i, ∫ x in meshSquare a c l, gam θ θ x * (localSquareL2 U a c l (b i) x) ^ 2 ≤ K * ∫ z, gam θ θ z := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    have hae := sum_bound hne hU hl φ hφK hφ1 hR hbS hbo
    rw [← hK] at hae
    calc ∫ x in meshSquare a c l, ∑ i, gam θ θ x * (localSquareL2 U a c l (b i) x) ^ 2
        ≤ ∫ x in meshSquare a c l, K * gam θ θ x := by
          refine integral_mono_ae (integrable_finsetSum _ fun i _ => hint i) ((gi.const_mul K).restrict) ?_
          refine ae_restrict_of_ae ?_
          filter_upwards [hae] with x hx
          rw [← Finset.mul_sum]
          by_cases h : x ∈ tsupport (fderiv ℝ θ)
          · rw [mul_comm K]
            exact mul_le_mul_of_nonneg_left (hx (hRO x h) (hgQ x h)) (g0 x)
          · rw [gam_out h, zero_mul, mul_zero]
      _ ≤ ∫ x, K * gam θ θ x := setIntegral_le_integral (gi.const_mul K)
          (ae_of_all _ fun x => mul_nonneg K0 (g0 x))
      _ = K * ∫ z, gam θ θ z := integral_const_mul _ _
  calc ∑ i, ‖mulGrad U θ hθ (b i)‖ ^ 2
      = (2 * π)⁻¹ * ∑ i, ∫ x in meshSquare a c l, gam θ θ x * (localSquareL2 U a c l (b i) x) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => step2 i
    _ ≤ (2 * π)⁻¹ * (K * ∫ z, gam θ θ z) := mul_le_mul_of_nonneg_left step3 (by positivity)

end IGBlueprint.PrintedP5.Ene
