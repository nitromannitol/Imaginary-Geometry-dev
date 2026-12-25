import IGBlueprint.Lib.PrintedP16CurveEndMarkov
import IGBlueprint.Lib.N29_7Marginals

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

/-! # The mean at a time which may be infinite, where the time is finite

The Markov property at a time which may be infinite gives some mean `M`. Where the time is below
`m`, the information and the complement of the curve are those of the time `τ ∧ m`, so `M` is, up
to a multiple of `r`, the mean there: it is the harmonic function read off the curve. -/

/-- Two plane fields which agree on the countably many tests are equal. -/
theorem planeField_eq_of_basic {y z : PlaneField}
    (h : ∀ k (c : CoordJ), y (N29_7.Marginals.basic k c) = z (N29_7.Marginals.basic k c)) :
    y = z := by
  refine DFunLike.ext y z fun ψ => ?_
  obtain ⟨k, hk1, -⟩ := N29_7.Marginals.exists_ballWin (W := univ)
    ψ.hasCompactSupport.isCompact isOpen_univ (subset_univ _)
  set V := N29_7.Marginals.ballWin k with hV
  let ψV : Test V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hk1⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset V ψ.hasCompactSupport.isCompact hk1
  let ψK := mkT V ψV hn
  have hψK : iotaK V n ψK = ψV := by ext; rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    (show ψK ∈ closure (combSub V n : Set _) by
      rw [(dense_combSub V n).closure_eq]; trivial)
  choose c hc using hs
  let Φ : ℕ → PlaneTest := fun j => N29_7.Marginals.basic k (c j)
  have hupψ : N29_7.Marginals.up V ψV = ψ := by
    ext x; rw [N29_7.Marginals.up_apply]; rfl
  have hΦ : Tendsto Φ atTop (𝓝 ψ) := by
    have h1 := (((N2_3R.incl V ⊤).comp (iotaK V n)).continuous.tendsto ψK).comp hlim
    have e1 : ((N2_3R.incl V ⊤).comp (iotaK V n)) ψK = ψ := by
      rw [ContinuousLinearMap.comp_apply, hψK]; exact hupψ
    rw [e1] at h1
    refine h1.congr fun j => ?_
    change N2_3R.incl V ⊤ (iotaK V n (s j)) = N29_7.Marginals.up V (LQGMetric.comb V (c j))
    rw [hc j]; rfl
  have hy : Tendsto (fun j => y (Φ j)) atTop (𝓝 (y ψ)) := (y.continuous.tendsto ψ).comp hΦ
  have hz : Tendsto (fun j => z (Φ j)) atTop (𝓝 (z ψ)) := (z.continuous.tendsto ψ).comp hΦ
  exact tendsto_nhds_unique hy (hz.congr fun j => (h k (c j)).symm)

/-- Two angles with the same point of the circle differ by a multiple of `2 π`. -/
theorem sub_eq_of_cis_eq {a b : ℝ} (h : cis a = cis b) : ∃ j : ℤ, a - b = j * (2 * π) := by
  unfold cis at h
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨j, ?_⟩
  have h' := congrArg Complex.im hj
  simp at h'
  linarith

/-- Two fields which have the same points of the circle on all tests of mass zero and on a test of
mass `2 π / r`, for the countably many tests, differ by a multiple of `r`. -/
theorem eq_shift_of_cis {r : ℝ} (hr : 0 < r) {ρ0 : PlaneTest} (hρ0 : mass ρ0 = 1)
    {y z : PlaneField}
    (hflat : ∀ k (c : CoordJ) (a : ℝ),
      a = 1 ∨ a = Real.sqrt 2 →
      cis (y (a • (N29_7.Marginals.basic k c - mass (N29_7.Marginals.basic k c) • ρ0))) =
        cis (z (a • (N29_7.Marginals.basic k c - mass (N29_7.Marginals.basic k c) • ρ0))))
    (hone : cis (y ((2 * π / r) • ρ0)) = cis (z ((2 * π / r) • ρ0))) :
    ∃ j : ℤ, y = shift z (j * r) := by
  set u : ℝ := 2 * π / r with hu
  have hur : r * u = 2 * π := by rw [hu]; field_simp
  have h2π : (2 : ℝ) * π ≠ 0 := by positivity
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hur
    exact h2π hur.symm
  obtain ⟨j, hj⟩ := sub_eq_of_cis_eq hone
  have h0 : y ρ0 - z ρ0 = j * r := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, ← hur] at hj
    refine mul_left_cancel₀ hu0 (hj.trans ?_)
    ring
  refine ⟨j, planeField_eq_of_basic fun k c => ?_⟩
  set β := N29_7.Marginals.basic k c with hβ
  set f : PlaneTest := β - mass β • ρ0 with hf
  have hf0 : y f = z f := by
    have h1 := hflat k c 1 (Or.inl rfl)
    have h2 := hflat k c (Real.sqrt 2) (Or.inr rfl)
    rw [← hβ, ← hf] at h1 h2
    rw [one_smul] at h1
    obtain ⟨j1, hj1⟩ := sub_eq_of_cis_eq h1
    obtain ⟨j2, hj2⟩ := sub_eq_of_cis_eq h2
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, hj1] at hj2
    have h3 : Real.sqrt 2 * (j1 : ℝ) = j2 := by
      refine mul_right_cancel₀ h2π ?_
      rw [mul_assoc]
      exact hj2
    have h4 : j1 = 0 := by
      by_contra h
      exact (irrational_sqrt_two.mul_intCast h).ne_int j2 h3
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hj1
    exact hj1
  have hsp (w : PlaneField) : w β = w f + mass β * w ρ0 := by
    have e : β = f + mass β • ρ0 := by rw [hf, sub_add_cancel]
    conv_lhs => rw [e]
    rw [map_add, map_smul, smul_eq_mul]
  rw [IGBlueprint.Lib.N21_2.shift_apply, hsp y, hsp z, hf0,
    show y ρ0 = z ρ0 + j * r by linarith]
  ring

/-- A representation by a function plus a multiple of `r` survives a shift by another one. -/
theorem represents_shift {M : PlaneField} {A : Set ℂ} {g : ℂ → ℝ} (hg : ContinuousOn g A)
    {r : ℝ} {i j : ℤ} (h : Represents M A (fun z => g z + i * r)) :
    Represents (shift M (j * r)) A (fun z => g z + ((i + j : ℤ) : ℝ) * r) := by
  intro ψ hψ
  have hgi : ContinuousOn (fun z => g z + i * r) A := hg.add continuousOn_const
  have hint : Integrable (fun z => (g z + i * r) * ψ z) := by
    have hon : IntegrableOn (fun z => (g z + i * r) * ψ z) (tsupport ψ) :=
      ((hgi.mono hψ).mul ψ.continuous.continuousOn).integrableOn_compact
        ψ.hasCompactSupport.isCompact
    exact hon.integrable_of_forall_notMem_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hψi : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have e : (fun z => (g z + ((i + j : ℤ) : ℝ) * r) * ψ z) =
      fun z => (g z + i * r) * ψ z + j * r * ψ z := by
    funext z
    push_cast
    ring
  rw [IGBlueprint.Lib.N21_2.shift_apply, h ψ hψ, e, integral_add hint (hψi.const_mul _),
    integral_const_mul]
  rfl

/-- **The mean where the time is finite.** Any mean of the Markov property at a time which may be
infinite is, at finite times, the harmonic mean off the curve up to a multiple of `r`. -/
theorem plane_markov_curve_end_repr (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) {τ : PlaneRay → EReal}
    (hτ : AEMeasurable τ p.rayLaw) (hbot : ∀ᵐ e ∂p.rayLaw, τ e ≠ ⊥)
    (hstop : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ (t : EReal)})
    (M : PlanePair p → PlaneField)
    (hM : ModGreenGiven J (⨆ n, readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) Prod.snd M
      (fun x => outsideUpTo x.1 (τ x.1))) :
    ∀ᵐ x ∂J, τ x.1 ≠ ⊤ → x.1.hasBanks p (τ x.1).toReal ∧
      ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1).toReal)
        (fun z => x.1.mean p (τ x.1).toReal z + n * p.r) := by
  have : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  set F : ℕ → MeasurableSpace (PlanePair p) :=
    fun n => readSigma J (fun x => x.1.record p.ρ (stopAt τ n x.1)) with hF
  have hmono : Monotone F := readSigma_stop_mono p hp J hJf hτ hbot
  have hle (n : ℕ) : F n ≤ (inferInstance : MeasurableSpace (PlanePair p)) :=
    IGBlueprint.Lib.N21_3.readSigma_le _ _
  have hFeq : (fun n => readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) = F :=
    funext fun n => readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ n)
  rw [hFeq] at hM
  have hFsup : ⨆ n, F n ≤ (inferInstance : MeasurableSpace (PlanePair p)) := iSup_le hle
  have hbJ : ∀ᵐ x ∂J, τ x.1 ≠ ⊥ := by
    have h := hbot
    rw [← hJf] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hτJ : ∀ᵐ x ∂J, τ x.1 = hτ.mk τ x.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e => τ e = hτ.mk τ e)
      measurable_fst.aemeasurable ?_
    rw [hJf]
    exact hτ.ae_eq_mk
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : PlaneTest, mass ρ0 = 1 :=
    ⟨IGBlueprint.Lib.N29_7.Growth.bump 1 0, IGBlueprint.Lib.N29_7.Growth.integral_bump one_pos 0⟩
  -- where the time is below `m`
  have hat (m : ℕ) : ∀ᵐ x ∂J, τ x.1 < ((m : ℝ) : EReal) →
      x.1.hasBanks p (τ x.1).toReal ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1).toReal)
          (fun z => x.1.mean p (τ x.1).toReal z + n * p.r) := by
    obtain ⟨Mm, hR, hG⟩ := plane_markov_curve p hp J hJ hJf (aemeasurable_stopAt hτ m)
      (curveStop_stopAt p hbot hstop m)
    rw [readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ m)] at hG
    change ModGreenGiven J (F m) Prod.snd Mm (fun x => x.1.outside (stopAt τ m x.1)) at hG
    set S : Set (PlanePair p) := {x | hτ.mk τ x.1 < ((m : ℝ) : EReal)} with hS
    have hS0 : MeasurableSet S :=
      measurableSet_lt (hτ.measurable_mk.comp measurable_fst) measurable_const
    have hSτ : ∀ᵐ x ∂J, (x ∈ S ↔ τ x.1 < ((m : ℝ) : EReal)) :=
      hτJ.mono fun x hx => by rw [hS, mem_ofPred_eq, hx]
    have hSm : MeasurableSet[F m] S := by
      refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hS0,
        (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹' {w | w.1 < (m : ℝ)},
        ⟨_, measurableSet_lt measurable_fst measurable_const, rfl⟩, ?_⟩
      filter_upwards [hSτ, hbJ] with x h1 h2
      change x ∈ S ↔ stopAt τ m x.1 < (m : ℝ)
      rw [h1, ← EReal.coe_lt_coe_iff, coe_stopAt h2, min_lt_iff, lt_self_iff_false, or_false]
    have hstopm (x : PlanePair p) (hx : τ x.1 < ((m : ℝ) : EReal)) (n : ℕ) (hn : m ≤ n) :
        stopAt τ n x.1 = stopAt τ m x.1 := by
      have hmn : ((m : ℝ) : EReal) ≤ ((n : ℝ) : EReal) := by exact_mod_cast hn
      unfold stopAt
      rw [min_eq_left (hx.le.trans hmn), min_eq_left hx.le]
    have hstep (n : ℕ) (t : Set (PlanePair p)) (ht : MeasurableSet[F n] t) :
        MeasurableSet[F m] (S ∩ t) := by
      rcases le_total n m with hn | hn
      · exact hSm.inter (hmono hn _ ht)
      obtain ⟨ht0, T, ⟨B, hB, rfl⟩, hT⟩ := IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 ht
      refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hS0.inter ht0,
        (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹'
          ({w | w.1 < (m : ℝ)} ∩ B),
        ⟨_, (measurableSet_lt measurable_fst measurable_const).inter hB, rfl⟩, ?_⟩
      filter_upwards [hT, hSτ, hbJ] with x h1 h2 h3
      have hS1 : x ∈ S ↔ stopAt τ m x.1 < (m : ℝ) := by
        rw [h2, ← EReal.coe_lt_coe_iff, coe_stopAt h3, min_lt_iff, lt_self_iff_false, or_false]
      have key : x ∈ S → (x ∈ t ↔ x.1.record p.ρ (stopAt τ m x.1) ∈ B) := fun hx => by
        rw [h1, mem_preimage, hstopm x (h2.1 hx) n hn]
      exact ⟨fun hx => ⟨hS1.1 hx.1, (key hx.1).1 hx.2⟩,
        fun hx => ⟨hS1.2 hx.1, (key (hS1.2 hx.1)).2 hx.2⟩⟩
    have hloc (t : Set (PlanePair p)) :
        MeasurableSet[⨆ n, F n] (S ∩ t) ↔ MeasurableSet[F m] (S ∩ t) := by
      refine ⟨fun h => ?_, fun h => le_iSup F m _ h⟩
      let A : MeasurableSpace (PlanePair p) :=
        { MeasurableSet' := fun t => MeasurableSet[F m] (S ∩ t)
          measurableSet_empty := by
            rw [inter_empty]; exact @MeasurableSet.empty _ (F m)
          measurableSet_compl := fun t ht => by
            have e : S ∩ tᶜ = S ∩ (S ∩ t)ᶜ := by
              ext x
              simp only [mem_inter_iff, mem_compl_iff]
              tauto
            rw [e]
            exact hSm.inter ht.compl
          measurableSet_iUnion := fun f hf => by
            rw [inter_iUnion]
            exact MeasurableSet.iUnion hf }
      have hsupA : ⨆ n, F n ≤ A := iSup_le hstep
      have h' : MeasurableSet[F m] (S ∩ (S ∩ t)) := hsupA _ h
      rwa [← inter_assoc, inter_self] at h'
    have hchar (ψ : PlaneTest) (hψ : resonant p.r ψ) :
        ∀ᵐ x ∂J, x ∈ S → cis (M x ψ) = cis (Mm x ψ) := by
      have hc := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := J)
        (f := fun x => cis (x.2.rep ψ)) hFsup (hle m) (le_iSup F m _ hSm) hloc
      rw [Filter.EventuallyEq, ae_restrict_iff' hS0] at hc
      filter_upwards [hc, hM.2.2 ψ hψ, hG.2.2 ψ hψ, hSτ, hbJ] with x h1 h2 h3 h4 h5 hx
      have hlt := h4.1 hx
      have e := h2.symm.trans ((h1 hx).trans h3)
      have ht : stopAt τ m x.1 = (τ x.1).toReal := by
        unfold stopAt
        rw [min_eq_left hlt.le]
      have htop : τ x.1 ≠ ⊤ := (hlt.trans (EReal.coe_lt_top _)).ne
      have hset : outsideUpTo x.1 (τ x.1) = x.1.outside (stopAt τ m x.1) := by
        rw [ht]
        conv_lhs => rw [← EReal.coe_toReal htop h5]
        simp only [outsideUpTo, EReal.coe_le_coe_iff]
        rfl
      rw [hset] at e
      have hcis (a b : ℝ) : charGaussian a b = cis a * Complex.exp (-(b : ℂ) / 2) := by
        unfold charGaussian cis
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hcis, hcis] at e
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) e
    have hmass (b : PlaneTest) (a : ℝ) : mass (a • (b - mass b • ρ0)) = 0 := by
      have hi1 : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hi2 : Integrable ρ0 := ρ0.continuous.integrable_of_hasCompactSupport ρ0.hasCompactSupport
      have e : ∀ z, (a • (b - mass b • ρ0)) z = a * (b z - mass b * ρ0 z) := fun z => rfl
      unfold mass at hρ0 e ⊢
      simp only [e]
      rw [integral_const_mul, integral_sub hi1 (hi2.const_mul _), integral_const_mul, hρ0, mul_one,
        sub_self, mul_zero]
    have hres0 (b : PlaneTest) (a : ℝ) : resonant p.r (a • (b - mass b • ρ0)) :=
      ⟨0, by rw [hmass]; simp⟩
    have hres1 : resonant p.r ((2 * π / p.r) • ρ0) := by
      refine ⟨1, ?_⟩
      have e : ∀ z, ((2 * π / p.r) • ρ0) z = (2 * π / p.r) * ρ0 z := fun z => rfl
      have h1 : mass ((2 * π / p.r) • ρ0) = 2 * π / p.r := by
        unfold mass at hρ0 ⊢
        simp only [e]
        rw [integral_const_mul, hρ0, mul_one]
      rw [h1]
      field_simp
      norm_num
    have hflat : ∀ᵐ x ∂J, ∀ k (c : CoordJ), x ∈ S → ∀ a : ℝ, a = 1 ∨ a = Real.sqrt 2 →
        cis (M x (a • (N29_7.Marginals.basic k c - mass (N29_7.Marginals.basic k c) • ρ0))) =
          cis (Mm x (a • (N29_7.Marginals.basic k c - mass (N29_7.Marginals.basic k c) • ρ0))) := by
      refine ae_all_iff.2 fun k => ae_all_iff.2 fun c => ?_
      filter_upwards [hchar _ (hres0 (N29_7.Marginals.basic k c) 1),
        hchar _ (hres0 (N29_7.Marginals.basic k c) (Real.sqrt 2))] with x h1 h2 hx a ha
      rcases ha with rfl | rfl
      exacts [h1 hx, h2 hx]
    filter_upwards [hflat, hchar _ hres1, hSτ, hR, hbJ] with x h1 h2 h3 h4 h5 hlt
    have hx : x ∈ S := h3.2 hlt
    obtain ⟨j, hj⟩ := eq_shift_of_cis hr hρ0 (fun k c a ha => h1 k c hx a ha) (h2 hx)
    have ht : stopAt τ m x.1 = (τ x.1).toReal := by
      unfold stopAt
      rw [min_eq_left hlt.le]
    obtain ⟨hbank, i, hi⟩ := h4
    rw [ht] at hbank hi
    refine ⟨hbank, i + j, ?_⟩
    rw [hj]
    exact represents_shift (fun z hz => (hbank.1 z hz).1.continuousAt.continuousWithinAt) hi
  filter_upwards [ae_all_iff.2 hat, hbJ] with x h1 h2 htop
  obtain ⟨m, hm⟩ := exists_nat_gt (τ x.1).toReal
  refine h1 m ?_
  rw [← EReal.coe_toReal htop h2]
  exact EReal.coe_lt_coe_iff.2 hm

end IGBlueprint.PrintedIV
