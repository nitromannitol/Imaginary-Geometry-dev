import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical InnerProductSpace

/-! Node 33.2, task 08: downward convergence of conditional expectations in measure. -/

namespace IGBlueprint.Lib.N33_2

theorem norm_toLp_two_sq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg : MemLp g 2 P) : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (hg.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

theorem ReverseL2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : ℕ → MeasurableSpace Ω) (hj : Antitone J) (hle : ∀ n, J n ≤ mΩ)
    (Y : Ω → ℝ) (hy : MemLp Y 2 P) :
    TendstoInMeasure P (fun n => condExp (J n) P Y) atTop (condExp (⨅ n, J n) P Y) := by
  set f : ℕ → Ω → ℝ := fun n => condExp (J n) P Y with hfdef
  have hYi : Integrable Y P := hy.integrable one_le_two
  have hfm : ∀ n, MemLp (f n) 2 P := fun n => hy.condExp one_le_two
  have hfsm : ∀ n, StronglyMeasurable[J n] (f n) := fun n => stronglyMeasurable_condExp
  set a : ℕ → ℝ := fun n => ∫ x, (f n x) ^ 2 ∂P with hadef
  -- orthogonality of the increments
  have horth : ∀ i j, i ≤ j → ∫ x, (f i x - f j x) ^ 2 ∂P = a i - a j := by
    intro i j hij
    have hJ : J j ≤ J i := hj hij
    have hcross : ∫ x, f j x * f i x ∂P = a j := by
      have hmul : Integrable (f j * f i) P := (hfm j).integrable_mul (hfm i)
      have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := J j) (hfsm j) hmul
        ((hfm i).integrable one_le_two)
      have h2 : P[f i|J j] =ᵐ[P] f j := condExp_condExp_of_le hJ (hle i)
      calc ∫ x, f j x * f i x ∂P = ∫ x, (P[f j * f i|J j]) x ∂P :=
            (integral_condExp (hle j)).symm
        _ = ∫ x, (f j x) ^ 2 ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [h1, h2] with x e1 e2
            rw [e1, Pi.mul_apply, e2, sq]
    have hi2 : Integrable (fun x => (f i x) ^ 2) P := (hfm i).integrable_sq
    have hj2 : Integrable (fun x => (f j x) ^ 2) P := (hfm j).integrable_sq
    have hc : Integrable (fun x => 2 * (f j x * f i x)) P :=
      ((hfm j).integrable_mul (hfm i)).const_mul 2
    have e : (fun x => (f i x - f j x) ^ 2) =
        fun x => ((f i x) ^ 2 - 2 * (f j x * f i x)) + (f j x) ^ 2 := by
      funext x
      ring
    have hd : Integrable (fun x => (f i x) ^ 2 - 2 * (f j x * f i x)) P := hi2.sub hc
    rw [e, integral_add hd hj2, integral_sub hi2 hc, integral_const_mul, hcross]
    simp only [hadef]
    ring
  have haanti : Antitone a := by
    intro i j hij
    have h0 : (0:ℝ) ≤ ∫ x, (f i x - f j x) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    rw [horth i j hij] at h0
    linarith
  have habdd : BddBelow (range a) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact integral_nonneg fun x => sq_nonneg _⟩
  have halim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf haanti habdd
  set F : ℕ → Lp ℝ 2 P := fun n => (hfm n).toLp (f n) with hFdef
  have hdist : ∀ i j, i ≤ j → dist (F i) (F j) ^ 2 = a i - a j := by
    intro i j hij
    rw [dist_eq_norm, hFdef]
    simp only
    rw [← MemLp.toLp_sub (hfm i) (hfm j), norm_toLp_two_sq ((hfm i).sub (hfm j)),
      ← horth i j hij]
    rfl
  have hCauchy : CauchySeq F := by
    refine cauchySeq_of_le_tendsto_0 (fun N => Real.sqrt (a N - ⨅ n, a n)) (fun i j N hi hj' => ?_)
      ?_
    · refine Real.le_sqrt_of_sq_le ?_
      rcases le_total i j with hij | hij
      · rw [hdist i j hij]
        have h1 := haanti hi
        have h2 := ciInf_le habdd j
        linarith
      · rw [dist_comm, hdist j i hij]
        have h1 := haanti hj'
        have h2 := ciInf_le habdd i
        linarith
    · have := (halim.sub_const (⨅ n, a n)).sqrt
      simpa using this
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hL2 : Tendsto (fun n => eLpNorm (f n - (G : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 hG).congr fun n => ?_
    exact eLpNorm_congr_ae ((hfm n).coeFn_toLp.sub EventuallyEq.rfl)
  have hmeas : TendstoInMeasure P f atTop G :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun n => (hfm n).1) (Lp.aestronglyMeasurable G) hL2
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  set Z : Ω → ℝ := fun x => limUnder atTop (fun k => f (ns k) x) with hZdef
  have hZG : Z =ᵐ[P] G := hae.mono fun x hx => hx.limUnder_eq
  have hZm : ∀ N, StronglyMeasurable[J N] Z := by
    intro N
    have e : Z = fun x => limUnder atTop (fun k => f (ns (k+N)) x) := by
      funext x
      have h1 : map (fun k => f (ns (k+N)) x) atTop = map (fun k => f (ns k) x) atTop := by
        rw [show (fun k => f (ns (k+N)) x) = (fun k => f (ns k) x) ∘ (fun k => k+N) from rfl,
          ← Filter.map_map, map_add_atTop_eq_nat]
      simp only [hZdef, limUnder, h1]
    rw [e]
    letI : MeasurableSpace Ω := J N
    refine StronglyMeasurable.limUnder (l := atTop) (f := fun k x => f (ns (k+N)) x) fun k => ?_
    exact (hfsm (ns (k+N))).mono (hj ((Nat.le_add_left N k).trans (hns.id_le _)))
  have hZinf : StronglyMeasurable[⨅ n, J n] Z := by
    have : Measurable[⨅ n, J n] Z :=
      measurable_iff_comap_le.2 (le_iInf fun N => (hZm N).measurable.comap_le)
    exact this.stronglyMeasurable
  have hinf : (⨅ n, J n) ≤ mΩ := (iInf_le J 0).trans (hle 0)
  have hZi : Integrable Z P := ((Lp.memLp G).integrable one_le_two).congr hZG.symm
  have hL1 : Tendsto (fun n => eLpNorm (f n - Z) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2
      (fun n => zero_le) fun n => ?_
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      ((hfm n).1.sub hZi.1)).trans_eq ?_
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hZG)
  have hint : ∀ D, MeasurableSet[⨅ n, J n] D → ∫ x in D, Z x ∂P = ∫ x in D, Y x ∂P := by
    intro D hD
    have h1 := tendsto_setIntegral_of_L1' (μ := P) Z hZi.1 (F := f) (l := atTop)
      (.of_forall fun n => (hfm n).integrable one_le_two) hL1 D
    have h2 : (fun n => ∫ x in D, f n x ∂P) = fun _ => ∫ x in D, Y x ∂P := by
      funext n
      exact setIntegral_condExp (hle n) hYi (MeasurableSpace.measurableSet_iInf.1 hD n)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hfin : Z =ᵐ[P] P[Y|⨅ n, J n] :=
    ae_eq_condExp_of_forall_setIntegral_eq hinf hYi (fun _ _ _ => hZi.integrableOn)
      (fun D hD _ => hint D hD) hZinf.aestronglyMeasurable
  exact hmeas.congr (fun _ => EventuallyEq.rfl) (hZG.symm.trans hfin)

end IGBlueprint.Lib.N33_2
