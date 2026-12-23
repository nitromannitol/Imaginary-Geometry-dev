import IGBlueprint.Lib.N22_1NoiseB

/-!
# Node 22.1, uniqueness: the law of a stopped ray is determined by its centre value

* `eq_of_pathLaw`: two measures on coded rays whose continued centre values have the same law are
  equal, provided that a ray is determined by its centre value (glue along the centre value).
* `eq_of_exp`: hence a measure on stopped rays is determined by the stopped exponentials.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Noise

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

theorem rayDecode_injective : Function.Injective rayDecode := by
  intro s s' h
  have h1 := congrArg PlaneRay.U h
  have h2 := congrArg PlaneRay.X h
  have h3 := congrArg PlaneRay.η h
  exact Prod.ext (DFunLike.coe_injective h1)
    (Prod.ext (DFunLike.coe_injective h2) (DFunLike.coe_injective h3))

/-- The ray `s` has the centre value `y` up to its exit. -/
def Reads (p : Seed) (V : Window) (y : ℚ → ℝ) (s : RayPath) : Prop :=
  (Adm p V (rayDecode s) ∧ PassiveUp (rayDecode s) ((rayDecode s).exitTime V)) ∧
    ∀ q : ℚ, (q : ℝ) ≤ Tx V s → y q = Nv p q s

theorem Reads.eq
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {y : ℚ → ℝ} {s s' : RayPath} (h : Reads p V y s) (h' : Reads p V y s') : s = s' := by
  refine rayDecode_injective (hray _ _ h.1.1 h'.1.1 h.1.2 h'.1.2 ?_)
  have hc : IsClosed {t | Nv p t s = Nv p t s'} :=
    isClosed_eq (continuous_Nv p s) (continuous_Nv p s')
  have h1 : Iio (min (Tx V s) (Tx V s')) ∩ range ((↑) : ℚ → ℝ) ⊆ {t | Nv p t s = Nv p t s'} := by
    rintro _ ⟨hq, q, rfl⟩
    have hq' : (q : ℝ) < min (Tx V s) (Tx V s') := hq
    exact (h.2 q (hq'.le.trans (min_le_left _ _))).symm.trans
      (h'.2 q (hq'.le.trans (min_le_right _ _)))
  have h2 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter
    (isOpen_Iio (a := min (Tx V s) (Tx V s')))
  have h3 : Iic (min (Tx V s) (Tx V s')) ⊆ {t | Nv p t s = Nv p t s'} := by
    rw [← closure_Iio]
    exact closure_minimal (h2.trans (closure_minimal h1 hc)) hc
  exact fun t ht => h3 ht

section Glue

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {W₀ : Measure Ω₀} [IsProbabilityMeasure W₀]
  {β : ℝ≥0 → Ω₀ → ℝ} (hβm : ∀ t, Measurable (β t))
  (hβc : ∀ ω, Continuous (β · ω)) {S₀ : ℝ}

/-- The joint law of the continued centre value and the ray. -/
def joint (p : Seed) (V : Window) (S₀ : ℝ) (β : ℝ≥0 → Ω₀ → ℝ) (W₀ : Measure Ω₀)
    (Q : Measure RayPath) : Measure ((ℚ → ℝ) × RayPath) :=
  (Q.prod W₀).map fun x => (fun q : ℚ => Bv p V S₀ β x q, x.1)

include hβm hβc

theorem measurable_joint :
    Measurable fun x : RayPath × Ω₀ => ((fun q : ℚ => Bv p V S₀ β x q), x.1) :=
  (measurable_path hβm hβc).prodMk measurable_fst

theorem joint_snd (Q : Measure RayPath) [SFinite Q] : (joint p V S₀ β W₀ Q).snd = Q := by
  unfold joint
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_joint hβm hβc)]
  show (Q.prod W₀).map Prod.fst = Q
  rw [Measure.map_fst_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure W₀] in
theorem joint_fst (Q : Measure RayPath) : (joint p V S₀ β W₀ Q).fst =
    (Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) := by
  unfold joint
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_joint hβm hβc)]
  rfl

theorem joint_reads {Q : Measure RayPath} [SFinite Q] (hA : ∀ᵐ s ∂Q, Adm p V (rayDecode s))
    (hP : ∀ᵐ s ∂Q, PassiveUp (rayDecode s) ((rayDecode s).exitTime V)) :
    ∀ᵐ z ∂joint p V S₀ β W₀ Q, Reads p V z.1 z.2 := by
  have h1 : ∀ᵐ z ∂joint p V S₀ β W₀ Q, Adm p V (rayDecode z.2) ∧
      PassiveUp (rayDecode z.2) ((rayDecode z.2).exitTime V) := by
    have h := hA.and hP
    rw [← joint_snd (p := p) (V := V) (S₀ := S₀) (W₀ := W₀) hβm hβc Q] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have h2 : ∀ᵐ z ∂joint p V S₀ β W₀ Q, ∀ q : ℚ, (q : ℝ) ≤ Tx V z.2 → z.1 q = Nv p q z.2 := by
    refine ae_all_iff.2 fun q => ?_
    have hm : MeasurableSet {z : (ℚ → ℝ) × RayPath | (q : ℝ) ≤ Tx V z.2 → z.1 q = Nv p q z.2} := by
      have a1 : MeasurableSet {z : (ℚ → ℝ) × RayPath | (q : ℝ) ≤ Tx V z.2} :=
        measurableSet_le measurable_const ((measurable_Tx V).comp measurable_snd)
      have a2 : MeasurableSet {z : (ℚ → ℝ) × RayPath | z.1 q = Nv p q z.2} :=
        measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_fst)
          ((measurable_Nv p q).comp measurable_snd)
      exact a1.imp a2
    exact (ae_map_iff (measurable_joint hβm hβc).aemeasurable hm).2
      (Eventually.of_forall fun x hx => Bv_of_le hx)
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

/-- **Two finite measures on rays with the same law of the continued centre value agree.** -/
theorem eq_of_pathLaw_finite
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {Q Q' : Measure RayPath} [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (hA : ∀ᵐ s ∂Q, Adm p V (rayDecode s)) (hA' : ∀ᵐ s ∂Q', Adm p V (rayDecode s))
    (hP : ∀ᵐ s ∂Q, PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (hP' : ∀ᵐ s ∂Q', PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (h : (Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) =
      (Q'.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q)) : Q = Q' := by
  set J := joint p V S₀ β W₀ Q with hJ
  set J' := joint p V S₀ β W₀ Q' with hJ'
  have : IsFiniteMeasure J := by rw [hJ]; unfold joint; infer_instance
  have : IsFiniteMeasure J' := by rw [hJ']; unfold joint; infer_instance
  have hf : J.fst = J'.fst := by rw [hJ, hJ', joint_fst hβm hβc, joint_fst hβm hβc, h]
  have e1 : J.fst ⊗ₘ J.condKernel = J := J.disintegrate J.condKernel
  have e2 : J'.fst ⊗ₘ J'.condKernel = J' := J'.disintegrate J'.condKernel
  have r1 : ∀ᵐ z ∂J, Reads p V z.1 z.2 := joint_reads hβm hβc hA hP
  have r2 : ∀ᵐ z ∂J', Reads p V z.1 z.2 := joint_reads hβm hβc hA' hP'
  rw [← e1] at r1
  rw [← e2] at r2
  have k1 := Measure.ae_ae_of_ae_compProd r1
  have k2 := Measure.ae_ae_of_ae_compProd r2
  rw [← hf] at k2
  have hK : J.condKernel =ᵐ[J.fst] J'.condKernel := by
    filter_upwards [k1, k2] with y h1 h2
    obtain ⟨s₀, hs₀⟩ := h1.exists
    have a1 : ∀ᵐ s ∂J.condKernel y, s = s₀ := h1.mono fun s hs => hs.eq hray hs₀
    have a2 : ∀ᵐ s ∂J'.condKernel y, s = s₀ := h2.mono fun s hs => hs.eq hray hs₀
    have key : ∀ (μ : Measure RayPath) [IsProbabilityMeasure μ], (∀ᵐ s ∂μ, s = s₀) →
        μ = Measure.dirac s₀ := fun μ _ hμ => by
      have : μ.map (id : RayPath → RayPath) = μ.map fun _ => s₀ := Measure.map_congr hμ
      rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at this
      exact this
    rw [key _ a1, key _ a2]
  have hJJ : J = J' := by
    rw [← e1, ← e2, ← hf]
    exact Measure.compProd_congr hK
  rw [← joint_snd (p := p) (V := V) (S₀ := S₀) (W₀ := W₀) hβm hβc Q,
    ← joint_snd (p := p) (V := V) (S₀ := S₀) (W₀ := W₀) hβm hβc Q', ← hJ, ← hJ', hJJ]

/-- The infinite case. -/
theorem eq_of_pathLaw
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {Q Q' : Measure RayPath} [SFinite Q] [SFinite Q']
    (hA : ∀ᵐ s ∂Q, Adm p V (rayDecode s)) (hA' : ∀ᵐ s ∂Q', Adm p V (rayDecode s))
    (hP : ∀ᵐ s ∂Q, PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (hP' : ∀ᵐ s ∂Q', PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) (hT' : ∀ᵐ s ∂Q', S₀ ≤ Tx V s)
    {q₀ : ℚ} (hq : (q₀ : ℝ) ≤ S₀) (hf : ∀ R : ℝ, Q {s | |Nv p q₀ s| ≤ R} < ⊤)
    (hf' : ∀ R : ℝ, Q' {s | |Nv p q₀ s| ≤ R} < ⊤)
    (h : (Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) =
      (Q'.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q)) : Q = Q' := by
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun R : ℕ => {s | |Nv p q₀ s| ≤ R})
    ?_).2 fun R => ?_
  · exact eq_univ_of_forall fun z => mem_iUnion.2 (exists_nat_ge |Nv p q₀ z|)
  have hB := measurable_path (p := p) (V := V) (S₀ := S₀) hβm hβc
  have key : ∀ (Q : Measure RayPath) [SFinite Q], (∀ᵐ s ∂Q, S₀ ≤ Tx V s) →
      ((Q.restrict {s | |Nv p q₀ s| ≤ R}).prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) =
        ((Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q)).restrict {y | |y q₀| ≤ R} :=
    fun Q _ hT => by
      have hm : MeasurableSet {y : ℚ → ℝ | |y q₀| ≤ R} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [Measure.restrict_map hB hm]
      congr 1
      have e : (Q.restrict {s | |Nv p q₀ s| ≤ R}).prod W₀ =
          (Q.prod W₀).restrict ({s | |Nv p q₀ s| ≤ R} ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e]
      refine Measure.restrict_congr_set ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT] with x hx
      refine propext ?_
      show (|Nv p q₀ x.1| ≤ R ∧ True) ↔ |Bv p V S₀ β x q₀| ≤ R
      rw [Bv_of_le (hq.trans hx), and_true]
  have : IsFiniteMeasure (Q.restrict {s | |Nv p q₀ s| ≤ R}) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hf R⟩
  have : IsFiniteMeasure (Q'.restrict {s | |Nv p q₀ s| ≤ R}) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hf' R⟩
  refine eq_of_pathLaw_finite (S₀ := S₀) (W₀ := W₀) hβm hβc hray (ae_restrict_of_ae hA)
    (ae_restrict_of_ae hA') (ae_restrict_of_ae hP) (ae_restrict_of_ae hP') ?_
  rw [key Q hT, key Q' hT', h]

end Glue

/-- **The stopped exponentials determine a measure on stopped rays.** -/
theorem eq_of_exp
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {Q Q' : Measure RayPath} [SFinite Q] [SFinite Q'] {S₀ S₁ : ℝ} (hS : S₁ ≤ S₀)
    (hA : ∀ᵐ s ∂Q, Adm p V (rayDecode s)) (hA' : ∀ᵐ s ∂Q', Adm p V (rayDecode s))
    (hP : ∀ᵐ s ∂Q, PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (hP' : ∀ᵐ s ∂Q', PassiveUp (rayDecode s) ((rayDecode s).exitTime V))
    (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) (hT' : ∀ᵐ s ∂Q', S₀ ≤ Tx V s)
    (hf : ∀ S ≤ S₁, ∀ R : ℝ, Q {s | |Nv p S s| ≤ R} < ⊤)
    (hf' : ∀ S ≤ S₁, ∀ R : ℝ, Q' {s | |Nv p S s| ≤ R} < ⊤)
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → ∀ (n : ℕ) (t ξ : ℕ → ℝ),
      Monotone t → t 0 ≤ S₁ →
        ∫ s, b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q =
        ∫ s, b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q') : Q = Q' := by
  obtain ⟨Ω₀, _, W₀, _, β, hβ, hβm, hβc⟩ := exists_brown
  obtain ⟨q₀, hq₀⟩ := exists_rat_lt S₁
  exact eq_of_pathLaw (W₀ := W₀) hβm hβc hray hA hA' hP hP' hT hT' (hq₀.le.trans hS)
    (hf _ hq₀.le) (hf' _ hq₀.le) (pathLaw_eq hβ hβm hβc hS hT hT' hf hf' h)

end IGBlueprint.Lib.N22_1Noise
