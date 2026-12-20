import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3KRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex TopologicalSpace
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3
attribute [local instance] ncSigma ncBorel
variable {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]

theorem measurable_hullMapG_local (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H) (hR : Measurable R)
    (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) :
    Measurable[readSigma P F] (hullMapG R s) := by
  have hG : MeasurableSet[readSigma P F] {x | GoodCond (R x)} :=
    measurableSet_readSigma_of_ae P F (measurableSet_goodCond hR)
      hGood
  set f : ℕ → Ω → NonemptyCompacts ℂ := fun n x =>
    if GoodCond (R x) then gridNC (R x) s n else finNC (m := 0) Fin.elim0 with hf
  have hfm : ∀ n, Measurable[readSigma P F] (f n) := by
    intro n
    refine Measurable.ite hG ?_ measurable_const
    have hpi : Measurable[readSigma P F] fun x => fun i : Fin (n + 1) => (R x).η (tq s i) :=
      (@measurable_pi_iff Ω (Fin (n + 1)) (fun _ => ℂ) (readSigma P F) _ _).2
        fun i => hη _ (tq_le s i)
    exact @Measurable.comp _ _ _ (readSigma P F) _ _ _ _ (continuous_finNC _).measurable hpi
  refine @measurable_of_tendsto_metrizable Ω (NonemptyCompacts ℂ) (readSigma P F) _ _ _ _ f
    (hullMapG R s) hfm ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : GoodCond (R x)
  · simp only [hf, hullMapG, if_pos hx]
    exact tendsto_gridNC (goodRay_of_goodCond hx) s
  · simp only [hf, hullMapG, if_neg hx]
    exact tendsto_const_nhds

theorem hullMapG_local_eq {R : Ω → PlaneRay} {x : Ω} (hx : GoodCond (R x)) (s : ℝ) :
    (hullMapG R s x : Set ℂ) = (R x).trace s := by
  rw [hullMapG, if_pos hx, coe_hullNC (goodRay_of_goodCond hx),
    (isClosed_trace (R x) s (goodRay_of_goodCond hx).2 (goodRay_of_goodCond hx).1.continuousOn).closure_eq]

/-- **The chart value is read by any observation that reads the ray up to the cut.** -/
theorem exists_measurable_recipChartG_local (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H)
    (hR : Measurable R) (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hf : ∀ᵐ x∂P,reciprocalDisk ((R x).trace s) s ((R x).inv s))
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ g : Ω → ℂ, Measurable[readSigma P F] g ∧ ∀ᵐ x ∂P, g x = recipChart ((R x).inv s) z := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurable_chartFn s hz
  refine ⟨ψ ∘ hullMapG R s, hψ.comp (measurable_hullMapG_local P F hR hGood s hη), ?_⟩
  filter_upwards [hGood,hf] with x hx hfx
  have he := hullMapG_local_eq hx s
  have hmem : hullMapG R s x ∈ chartSet s :=
    ⟨by rw [he]; exact mem_insert _ _, by rw [he]; exact hfx⟩
  rw [Function.comp_apply, hψe _ hmem, chartFn, he]
  rfl

theorem exists_kCoef_read_local (P : Measure Ω) {R : Ω→PlaneRay} (F : Ω→H)
    (hR : Measurable R) (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hf : ∀ᵐ x∂P,reciprocalDisk ((R x).trace s) s ((R x).inv s))
    (hη : ∀ u ≤ s,Measurable[readSigma P F] fun x=>(R x).η u) :
    ∃ k : Ω→ℂ,Measurable[readSigma P F] k ∧ k=ᵐ[P] fun x=>kCoef (R x) s := by
  let z (n : ℕ) : ℂ := ((1 / ((n:ℝ)+2):ℝ):ℂ)
  have hz0 (n : ℕ) : z n≠0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hz1 (n : ℕ) : z n∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose g hgm hge using (fun n : ℕ=>exists_measurable_recipChartG_local P F hR hGood s hf hη (hz1 n))
  let f (n : ℕ) (x : Ω) : ℂ := -(Real.exp s:ℂ)*((Real.exp s:ℂ)*(g n x/z n)-1)/z n
  have hfm (n : ℕ) : Measurable[readSigma P F] (f n) := by
    letI := readSigma P F
    exact (measurable_const.mul ((measurable_const.mul ((hgm n).div_const _)).sub measurable_const)).div_const _
  obtain ⟨k,hkm,hk⟩ := @exists_measurable_seq_limit (Ω) (readSigma P F) f hfm
  refine ⟨k,hkm,?_⟩
  have hge' := ae_all_iff.2 hge
  filter_upwards [hf,hge'] with x hx hgx
  apply hk
  have hf := hx
  have hd := ((denQ_props hf).1.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hzn : Tendsto z atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,Eventually.of_forall hz0⟩
    have h := Complex.continuous_ofReal.continuousAt (x:=0)
    have hseq := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have hz : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+2)) atTop (𝓝 0) := by
      convert hseq using 1
      funext n
      simp [Function.comp_def]
      ring
    have hh := h.tendsto.comp hz
    rw [ofReal_zero] at hh
    exact hh.congr (fun n=>rfl)
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hzn
  have hh := tendsto_const_nhds.mul ht (a:=-(Real.exp s:ℂ))
  apply hh.congr
  intro n
  simp only [Function.comp_apply,zero_add,smul_eq_mul]
  change -(Real.exp s:ℂ)*((z n)⁻¹*(denQ (R x) s (z n)-denQ (R x) s 0))=f n x
  unfold f
  rw [(denQ_props hf).2.2,denQ,dslope_of_ne _ (hz0 n),slope_def_field,recipChart_zero hf,hgx n]
  simp [div_eq_mul_inv]
  ring

end IGBlueprint.Lib.N22_1
