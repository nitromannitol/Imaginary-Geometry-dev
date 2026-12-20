import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N21_3KRead
import IGBlueprint.Lib.N22_1Clip

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open TopologicalSpace (NonemptyCompacts)
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3
attribute [local instance] ncSigma ncBorel

/-- A measurable hull read defined for every plane-ray code. -/
def absoluteHullRead (s : ℝ) (e : PlaneRay) : NonemptyCompacts ℂ :=
  if e∈PrefixRegular then hullNC e s else finNC (m:=0) Fin.elim0

theorem measurable_absoluteHullRead (s : ℝ) : Measurable (absoluteHullRead s) := by
  let f (n : ℕ) (e : PlaneRay) := if e∈PrefixRegular then gridNC e s n else finNC (m:=0) Fin.elim0
  have hfm (n : ℕ) : Measurable (f n) := by
    refine Measurable.ite measurableSet_prefixRegular ?_ measurable_const
    exact (continuous_finNC _).measurable.comp (measurable_pi_iff.2 fun i=>N24_5.measurable_rayη (tq s i))
  apply measurable_of_tendsto_metrizable hfm
  apply tendsto_pi_nhds.2
  intro e
  by_cases he : e∈PrefixRegular
  · simpa [f,absoluteHullRead,he] using tendsto_gridNC ⟨he.1.1.2,prefixRegular_tendsto he⟩ s
  · simpa [f,absoluteHullRead,he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>finNC (m:=0) Fin.elim0) atTop (𝓝 (finNC (m:=0) Fin.elim0)))

theorem absoluteHullRead_eq {e : PlaneRay} (he : e∈PrefixRegular) {s : ℝ}
    (hg : e.geometricTo s) : (absoluteHullRead s e : Set ℂ)=e.trace s := by
  rw [absoluteHullRead,if_pos he,coe_hullNC ⟨he.1.1.2,prefixRegular_tendsto he⟩,
    (isClosed_trace e s hg.1 hg.2.2.1).closure_eq]

/-- A single Borel chart-coefficient reader works at any fixed absolute
capacity on every geometrically admissible continuous stopped ray. -/
theorem exists_absolute_kCoef_read (s : ℝ) :
    ∃ k : PlaneRay→ℂ,Measurable k ∧
      ∀ e : PlaneRay,e∈PrefixRegular→e.geometricTo s→k e=kCoef e s := by
  let z (n : ℕ) : ℂ := ((1 / ((n:ℝ)+2):ℝ):ℂ)
  have hz0 (n : ℕ) : z n≠0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hz1 (n : ℕ) : z n∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose ψ hψ hψe using fun n : ℕ=>exists_measurable_chartFn s (hz1 n)
  let g (n : ℕ) := ψ n∘absoluteHullRead s
  have hgm (n : ℕ) : Measurable (g n) := (hψ n).comp (measurable_absoluteHullRead s)
  have hge (n : ℕ) (e : PlaneRay) (he : e∈PrefixRegular) (hg : e.geometricTo s) :
      g n e=recipChart (e.inv s) (z n) := by
    have heq := absoluteHullRead_eq he hg
    have hmem : absoluteHullRead s e∈chartSet s := by
      refine ⟨?_,?_⟩
      · rw [heq];exact mem_insert _ _
      · rw [heq];exact (hg.2.2.2 _ le_rfl).2.1.1
    rw [show g n e=ψ n (absoluteHullRead s e) from rfl,hψe n _ hmem,chartFn,heq]
    rfl
  let f (n : ℕ) (e : PlaneRay) : ℂ := -(Real.exp s:ℂ)*((Real.exp s:ℂ)*(g n e/z n)-1)/z n
  have hfm (n : ℕ) : Measurable (f n) :=
    (measurable_const.mul ((measurable_const.mul ((hgm n).div_const _)).sub measurable_const)).div_const _
  obtain ⟨k,hkm,hk⟩ := exists_measurable_seq_limit hfm
  refine ⟨k,hkm,?_⟩
  intro e he hg
  apply hk
  have hf := (hg.2.2.2 _ le_rfl).2.1.1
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
  change -(Real.exp s:ℂ)*((z n)⁻¹*(denQ e s (z n)-denQ e s 0))=f n e
  unfold f
  rw [(denQ_props hf).2.2,denQ,dslope_of_ne _ (hz0 n),slope_def_field,recipChart_zero hf,hge n e he hg]
  simp [div_eq_mul_inv]
  ring

end IGBlueprint.Lib.N22_1
