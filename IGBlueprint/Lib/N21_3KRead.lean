import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3Drive
import IGBlueprint.Lib.N21_3LiftBrownian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

/-- A measurable value of a converging sequence on its whole convergence set. -/
theorem exists_measurable_seq_limit {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ}
    (hf : ∀ n,Measurable (f n)) : ∃ g : Ω → ℂ,Measurable g ∧
      ∀ x z,Tendsto (fun n=>f n x) atTop (𝓝 z) → g x=z := by
  let E := {x|∃ z,Tendsto (fun n=>f n x) atTop (𝓝 z)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hf
  let g (x : Ω) : ℂ := if h : x∈E then h.choose else 0
  have ht (x : Ω) : Tendsto (fun n=>E.indicator (f n) x) atTop (𝓝 (g x)) := by
    by_cases hx:x∈E
    · simpa [g,hx] using hx.choose_spec
    · simpa [g,hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))
  refine ⟨g,measurable_of_tendsto_metrizable (fun n=>(hf n).indicator hE) (tendsto_pi_nhds.2 ht),?_⟩
  intro x z hz
  exact tendsto_nhds_unique (by simpa [show x∈E from ⟨z,hz⟩] using ht x) hz

/-- The Loewner coefficient at each deterministic cut is read by the
completed marked record from countably many reciprocal chart values. -/
theorem exists_kCoef_read {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (s : ℝ) :
    ∃ k : PlanePair p → ℂ,Measurable[recFilt J p.ρ s] k ∧ k=ᵐ[J] fun x=>kCoef x.1 s := by
  let z (n : ℕ) : ℂ := ((1 / ((n:ℝ)+2):ℝ):ℂ)
  have hz0 (n : ℕ) : z n≠0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hz1 (n : ℕ) : z n∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose g hgm hge using (fun n : ℕ=>exists_measurable_recipChart_recFilt J hJ.2.2.1 s (hz1 n))
  let f (n : ℕ) (x : PlanePair p) : ℂ := -(Real.exp s:ℂ)*((Real.exp s:ℂ)*(g n x/z n)-1)/z n
  have hfm (n : ℕ) : Measurable[recFilt J p.ρ s] (f n) := by
    letI := recFilt J p.ρ s
    exact (measurable_const.mul ((measurable_const.mul ((hgm n).div_const _)).sub measurable_const)).div_const _
  obtain ⟨k,hkm,hk⟩ := @exists_measurable_seq_limit (PlanePair p) (recFilt J p.ρ s) f hfm
  refine ⟨k,hkm,?_⟩
  have hge' := ae_all_iff.2 hge
  filter_upwards [hJ.2.2.1,hge'] with x hx hgx
  apply hk
  have hf := reciprocalDisk_inv hx s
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
  change -(Real.exp s:ℂ)*((z n)⁻¹*(denQ x.1 s (z n)-denQ x.1 s 0))=f n x
  unfold f
  rw [(denQ_props hf).2.2,denQ,dslope_of_ne _ (hz0 n),slope_def_field,recipChart_zero hf,hgx n]
  simp [div_eq_mul_inv]
  ring

end IGBlueprint.Lib.N21_3
