import IGBlueprint.Lib.N21_2DiscLogSmall
import IGBlueprint.Lib.N21_2Lift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

theorem reciprocal_harmonic_oscillation (p : Seed) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, δ<1 ∧ ∀ (u v : ℝ) (z : ℂ), ‖z‖<δ →
      |(CircleWord.reciprocal u v p.ρ).harmonic p.q p.C z-
        (CircleWord.reciprocal u v p.ρ).harmonic p.q p.C 0|<ε := by
  let C := |2/Real.sqrt p.q|+|p.ρ/Real.sqrt p.q|+1
  have hC : 0<C := by dsimp [C];positivity
  have hc : ContinuousAt Complex.arg (1:ℂ) :=
    Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))
  obtain ⟨η,hη,hη'⟩ := Metric.continuousAt_iff.1 hc (ε/C) (div_pos hε hC)
  let δ := min η (1/2)
  refine ⟨δ,lt_min hη (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro u v z hz
  have harg (w : ℝ) : |(1-z*cis (-w)).arg|<ε/C := by
    have hdist : dist (1-z*cis (-w)) 1<η := by
      rw [dist_eq_norm,show 1-z*cis (-w)-1=-(z*cis (-w)) by ring,norm_neg,norm_mul,norm_cis,mul_one]
      exact hz.trans_le (min_le_left _ _)
    simpa only [Complex.arg_one,Real.dist_eq,sub_zero] using hη' hdist
  let a := CircleWord.reciprocal u v p.ρ
  have hs (z : ℂ) : a.harmonic p.q p.C z =
      p.C-(u+p.ρ*v/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-z*cis (-u)).arg-
        p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg := by
    have h₁ : (∑ i,a.ρ i*a.v i)=p.ρ*v := Fin.sum_univ_one (fun i : Fin 1 => a.ρ i*a.v i)
    have h₂ : (∑ i,a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)=p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg := Fin.sum_univ_one (fun i : Fin 1 => a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)
    unfold CircleWord.harmonic
    rw [h₁,h₂,show a.w=u from rfl]
  change |a.harmonic p.q p.C z-a.harmonic p.q p.C 0|<ε
  rw [hs,hs]
  simp only [zero_mul,sub_zero,Complex.arg_one,mul_zero]
  rw [show p.C-(u+p.ρ*v/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-z*cis (-u)).arg-p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg-(p.C-(u+p.ρ*v/2)/Real.sqrt p.q)=
    -(2/Real.sqrt p.q*(1-z*cis (-u)).arg+p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg) by ring,abs_neg]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (harg u).le (abs_nonneg (2/Real.sqrt p.q))
  have h2 := mul_le_mul_of_nonneg_left (harg v).le (abs_nonneg (p.ρ/Real.sqrt p.q))
  refine (add_le_add h1 h2).trans_lt ?_
  have hce : |2/Real.sqrt p.q|+|p.ρ/Real.sqrt p.q|=C-1 := by dsimp [C];ring
  rw [← add_mul,hce]
  calc (C-1)*(ε/C)=ε-ε/C := by field_simp
    _ < ε := sub_lt_self _ (div_pos hε hC)

/-- The deterministic field correction relative to the value at the
disk centre becomes uniformly small on a sufficiently small disk,
independently of the angular mark and capacity. -/
theorem earlyMean_oscillation (p : Seed) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, δ<1 ∧ ∀ {e : PlaneRay} {s : ℝ},reciprocalDisk (e.trace s) s (e.inv s) →
      ∀ w∈(puncDisc:Set ℂ), ‖w‖<δ →
      |(e.initial p.ρ s).harmonic p.q p.C w+e.chartTerm p s (chart (e.inv s) w)-
        ((e.initial p.ρ s).harmonic p.q p.C 0+p.b*s-π*p.σ)|<ε := by
  let C := |p.a|+|p.σ|+|p.b|+1
  have hC : 0<C := by dsimp [C];positivity
  obtain ⟨d,hd,hd1,hH⟩ := reciprocal_harmonic_oscillation p (ε/2) (by positivity)
  obtain ⟨f,hf,hf1,hL⟩ := extLogs_uniform_small (ε/(2*C)) (by positivity)
  refine ⟨min d f,lt_min hd hf,(min_le_left _ _).trans_lt hd1,?_⟩
  intro e s h w hw hnorm
  have hH' := hH (e.w s) (e.v s) w (hnorm.trans_le (min_le_left _ _))
  have hL' := hL h w (mem_ball_zero_iff.2 (hnorm.trans_le (min_le_right _ _)))
  have hterm : e.chartTerm p s (chart (e.inv s) w) =
      p.a*(extQ e s w).im-p.σ*(extL e s w).im+p.b*(extQ e s w).re+p.b*s-π*p.σ := by
    simp only [PlaneRay.chartTerm,extQ,extL,extDisc_of_ne _ hw.2]
  rw [hterm]
  have hQim := (Complex.abs_im_le_norm (extQ e s w)).trans hL'.1.le
  have hLim := (Complex.abs_im_le_norm (extL e s w)).trans hL'.2.le
  have hQre := (Complex.abs_re_le_norm (extQ e s w)).trans hL'.1.le
  let a := e.initial p.ρ s
  change |a.harmonic p.q p.C w+(p.a*(extQ e s w).im-p.σ*(extL e s w).im+
      p.b*(extQ e s w).re+p.b*s-π*p.σ)-(a.harmonic p.q p.C 0+p.b*s-π*p.σ)|<ε
  rw [show a.harmonic p.q p.C w+(p.a*(extQ e s w).im-p.σ*(extL e s w).im+
      p.b*(extQ e s w).re+p.b*s-π*p.σ)-(a.harmonic p.q p.C 0+p.b*s-π*p.σ)=
        (a.harmonic p.q p.C w-a.harmonic p.q p.C 0)+
        (p.a*(extQ e s w).im-p.σ*(extL e s w).im+p.b*(extQ e s w).re) by ring]
  have hB : |p.a*(extQ e s w).im-p.σ*(extL e s w).im+p.b*(extQ e s w).re|<ε/2 := by
    have hb := (abs_add_le (p.a*(extQ e s w).im-p.σ*(extL e s w).im) (p.b*(extQ e s w).re)).trans
      (add_le_add (abs_sub (p.a*(extQ e s w).im) (p.σ*(extL e s w).im)) le_rfl)
    refine hb.trans_lt ?_
    rw [abs_mul,abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hQim (abs_nonneg p.a)
    have h2 := mul_le_mul_of_nonneg_left hLim (abs_nonneg p.σ)
    have h3 := mul_le_mul_of_nonneg_left hQre (abs_nonneg p.b)
    refine (add_le_add (add_le_add h1 h2) h3).trans_lt ?_
    have he : |p.a|+|p.σ|+|p.b|=C-1 := by dsimp [C];ring
    rw [← add_mul,← add_mul,he]
    calc (C-1)*(ε/(2*C))=ε/2-ε/(2*C) := by field_simp
      _ < ε/2 := sub_lt_self _ (by positivity)
  exact (abs_add_le _ _).trans_lt (by change |a.harmonic p.q p.C w-a.harmonic p.q p.C 0|<ε/2 at hH';linarith)

end IGBlueprint.Lib.N21_2
