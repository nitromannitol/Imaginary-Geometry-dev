import IGBlueprint.Lib.N29_1ExteriorStep
import IGBlueprint.Lib.N29_1OldTrack
import IGBlueprint.Lib.N29_1HarmonicBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- At an intact unmarked old point the difference of the two actual real plane
means tends to zero in the late disk chart. Both normalized exterior log terms
cancel through the transition, even without individual boundary log limits. -/
theorem old_bank_mean_persistence {p : Seed} (hp : p.good) {e : PlaneRay}
    (he : e.generated) {s t x y : ℝ} (hst : s < t) (hc : e.coherentTo t)
    (hold : e.oldPoint s t x y)
    (hxs : x ≠ e.cut s) (hyt : y ≠ e.cut t)
    (hmark_s : cis (x-e.U s) ≠ cis (-(e.U s)) ∧ cis (x-e.U s) ≠ cis (-(e.V s)))
    (hmark_t : cis (y-e.U t) ≠ cis (-(e.U t)) ∧ cis (y-e.U t) ≠ cis (-(e.V t))) :
    let T := (t-s).toNNReal
    let G := radialInv (e.inward s).W T
    Tendsto (fun w => meanDisc e p t w-meanDisc e p s (G w))
      (𝓝[D] (cis (y-e.U t))) (𝓝 0) := by
  intro T G
  let W := (e.inward s).W
  let q := logRatio D G (-(T : ℝ))
  let l := jacobianIntegral W T
  let δ := (x-e.U s)-(y-e.U t)
  have hT : (T : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T : ℝ) = t := by rw [hT]; ring
  have hstep := extLogs_step he s T
  rw [hst'] at hstep
  obtain ⟨hQ,hL,hG⟩ := old_point_log_limits he hst hold
  have hQ' : Tendsto q (𝓝[D] (cis (y-e.U t))) (𝓝 ((δ : ℂ)*Complex.I)) := hQ
  have hL' : Tendsto (fun w => (l w).im) (𝓝[D] (cis (y-e.U t))) (𝓝 δ) := hL
  have hG' : Tendsto G (𝓝[D] (cis (y-e.U t))) (𝓝 (cis (x-e.U s))) := hG
  have hhs := harmonic_continuousAt_cis (e.lifted p.ρ s) p.q p.C (x-e.U s)
    hmark_s.1 (fun i => by have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0; subst i; exact hmark_s.2)
  have hht := harmonic_continuousAt_cis (e.lifted p.ρ t) p.q p.C (y-e.U t)
    hmark_t.1 (fun i => by have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0; subst i; exact hmark_t.2)
  have h1 : Tendsto ((e.lifted p.ρ t).harmonic p.q p.C) (𝓝[D] (cis (y-e.U t)))
      (𝓝 ((e.lifted p.ρ t).harmonic p.q p.C (cis (y-e.U t)))) :=
    hht.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := hhs.tendsto.comp hG'
  have h3 := (Complex.continuous_im.tendsto _).comp hQ'
  have h4 := (Complex.continuous_re.tendsto _).comp hQ'
  have he3 : (((δ : ℂ)*Complex.I).im) = δ := by simp
  have he4 : (((δ : ℂ)*Complex.I).re) = 0 := by simp
  rw [he3] at h3
  rw [he4] at h4
  have hlim := (((h1.sub h2).sub (h3.const_mul p.a)).add (hL'.const_mul p.σ)).sub (h4.const_mul p.b)
  have hsX := ((he s).2.2.2 s le_rfl).1
  have htX := ((he t).2.2.2 t le_rfl).1
  have hold' := hold
  obtain ⟨g,hgs,hgt,hg⟩ := hold'
  have hx : x ∈ Ioo 0 fullTurn := hgs ▸ (hg s ⟨le_rfl,hst.le⟩).1
  have hy : y ∈ Ioo 0 fullTurn := hgt ▸ (hg t ⟨hst.le,le_rfl⟩).1
  have heq := old_bank_mean_eq hp hst hc hold hsX htX hx hy hxs hyt
    (Qs := 0) (Qt := -(δ : ℂ)*Complex.I + ((s-t : ℝ) : ℂ))
    (Ls := 0) (Lt := -(δ : ℂ)*Complex.I)
    (by simp [δ] <;> ring) (by simp [δ] <;> ring) (by simp)
  have hzero :
      (e.lifted p.ρ t).harmonic p.q p.C (cis (y-e.U t)) -
      (e.lifted p.ρ s).harmonic p.q p.C (cis (x-e.U s)) -
      p.a*δ+p.σ*δ-p.b*0 = 0 := by
    simp only [Complex.zero_re,Complex.zero_im,Complex.add_im,Complex.add_re,Complex.mul_im,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] at heq
    linear_combination -heq
  rw [hzero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨hq,hl⟩ := hstep w hw
  change (e.lifted p.ρ t).harmonic p.q p.C w -
    (e.lifted p.ρ s).harmonic p.q p.C (G w) - p.a*(q w).im+p.σ*(l w).im-p.b*(q w).re = _
  unfold meanDisc
  change extQ e t w = extQ e s (G w)-q w-(T : ℂ) at hq
  change extL e t w = extL e s (G w)-l w-(T : ℂ) at hl
  rw [hq,hl]
  simp only [Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re]
  push_cast
  rw [hT]
  ring

end IGBlueprint.Lib.N29_1
