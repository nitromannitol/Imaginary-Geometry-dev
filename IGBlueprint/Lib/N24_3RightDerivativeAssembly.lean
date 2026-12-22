import IGBlueprint.Lib.N24_3ShrinkingODE
import IGBlueprint.Lib.N24_3RadialRightODE

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib

/-- The actual moving evaluation point can be inserted in the
locally uniform normalized-generator limit. -/
theorem radial_increment_quotient {h : ℕ→ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hhp : ∀ᶠ n in atTop,0< h n) {y : ℕ→ℂ} {y₀ p : ℂ}
    (hy₀ : y₀∈D) (hp : ‖p‖=1)
    (hy : Tendsto y atTop (𝓝 y₀)) (hyD : ∀ᶠ n in atTop,y n∈D)
    {Q : ℕ→ℂ→ℂ}
    (hQ : TendstoLocallyUniformlyOn Q (fun z=>herglotzRieszKernel 0 z p) atTop D)
    (hEq : ∀ᶠ n in atTop,y₀=y n*Complex.exp (-(h n:ℂ)*Q n (y n))) :
    Tendsto (fun n=>(y n-y₀)/(h n:ℂ)) atTop
      (𝓝 (y₀*herglotzRieszKernel 0 y₀ p)) := by
  have hneq : p≠y₀ := by
    intro he
    have hh := mem_ball_zero_iff.1 hy₀
    rw [←he,hp] at hh
    exact (lt_irrefl _ hh)
  have hc : ContinuousAt (fun z=>herglotzRieszKernel 0 z p) y₀ := by
    unfold herglotzRieszKernel
    simp only [sub_zero]
    exact
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hneq)
  have hQy := hQ.tendsto_comp hc.continuousWithinAt hy₀
    (tendsto_nhdsWithin_iff.2 ⟨hy,hyD⟩)
  exact mapping_out_increment_limit hh hhp hy hQy hEq

/-- A genuine mapping-out trajectory has the right radial
derivative whenever each shrinking sequence of actual increments
has the normalized generator limit at the observed access. -/
theorem radial_mapping_right_derivative {s : ℝ} {y : ℝ→ℂ} {p : ℂ}
    (hp : ‖p‖=1) (hyD : y s∈D)
    (hy : Tendsto y (𝓝[Ioi s] s) (𝓝 (y s)))
    (hDom : ∀ᶠ t in 𝓝[Ioi s] s,y t∈D)
    (hseq : ∀ t : ℕ→ℝ,Tendsto t atTop (𝓝[Ioi s] s)→(∀ n,s< t n)→
      ∃ Q : ℕ→ℂ→ℂ,
        TendstoLocallyUniformlyOn Q (fun z=>herglotzRieszKernel 0 z p) atTop D ∧
        ∀ᶠ n in atTop,y s=y (t n)*Complex.exp (-((t n-s:ℝ):ℂ)*Q n (y (t n)))) :
    HasDerivWithinAt y (y s*herglotzRieszKernel 0 (y s) p) (Ioi s) s := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).2
  change Filter.Tendsto _ (nhdsWithin s (Set.Ioi s)) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro t ht
  let u := fun n=>if s< t n then t n else s+1
  have he : u=ᶠ[atTop] t := (ht.eventually self_mem_nhdsWithin).mono fun n hn=>if_pos hn
  have hu := ht.congr' he.symm
  have hup (n : ℕ) : s< u n := by dsimp [u];split_ifs <;> linarith
  obtain ⟨Q,hQ,hEq⟩ := hseq u hu hup
  have htime : Tendsto (fun n=>u n-s) atTop (𝓝 0) := by
    simpa only [sub_self] using (hu.mono_right nhdsWithin_le_nhds).sub (tendsto_const_nhds (x:=s))
  have hlim := radial_increment_quotient htime
    (Eventually.of_forall fun n=>sub_pos.2 (hup n)) hyD hp (hy.comp hu) (hu.eventually hDom) hQ hEq
  apply hlim.congr'
  filter_upwards [he] with n hn
  change (y (u n)-y s)/((u n-s:ℝ):ℂ)=slope y s (t n)
  rw [hn,slope_def_module,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end IGBlueprint.Lib.N24_3
