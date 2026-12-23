import IGBlueprint.Lib.N23_1BoundaryNull
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.RadGen

/-!
# Node 79.1, `EdgeStep`: a later start of a generated driver has continuous inverse maps

If the inverse maps of `W` are continuous on the closed disc, so are those of `W` started at a later time (`shift_cont`). With `F = radialInv W s` and `K = radialInv W (s + t)`
the inverse map `h` of the later start satisfies `K = F ∘ h` on the disc. Two cluster values of `h` at a point of the circle would give a set of the circle of positive measure
on which `F` is constant (F. and M. Riesz: `N23_1.volume_boundary_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew

theorem clD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero

theorem exists_angle {u : ℂ} (hu : u ∈ closure D) (hu' : u ∉ D) : ∃ θ ∈ Icc (0:ℝ) fullTurn, cis θ = u := by
  have h1 : ‖u‖ = 1 := le_antisymm (by rw [clD] at hu; simpa using hu) (not_lt.1 fun h => hu' (by simpa [D] using h))
  have h2 : cis u.arg = u := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [h1, Complex.ofReal_one, one_mul] at this
    exact this
  have hp := Real.pi_pos
  rcases le_or_gt 0 u.arg with h | h
  · exact ⟨u.arg, ⟨h, by unfold fullTurn; linarith [Complex.arg_le_pi u]⟩, h2⟩
  · refine ⟨u.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg u], by unfold fullTurn; linarith⟩, ?_⟩
    refine Eq.trans ?_ h2
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

variable {F h K : ℂ → ℂ} {v : ℂ}

/-- A value taken by `F` in the disc: `h` converges to its place. -/
theorem lim_of_inner (hFd : DifferentiableOn ℂ F D) (hi : InjOn F D) (hm : MapsTo h D D) (hK : ContinuousOn K (closure D))
    (he : ∀ z ∈ D, K z = F (h z)) (hv : v ∈ closure D) {z : ℂ} (hz : z ∈ D) (hzv : F z = K v) : Tendsto h (𝓝[D] v) (𝓝 z) := by
  have hDo : IsOpen D := isOpen_ball
  have hopen : ∀ s ⊆ D, IsOpen s → IsOpen (F '' s) := by
    rcases (hFd.analyticOnNhd hDo).is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨w, hw⟩ | h1
    · exfalso
      have h2 : (0:ℂ) ∈ D := by simp [D]
      have h3 : (1/2:ℂ) ∈ D := by simp [D]; norm_num
      have := hi h2 h3 ((hw _ h2).trans (hw _ h3).symm)
      norm_num at this
    · exact h1
  rw [_root_.tendsto_nhds]
  intro s hs hzs
  have h1 : F '' (s ∩ D) ∈ 𝓝 (K v) := (hopen _ inter_subset_right (hs.inter hDo)).mem_nhds ⟨z, ⟨hzs, hz⟩, hzv⟩
  filter_upwards [((hK v hv).mono subset_closure).tendsto.eventually h1, self_mem_nhdsWithin] with x hx hxD
  obtain ⟨y, hy, hy'⟩ := hx
  show h x ∈ s
  rw [← hi hy.2 (hm hxD) (hy'.trans (he x hxD))]
  exact hy.1

/-- The inner function has a limit at every point of the closed disc. -/
theorem exists_limit (hF : ContinuousOn F (closure D)) (hFd : DifferentiableOn ℂ F D) (hi : InjOn F D) (hh : ContinuousOn h D) (hm : MapsTo h D D)
    (hK : ContinuousOn K (closure D)) (he : ∀ z ∈ D, K z = F (h z)) (hv : v ∈ closure D) : ∃ y, Tendsto h (𝓝[D] v) (𝓝 y) := by
  by_cases hin : ∃ z ∈ D, F z = K v
  · obtain ⟨z, hz, hzv⟩ := hin
    exact ⟨z, lim_of_inner hFd hi hm hK he hv hz hzv⟩
  push Not at hin
  have hne : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hcomp : IsCompact (closure D) := by rw [clD]; exact isCompact_closedBall _ _
  have hev : ∀ᶠ z in 𝓝[D] v, h z ∈ closure D := by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (hm hz)
  -- the null set of angles
  have hE : volume {θ ∈ Icc (0 : ℝ) fullTurn | F (cis θ) - K v = 0} = 0 :=
    N23_1.volume_boundary_zero (F := fun z => F z - K v) (hF.sub continuousOn_const) (hFd.sub_const _) fun z hz => sub_ne_zero.2 (hin z hz)
  set E := {θ ∈ Icc (0 : ℝ) fullTurn | F (cis θ) - K v = 0}
  obtain ⟨a, haD, ha⟩ := hcomp.exists_clusterPt (f := map h (𝓝[D] v)) (le_principal_iff.2 hev)
  replace ha : MapClusterPt a (𝓝[D] v) h := ha
  refine ⟨a, hcomp.le_nhds_of_unique_clusterPt hev fun b _ hb => ?_⟩
  replace hb : MapClusterPt b (𝓝[D] v) h := hb
  by_contra hab
  set g : ℂ → ℝ := fun z => (conj (b - a) * z).re with hg
  have hgc : Continuous g := by fun_prop
  have hlt : g a < g b := by
    have h1 : g b - g a = Complex.normSq (b - a) := by
      simp only [hg, ← Complex.sub_re, ← mul_sub]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have := Complex.normSq_pos.2 (sub_ne_zero.2 hab)
    linarith
  -- every value between is taken on the null set
  have key : Ioo (g a) (g b) ⊆ (fun θ : ℝ => g (cis θ)) '' E := by
    intro m hmm
    have hfr : ∃ᶠ z in 𝓝[D] v, g (h z) = m := by
      refine nhdsWithin_basis_ball.frequently_iff.2 fun δ hδ => ?_
      have hS : ball v δ ∩ D ∈ 𝓝[D] v := inter_comm D (ball v δ) ▸ inter_mem_nhdsWithin D (ball_mem_nhds v hδ)
      obtain ⟨x, hx1, hx2⟩ := ((ha.frequently ((isOpen_lt hgc continuous_const).mem_nhds hmm.1)).and_eventually hS).exists
      obtain ⟨y, hy1, hy2⟩ := ((hb.frequently ((isOpen_lt continuous_const hgc).mem_nhds hmm.2)).and_eventually hS).exists
      have hpre : IsPreconnected (ball v δ ∩ D) := ((convex_ball v δ).inter (convex_ball (0:ℂ) 1)).isPreconnected
      obtain ⟨z, hz, hz'⟩ := hpre.intermediate_value hx2 hy2 (hgc.comp_continuousOn (hh.mono inter_subset_right)) ⟨le_of_lt hx1, le_of_lt hy1⟩
      exact ⟨z, hz, hz'⟩
    have hne' := frequently_iff_neBot.1 hfr
    obtain ⟨u, huD, hu⟩ := hcomp.exists_clusterPt (f := map h (𝓝[D] v ⊓ 𝓟 {z | g (h z) = m})) (le_principal_iff.2 (hev.filter_mono inf_le_left))
    obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hu
    have hU1 : (U : Filter ℂ) ≤ 𝓝[D] v := hU.trans inf_le_left
    have hUm : ∀ᶠ z in (U : Filter ℂ), g (h z) = m := hU (mem_inf_of_right (mem_principal_self _))
    have e1 : g u = m := tendsto_nhds_unique ((hgc.tendsto u).comp hUt) (tendsto_const_nhds.congr' (hUm.mono fun _ h => h.symm))
    have e2 : F u = K v := by
      have h1 : Tendsto (fun z => F (h z)) U (𝓝 (F u)) := (hF u huD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUt, hU1 hev⟩)
      have h2 : Tendsto K U (𝓝 (K v)) := ((hK v hv).mono subset_closure).tendsto.mono_left hU1
      exact tendsto_nhds_unique (h1.congr' (by filter_upwards [hU1 self_mem_nhdsWithin] with z hz using (he z hz).symm)) h2
    obtain ⟨θ, hθ, hθu⟩ := exists_angle huD fun h3 => hin u h3 e2
    exact ⟨θ, ⟨hθ, by rw [hθu, e2, sub_self]⟩, by show g (cis θ) = m; rw [hθu, e1]⟩
  have hdiff : Differentiable ℝ fun θ : ℝ => g (cis θ) := by
    have h1 : Differentiable ℝ fun θ : ℝ => conj (b - a) * cis θ := by
      unfold cis
      exact (((Complex.ofRealCLM.differentiable).mul_const _).cexp).const_mul _
    exact Complex.reCLM.differentiable.comp h1
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn hE
  have h1 := measure_mono_null key h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- **The inverse maps of a later start.** -/
theorem shift_cont {W : Angle} (hW : Continuous W) (hg : ∀ t, ContinuousOn (radialInv W t) (closure D)) (s t : ℝ≥0) :
    ContinuousOn (radialInv (shiftW W s) t) (closure D) := by
  have hW' := continuous_shiftW hW s
  have hcont : ContinuousOn (radialInv (shiftW W s) t) D := (radialInv_differentiableOn (contW hW' t)).continuousOn
  have hlim := fun v (hv : v ∈ closure D) => exists_limit (hg s) (radialInv_differentiableOn (contW hW s)) (RadGen.bijOn_radialInv (contW hW s)).injOn
    hcont (fun z hz => radialInv_mem_D hW' hz) (hg (s + t)) (fun z hz => radialInv_add hW hz) hv
  refine (continuousOn_extendFrom subset_rfl hlim).congr fun x hx => ?_
  obtain ⟨y, hy⟩ := hlim x hx
  have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  rw [extendFrom_eq hx hy]
  by_cases hxD : x ∈ D
  · exact tendsto_nhds_unique (hcont x hxD) hy
  · exact radialInv_eq_limit hW' hx hxD hy

end IGBlueprint.Lib.N79_1Foe2
