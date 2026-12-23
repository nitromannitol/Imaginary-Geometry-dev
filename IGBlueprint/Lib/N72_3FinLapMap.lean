import IGBlueprint.Lib.N72_3FinLapBnd
import IGBlueprint.Lib.N34_5FinFra

/-!
# Node 72.3: the lifted chart on the sphere

`chart_ext`: the chart of the domain, with the tip at `1`, is a uniformization with boundary values. `Em r t` is the lifted chart, a map of the sphere;
`Em_cont`: it is continuous on the closed half-plane, also at `pole`. `Em_cover`: it covers the chart.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N72_3Fin.Lap

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {r : Radial} {t : ℝ≥0}

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem ext_of {G : ℂ → ℂ} {V : Set ℂ} (h1 : ContinuousOn G (closure D)) (h2 : DifferentiableOn ℂ G D) (h3 : BijOn G D V) (hV : IsOpen V) :
    Extended (fun x => pt (G (value x))) disc (pt '' V) := by
  have hc : IsConnected V := by
    rw [← h3.image_eq]
    exact (Metric.isConnected_ball (x := (0 : ℂ)) one_pos).image _ (h1.mono subset_closure)
  have hcl : ContinuousOn (fun x : Sph => (pt (G (value x)) : Sph)) (closure disc) := by
    refine ContinuousOn.mono ?_ SphereRiemann.closure_disc_subset
    rintro _ ⟨z, hz, rfl⟩
    have h4 : ContinuousWithinAt (G ∘ value) (pt '' closedBall 0 1) (pt z) := by
      refine ContinuousWithinAt.comp (t := closure D) (h1 z (by rwa [D, closure_ball _ one_ne_zero])) N59_2Fin.continuousAt_value.continuousWithinAt ?_
      rintro _ ⟨a, ha, rfl⟩
      show a ∈ closure D
      rwa [D, closure_ball _ one_ne_zero]
    exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h4
  refine ⟨⟨N34_5Fin.isRegion_disc', ⟨OnePoint.isOpenMap_coe _ hV, hc.image _ OnePoint.continuous_coe.continuousOn⟩, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, h3.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact congrArg pt (h3.injOn hz hw (OnePoint.coe_injective he))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, he⟩ := h3.surjOn hz
    exact ⟨pt w, ⟨w, hw, rfl⟩, congrArg pt he⟩
  · intro z hz _
    have hzD : z ∈ D := by obtain ⟨u, hu, he⟩ := hz; rwa [OnePoint.coe_injective he] at hu
    exact h2.differentiableAt (isOpen_ball.mem_nhds hzD)

theorem chart_ext (g : AllGen r.W) : Extended (chartAt r t) disc (pt '' r.dom t) := by
  have hg := g.gen0 t
  have hc1 := cis_norm (r.W t)
  have hc0 : cis (r.W t) ≠ 0 := norm_pos_iff.1 (by rw [hc1]; exact one_pos)
  have hD : ∀ z, cis (r.W t) * z ∈ D ↔ z ∈ D := fun z => by rw [D, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, hc1, one_mul]
  have hDc : ∀ z ∈ closure D, cis (r.W t) * z ∈ closure D := fun z hz => by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, hc1, one_mul]
  refine ext_of (G := fun z => radialInv r.W t (cis (r.W t) * z)) (hg.1.comp (by fun_prop) hDc) (hg.2.1.comp (by fun_prop) fun z hz => (hD z).2 hz)
    ⟨fun z hz => hg.2.2.1.mapsTo ((hD z).2 hz), fun z hz w hw e => mul_left_cancel₀ hc0 (hg.2.2.1.injOn ((hD z).2 hz) ((hD w).2 hw) e), fun y hy => ?_⟩
    (RadGen.isOpen_radialDomain (RadSew.contW g.cont t))
  obtain ⟨z, hz, e⟩ := hg.2.2.1.surjOn hy
  have h1 : cis (r.W t) * ((cis (r.W t))⁻¹ * z) = z := mul_inv_cancel_left₀ hc0 z
  exact ⟨(cis (r.W t))⁻¹ * z, (hD _).1 (by rw [h1]; exact hz), by simp only [h1]; exact e⟩

/-! ### The lifted chart -/

theorem dn_up (w : ℂ) : dn w = N62_7Fin.up (Complex.I * w) := by
  unfold dn N62_7Fin.up
  congr 2; linear_combination w * Complex.I_sq

theorem dn_half {w : ℂ} (h : 0 < w.im) : dn w ∈ half := by
  rw [dn_up]; refine N62_7Fin.up_half ?_; simp; exact h

theorem cone_dn (w : ℂ) : coneProjection (dn w) = pt (Complex.exp (Complex.I * w)) := by
  rw [cone_eq, dn_up, N60_2Fin.cover_up, cis_1]

theorem dn_tend {ι : Type} {l : Filter ι} {F : ι → ℂ} (h : Tendsto (fun i => ‖F i‖) l atTop) : Tendsto (fun i => dn (F i)) l (𝓝 (pt 0)) := by
  simp only [dn_up]
  exact N62_7Fin.up_tendsto (by simpa using h)

/-- The lifted chart. -/
def Em (r : Radial) (t : ℝ≥0) : SphereMap := fun x => if x = pole then pt 0 else dn (em r.W t (value x))

theorem Em_pole : Em r t pole = pt 0 := ite_eq_left rfl
theorem Em_pt (z : ℂ) : Em r t (pt z) = dn (em r.W t z) := ite_eq_right (OnePoint.coe_ne_infty _)

theorem cl_im {x : Sph} (hx : x ∈ closure half) (hp : x ≠ pole) : ∃ z : ℂ, 0 ≤ z.im ∧ x = pt z := by
  obtain ⟨z, hz, rfl⟩ := N62_6Fin.closure_half_im hx hp
  exact ⟨z, hz, rfl⟩

theorem half_im {z : ℂ} : (pt z : Sph) ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

variable (g : AllGen r.W)
include g

theorem Em_cont : ContinuousOn (Em r t) (closure half) := fun x hx => by
  by_cases hp : x = pole
  · subst hp
    obtain ⟨C, hC⟩ := em_near (T := t) g
    have h0 : Tendsto (fun z : ℂ => ‖(if 0 ≤ z.im then em r.W t z else 2 * π * z)‖) (cocompact ℂ) atTop := by
      have h1 : Tendsto (fun z : ℂ => 2 * π * ‖z‖ + -|C|) (cocompact ℂ) atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop.const_mul_atTop Real.two_pi_pos)
      refine tendsto_atTop_mono (fun z => ?_) h1
      have h2 : ‖(2 * π * z : ℂ)‖ = 2 * π * ‖z‖ := by
        rw [show (2 * π * z : ℂ) = ((2 * π : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      split_ifs with h
      · have h3 := norm_sub_norm_le (2 * π * z) (em r.W t z)
        rw [norm_sub_rev] at h3
        linarith [hC z h, le_abs_self C]
      · rw [h2]; linarith [abs_nonneg C]
    let M : SphereMap := fun x => if x = pole then pt 0 else dn (if 0 ≤ (value x).im then em r.W t (value x) else 2 * π * value x)
    have h3 : ContinuousAt M pole := by
      refine OnePoint.continuousAt_infty'.2 ?_
      rw [coclosedCompact_eq_cocompact]
      have e : M OnePoint.infty = pt 0 := ite_eq_left rfl
      rw [e]
      refine (dn_tend h0).congr fun z => ?_
      exact (ite_eq_right (OnePoint.coe_ne_infty z)).symm
    refine h3.continuousWithinAt.congr (fun y hy => ?_) (by rw [Em_pole]; exact (ite_eq_left rfl).symm)
    by_cases hy' : y = pole
    · subst hy'; rw [Em_pole]; exact (ite_eq_left rfl).symm
    · obtain ⟨z, hz, rfl⟩ := cl_im hy hy'
      rw [Em_pt]
      refine Eq.trans ?_ (ite_eq_right hy').symm
      exact congrArg dn (ite_eq_left hz).symm
  · obtain ⟨z, hz, rfl⟩ := cl_im hx hp
    have h1 : ContinuousWithinAt (fun w : ℂ => Em r t (pt w)) {z | 0 ≤ z.im} z := by
      simp only [Em_pt]
      exact dn_cont.continuousAt.comp_continuousWithinAt (em_cont g z hz)
    show Tendsto (Em r t) (𝓝[closure half] ((z : ℂ) : OnePoint ℂ)) _
    rw [← OnePoint.isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, tendsto_map'_iff]
    refine Tendsto.mono_left h1 (nhdsWithin_mono _ fun _ hw => ?_)
    obtain ⟨w', h2, e⟩ := cl_im hw (OnePoint.coe_ne_infty _)
    rw [OnePoint.coe_injective e]; exact h2

theorem Em_cover : EqOn (coneProjection ∘ Em r t) (proj r t) (closure half) := fun x hx => by
  by_cases hp : x = pole
  · subst hp
    show coneProjection (Em r t pole) = pt (radialInv r.W t (cis (r.W t) * value (ConeCollision.raw pole)))
    rw [Em_pole, raw_pole, cone_eq, N57_2Fin.cov_zero, N59_2Fin.value_pt, mul_zero, radialInv_zero (RadSew.contW g.cont t)]
  · obtain ⟨z, hz, rfl⟩ := cl_im hx hp
    show coneProjection (Em r t (pt z)) = pt (radialInv r.W t (cis (r.W t) * value (ConeCollision.raw (pt z))))
    rw [Em_pt, cone_dn, em_exp g hz, raw_pt, N59_2Fin.value_pt]
    unfold fullTurn; push_cast; rfl

end IGBlueprint.Lib.N72_3Fin.Lap
