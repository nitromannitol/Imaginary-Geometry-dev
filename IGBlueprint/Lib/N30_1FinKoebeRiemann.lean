import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.Koebe

/-!
# Exterior Riemann maps (`GoalRiemann`)

For a nontrivial compact connected `K` with connected complement and `p ∈ K`, the set
`V = {0} ∪ {1/(z - p) | z ∉ K}` is a simply connected plane domain, `V ≠ ℂ`. With the Riemann map
`f : 𝔻 → V`, `f 0 = 0`, `f' 0 = 1/ρ > 0`, the map `h ζ = p + 1/f (1/ζ)` takes `1 < ‖ζ‖` onto `Kᶜ` and
`h ζ - ρ ζ → c` at infinity. The normalized map is `g z = h ((z - c)/ρ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexOrder

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-- The complement of `K` with the point at infinity, in the coordinate `u = 1/(z - p)`. -/
def invDom (K : Set ℂ) (p : ℂ) : Set ℂ := {u | u = 0 ∨ p + u⁻¹ ∉ K}

/-- The complement of a plane compact set with connected complement is connected on the sphere. -/
theorem isPreconnected_compl_pt_image {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected Kᶜ) :
    IsPreconnected (pt '' K)ᶜ := by
  have hp : pole ∈ closure (pt '' Kᶜ) := by
    have h1 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
      rw [cobounded_eq_coclosedCompact]; exact OnePoint.tendsto_coe_infty
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Bornology.isBounded_def.1 hK.isBounded] with z hz using mem_image_of_mem pt hz
  refine (hc.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact hz (pt_injective h ▸ hw)
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact hp
    | coe z => exact subset_closure ⟨z, fun hz => hx ⟨z, hz, rfl⟩, rfl⟩

theorem isSimplyConnected_invDom {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hc : IsConnected Kᶜ) {p : ℂ} (hp : p ∈ K) :
    IsOpen (invDom K p) ∧ IsConnected (invDom K p) ∧ IsSimplyConnected (invDom K p) := by
  have hpF : pole ∈ (pt '' K)ᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have hU : IsComp (pt '' K)ᶜ (pt '' K)ᶜ :=
    ⟨pole, hpF, ((isPreconnected_compl_pt_image hK hc).connectedComponentIn hpF).symm⟩
  have hF : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have h := isSimplyConnected_toPole hF
    (hKc.image pt OnePoint.continuous_coe.continuousOn) (mem_image_of_mem pt hp) hU
  have he : pt ⁻¹' (toPole p '' (pt '' K)ᶜ) = invDom K p := by
    ext u
    rw [mem_preimage, (toPole p).image_eq_preimage_symm, mem_preimage]
    by_cases hu : u = 0
    · rw [hu, toPole_symm_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => hpF⟩
    · rw [toPole_symm_pt p hu]
      constructor
      · intro h
        exact Or.inr fun h' => h (mem_image_of_mem pt h')
      · rintro (h | h) ⟨w, hw, h'⟩
        · exact hu h
        · exact h (pt_injective h' ▸ hw)
  rwa [he] at h

/-- The Laurent expansion of the reciprocal at a simple zero, up to the constant term. -/
theorem exists_tendsto_inv_sub {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h0 : f 0 = 0) (h1 : deriv f 0 ≠ 0) :
    ∃ b : ℂ, Tendsto (fun u => (f u)⁻¹ - (deriv f 0)⁻¹ * u⁻¹) (𝓝[≠] 0) (𝓝 b) := by
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  let G : ℂ → ℂ := fun u => (dslope f 0 u)⁻¹
  have hG : DifferentiableAt ℂ G 0 :=
    ((Koebe.differentiableOn_phi hd).differentiableAt hn).inv (by rwa [dslope_same])
  refine ⟨deriv G 0, ?_⟩
  refine (hasDerivAt_iff_tendsto_slope.1 hG.hasDerivAt).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  have hG0 : G 0 = (deriv f 0)⁻¹ := by simp only [G, dslope_same]
  have hGu : G u = u * (f u)⁻¹ := by
    simp only [G]
    rw [dslope_of_ne f hu0, slope_def_field, sub_zero, h0, sub_zero, inv_div, div_eq_mul_inv]
  rw [slope_def_field, sub_zero, hG0, hGu, sub_div, mul_div_cancel_left₀ _ hu0, div_eq_mul_inv]

/-- **The exterior Riemann map.** -/
theorem exists_uni_bijOn {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hKn : K.Nontrivial) (hc : IsConnected Kᶜ) :
    ∃ (c : ℂ) (r : ℝ) (g : ℂ → ℂ), 0 < r ∧ Uni (closedBall c r) g ∧
      BijOn g (closedBall c r)ᶜ Kᶜ := by
  obtain ⟨p, hp, p', hp', hpp⟩ := hKn
  obtain ⟨hVo, hVc, hVs⟩ := isSimplyConnected_invDom hK hKc hc hp
  have hne : invDom K p ≠ univ := by
    intro h
    have hm : (p' - p)⁻¹ ∈ invDom K p := h ▸ mem_univ _
    rcases hm with hm | hm
    · exact hpp (sub_eq_zero.1 (inv_eq_zero.1 hm)).symm
    · rw [inv_inv, add_sub_cancel] at hm; exact hm hp'
  obtain ⟨f, ⟨hfd, hfb⟩, hf0, hf'⟩ :=
    InteractingSLE.exists_isConformalBijection_ball_onto hVo hVc hVs hne (a := 0) (Or.inl rfl)
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨b, hb⟩ := exists_tendsto_inv_sub hfd hf0 hf'.ne'
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 hf'
  set r : ℝ := (deriv f 0).re⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hre
  have hrc : (r : ℂ) = (deriv f 0)⁻¹ := by
    rw [hr, Complex.ofReal_inv]
    congr 1
    exact Complex.ext (by simp) (by simp [← him])
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  set c : ℂ := p + b with hcdef
  -- the coordinate `u = r / (z - c)`
  let e : ℂ → ℂ := fun z => (r : ℂ) * (z - c)⁻¹
  have hzc : ∀ z ∈ (closedBall c r)ᶜ, z - c ≠ 0 ∧ r < ‖z - c‖ := by
    intro z hz
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
    exact ⟨norm_pos_iff.1 (hr0.trans hz), hz⟩
  have heD : ∀ z ∈ (closedBall c r)ᶜ, e z ∈ ball (0 : ℂ) 1 ∧ e z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hzc z hz
    refine ⟨?_, mul_ne_zero hrc0 (inv_ne_zero h1)⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_inv,
      ← div_eq_mul_inv]
    exact (div_lt_one (hr0.trans h2)).2 h2
  have hfn : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → f u ≠ 0 := fun u hu h0 h =>
    h0 (hfb.injOn hu h0D (h.trans hf0.symm))
  let g : ℂ → ℂ := fun z => p + (f (e z))⁻¹
  have hed : DifferentiableOn ℂ e (closedBall c r)ᶜ := fun z hz =>
    (((differentiableAt_id.sub_const c).inv (hzc z hz).1).const_mul _).differentiableWithinAt
  have hei : ∀ z, r * (e z)⁻¹ = z - c := by
    intro z
    simp only [e]
    rw [mul_inv, inv_inv, mul_inv_cancel_left₀ hrc0]
  have hinj : InjOn g (closedBall c r)ᶜ := by
    intro z hz z' hz' h
    have h1 := hfb.injOn (heD z hz).1 (heD z' hz').1 (inv_injective (add_left_cancel h))
    have h2 : z - c = z' - c := by rw [← hei z, ← hei z', h1]
    exact sub_left_injective h2
  refine ⟨c, r, g, hr0, ⟨?_, hinj, ?_⟩, ?_, hinj, ?_⟩
  · exact ((hfd.comp hed fun z hz => (heD z hz).1).inv
      fun z hz => hfn _ (heD z hz).1 (heD z hz).2).const_add p
  · have he : Tendsto e (Bornology.cobounded ℂ) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun z : ℂ => z - c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
          tendsto_sub_const_cobounded c
        simpa using (tendsto_inv₀_cobounded.comp h1).const_mul (r : ℂ)
      · filter_upwards [Bornology.isBounded_def.1 (isBounded_closedBall (x := c) (r := r))]
          with z hz using (heD z hz).2
    have h := ((hb.comp he).const_add p).sub_const c
    rw [hcdef, sub_self] at h
    refine h.congr fun z => ?_
    simp only [Function.comp_apply, g]
    rw [← hrc, hei z, hcdef]
    ring
  · intro z hz hK'
    rcases hfb.mapsTo (heD z hz).1 with h | h
    · exact hfn _ (heD z hz).1 (heD z hz).2 h
    · exact h hK'
  · intro w hw
    have hwp : w - p ≠ 0 := fun h => hw (sub_eq_zero.1 h ▸ hp)
    obtain ⟨u, hu, hfu⟩ := hfb.surjOn
      (show (w - p)⁻¹ ∈ invDom K p from Or.inr (by rwa [inv_inv, add_sub_cancel]))
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, hf0] at hfu
      exact inv_ne_zero hwp hfu.symm
    have hez : e (c + r * u⁻¹) = u := by
      simp only [e]
      rw [add_sub_cancel_left, mul_inv, inv_inv, mul_inv_cancel_left₀ hrc0]
    refine ⟨c + r * u⁻¹, ?_, ?_⟩
    · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, not_le, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_inv, ← div_eq_mul_inv,
        lt_div_iff₀ (norm_pos_iff.2 hu0)]
      exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.1 hu)
    · simp only [g]
      rw [hez, hfu, inv_inv, add_sub_cancel]

theorem goalRiemann : GoalRiemann := fun _ hK hKc hKn hc => exists_uni_bijOn hK hKc hKn hc

end IGBlueprint.Lib.N30_1FinKoebe
