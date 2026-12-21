import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.N23_1CoverNear
import IGBlueprint.Lib.N23_1CombInjective

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- An original-circle access under a generated radial inverse is a
point of the actual survivor frontier. -/
theorem radialInv_circle_mem_frontier {W : Angle} {T : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W T) {z : ℂ} (hz : z ∈ circle) : radialInv W T z ∈ frontier (radialDomain W T) := by
  let F := radialInv W T
  let U := radialDomain W T
  have hUo : IsOpen U := RadGen.isOpen_radialDomain (RadSew.contW hW T)
  have hzcl : z ∈ closure D := by rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 hz]
  have hzD : z ∉ D := fun he => (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hz).symm.le) (mem_ball_zero_iff.1 he)
  have hcl : F z ∈ closure U := by
    haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    apply mem_closure_of_tendsto ((hg.1 z hzcl).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hg.2.2.1.mapsTo hw
  have hop (s : Set ℂ) (hs : s ⊆ D) (ho : IsOpen s) : IsOpen (F '' s) :=
    QuantumZipper.CA.isOpen_image_of_injOn' ho (hg.2.1.mono hs) (hg.2.2.1.injOn.mono hs)
  have hnot : F z ∉ U := by
    change F z ∉ radialDomain W T
    rw [←hg.2.2.1.image_eq]
    exact RadSew.not_mem_image_of_frontier hg.1 hg.2.2.1.injOn hop hzcl hzD
  change F z ∈ frontier U
  rw [hUo.frontier_eq]
  exact ⟨hcl,hnot⟩

/-- In a normalized radial cover, if the actual survivor frontier is
contained in a proper simple periodic spine with attached terminal
slits, inverse boundary accesses between consecutive lifted tips
are injective. -/
theorem radialCoverInv_injOn_between_tips {W : Angle} {T : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W T) {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε)
    {B : ℝ → ℂ} {γ : ℤ → ℝ → ℂ} {a : ℤ → ℝ} {E₀ : Set ℂ}
    (hBc : Continuous B) (hBi : Function.Injective B)
    (hBuL : ∀ b : ℝ, ¬ IsBounded (B '' Iio b)) (hBuR : ∀ b : ℝ, ¬ IsBounded (B '' Ioi b))
    (hγc : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (hγi : ∀ j, InjOn (γ j) (Icc 0 1))
    (hroot : ∀ j, γ j 0 = B (a j)) (hai : Function.Injective a)
    (hγB : ∀ j, Disjoint (γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k => Disjoint (γ j '' Icc 0 1) (γ k '' Icc 0 1))
    (hE₀c : IsClosed E₀) (hE₀d : E₀ ⊆ closure D)
    (hE₀fr : frontier (radialDomain W T) ⊆ E₀) (hE₀U : E₀ ⊆ (radialDomain W T)ᶜ)
    (hE : SpineSet B γ = {z | Complex.exp (Complex.I*z) ∈ E₀})
    (htip : ∀ j : ℤ, radialCoverInv W T (W T+2*π*(j : ℝ) : ℝ) = γ j 1) (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W T r) (Icc (W T+2*π*j) (W T+2*π*(j+1))) := by
  let E : ℂ → ℂ := fun z => Complex.exp (Complex.I*z)
  let F := radialCoverInv W T
  let U := E ⁻¹' radialDomain W T
  have hEc : Continuous E := Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  have hEnorm (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
    dsimp [E]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hEcl (z : ℂ) (hz : E z ∈ closure D) : 0 ≤ z.im := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hEnorm,Real.exp_le_one_iff] at hz
    linarith
  have hUo : IsOpen U := (RadGen.isOpen_radialDomain (RadSew.contW hW T)).preimage hEc
  have hUH : U ⊆ H := fun z hz => by
    have h := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hz)
    rw [hEnorm,Real.exp_lt_one_iff] at h
    exact show 0 < z.im by linarith
  have hV := radialCoverInv_spec hW hg
  have hbij : BijOn F H U := radialCoverInv_bijOn hW hg
  have hSc : IsClosed (SpineSet B γ) := by
    rw [hE]
    exact hE₀c.preimage hEc
  have hSH : SpineSet B γ ⊆ QuantumZipper.Hbar := fun z hz => by
    rw [hE] at hz
    exact hEcl z (hE₀d hz)
  have hfr : frontier U ⊆ SpineSet B γ := fun z hz => by
    rw [hE]
    exact hE₀fr (hEc.frontier_preimage_subset _ hz)
  have hSU : SpineSet B γ ⊆ Uᶜ := fun z hz => by
    rw [hE] at hz
    exact hE₀U hz
  have hF (r : ℝ) : F r ∈ SpineSet B γ := by
    have hr : 0 ≤ (r : ℂ).im := by simp
    have he := hV.2.2.2.2.2.1 (r : ℂ) hr
    rw [show Complex.exp (Complex.I*(r : ℂ)) = cis r by unfold cis; rw [mul_comm]] at he
    rw [hE]
    change Complex.exp (Complex.I*F r) ∈ E₀
    rw [he]
    exact hE₀fr (radialInv_circle_mem_frontier hW hg (mem_sphere_zero_iff_norm.2 (norm_cis _)))
  have hInf : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ) :=
    cover_tendsto_infty_of_near (fun z hz => radialCoverInv_norm_sub_le hW hg hε hnear hz.le)
  have hrepeated (x y : ℝ) (hxy : x < y) (he : F x = F y) := cover_boundary_repeat_encloses_tip (tip := fun k => W T+2*π*(k : ℝ))
    hBc hBi hBuL hBuR hγc hγi hroot hai hγB hpair hV.1 hV.2.1 hbij hV.2.2.1 hUo hUH
    hSc hSH hfr hSU hF hInf htip hxy he
  have hnone (x y : ℝ) (hx : x ∈ Icc (W T+2*π*j) (W T+2*π*(j+1)))
      (hy : y ∈ Icc (W T+2*π*j) (W T+2*π*(j+1))) (hxy : x < y)
      (he : F x = F y) : False := by
    obtain ⟨k,hk⟩ := hrepeated x y hxy he
    have hjk : j < k := by
      by_contra! hn
      have hn' : (k : ℝ) ≤ j := by exact_mod_cast hn
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn'),hx.1,hk.1]
    have hkj : k < j+1 := by
      by_contra! hn
      have hn' : (j : ℝ)+1 ≤ k := by exact_mod_cast hn
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn'),hy.2,hk.2]
    omega
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hnone x y hx hy h he).elim
  · exact h
  · exact (hnone y x hy hx h he.symm).elim

end IGBlueprint.Lib.N23_1
