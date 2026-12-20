import IGBlueprint.Lib.N23_1JordanSpine
import IGBlueprint.Lib.RadSewC
import QuantumZipper.Proofs.Complex.CaraBdryFold
import QuantumZipper.Proofs.Complex.UniformizerBdry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA
open LQGMetric.JordanMap (IsJordanCurve)

/-- A disk chart has at most one circle access to a boundary point
whose deletion leaves the frontier preconnected. This is the disk
form of the existing boundary fold theorem. -/
theorem disk_boundary_unique_of_noncut {F : ℂ → ℂ} {U : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D) (hb : BijOn F D U)
    (hUo : IsOpen U) (hUD : U ⊆ D) {p : ℂ} (hp : IsPreconnected (frontier U \ {p}))
    {z w : ℂ} (hz : z ∈ circle) (hw : w ∈ circle) (hzp : F z = p) (hwp : F w = p) : z = w := by
  let G := F ∘ cayley
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hmap : MapsTo cayley QuantumZipper.Hbar (closure D) := fun z hz => by
    rw [hclosed]
    exact cayley_mem_closedBall hz
  have hGc : ContinuousOn G QuantumZipper.Hbar := hc.comp
    (continuousOn_cayley.mono fun z hz => ne_neg_I_iff.2 (add_I_ne_zero_of_im_nonneg hz)) hmap
  have hcar : Car.CarHyp G U (frontier U) 1 := by
    refine ⟨hd.comp (differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar) bijOn_cayley_H.mapsTo,
      hb.comp bijOn_cayley_H,hUo,hUD,isClosed_frontier,subset_rfl,?_,?_⟩
    · rw [hUo.frontier_eq]
      exact inter_subset_right
    · rw [←hclosed]
      exact frontier_subset_closure.trans (closure_mono hUD)
  have h1 : (1 : ℂ) ∈ closure D := by rw [hclosed,mem_closedBall_zero_iff,norm_one]
  have ht : Tendsto cayley (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure D] 1) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨tendsto_cayley_cobounded.mono_left inf_le_left,
      Filter.Eventually.filter_mono inf_le_right (show ∀ᶠ z in 𝓟 QuantumZipper.H, cayley z ∈ closure D from
        eventually_principal.2 fun z hz => hmap (QuantumZipper.H_subset_Hbar hz))⟩
  have hInf : Tendsto G (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 (F 1)) := (hc 1 h1).tendsto.comp ht
  have hC := Car.eq_of_isPreconnected_diff hcar (fun _ _ => rfl) hGc hInf hp
  have hreal (v : ℂ) (hv : v ∈ circle) (hne : v ≠ 1) : ∃ x : ℝ, cayley x = v := by
    have hm : v ∈ sphere (0 : ℂ) 1 \ {1} := ⟨hv,hne⟩
    rw [Uniformizer.sphere_diff_one] at hm
    obtain ⟨a,ha,hav⟩ := hm
    refine ⟨a.re,?_⟩
    rw [show (a.re : ℂ) = a by exact Complex.ext (by simp) (by simpa using (show a.im = 0 from ha).symm)]
    exact hav
  by_cases hz1 : z = 1
  · by_contra hne
    subst z
    obtain ⟨x,hx⟩ := hreal w hw (Ne.symm hne)
    have hG : G x = p := by change F (cayley x) = p; rwa [hx]
    exact hC.2 hzp x hG
  · by_cases hw1 : w = 1
    · subst w
      obtain ⟨x,hx⟩ := hreal z hz hz1
      have hG : G x = p := by change F (cayley x) = p; rwa [hx]
      exact (hC.2 hwp x hG).elim
    · obtain ⟨x,hx⟩ := hreal z hz hz1
      obtain ⟨y,hy⟩ := hreal w hw hw1
      have hGx : G x = p := by change F (cayley x) = p; rwa [hx]
      have hGy : G y = p := by change F (cayley y) = p; rwa [hy]
      rw [←hx,←hy,hC.1 x y hGx hGy]

/-- Deleting a point of a Jordan curve leaves a preconnected set. -/
theorem isPreconnected_jordan_diff {J : Set ℂ} (hJ : IsJordanCurve J) (p : ℂ) :
    IsPreconnected (J \ {p}) := by
  obtain ⟨γ,hγc,hγi,rfl⟩ := hJ
  by_cases hp : p ∈ γ '' sphere (0 : ℂ) 1
  · obtain ⟨z,hz,hzp⟩ := hp
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hzne : z ≠ 0 := by intro he; rw [he,norm_zero] at hz1; exact zero_ne_one hz1
    have hrot : sphere (0 : ℂ) 1 \ {z} = (z*·) '' (sphere (0 : ℂ) 1 \ {1}) := by
      ext w
      constructor
      · rintro ⟨hw,hwz⟩
        refine ⟨w/z,⟨?_,?_⟩,?_⟩
        · rw [mem_sphere_zero_iff_norm,norm_div,mem_sphere_zero_iff_norm.1 hw,hz1,div_one]
        · intro he
          have h := (div_eq_iff hzne).1 he
          exact hwz (by simpa using h)
        · field_simp
      · rintro ⟨a,⟨ha,hane⟩,rfl⟩
        refine ⟨?_,?_⟩
        · rw [mem_sphere_zero_iff_norm,norm_mul,hz1,mem_sphere_zero_iff_norm.1 ha,mul_one]
        · intro h
          apply hane
          exact mul_left_cancel₀ hzne (h.trans (mul_one z).symm)
    have hpc : IsPreconnected (sphere (0 : ℂ) 1 \ {z}) := by
      rw [hrot]
      exact Uniformizer.isPreconnected_sphere_diff_one.image _ (continuous_const.mul continuous_id).continuousOn
    have himg : γ '' sphere (0 : ℂ) 1 \ {p} = γ '' (sphere (0 : ℂ) 1 \ {z}) := by
      ext w
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hne⟩
        refine ⟨a,⟨ha,?_⟩,rfl⟩
        intro e
        exact hne (e ▸ hzp)
      · rintro ⟨a,⟨ha,hane⟩,rfl⟩
        refine ⟨⟨a,ha,rfl⟩,?_⟩
        intro he
        exact hane (hγi ha hz (he.trans hzp.symm))
    rw [himg]
    exact hpc.image _ (hγc.mono sdiff_subset)
  · rw [sdiff_singleton_eq_self hp]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one).isPreconnected.image _ hγc

/-- The inverse radial chart of a Jordan survivor is injective on
its entire original circle, including the last-contact access. -/
theorem radialInv_injOn_circle_of_jordan {W : Angle} {t : ℝ≥0}
    (hW : Continuous W) (hg : diskGenerated W t) (hJ : IsJordanCurve (frontier (radialDomain W t))) :
    InjOn (radialInv W t) circle := by
  intro z hz w hw he
  exact disk_boundary_unique_of_noncut hg.1 hg.2.1 hg.2.2.1
    (RadGen.isOpen_radialDomain (RadSew.contW hW t)) (fun z hz => RadSew.radialDomain_subset_D hz)
    (isPreconnected_jordan_diff hJ (radialInv W t z)) hz hw rfl he.symm

end IGBlueprint.Lib.N23_1
