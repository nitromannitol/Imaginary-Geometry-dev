import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N23_1CoverFold
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- Any two points with the same exponential-cover projection
are related by an integral real deck translation. -/
theorem deck_eq_of_cover_exp_eq {z w : ℂ}
    (h : Complex.exp (Complex.I*z) = Complex.exp (Complex.I*w)) : ∃ n : ℤ, z = w+2*π*n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n,?_⟩
  have he := congrArg (fun v : ℂ => -Complex.I*v) hn
  change -Complex.I*(Complex.I*z) = -Complex.I*(Complex.I*w+(n : ℂ)*(2*π*Complex.I)) at he
  ring_nf at he
  simp only [Complex.I_sq] at he
  ring_nf at he ⊢
  exact he

/-- The actual lifted inverse takes the open half-plane bijectively
to the exponential preimage of the surviving punctured disk. -/
theorem radialCoverInv_bijOn {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    BijOn (radialCoverInv W t) H {z : ℂ | Complex.exp (Complex.I*z) ∈ radialDomain W t} := by
  let E : ℂ → ℂ := fun z => Complex.exp (Complex.I*z)
  let F := radialCoverInv W t
  have hEnorm (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
    dsimp [E]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hED (z : ℂ) : E z ∈ D ↔ z ∈ H := by
    rw [D,mem_ball_zero_iff,hEnorm,Real.exp_lt_one_iff]
    exact neg_lt_zero
  have hspec := radialCoverInv_spec hW hg
  have hExp (z : ℂ) (hz : 0 ≤ z.im) : E (F z) = radialInv W t (E z) := hspec.2.2.2.2.2.1 z hz
  refine ⟨?_,hspec.2.2.2.2.1,?_⟩
  · intro z hz
    change E (F z) ∈ radialDomain W t
    rw [hExp z hz.le]
    exact hg.2.2.1.mapsTo ((hED z).2 hz)
  · intro w hw
    change E w ∈ radialDomain W t at hw
    obtain ⟨p,hp,hpw⟩ := hg.2.2.1.surjOn hw
    have hp0 : p ≠ 0 := by
      intro he
      rw [he,radialInv_zero (RadSew.contW hW t)] at hpw
      exact Complex.exp_ne_zero _ hpw.symm
    let z := -Complex.I*Complex.log p
    have hEz : E z = p := by
      change Complex.exp (Complex.I*(-Complex.I*Complex.log p)) = p
      rw [show Complex.I*(-Complex.I*Complex.log p) = Complex.log p by ring_nf; simp [Complex.I_sq],
        Complex.exp_log hp0]
    have hz : z ∈ H := (hED z).1 (hEz.symm ▸ hp)
    have h := hExp z hz.le
    rw [hEz,hpw] at h
    obtain ⟨n,hn⟩ := deck_eq_of_cover_exp_eq h.symm
    have hzn : z+2*π*n ∈ H := by
      change 0 < (z+2*π*n).im
      have hz' : 0 < z.im := hz
      simpa [Complex.add_im,Complex.mul_im] using hz'
    refine ⟨z+2*π*n,hzn,?_⟩
    rw [hspec.2.2.2.2.2.2 z n]
    exact hn.symm

/-- The actual radial survivor at a later time is contained in the
earlier one, by monotonicity of the generated trace complements. -/
theorem radialDomain_mono_of_generated {W : Angle} {s t : ℝ≥0}
    (hs : diskGenerated W s) (ht : diskGenerated W t) (hst : s ≤ t) :
    radialDomain W t ⊆ radialDomain W s := by
  rw [hs.2.2.2.2.2,ht.2.2.2.2.2]
  exact connectedComponentIn_mono 0 (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hst)))

/-- After the last contact, the frontier of the survivor is contained
in its earlier Jordan spine together with the current traced arc.
Every point of this enlarged frontier is outside the current domain. -/
theorem radialFrontier_subset_last_contact {W : Angle} {s t : ℝ≥0}
    (hW : Continuous W) (hs : diskGenerated W s) (ht : diskGenerated W t) (hst : s ≤ t)
    (hc : ContinuousOn (radialTip W) (Icc 0 t)) :
    frontier (radialDomain W t) ⊆ frontier (radialDomain W s) ∪ radialTip W '' Icc 0 t ∧
    frontier (radialDomain W s) ∪ radialTip W '' Icc 0 t ⊆ (radialDomain W t)ᶜ := by
  let K := radialTip W '' Icc 0 t
  let U := radialDomain W t
  let V := radialDomain W s
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hUt : U = connectedComponentIn (D \ K) 0 := ht.2.2.2.2.2
  have hUo : IsOpen U := RadGen.isOpen_radialDomain (RadSew.contW hW t)
  have hVo : IsOpen V := RadGen.isOpen_radialDomain (RadSew.contW hW s)
  have hUV : U ⊆ V := radialDomain_mono_of_generated hs ht hst
  have hfr : frontier U ⊆ (D \ K)ᶜ := by
    rw [hUt]
    exact InteractingSLE.frontier_connectedComponentIn_subset_compl
      (isOpen_ball.sdiff hKc) 0
  refine ⟨?_,?_⟩
  · intro z hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    · have hzD : z ∉ D := fun hzD => hfr hz ⟨hzD,hzK⟩
      have hzV : z ∈ closure V := closure_mono hUV (frontier_subset_closure hz)
      have hzVn : z ∉ V := fun h => hzD (RadSew.radialDomain_subset_D h)
      exact Or.inl (by rw [hVo.frontier_eq]; exact ⟨hzV,hzVn⟩)
  · intro z hz hU
    rcases hz with hz | hz
    · rw [hVo.frontier_eq] at hz
      exact hz.2 (hUV hU)
    · change z ∈ U at hU
      rw [hUt] at hU
      exact (connectedComponentIn_subset _ _ hU).2 hz

end IGBlueprint.Lib.N23_1
