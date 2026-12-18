import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.N21_1PairInitial
import QuantumZipper.Proofs.Complex.BasicsUnivalent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A nonvanishing holomorphic disk function has its prescribed normalized
logarithm, provided the normalization has the correct exponential. -/
theorem logAt_disk_spec {f : ℂ → ℂ} {v : ℂ} (hf : DifferentiableOn ℂ f D)
    (hn : ∀ z∈D,f z≠0) (h0 : f 0=Complex.exp v) :
    DifferentiableOn ℂ (logAt D f 0 v) D ∧ logAt D f 0 v 0=v ∧
      ∀ z∈D,Complex.exp (logAt D f 0 v z)=f z := by
  have h0D : (0:ℂ)∈D := mem_ball_self one_pos
  obtain ⟨g,hgc,hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D RadGen.isOpen_D
    hf.continuousOn (by rintro ⟨z,hz,he⟩;exact hn z hz he)
  have hgd : DifferentiableOn ℂ g D := fun z hz =>
    (differentiableAt_of_exp_eq RadGen.isOpen_D hf hgc (fun z hz => hge hz) hz).differentiableWithinAt
  obtain ⟨n,hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hge h0D).trans h0)
  unfold logAt
  apply Classical.epsilon_spec (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g D ∧ g 0=v ∧ ∀ z∈D,Complex.exp (g z)=f z)
  refine ⟨fun z => g z-n*(2*π*Complex.I),hgd.sub_const _,?_,?_⟩
  · change g 0 - n*(2*π*Complex.I)=v
    rw [hn']
    ring
  · intro z hz
    change Complex.exp (g z-n*(2*π*Complex.I))=f z
    rw [Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    exact hge hz

variable {W : Angle} {T : ℝ≥0}

/-- The inverse radial map is holomorphic with nonzero derivative at
all disk points. Its derivative has the normalized logarithm used by
recharting the field. -/
theorem radialInv_logDeriv_spec (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T:ℝ))) :
    DifferentiableOn ℂ (logDeriv D (radialInv W T) (-(T:ℝ))) D ∧
    logDeriv D (radialInv W T) (-(T:ℝ)) 0=Complex.ofReal (-(T:ℝ)) ∧
    ∀ z∈D,Complex.exp (logDeriv D (radialInv W T) (-(T:ℝ)) z)=deriv (radialInv W T) z := by
  unfold logDeriv
  apply logAt_disk_spec (v := Complex.ofReal (-(T:ℝ))) ((radialInv_differentiableOn hW).deriv RadGen.isOpen_D)
  · exact fun _ hz => QuantumZipper.CA.deriv_ne_zero_of_injOn RadGen.isOpen_D (radialInv_differentiableOn hW) (RadGen.injOn_radialInv hW) hz
  · rw [(radialInv_hasDerivAt_zero hW).deriv,Complex.ofReal_neg]

/-- The forward radial map differentiates as the inverse of its
holomorphic inverse at every surviving point, not only at zero. -/
theorem radialMap_deriv_inverse (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T:ℝ)))
    {z : ℂ} (hz : z∈radialDomain W T) :
    HasDerivAt (radialMap W T) (deriv (radialInv W T) (radialMap W T z))⁻¹ z := by
  have hg := (RadGen.continuousOn_radialMap hW).continuousAt ((RadGen.isOpen_radialDomain hW).mem_nhds hz)
  have hd := radialMap_mem hz
  have hF := ((radialInv_differentiableOn hW) _ hd).differentiableAt (RadGen.isOpen_D.mem_nhds hd)
  have hFn := QuantumZipper.CA.deriv_ne_zero_of_injOn RadGen.isOpen_D (radialInv_differentiableOn hW) (RadGen.injOn_radialInv hW) hd
  have he : ∀ᶠ y in 𝓝 z,radialInv W T (radialMap W T y)=y :=
    Filter.eventually_of_mem ((RadGen.isOpen_radialDomain hW).mem_nhds hz) fun y hy => (RadGen.invOn_radial hW).2 hy
  have hz' := (RadGen.invOn_radial hW).2 hz
  exact hF.hasDerivAt.of_local_left_inverse (by simpa only [hz'] using hg) hFn (by simpa only [hz'] using he)

/-- Forward derivative logarithm with the prescribed value at zero. -/
theorem radialMap_logDeriv_spec (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T:ℝ))) :
    DifferentiableOn ℂ (logDeriv (radialDomain W T) (radialMap W T) T) (radialDomain W T) ∧
    logDeriv (radialDomain W T) (radialMap W T) T 0=((T:ℝ):ℂ) ∧
    ∀ z∈radialDomain W T,Complex.exp (logDeriv (radialDomain W T) (radialMap W T) T z)=deriv (radialMap W T) z := by
  obtain ⟨hld,hl0,hle⟩ := radialInv_logDeriv_spec hW
  let l := logDeriv D (radialInv W T) (-(T:ℝ))
  have hmap : DifferentiableOn ℂ (radialMap W T) (radialDomain W T) := fun z hz =>
    (radialMap_deriv_inverse hW hz).differentiableAt.differentiableWithinAt
  unfold logDeriv logAt
  apply Classical.epsilon_spec (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g (radialDomain W T) ∧
    g 0=((T:ℝ):ℂ) ∧ ∀ z∈radialDomain W T, Complex.exp (g z)=deriv (radialMap W T) z)
  refine ⟨fun z => -l (radialMap W T z),(hld.comp hmap (fun _ hz => radialMap_mem hz)).neg,?_,?_⟩
  · change -l (radialMap W T 0)=((T:ℝ):ℂ)
    rw [RadGen.radialMap_zero hW,show l 0=Complex.ofReal (-(T:ℝ)) from hl0,Complex.ofReal_neg,neg_neg]
  · intro z hz
    change Complex.exp (-l (radialMap W T z))=deriv (radialMap W T) z
    rw [Complex.exp_neg,show Complex.exp (l (radialMap W T z))=deriv (radialInv W T) (radialMap W T z) from hle _ (radialMap_mem hz),
      (radialMap_deriv_inverse hW hz).deriv]

/-- Forward quotient logarithm on the surviving domain, normalized on
the same sheet as the original radial clock. -/
theorem radialMap_logRatio_spec (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T:ℝ))) :
    DifferentiableOn ℂ (logRatio (radialDomain W T) (radialMap W T) T) (radialDomain W T) ∧
    logRatio (radialDomain W T) (radialMap W T) T 0=((T:ℝ):ℂ) ∧
    ∀ z∈radialDomain W T,Complex.exp (logRatio (radialDomain W T) (radialMap W T) T z)=
      (if z=0 then deriv (radialMap W T) 0 else radialMap W T z/z) := by
  obtain ⟨hld,hl0,hle⟩ := logRatio_radialInv hW
  let l := logRatio D (radialInv W T) (-(T:ℝ))
  have hmap : DifferentiableOn ℂ (radialMap W T) (radialDomain W T) := fun z hz =>
    (radialMap_deriv_inverse hW hz).differentiableAt.differentiableWithinAt
  have h0 : -l (radialMap W T 0)=((T:ℝ):ℂ) := by
    rw [RadGen.radialMap_zero hW,show l 0=Complex.ofReal (-(T:ℝ)) from hl0,Complex.ofReal_neg,neg_neg]
  unfold logRatio logAt
  apply Classical.epsilon_spec (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g (radialDomain W T) ∧
    g 0=((T:ℝ):ℂ) ∧ ∀ z∈radialDomain W T, Complex.exp (g z)=
      (if z=0 then deriv (radialMap W T) 0 else radialMap W T z/z))
  refine ⟨fun z => -l (radialMap W T z),(hld.comp hmap (fun _ hz => radialMap_mem hz)).neg,h0,?_⟩
  intro z hz
  by_cases he : z=0
  · subst z
    change Complex.exp (-l (radialMap W T 0))=(if (0:ℂ)=0 then deriv (radialMap W T) 0 else _)
    rw [if_pos rfl,h0,RadGen.deriv_radialMap_zero hW,Complex.ofReal_exp]
  · have hn : radialMap W T z≠0 := by
      intro hh
      apply he
      rw [← (RadGen.invOn_radial hW).2 hz,hh,radialInv_zero hW]
    change Complex.exp (-l (radialMap W T z))=(if z=0 then deriv (radialMap W T) 0 else radialMap W T z/z)
    rw [Complex.exp_neg,show Complex.exp (l (radialMap W T z))=_ from hle _ (radialMap_mem hz),if_neg hn,if_neg he,
      (RadGen.invOn_radial hW).2 hz,inv_div]

end IGBlueprint.Lib.N21_1Pair
