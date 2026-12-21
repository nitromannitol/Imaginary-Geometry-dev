import IGBlueprint.Lib.N4_1Flat
import IGBlueprint.Lib.N4_1BVReflect
import InteractingSLE.Spec.Sec7.R5LiftOrder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.OpenMapping

/-! The transition between the two active post-Loewner coordinates
is flat once its imaginary component tends to zero at the buffered banks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
open QuantumZipper (H Hbar)
open InteractingSLE.Analysis.SchwarzHarmonic
namespace IGBlueprint.Lib.N4_1

theorem real_extension_of_im_limit {f : ℂ → ℂ} {x r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ f (ball (x:ℂ) r∩H))
    (hlim : ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → Tendsto (fun z => (f z).im) (𝓝[H] (t:ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x:ℂ) r) ∧ EqOn G f (ball (x:ℂ) r∩H) ∧
      ∀ z∈ball (x:ℂ) r, z.im=0 → (G z).im=0 := by
  let B := ball (x:ℂ) r
  let D := B∩H
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  let u := fun z => (f z).im
  have hu : InnerProductSpace.HarmonicOnNhd u D := fun z hz => (hd.analyticAt (hDo.mem_nhds hz)).harmonicAt_im
  have hconj (z : ℂ) (hz : z∈B) : conj z∈B := by rw [mem_ball,←conj_ofReal x,dist_conj_conj]; exact hz
  have huL (t : ℝ) (ht : (t:ℂ)∈B) : Tendsto u (𝓝[D] (t:ℂ)) (𝓝 0) :=
    (hlim t ht).mono_left (nhdsWithin_mono _ inter_subset_right)
  have ho := harmonicOnNhd_oddExtension isOpen_ball hconj hu huL
  obtain ⟨A,hA,hRe⟩ := ho.exists_analyticOnNhd_ball_re_eq
  let q := fun z => f z-I*A z
  have hqd : DifferentiableOn ℂ q D := hd.sub ((hA.differentiableOn.mono inter_subset_left).const_mul I)
  have hqr (z : ℂ) (hz : z∈D) : (q z).im=0 := by
    have he := (hRe hz.1).trans (oddExtension_of_pos hz.2)
    change (A z).re=(f z).im at he
    simp [q,Complex.mul_im,he]
  let z₀ : ℂ := (x:ℂ)+((r/2:ℝ):ℂ)*I
  have hz₀ : z₀∈D := by
    refine ⟨?_,?_⟩
    · change dist ((x:ℂ)+((r/2:ℝ):ℂ)*I) (x:ℂ)<r
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r/2)]
      linarith
    · change 0<z₀.im; simp [z₀,show 0<r/2 by linarith]
  obtain hconst|hopen := (hqd.analyticOnNhd hDo).is_constant_or_isOpen hDc.isPreconnected
  · obtain ⟨c,hc⟩ := hconst
    have hcim : c.im=0 := hc z₀ hz₀ ▸ hqr z₀ hz₀
    let G := fun z => I*A z+c
    refine ⟨G,(hA.differentiableOn.const_mul I).add_const _,?_,?_⟩
    · intro z hz
      have he := hc z hz
      change f z-I*A z=c at he
      change I*A z+c=f z
      rw [←he]; ring
    · intro z hz hzi
      have he := (hRe hz).trans (oddExtension_of_im_eq_zero hzi)
      change (A z).re=0 at he
      simp [G,Complex.mul_im,he,hcim]
  · have hqopen := hopen D subset_rfl hDo
    have hmem : q z₀∈q '' D := ⟨z₀,hz₀,rfl⟩
    obtain ⟨δ,hδ,hδq⟩ := isOpen_iff.1 hqopen (q z₀) hmem
    let y := q z₀+((δ/2:ℝ):ℂ)*I
    have hy : y∈ball (q z₀) δ := by
      change dist (q z₀+((δ/2:ℝ):ℂ)*I) (q z₀)<δ
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<δ/2)]
      linarith
    obtain ⟨v,hv,hvy⟩ := hδq hy
    have hvim : y.im=0 := hvy ▸ hqr v hv
    have hpos : 0<y.im := by simp [y,Complex.mul_im,hqr z₀ hz₀,show 0<δ/2 by linarith]
    exact (hpos.ne' hvim).elim

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.real_extension_of_im_limit
