import IGBlueprint.Lib.N28_3BoundaryRescale
import QuantumZipper.Proofs.Complex.BasicsCayley

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
open QuantumZipper.CA

namespace IGBlueprint.Lib.N28_3

/-- Restore the transverse scale in a complex coordinate. -/
def restoreHeight (p : ℝ × ℂ) : ℂ :=
  (p.2.re : ℂ)+(p.1*p.2.im : ℂ)*Complex.I

@[simp] theorem restoreHeight_re (t : ℝ) (z : ℂ) : (restoreHeight (t,z)).re = z.re := by
  simp [restoreHeight]

@[simp] theorem restoreHeight_im (t : ℝ) (z : ℂ) : (restoreHeight (t,z)).im = t*z.im := by
  simp [restoreHeight]

theorem contDiff_restoreHeight : ContDiff ℝ ∞ restoreHeight := by
  unfold restoreHeight
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1*p.2.im) := contDiff_fst.mul him
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_mul] using
    ((Complex.ofRealCLM.contDiff.comp hre).add ((Complex.ofRealCLM.contDiff.comp ht).mul (contDiff_const (c := Complex.I))))

/-- A real Möbius map in coordinates where vertical distance has been
rescaled. Its expression extends smoothly through scale zero away from
the real pole, because the transformed imaginary part contains the
original height as an exact factor. -/
def rescaledMobius (a b c d : ℝ) (p : ℝ × ℂ) : ℂ :=
  ((realMobius a b c d (restoreHeight p)).re : ℂ) +
    (((a*d-b*c)*p.2.im / Complex.normSq ((c : ℂ)*restoreHeight p+d) : ℝ) : ℂ)*Complex.I

@[simp] theorem rescaledMobius_re (a b c d : ℝ) (p : ℝ × ℂ) :
    (rescaledMobius a b c d p).re = (realMobius a b c d (restoreHeight p)).re := by
  simp [rescaledMobius]

@[simp] theorem rescaledMobius_im (a b c d : ℝ) (p : ℝ × ℂ) :
    (rescaledMobius a b c d p).im = (a*d-b*c)*p.2.im/Complex.normSq ((c : ℂ)*restoreHeight p+d) := by
  simp [rescaledMobius]

theorem restore_rescaledMobius (a b c d t : ℝ) (z : ℂ) :
    restoreHeight (t,rescaledMobius a b c d (t,z)) = realMobius a b c d (restoreHeight (t,z)) := by
  apply Complex.ext
  · simp only [restoreHeight_re,rescaledMobius_re]
  · rw [restoreHeight_im,rescaledMobius_im,realMobius_im,restoreHeight_im,mul_div_assoc]
    ring_nf

theorem restoreHeight_injective (t : ℝ) (ht : t ≠ 0) :
    Function.Injective (fun z => restoreHeight (t,z)) := by
  intro z w h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [restoreHeight_re] at hre
  simp only [restoreHeight_im] at him
  exact Complex.ext hre (mul_left_cancel₀ ht him)

theorem contDiffOn_rescaledMobius (a b c d : ℝ) :
    ContDiffOn ℝ ∞ (rescaledMobius a b c d) {p : ℝ × ℂ | (c : ℂ)*restoreHeight p+d ≠ 0} := by
  let E := {p : ℝ × ℂ | (c : ℂ)*restoreHeight p+d ≠ 0}
  have hn : ContDiff ℝ ∞ (fun p => (a : ℂ)*restoreHeight p+b) :=
    (contDiff_const.mul contDiff_restoreHeight).add contDiff_const
  have hd : ContDiff ℝ ∞ (fun p => (c : ℂ)*restoreHeight p+d) :=
    (contDiff_const.mul contDiff_restoreHeight).add contDiff_const
  have hM : ContDiffOn ℝ ∞ (realMobius a b c d ∘ restoreHeight) E := by
    change ContDiffOn ℝ ∞ (fun p => ((a : ℂ)*restoreHeight p+b)/((c : ℂ)*restoreHeight p+d)) E
    have hn' : ContDiffOn ℝ ∞ (fun p => (a : ℂ)*restoreHeight p+b) E := hn.contDiffOn
    have hd' : ContDiffOn ℝ ∞ (fun p => (c : ℂ)*restoreHeight p+d) E := hd.contDiffOn
    have hinv : ContDiffOn ℝ ∞ (Inv.inv : ℂ → ℂ) ({0} : Set ℂ)ᶜ := contDiffOn_inv ℝ
    simpa only [div_eq_mul_inv,Function.comp_apply] using
      hn'.mul (hinv.comp hd' (fun p hp => hp))
  have hreal : ContDiffOn ℝ ∞ (fun p => ((realMobius a b c d (restoreHeight p)).re : ℂ)) E :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffOn.comp hM (mapsTo_univ _ _)
  have hnorm : ContDiff ℝ ∞ (fun p => Complex.normSq ((c : ℂ)*restoreHeight p+d)) := by
    rw [show (fun p => Complex.normSq ((c : ℂ)*restoreHeight p+d)) =
      fun p => (((c : ℂ)*restoreHeight p+d).re)^2+(((c : ℂ)*restoreHeight p+d).im)^2 from
      funext fun z => by rw [Complex.normSq_apply]; ring]
    exact ((Complex.reCLM.contDiff.comp hd).pow 2).add ((Complex.imCLM.contDiff.comp hd).pow 2)
  have him : ContDiffOn ℝ ∞ (fun p => (a*d-b*c)*p.2.im/Complex.normSq ((c : ℂ)*restoreHeight p+d)) E :=
    (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).contDiffOn.div hnorm.contDiffOn
      (fun p hp => (Complex.normSq_pos.2 hp).ne')
  exact hreal.add (((Complex.ofRealCLM.contDiff.contDiffOn).comp him (mapsTo_univ _ _)).mul contDiffOn_const)

theorem rescaledMobius_inverse {a b c d t : ℝ} (hdet : 0 < a*d-b*c) (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) :
    rescaledMobius d (-b) (-c) a (t,rescaledMobius a b c d (t,z)) = z := by
  apply restoreHeight_injective t ht.ne'
  change restoreHeight (t,rescaledMobius d (-b) (-c) a (t,rescaledMobius a b c d (t,z))) = restoreHeight (t,z)
  rw [restore_rescaledMobius,restore_rescaledMobius,realMobius_inv_apply hdet]
  change 0 < (restoreHeight (t,z)).im
  rw [restoreHeight_im]
  exact mul_pos ht hz

theorem rescaledMobius_denom_after_inverse {a b c d t : ℝ} {z : ℂ} (hdet : 0 < a*d-b*c)
    (hden : (-c : ℝ) * z.re+a ≠ 0) :
    (c : ℂ)*restoreHeight (t,rescaledMobius d (-b) (-c) a (t,z))+d ≠ 0 := by
  rw [restore_rescaledMobius]
  let w := restoreHeight (t,z)
  have h : ((-c : ℝ) : ℂ)*w+a ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hre
    exact hden (by simpa [w] using hre)
  have he : (c : ℂ)*realMobius d (-b) (-c) a w+d =
      ((a : ℂ)*d-b*c)/(((-c : ℝ) : ℂ)*w+a) := by
    unfold realMobius
    rw [eq_div_iff h,add_mul,mul_assoc,div_mul_cancel₀ _ h]
    push_cast
    ring
  rw [he]
  exact div_ne_zero (by exact_mod_cast hdet.ne') h

end IGBlueprint.Lib.N28_3
