import IGBlueprint.Lib.N21_1DiskAngleDeriv
import InteractingSLE.Spec.Ito.Observable

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Ito

/-- The finite variation coordinates at a surviving point comprise the
compensated driver, the labelled force angles, its image and two logs. -/
abbrev DiskCoord (a : CircleWord) := ℝ × (a.Idx → ℝ) × ℂ × ℂ × ℂ

def diskCoordW {a : CircleWord} (q : ℝ) (p : DiskCoord a × ℝ) : ℝ := p.1.1+Real.sqrt q*p.2

def diskCoordZ {a : CircleWord} (p : DiskCoord a × ℝ) : ℂ := p.1.2.2.1

def diskObservable (a : CircleWord) (q b C : ℝ) (p : DiskCoord a × ℝ) : ℝ :=
  C+(diskAngleTerm q 2 (diskCoordW q p) (diskCoordZ p)+
    ∑ i : a.Idx,diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)+
    ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1-(chi q:ℂ)*p.1.2.2.2.2).im

/-- Smoothness of the actual analytic angle expression in the joint real
angle and complex image coordinates. -/
theorem diskAngleTerm_contDiffAt (q ρ : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖<1) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℂ => diskAngleTerm q ρ p.1 p.2) p := by
  have hv : ContDiff ℝ 3 (fun p : ℝ × ℂ => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hz : ContDiff ℝ 3 (fun p : ℝ × ℂ => p.2) := contDiff_snd
  have hc : ContDiff ℝ 3 (fun p : ℝ × ℂ => cis (-p.1)) := by
    unfold cis
    have hphase : ContDiff ℝ 3 (fun p : ℝ × ℂ => (-(p.1:ℂ))*I) := hv.neg.mul contDiff_const
    have hexpC : ContDiff ℂ 3 Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ 3 Complex.exp := hexpC.restrict_scalars ℝ
    simpa only [Complex.ofReal_neg,Function.comp_def] using hexp.comp hphase
  let h (p : ℝ × ℂ) : ℂ := 1-p.2*cis (-p.1)
  have hh : ContDiff ℝ 3 h := contDiff_const.sub (hz.mul hc)
  have hlog : ContDiffAt ℝ 3 Complex.log (h p) :=
    (Complex.contDiffAt_log (IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) hp)).restrict_scalars ℝ
  have hl : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => Complex.log (1-p.2*cis (-p.1))) p := hlog.comp p hh.contDiffAt
  unfold diskAngleTerm
  exact (contDiff_const.mul hv).contDiffAt.sub (contDiffAt_const.mul hl)

/-- The radial mean observable is smooth wherever the image is inside
the disk. Contacts of marked angles create no singularity in this function. -/
theorem diskObservable_contDiffAt (a : CircleWord) (q b C : ℝ) {p : DiskCoord a × ℝ}
    (hp : ‖diskCoordZ p‖<1) : ContDiffAt ℝ 3 (diskObservable a q b C) p := by
  have hW : ContDiff ℝ 3 (diskCoordW (a := a) q) := by unfold diskCoordW; fun_prop
  have hZ : ContDiff ℝ 3 (diskCoordZ (a := a)) := by unfold diskCoordZ; fun_prop
  have hA (ρ : ℝ) (v : DiskCoord a × ℝ → ℝ) (hv : ContDiff ℝ 3 v) :
      ContDiffAt ℝ 3 (fun p => diskAngleTerm q ρ (v p) (diskCoordZ p)) p := by
    exact (diskAngleTerm_contDiffAt q ρ (p := (v p,diskCoordZ p)) hp).comp p (hv.prodMk hZ).contDiffAt
  have hsum : ContDiffAt ℝ 3 (fun p : DiskCoord a × ℝ => ∑ i : a.Idx,
      diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)) p := by
    apply ContDiffAt.sum
    intro i _
    exact hA (a.ρ i) _ ((contDiff_pi.1 (contDiff_fst.snd.fst : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => p.1.2.1))) i)
  have hR : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1) := by fun_prop
  have hD : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => (chi q:ℂ)*p.1.2.2.2.2) := by fun_prop
  exact contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp p
    ((((hA 2 (diskCoordW q) hW).add hsum).add hR.contDiffAt).sub hD.contDiffAt))

end IGBlueprint.Lib.N21_1Pair
