import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N62_8FinBkGerm
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Lib.PrintedP8eHull
import QuantumZipper.Proofs.Thm11.ExtMeasCont

/-!
# A side chart of a line, seen through the unzipping

A chart on the side of the line, unzipped at a later time, extends analytically across its diameter,
and its turning differs from the one of the unzipped chart by the turning of the zipper.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin
  IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N62_8Fin InteractingSLE QuantumZipper

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- The extended zipper has collars. -/
theorem zip_flap (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Flap (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) (zipMap a t)
      (fwdMap a.toDrive.realDriver t) := by
  have hW := drv_cont h
  have hW0 := drv_zero h
  have ht' : (0 : ℝ) ≤ t := t.coe_nonneg
  have hP := zip_plate h ht0 ht
  have he : ∀ z ∈ QuantumZipper.H, zipMap a t z = fwdMapInv a.toDrive.realDriver t z :=
    fun z hz => zip_eq h ht hz
  refine ⟨hP.cont, hP.hol, fun z hz => ?_, FwdHolo.differentiableOn_fwdMap hW ht', fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun C => ?_⟩
  · rw [he z hz]; exact RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht' hz
  · exact Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW hz.1 ht' hz.2 ⟨ht', le_rfl⟩
  · rw [he z hz]; exact RS.fwdMap_fwdMapInv hW hW0 ht' hz
  · have h1 : 0 < (fwdMap a.toDrive.realDriver t z).im :=
      Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW hz.1 ht' hz.2 ⟨ht', le_rfl⟩
    rw [he _ h1]; exact RS.fwdMapInv_fwdMap hW hW0 ht' hz
  · have h1 := hP.far.eventually_gt_atTop C
    rw [eventually_inf_principal] at h1
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm.eventually_iff).1 h1
    refine ⟨M, fun z hz hzC => le_of_not_gt fun hlt => ?_⟩
    have hz' : z ∈ Hbar := (le_of_lt (show 0 < z.im from hz) : (0 : ℝ) ≤ z.im)
    exact absurd hzC (not_le.2 (hM (show M ≤ ‖z‖ from hlt.le) hz'))

/-- **A side chart unzipped at a later time.** -/
theorem chart_collar (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {Φ : ℂ → ℂ}
    {α : ℂ → ℝ} {r : ℝ} (hc : ContinuousOn Φ (base r)) (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hi : InjOn Φ (base r))
    (hm : MapsTo Φ (halfDisk r) (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    (hreal : ∀ x ∈ Ioo (-r) r, Φ x ∉ QuantumZipper.H \ fwdHull a.toDrive.realDriver t)
    (hαc : ContinuousOn α (halfDisk r)) (hα : ∀ z ∈ halfDisk r, ArgOf (α z) (deriv Φ z))
    {p : ℝ} (hp : p ∈ Ioo (-r) r) :
    ∃ δ > 0, ∃ G : ℂ → ℂ, ∃ c : ℝ, (∃ n : ℤ, c = 2 * π * n) ∧ ball (p : ℂ) δ ⊆ ball 0 r ∧
      RH G p δ ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 < z.im → 0 < (G z).im ∧
        fwdMap a.toDrive.realDriver t (Φ z) = G z ∧
        fwdMapInv a.toDrive.realDriver t (G z) = Φ z ∧
        α z + (logDerivFwd a.toDrive.realDriver t (Φ z)).im = (deriv G z).arg + c) ∧
      (∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0) ∧
      ∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re := by
  have hW := drv_cont h
  have ht' : (0 : ℝ) ≤ t := t.coe_nonneg
  have hr' : 0 < r - |p| := sub_pos.2 (abs_lt.2 hp)
  have hsub : ball (p : ℂ) (r - |p|) ⊆ ball 0 r := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hbase : ball (p : ℂ) (r - |p|) ∩ Hc ⊆ base r := fun z hz =>
    ⟨hz.2, mem_ball_zero_iff.1 (hsub hz.1)⟩
  have hhalf : ball (p : ℂ) (r - |p|) ∩ QuantumZipper.H ⊆ halfDisk r := fun z hz =>
    ⟨hz.2, hsub hz.1⟩
  have hhb : halfDisk r ⊆ base r := fun z hz =>
    ⟨le_of_lt (show 0 < z.im from hz.1), mem_ball_zero_iff.1 hz.2⟩
  obtain ⟨G, δ, hδ, hδr, hRH, hup, hlow, hinv, hre⟩ := (zip_flap h ht0 ht).collar hr'
    (ψ := Φ) (hc.mono hbase) (hd.mono hhalf) (hm.mono_left hhalf)
    ((hi.mono hhb).mono hhalf) (fun y hy => by
      refine hreal y (abs_lt.1 ?_)
      have := mem_ball_zero_iff.1 (hsub hy)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this)
  have hsubδ : ball (p : ℂ) δ ⊆ ball 0 r := (ball_subset_ball hδr).trans hsub
  set S : Set ℂ := ball (p : ℂ) δ ∩ {z | 0 < z.im} with hS
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hSc : IsPreconnected S :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hSh : S ⊆ halfDisk r := fun z hz => ⟨hz.2, hsubδ hz.1⟩
  have hGe : ∀ z ∈ S, G z = fwdMap a.toDrive.realDriver t (Φ z) := fun z hz => hup z hz.1 hz.2
  have hGim : ∀ z ∈ S, 0 < (G z).im := fun z hz => by
    rw [hGe z hz]
    have h1 := hm (hSh hz)
    exact Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW h1.1 ht' h1.2 ⟨ht', le_rfl⟩
  have hder : ∀ z ∈ S, deriv G z =
      Complex.exp (logDerivFwd a.toDrive.realDriver t (Φ z)) * deriv Φ z := by
    intro z hz
    have h1 : HasDerivAt Φ (deriv Φ z) z := ((hd z (hSh hz)).differentiableAt
      ((N26_2.isOpen_halfDisk r).mem_nhds (hSh hz))).hasDerivAt
    have h2 := FwdHolo.hasDerivAt_fwdMap hW ht' (hm (hSh hz))
    exact ((h2.comp z h1).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hSo.mem_nhds hz) fun u hu => hGe u hu)).deriv
  set A : ℂ → ℝ := fun z => α z + (logDerivFwd a.toDrive.realDriver t (Φ z)).im with hA
  set B : ℂ → ℝ := fun z => (deriv G z).arg with hB
  have hAc : ContinuousOn A S := by
    refine (hαc.mono hSh).add fun z hz => ?_
    have h1 := N6_3Arg.continuousAt_logDerivFwd hW ht' (hm (hSh hz))
    have h2 : ContinuousAt Φ z := ((hd z (hSh hz)).differentiableAt
      ((N26_2.isOpen_halfDisk r).mem_nhds (hSh hz))).continuousAt
    exact (Complex.continuous_im.continuousAt.comp (h1.comp h2)).continuousWithinAt
  have hGd : ContinuousOn (deriv G) (ball (p : ℂ) δ) := (hRH.diff.deriv isOpen_ball).continuousOn
  have hBc : ContinuousOn B S := fun z hz =>
    ((Complex.continuousAt_arg (Or.inl (hre z hz.1))).comp
      (hGd.continuousAt (isOpen_ball.mem_nhds hz.1))).continuousWithinAt
  have hne : ∀ z ∈ S, deriv G z ≠ 0 := fun z hz h0 => by
    have := hre z hz.1
    rw [h0] at this; exact lt_irrefl _ this
  have hBa : ∀ z ∈ S, ArgOf (B z) (deriv G z) := fun z hz =>
    ⟨hne z hz, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hAa : ∀ z ∈ S, ArgOf (A z) (deriv G z) := fun z hz => by
    refine ⟨hne z hz, ?_⟩
    have h1 := (hα z (hSh hz)).2
    set l := logDerivFwd a.toDrive.realDriver t (Φ z) with hl
    have h2 : ‖deriv G z‖ = Real.exp l.re * ‖deriv Φ z‖ := by
      rw [hder z hz, norm_mul, Complex.norm_exp]
    have h3 : Complex.exp l = (Real.exp l.re : ℂ) * cis l.im := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have h4 : cis (A z) = cis (α z) * cis l.im := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      show ((α z + l.im : ℝ) : ℂ) * Complex.I = _
      push_cast; ring
    rw [h2, h4, hder z hz, ← hl, h3]
    conv_lhs => rw [h1]
    push_cast; ring
  have hz₀ : (p : ℂ) + (δ / 2 : ℝ) * Complex.I ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · show 0 < ((p : ℂ) + (δ / 2 : ℝ) * Complex.I).im
      simp [hδ]
  set z₀ : ℂ := (p : ℂ) + (δ / 2 : ℝ) * Complex.I with hz₀d
  have hconst : ∀ z ∈ S, A z - B z = A z₀ - B z₀ := fun z hz =>
    N27_4Fin.lift_diff hSc hAc hBc hAa hBa hz hz₀
  refine ⟨δ, hδ, G, A z₀ - B z₀, ?_, hsubδ, hRH, fun z hz hzim => ?_, hlow, hre⟩
  · have h1 : cis (A z₀) = cis (B z₀) := by
      have h2 := (hAa z₀ hz₀).2
      have h3 := (hBa z₀ hz₀).2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z₀ hz₀)))
        (h2.symm.trans h3)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h4 := congrArg Complex.im hn
    simp at h4
    rw [h4]; ring
  · have hz' : z ∈ S := ⟨hz, hzim⟩
    refine ⟨hGim z hz', (hGe z hz').symm, ?_, ?_⟩
    · exact (zip_eq h ht (hGim z hz')).symm.trans (hinv z hz hzim.le)
    · have := hconst z hz'
      show A z = B z + (A z₀ - B z₀)
      linarith

end IGBlueprint.PrintedIV.Segment
