import IGBlueprint.Lib.N24_3FinGround
import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N21_2FinField

/-! # Node 24.3: the field in the image chart

The map `M ↦ M ∘ g - σ a` on fields: measurability (`fldI_meas`), its inverse (`fldI_inv`), the
law of the image of a free field (`fldI_gff`), restriction to subwindows and reduction modulo the
period (`inChart_restrict`), and admissibility of the image window (`adm_img`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a)
include c

theorem push_ex (φ : Test V) : ∃ ψ : Test U, IsPush g V φ ψ ∧ tsupport (ψ : ℂ → ℝ) ⊆ g '' tsupport (φ : ℂ → ℝ) :=
  exists_push c.gd c.gbij.injOn c.gbij.mapsTo φ

theorem fldI_ap {σ : ℝ} (M : Fld U) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    fldI V g a σ M φ = M ψ + ∫ z, -σ*a z*φ z :=
  hp.apply c.gd c.gbij.injOn c.gbij.mapsTo (continuousOn_const.mul c.acont) M

theorem fldI_meas (σ : ℝ) : Measurable (fldI V g a σ : Fld U → Fld V) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have e : (fun M : Fld U => fldI V g a σ M φ) = fun M => M ψ + ∫ z, -σ*a z*φ z := funext fun M => fldI_ap c M hp
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _

/-- **The inverse chart undoes the image field.** -/
theorem fldI_inv (σ : ℝ) (M : Fld U) : fldI U f (fun z => -a (f z)) σ (fldI V g a σ M) = M := by
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c.symm φ
  have hq : IsPush g V ψ φ := hp.inv c.fd c.bij.injOn
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h))
    (fun y hy => ψ.tsupport_subset (subset_tsupport _ hy)) c.bij.image_eq.ge fun z hz => c.gf hz
  rw [fldI_ap c.symm _ hp,fldI_ap c M hq,hp.integral c.fd c.bij.injOn c.bij.mapsTo (fun z => -σ*a z),add_assoc,
    ← integral_add]
  · have e : ∀ z, -σ*a (f z)*φ z + -σ*-a (f z)*φ z = 0 := fun z => by ring
    simp only [e,integral_zero,add_zero]
  · exact integrable_mul_test φ fun z hz => continuousAt_const.mul ((c.acont.continuousAt (c.oV.mem_nhds
      (c.fmem (φ.tsupport_subset hz)))).comp (c.fd.continuousOn.continuousAt (c.oU.mem_nhds (φ.tsupport_subset hz))))
  · exact integrable_mul_test φ fun z hz => continuousAt_const.mul (((c.acont.continuousAt (c.oV.mem_nhds
      (c.fmem (φ.tsupport_subset hz)))).comp (c.fd.continuousOn.continuousAt (c.oU.mem_nhds (φ.tsupport_subset hz)))).neg)

open scoped Classical in
/-- The image window is admissible. -/
theorem adm_img (hU : ZBAdmissible U) : ZBAdmissible V := by
  have hAU : N22_1Fin.Anch U := N22_1Fin.anch_of_adm hU ⟨0,c.zU⟩
  refine N25_3Fin.adm_of_anch ?_
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 c.oV 0 c.zV
  let β : ContDiffBump (0 : ℂ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  have hβ : tsupport (β.normed volume) ⊆ points V := by
    rw [ContDiffBump.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hb
  let ζV : Test V := ⟨β.normed volume,β.contDiff_normed,β.hasCompactSupport_normed,hβ⟩
  let ζ : TestC := ⟨β.normed volume,β.contDiff_normed,β.hasCompactSupport_normed,by simp⟩
  obtain ⟨φ,hφ,-⟩ := push_ex c ζV
  let φ' : TestC := ⟨φ,φ.contDiff,φ.hasCompactSupport,by simp⟩
  have hf : IsConformalOnto f (points U) (points V) := ⟨c.oU,c.fd,c.bij.injOn,c.bij.image_eq,fun z hz => c.deriv_f_ne hz⟩
  have hg : IsConformalOnto g (points V) (points U) := ⟨c.oV,c.gd,c.gbij.injOn,c.gbij.image_eq,fun z hz => c.symm.deriv_f_ne hz⟩
  refine ⟨ζ,greenCov U φ' φ',N22_1Fin.gc_nonneg hAU ⟨0,c.zU⟩ φ',β.integral_normed,fun q hq => ?_⟩
  have hF := precomp_mem_zeroSpace hf hg (fun z hz => c.gf hz) hq
  have hE := dirichletEnergyOn_eq_of_eqOn_comp hf hF.1 hq.1 fun z hz => ite_eq_left hz
  have h1 := N22_1Fin.sq_int_le hAU ⟨0,c.zU⟩ φ' ⟨_,hF⟩
  have h2 : ∫ z, (if z ∈ points U then q (f z) else 0)*φ z = ∫ z, q z*ζ z := by
    rw [hφ.integral c.gd c.gbij.injOn c.gbij.mapsTo]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (if g z ∈ points U then q (f (g z)) else 0)*ζV z = q z*ζV z
    by_cases hz : z ∈ points V
    · rw [ite_eq_left (c.gmem hz),c.fg hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (ζV.tsupport_subset h),mul_zero,mul_zero]
  rw [← h2]
  refine h1.trans (le_of_eq ?_)
  show _*dirichletEnergyOn _ _ = _
  rw [show dirichletEnergyOn ((U : Window) : Set ℂ) _ = _ from hE]
  rfl

theorem green_img (φ₁ φ₂ : Test V) {ψ₁ ψ₂ : Test U} (h₁ : IsPush g V φ₁ ψ₁) (h₂ : IsPush g V φ₂ ψ₂) :
    greenCov (points U) ψ₁ ψ₂ = greenCov (points V) φ₁ φ₂ := by
  have h := green_push c.gd c.gbij isClosed_empty isClosed_empty (fun z _ => Iff.rfl) h₁ h₂
  rwa [sdiff_empty,sdiff_empty] at h

theorem meanI_harm' {σ : ℝ} {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) : Harmonic (points V) (meanI g a σ m₀) := fun z hz => by
  have h0 : Harmonic (points V) a := N4_1.harmonicOnNhd_lift c.oV c.gd ⟨c.acont,c.arg⟩
  have h1 := (N4_1.harmonicAt_comp (hm _ (c.gmem hz)) (c.gd.analyticAt (c.oV.mem_nhds hz))).add
    (N21_3.harmonicAt_const_mul (h0 z hz) (-σ))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h1
  show m₀ (g x) - σ*a x = m₀ (g x) + -σ*a x
  ring

omit c in
theorem harm_loc {W : Window} {m₀ : ℂ → ℝ} (hm : Harmonic (points W) m₀) : LocallyIntegrableOn m₀ (points W) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (HarmonicAt.analyticAt (hm z hz)).continuousAt.continuousWithinAt)
    W.isOpen.measurableSet

/-- The mean paired with a test. -/
theorem meanI_pair {σ : ℝ} {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    ∫ z, meanI g a σ m₀ z*φ z = (∫ z, m₀ z*ψ z) + ∫ z, -σ*a z*φ z := by
  rw [hp.integral c.gd c.gbij.injOn c.gbij.mapsTo,← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m₀ (g z) - σ*a z)*φ z = m₀ (g z)*φ z + -σ*a z*φ z
    ring
  · exact integrable_mul_test φ fun z hz => ContinuousAt.comp (g := m₀)
      (HarmonicAt.analyticAt (hm _ (c.gmem (φ.tsupport_subset hz)))).continuousAt
      (c.gd.continuousOn.continuousAt (c.oV.mem_nhds (φ.tsupport_subset hz)))
  · exact integrable_mul_test φ fun z hz => continuousAt_const.mul (c.acont.continuousAt (c.oV.mem_nhds (φ.tsupport_subset hz)))

/-- **The image of the free field is the free field in the image window.** -/
theorem fldI_gff (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Fld U} {m₀ : ℂ → ℝ}
    (hm : Harmonic (points U) m₀) (σ : ℝ) (hG : GFF P H m₀) : GFF P (fun ω => fldI V g a σ (H ω)) (meanI g a σ m₀) := by
  have := hG.1
  refine gff_of_char (adm_img c hU) (harm_loc (meanI_harm' c hm)) ((fldI_meas c σ).comp hG.2.1) fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have h1 := gff_char hU hG ψ
  simp only [fldI_ap c _ hp]
  have e : ∀ ω, cis (H ω ψ + ∫ z, -σ*a z*φ z) = cis (H ω ψ)*cis (∫ z, -σ*a z*φ z) := fun ω => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_mul_const,h1,meanI_pair c hm hp,green_img c φ φ hp hp]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Restriction to subwindows. -/
theorem fldI_restrict {O O' : Window} (hO : O ≤ U) (hO' : O' ≤ V) (hb : BijOn g (points O') (points O)) (σ : ℝ)
    (M : Fld U) : pullAdd O' g (fun z => -σ*a z) (restrictField O M) = restrictField O' (fldI V g a σ M) := by
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨φ₁,h1⟩ := restrict_test hO' φ
  obtain ⟨ψ,hp,-⟩ := exists_push (c.gd.mono hO') hb.injOn hb.mapsTo φ
  obtain ⟨ψ₁,hp₁,-⟩ := push_ex c φ₁
  have h2 : IsPush g O' φ₁ ψ₁ := hp₁.shrink c.gd c.gbij.injOn hO' fun z hz => by
    rw [h1]; exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  rw [h1] at h2
  have h3 : (ψ₁ : ℂ → ℝ) = ψ := h2.unique (c.gd.mono hO') hb.injOn hp
  have hc : ContinuousOn (fun z => -σ*a z) (points O') := continuousOn_const.mul (c.acont.mono hO')
  rw [hp.apply (c.gd.mono hO') hb.injOn hb.mapsTo hc,restrict_eval hO _ ψ ψ₁ h3,
    restrict_eval hO' _ φ φ₁ h1,fldI_ap c M hp₁,h1]

/-- **The local field modulo the period, read in the chart.** -/
theorem inChart_restrict {r : ℝ} (hr : 0 < r) {O O' : Window} (hO : O ≤ U) (hO' : O' ≤ V)
    (hb : BijOn g (points O') (points O)) (h0 : (0 : ℂ) ∈ points O) (h0' : (0 : ℂ) ∈ points O') (σ : ℝ) (M : Fld U) :
    (reduceField r (restrictField O M)).inChart O' g (fun z => -σ*a z) = reduceField r (restrictField O' (fldI V g a σ M)) := by
  have : Fact (points O).Nonempty := ⟨⟨0,h0⟩⟩
  have : Fact (points O').Nonempty := ⟨⟨0,h0'⟩⟩
  unfold ModField.inChart
  rw [rep_reduce hr,← fldI_restrict c hO hO' hb]
  obtain ⟨j,hj⟩ := canon_rel r (restrictField O M)
  rw [hj]
  refine (reduce_eq_iff (r := r)).2 ?_
  have e : pullAdd O' g (fun z => -σ*a z) (shift (restrictField O M) (j*r)) =
      shift (pullAdd O' g (fun z => -σ*a z) (restrictField O M)) (j*r) := by
    refine N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ,hp,-⟩ := exists_push (c.gd.mono hO') hb.injOn hb.mapsTo φ
    have hc : ContinuousOn (fun z => -σ*a z) (points O') := continuousOn_const.mul (c.acont.mono hO')
    rw [hp.apply (c.gd.mono hO') hb.injOn hb.mapsTo hc,shift_apply,shift_apply,
      hp.apply (c.gd.mono hO') hb.injOn hb.mapsTo hc,hp.mass (c.gd.mono hO') hb.injOn hb.mapsTo]
    ring
  rw [e]
  exact (fieldCongr_equivalence r).symm ⟨j,rfl⟩

end IGBlueprint.Lib.N24_3Fin
