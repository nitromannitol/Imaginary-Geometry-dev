import IGBlueprint.Lib.N79_1FsdDet
import IGBlueprint.Lib.N79_1FsdSml
import IGBlueprint.Lib.N79_1FsvTxt

/-!
# Node 79.1, `DiskStep`: the centre of the disc

`centre`: a conditional mean on `A \ {0}`, known only for tests which vanish near 0, extends to a conditional mean on `A`, without a pole at 0.
A point has no capacity, so the shift law passes to all tests (`shift_all`). The mean grows at most like a logarithm (`GrowStep`), so it is integrable at 0 and the characters
pass to all tests (`char_all`). The shift law and the characters together kill the Laplacians (`dir_zero`); Weyl's lemma ends the proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin

/-- A conditional mean `M₀` off the centre: only the tests which vanish near 0 are seen. -/
structure Off {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → DiskField) (m : Ω → ℂ → ℝ) (A : Ω → Set ℂ) (M₀ : Ω → ℂ → ℝ) (B : ℝ) : Prop where
  le : G ≤ mΩ
  meas : Measurable φ
  free : GFF P (fun x => φ x - regular dWin (m x)) fun _ => 0
  mean : ∀ᵐ x ∂P, Harmonic D (m x) ∧ ∀ z ∈ D, |m x z| ≤ B
  dom : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ D ∧ (0 : ℂ) ∈ A x ∧ Harmonic (A x \ {0}) (M₀ x)
  known : ∀ K : Set ℂ, IsCompact K → Known P G {x | K ⊆ A x}
  char : ∀ ψ : DiskTest, (0 : ℂ) ∉ tsupport ψ → ∀ᵐ x ∂P, tsupport ψ ⊆ A x →
    condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M₀ x) ψ) (greenCov (A x \ {0}) ψ ψ)
  shift : ∀ χ ψ : DiskTest, (0 : ℂ) ∉ tsupport χ → (0 : ℂ) ∉ tsupport ψ → ∀ E : Set Ω, MeasurableSet[G] E → (∀ᵐ x ∂P, x ∈ E → tsupport ψ ⊆ A x) →
    ∫ x in E, cis (φ x (χ + dirTest ψ)) ∂P = lc χ ψ * ∫ x in E, cis (φ x χ) ∂P
  rep : ∀ᵐ x ∂P, ∃ N : Fld punctured, ∀ ψ : Test punctured, tsupport ψ ⊆ A x → N ψ = ∫ z, M₀ x z * ψ z

/-- The factor of the shift law converges along tests with a hole. -/
theorem lc_lim {χ ψ : DiskTest} {u w : ℕ → DiskTest} (hu : Hole χ u) (hw : Hole ψ w) : Tendsto (fun n => lc (u n) (w n)) atTop (𝓝 (lc χ ψ)) := by
  have h1 : Tendsto (fun n => ∫ z, w n z * dirTest (w n) z) atTop (𝓝 (∫ z, ψ z * dirTest ψ z)) := by
    have e : ∀ f : DiskTest, ∫ z, f z * dirTest f z = greenCov D (dirTest f) (dirTest f) := fun f => by
      rw [← points_diskWin]; exact (N24_2Fin.cov_dir le_rfl f.tsupport_subset _).symm
    simp only [e]
    refine cov_lim RadGen.isOpen_D subset_rfl (hw.energy.congr fun n => ?_)
    rw [show dirTest ψ - dirTest (w n) = dirTest (ψ - w n) by
      rw [← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, map_sub]]
    exact (N24_2Fin.cov_dir le_rfl (ψ - w n).tsupport_subset _).symm
  have h2 : Tendsto (fun n => ∫ z, w n z * u n z) atTop (𝓝 (∫ z, ψ z * χ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |ψ z| * |χ z|) (fun n => ((w n).continuous.mul (u n).continuous).aestronglyMeasurable)
      ((ψ.continuous.abs.mul χ.continuous.abs).integrable_of_hasCompactSupport (HasCompactSupport.intro ψ.hasCompactSupport fun z hz => ?_))
      (fun n => ae_of_all _ fun z => ?_) (ae_ne.mono fun z hz => (hw.lim z hz).mul (hu.lim z hz))
    · show |ψ z| * |χ z| = 0
      rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, zero_mul]
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw.dom n z) (hu.dom n z) (abs_nonneg _) (abs_nonneg _)
  unfold lc
  exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((h1.neg.div_const 2).sub h2))

/-- A number whose small multiples have trivial characters is 0. -/
theorem zero_of_cis {c : ℝ} (h : ∀ n : ℕ, cis (((n : ℝ) + 1)⁻¹ * c) = 1) : c = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : |((n : ℝ) + 1)⁻¹ * c| < 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn0), inv_mul_lt_iff₀ hn0]; linarith
  have h2 : Real.sin (((n : ℝ) + 1)⁻¹ * c) = 0 := by
    have := congrArg Complex.im (h n)
    unfold cis at this
    rwa [Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
  have h3 := abs_lt.1 h1
  have h4 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).1 h2
  exact (mul_eq_zero.1 h4).resolve_left (inv_pos.2 hn0).ne'

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → DiskField} {m : Ω → ℂ → ℝ} {A : Ω → Set ℂ} {M₀ : Ω → ℂ → ℝ} {B : ℝ}

theorem Off.cont (h : Off G P φ m A M₀ B) : ∀ᵐ x ∂P, ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B :=
  h.mean.mono fun _ hx => ⟨InnerProductSpace.HarmonicOnNhd.continuousOn hx.1, hx.2⟩

/-- **The shift law for all tests.** -/
theorem Off.shift_all (h : Off G P φ m A M₀ B) : ShiftLaw P G φ A := by
  intro χ ψ E hE hψ
  have hP := h.free.1
  obtain ⟨u, hu⟩ := exists_hole χ
  obtain ⟨w, hw⟩ := exists_hole ψ
  have s1 := small_hole h.meas h.free h.cont hu
  have s2 := small_dir h.meas h.free (h.mean.mono fun _ hx => hx.1) hw
  have s3 : Small P φ fun n => (χ + dirTest ψ) - (u n + dirTest (w n)) := by
    have := s1.add s2
    have e : (fun n => (χ - u n) + (dirTest ψ - dirTest (w n))) = fun n => (χ + dirTest ψ) - (u n + dirTest (w n)) := funext fun n => by abel
    rwa [e] at this
  refine tendsto_nhds_unique (s3.set h.meas E) (((lc_lim hu hw).mul (s1.set h.meas E)).congr fun n => ?_)
  exact (h.shift (u n) (w n) (hu.off n) (hw.off n) E hE (hψ.mono fun x hx hxE => (hw.supp n).trans (hx hxE))).symm

/-- The mean is integrable at the centre. -/
theorem Off.loc (h : Off G P φ m A M₀ B) : ∀ᵐ x ∂P, LocallyIntegrableOn (M₀ x) (A x) := by
  have h1 := N79_1Fgr.growStep G P φ m M₀ (fun x => A x \ {0}) B h.le h.free h.cont
    (h.dom.mono fun x hx => ⟨hx.1.sdiff isClosed_singleton, sdiff_subset.trans hx.2.1, hx.2.2.2⟩) fun ψ => by
      by_cases h0 : (0 : ℂ) ∈ tsupport ψ
      · exact ae_of_all _ fun x hx => absurd rfl (hx h0).2
      · exact (h.char ψ h0).mono fun x hx hs => hx (hs.trans sdiff_subset)
  filter_upwards [h1, h.dom] with x a b
  exact loc_int b.1 b.2.2.1 b.2.1 (InnerProductSpace.HarmonicOnNhd.continuousOn b.2.2.2) a

/-- **The characters for all tests.** -/
theorem Off.char_all (h : Off G P φ m A M₀ B) (ψ : DiskTest) :
    ∀ᵐ x ∂P, tsupport ψ ⊆ A x → condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M₀ x) ψ) (greenCov (A x) ψ ψ) := by
  have hP := h.free.1
  obtain ⟨u, hu⟩ := exists_hole ψ
  obtain ⟨s, hs, hc⟩ := (small_hole h.meas h.free h.cont hu).cond (G := G) h.meas
  filter_upwards [hc, h.loc, h.dom, ae_all_iff.2 fun n => h.char (u n) (hu.off n)] with x a1 a2 a3 a4 hx
  refine tendsto_nhds_unique a1 ?_
  have b1 : Tendsto (fun n => against (M₀ x) (u n)) atTop (𝓝 (against (M₀ x) ψ)) := lim_of_dom hu.dom hu.lim (int_test a2 ψ hx)
  have b2 := cov_lim a3.1 a3.2.1 hu.cov
  have b3 : Tendsto (fun n => charGaussian (against (M₀ x) (u n)) (greenCov (A x) (u n) (u n))) atTop (𝓝 (charGaussian (against (M₀ x) ψ) (greenCov (A x) ψ ψ))) := by
    unfold charGaussian
    exact (Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp b1).const_mul _).sub (((Complex.continuous_ofReal.tendsto _).comp b2).div_const 2))
  refine (b3.comp hs.tendsto_atTop).congr fun n => ?_
  show charGaussian _ _ = _
  rw [a4 (s n) ((hu.supp _).trans hx), cov_punct a3.1 (hu.off _)]

/-- **The mean kills the Laplacians.** -/
theorem Off.dir_zero (h : Off G P φ m A M₀ B) (χ : DiskTest) : ∀ᵐ x ∂P, tsupport χ ⊆ A x → ∫ z, M₀ x z * dirTest χ z = 0 := by
  have hP := h.free.1
  obtain ⟨E, hE, hEA⟩ := h.known _ χ.hasCompactSupport.isCompact
  have key : ∀ n : ℕ, ∀ᵐ x ∂P, tsupport χ ⊆ A x → cis (((n : ℝ) + 1)⁻¹ * ∫ z, M₀ x z * dirTest χ z) = 1 := fun n => by
    set c : ℝ := ((n : ℝ) + 1)⁻¹
    have hcs : tsupport (c • χ : DiskTest) ⊆ tsupport χ := closure_mono fun z hz h0 => hz (by show c * χ z = 0; rw [h0, mul_zero])
    set f : Ω → ℂ := fun x => cis (φ x (dirTest (c • χ))) with hf
    have hfi : Integrable f P := int_cis h.meas _
    have hz : ∀ F : Set Ω, ∫ x in F, cis (φ x (0 : DiskTest)) ∂P = ∫ _ in F, (1 : ℂ) ∂P := fun F => integral_congr_ae (ae_of_all _ fun x => by
      show cis (φ x (0 : DiskTest)) = 1
      rw [map_zero]; unfold cis; simp)
    have h1 : E.indicator (fun _ => lc 0 (c • χ)) =ᵐ[P] condExp G P (E.indicator f) := by
      refine ae_eq_condExp_of_forall_setIntegral_eq h.le (hfi.indicator (h.le _ hE)) (fun F _ _ => ((integrable_const _).indicator (h.le _ hE)).integrableOn) (fun F hF _ => ?_)
        ((@stronglyMeasurable_const _ _ G _ _).indicator hE).aestronglyMeasurable
      rw [setIntegral_indicator (h.le _ hE), setIntegral_indicator (h.le _ hE)]
      have h2 := h.shift_all 0 (c • χ) (F ∩ E) (@MeasurableSet.inter _ G _ _ hF hE) (hEA.mono fun x hx hxE => hcs.trans (hx.2 hxE.2))
      rw [zero_add, hz] at h2
      rw [h2, integral_const, integral_const]
      simp [mul_comm]
    filter_upwards [h1, condExp_indicator (m := G) hfi hE, h.char_all (dirTest (c • χ)), hEA, h.dom] with x a1 a2 a3 a4 a5 hx
    have hxE : x ∈ E := a4.1 hx
    have hdx : tsupport (dirTest (c • χ)) ⊆ A x := ((disk_dirTest_spec _).2.trans hcs).trans hx
    rw [a2, indicator_of_mem hxE, indicator_of_mem hxE, a3 hdx] at a1
    let V : Window := ⟨A x, a5.1⟩
    have hV : V ≤ dWin := fun z hz => by
      show z ∈ points dWin
      rw [points_diskWin]; exact a5.2.1 hz
    have b1 : greenCov (A x) (dirTest (c • χ)) (dirTest (c • χ)) = ∫ z, (c • χ : DiskTest) z * dirTest (c • χ) z :=
      N24_2Fin.cov_dir (A := V) hV (hcs.trans hx) _
    have b2 : against (M₀ x) (dirTest (c • χ)) = c * ∫ z, M₀ x z * dirTest χ z := by
      rw [dirTest_smul]
      show ∫ z, M₀ x z * (c * dirTest χ z) = _
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by show M₀ x z * (c * dirTest χ z) = c * (M₀ x z * dirTest χ z); ring)
    have b3 : lc 0 (c • χ) = charGaussian 0 (∫ z, (c • χ : DiskTest) z * dirTest (c • χ) z) := by
      have e0 : ∫ z, (c • χ : DiskTest) z * (0 : DiskTest) z = 0 := by
        rw [← integral_zero ℂ ℝ]; exact integral_congr_ae (ae_of_all _ fun z => mul_zero _)
      unfold lc charGaussian
      rw [e0]; push_cast; congr 1; ring
    rw [b1, b2, b3, N27_3K1.charG_eq (c * _)] at a1
    have hne : charGaussian 0 (∫ z, (c • χ : DiskTest) z * dirTest (c • χ) z) ≠ 0 := Complex.exp_ne_zero _
    exact (mul_left_cancel₀ hne ((mul_one _).trans a1)).symm
  filter_upwards [ae_all_iff.2 key] with x hx hs
  exact zero_of_cis fun n => hx n hs

/-- **The conditional mean at the centre.** -/
theorem centre (h : Off G P φ m A M₀ B) : ∃ M : Ω → ℂ → ℝ, N79_1Fsv.Wide G P φ A M ∧ ∀ᵐ x ∂P, ∀ z ∈ A x, z ≠ 0 → M x z = M₀ x z := by
  have key : ∀ᵐ x ∂P, ∃ M' : ℂ → ℝ, ∃ T : DiskField, Harmonic (A x) M' ∧ Represents T (A x) M' ∧ ∀ z ∈ A x, z ≠ 0 → M' z = M₀ x z := by
    have hd : ∀ᵐ x ∂P, ∀ i : DiskBasisIndex, ∀ j, tsupport (diskLocalTest i j) ⊆ A x → ∫ z, M₀ x z * dirTest (diskLocalTest i j) z = 0 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => h.dir_zero _
    filter_upwards [hd, h.loc, h.dom, h.rep] with x a1 a2 a3 a4
    obtain ⟨T, hT⟩ := exists_rep a3.1 a3.2.2.1 a2 a4
    obtain ⟨M', b1, b2, b3⟩ := weak_harm a3.1 a3.2.1 a3.2.2.2 hT fun i hi j => by
      have hs := (diskLocalTest_support i j).trans hi
      rw [hT _ ((disk_dirTest_spec _).2.trans hs)]
      exact a1 i j hs
    exact ⟨M', T, b1, b2, b3⟩
  classical
  let M : Ω → ℂ → ℝ := fun x => if hx : ∃ M' : ℂ → ℝ, ∃ T : DiskField, Harmonic (A x) M' ∧ Represents T (A x) M' ∧ ∀ z ∈ A x, z ≠ 0 → M' z = M₀ x z then hx.choose else 0
  have hM : ∀ᵐ x ∂P, ∃ T : DiskField, Harmonic (A x) (M x) ∧ Represents T (A x) (M x) ∧ ∀ z ∈ A x, z ≠ 0 → M x z = M₀ x z := key.mono fun x hx => by
    have e : M x = hx.choose := dite_eq_left hx
    rw [e]; exact hx.choose_spec
  refine ⟨M, ⟨hM.mono fun x hx => hx.choose_spec.1, fun ψ => ?_, h.shift_all, hM.mono fun x hx => ⟨_, hx.choose_spec.2.1⟩⟩, hM.mono fun x hx => hx.choose_spec.2.2⟩
  filter_upwards [hM, h.char_all ψ] with x a1 a2 hx
  obtain ⟨T, -, -, a3⟩ := a1
  rw [a2 hx]
  congr 1
  refine integral_congr_ae (ae_ne.mono fun z hz => ?_)
  show M₀ x z * ψ z = M x z * ψ z
  by_cases hs : z ∈ tsupport ψ
  · rw [a3 z (hx hs) hz]
  · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, mul_zero]

end IGBlueprint.Lib.N79_1Fsd
