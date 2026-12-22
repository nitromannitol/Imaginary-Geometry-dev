import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N37_3Far
import InteractingSLE.Spec.ZhanGT4.MTildeFrozen
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.RS.GenerationBasic
import InteractingSLE.Spec.Exist.StagedLaw2Real
import InteractingSLE.Spec.Sec4.Aux25Real
import QuantumZipper.Proofs.Thm18.G4CMeas4Side

/-! The inverse forward slit map in coordinates based at an alive real point:
its Schwarz continuation across a real interval, for node 27.3. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N27_3
open QuantumZipper InteractingSLE InteractingSLE.ZhanGT4

/-- The forward map and its logarithmic derivative are regular at every alive
point. -/
theorem alive_regular {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : ∃ u, IsForwardSol V z t u) :
    HasDerivAt (fwdMap V t) (Complex.exp (logDerivFwd V t z)) z ∧
      ContinuousAt (logDerivFwd V t) z := by
  obtain ⟨u, hu⟩ := hz
  obtain ⟨δ, hδ, hlow, hzz⟩ := exists_aliveDisc_self hu ht
  refine ⟨hasDerivAt_fwdMap_aliveDisc hV hu hδ hlow hzz ⟨ht, le_rfl⟩, ?_⟩
  have h := continuousOn_logDerivFwd_aliveDisc hV hu hδ hlow
  have h2 : ContinuousOn (fun w => logDerivFwd V t w) (ball z (aliveRad t δ)) :=
    h.comp (f := fun w => (t, w)) (by fun_prop) fun w hw => ⟨⟨ht, le_rfl⟩, hw⟩
  exact h2.continuousAt (isOpen_ball.mem_nhds hzz)

theorem slit_chart {V : ℝ → ℝ} (hV : Continuous V) (h0 : V 0 = 0) {t x0 : ℝ} (ht : 0 ≤ t)
    (hx0 : x0 ≠ 0) (halive : ∃ u, IsForwardSol V (x0 : ℂ) t u) :
    ∃ (σ : ℝ) (φ : ℂ → ℂ) (r : ℝ), fwdMap V t x0 = (σ : ℂ) ∧ 0 < r ∧ CollarMap φ r ∧
      (∀ w ∈ H, φ w + (x0 : ℂ) = fwdMapInv V t (w + (σ : ℂ))) ∧
      (∀ w ∈ H ∪ Complex.ofReal '' Ioo (-r) r,
        Tendsto (fun z => fwdMap V t (z + (x0 : ℂ)) - (σ : ℂ)) (𝓝[H] (φ w)) (𝓝 w)) ∧
      (∀ w ∈ H, HasDerivAt (fun z => fwdMap V t (z + (x0 : ℂ)) - (σ : ℂ))
        (Complex.exp (logDerivFwd V t (φ w + (x0 : ℂ)))) (φ w)) ∧
      ContinuousOn (fun z => logDerivFwd V t (z + (x0 : ℂ))) (φ '' H) ∧
      (∀ v ∈ Ioo (-r) r, Tendsto (fun z => (logDerivFwd V t (z + (x0 : ℂ))).im)
        (𝓝[H] (φ v)) (𝓝 0)) := by
  obtain ⟨u, hu⟩ := halive
  obtain ⟨δ, hδ, hlow, hx0D⟩ := exists_aliveDisc_self hu ht
  set ρ := aliveRad t δ with hρdef
  have hρ : 0 < ρ := aliveRad_pos hδ
  set F := fwdMap V t with hFdef
  -- points of the disc are alive
  have hal : ∀ z ∈ ball (x0 : ℂ) ρ, ∃ v, IsForwardSol V z t v := fun z hz => by
    obtain ⟨v, hv, -⟩ := exists_sol_aliveDisc hV hu hδ hlow hz
    exact ⟨v, hv⟩
  have hconjD : ∀ z ∈ ball (x0 : ℂ) ρ, conj z ∈ ball (x0 : ℂ) ρ := fun z hz => by
    rw [mem_ball, ← conj_ofReal x0, dist_conj_conj]; exact hz
  -- the sign of the imaginary part is preserved on the disc
  have hup : ∀ z ∈ ball (x0 : ℂ) ρ, 0 < z.im → z ∈ H \ fwdHull V t ∧ 0 < (F z).im := by
    intro z hz hzim
    obtain ⟨v, hv⟩ := hal z hz
    have hmem : z ∈ H \ fwdHull V t :=
      (FwdHolo.mem_compl_fwdHull_iff ht).2
        ⟨hzim, Thm18Asm.G4Core.exists_isForwardSol_gt hV hzim ht hv⟩
    exact ⟨hmem, FwdHolo.mapsTo_fwdMap hV ht hmem⟩
  have hreal : ∀ z ∈ ball (x0 : ℂ) ρ, z.im = 0 → (F z).im = 0 := by
    intro z hz hzim
    obtain ⟨v, hv⟩ := hal z hz
    have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
    rw [hzre] at hv ⊢
    exact InteractingSLE.Exist.StagedLaw.im_fwdMap_ofReal V ht _
  have hlo : ∀ z ∈ ball (x0 : ℂ) ρ, z.im < 0 → (F z).im < 0 := by
    intro z hz hzim
    have hzc := hconjD z hz
    have h1 := (hup _ hzc (by rw [conj_im]; linarith)).2
    have h2 : F (conj (conj z)) = conj (F (conj z)) := N37_3F.fwdMap_conj ht (hal _ hzc)
    rw [conj_conj] at h2
    rw [h2, conj_im]; linarith
  have hsign : ∀ z ∈ ball (x0 : ℂ) ρ, 0 < (F z).im → 0 < z.im := by
    intro z hz h
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · linarith [hlo z hz h1]
    · linarith [hreal z hz h1]
    · exact h1
  have hsign0 : ∀ z ∈ ball (x0 : ℂ) ρ, (F z).im = 0 → z.im = 0 := by
    intro z hz h
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · linarith [hlo z hz h1]
    · exact h1
    · linarith [(hup z hz h1).2]
  -- real derivative at alive real points of the disc
  have hderiv : ∀ x : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) ρ →
      (deriv F x).im = 0 ∧ 0 < (deriv F x).re := fun x hx => by
    obtain ⟨v, hv⟩ := hal _ hx
    exact deriv_fwdMap_real hV hv ⟨ht, le_rfl⟩
  -- the local inverse at the base point
  set σ : ℝ := (F x0).re with hσdef
  have hσ : F x0 = (σ : ℂ) :=
    Complex.ext (by simp [hσdef]) (by rw [hreal _ hx0D (by simp)]; simp)
  have hFd : DifferentiableOn ℂ F (ball (x0 : ℂ) ρ) := fun z hz =>
    (alive_regular hV ht (hal z hz)).1.differentiableAt.differentiableWithinAt
  have hFs : HasStrictDerivAt F (deriv F x0) x0 :=
    (hFd.analyticAt (isOpen_ball.mem_nhds hx0D)).hasStrictDerivAt
  have hne : deriv F x0 ≠ 0 := by
    intro h
    have := (hderiv x0 hx0D).2
    rw [h] at this; simp at this
  set P := hFs.localInverse F (deriv F x0) x0 hne with hPdef
  have hPx : P (σ : ℂ) = x0 := by
    rw [← hσ]
    exact (hFs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hPc : ContinuousAt P (σ : ℂ) := by
    rw [← hσ]
    exact (hFs.hasStrictFDerivAt_equiv hne).localInverse_continuousAt
  have hright : ∀ᶠ y in 𝓝 (σ : ℂ), F (P y) = y := by
    rw [← hσ]
    exact (hFs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  set e := (hFs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph F with hedef
  have htar : ∀ᶠ y in 𝓝 (σ : ℂ), y ∈ e.target := by
    rw [← hσ]
    exact e.open_target.mem_nhds
      (hFs.hasStrictFDerivAt_equiv hne).image_mem_toOpenPartialHomeomorph_target
  have hPmem : ∀ᶠ y in 𝓝 (σ : ℂ), P y ∈ ball (x0 : ℂ) ρ := by
    have h : Tendsto P (𝓝 (σ : ℂ)) (𝓝 (x0 : ℂ)) := by
      have := hPc.tendsto
      rwa [hPx] at this
    exact h.eventually (isOpen_ball.mem_nhds hx0D)
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (hright.and (hPmem.and htar))
  have hmain : ∀ w ∈ ball (0 : ℂ) r, F (P (w + σ)) = w + σ ∧ P (w + σ) ∈ ball (x0 : ℂ) ρ ∧
      w + (σ : ℂ) ∈ e.target :=
    fun w hw => hrb _ (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact mem_ball_zero_iff.1 hw)
  have hb : ∀ w ∈ ball (0 : ℂ) r, F (P (w + σ)) = w + σ ∧ P (w + σ) ∈ ball (x0 : ℂ) ρ :=
    fun w hw => ⟨(hmain w hw).1, (hmain w hw).2.1⟩
  classical
  set φ : ℂ → ℂ := fun w =>
    if w ∈ ball (0 : ℂ) r then P (w + σ) - x0 else fwdMapInv V t (w + σ) - x0 with hφdef
  have hσH : ∀ w : ℂ, w ∈ H → w + (σ : ℂ) ∈ H := fun w hw => by
    change 0 < (w + (σ : ℂ)).im
    rw [add_im, ofReal_im, add_zero]; exact hw
  -- on the half-plane the two branches agree
  have hφH : ∀ w ∈ H, φ w + (x0 : ℂ) = fwdMapInv V t (w + σ) := by
    intro w hw
    by_cases hwb : w ∈ ball (0 : ℂ) r
    · have h1 := hb w hwb
      have h2 : P (w + σ) ∈ H \ fwdHull V t :=
        (hup _ h1.2 (hsign _ h1.2 (by rw [h1.1]; exact hσH w hw))).1
      have h3 := RS.fwdMapInv_fwdMap hV h0 ht h2
      change fwdMapInv V t (F (P (w + σ))) = P (w + σ) at h3
      rw [h1.1] at h3
      simp only [hφdef, if_pos hwb, sub_add_cancel]
      exact h3.symm
    · simp only [hφdef, if_neg hwb, sub_add_cancel]
  have hφmem : ∀ w ∈ H, φ w + (x0 : ℂ) ∈ H \ fwdHull V t := fun w hw => by
    rw [hφH w hw]
    exact RS.fwdMapInv_mem_compl_fwdHull hV h0 ht (hσH w hw)
  have hφF : ∀ w ∈ H ∪ ball (0 : ℂ) r, F (φ w + x0) = w + σ := by
    rintro w (hw | hw)
    · rw [hφH w hw]
      exact RS.fwdMap_fwdMapInv hV h0 ht (hσH w hw)
    · simp only [hφdef, if_pos hw, sub_add_cancel]
      exact (hb w hw).1
  have hφalive : ∀ w ∈ H ∪ ball (0 : ℂ) r, ∃ v, IsForwardSol V (φ w + x0) t v := by
    rintro w (hw | hw)
    · obtain ⟨-, T', hT', v, hv⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).1 (hφmem w hw)
      exact ⟨v, InteractingSLE.Aux25.isForwardSol_mono hv hT'.le⟩
    · simp only [hφdef, if_pos hw, sub_add_cancel]
      exact hal _ (hb w hw).2
  have hIoo : ∀ v ∈ Ioo (-r) r, (v : ℂ) ∈ ball (0 : ℂ) r := fun v hv => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hv
  have hsub : H ∪ Complex.ofReal '' Ioo (-r) r ⊆ H ∪ ball (0 : ℂ) r :=
    union_subset_union_right _ (image_subset_iff.2 hIoo)
  -- the real trace of the map
  have hφreal : ∀ v ∈ Ioo (-r) r, (φ v).im = 0 ∧ φ v + x0 = P ((v : ℂ) + σ) := by
    intro v hv
    have h1 := hb _ (hIoo v hv)
    have h2 : φ v + x0 = P ((v : ℂ) + σ) := by
      simp only [hφdef, if_pos (hIoo v hv), sub_add_cancel]
    have h3 := hsign0 _ h1.2 (by rw [h1.1]; simp)
    rw [← h2, add_im, ofReal_im, add_zero] at h3
    exact ⟨h3, h2⟩
  have hPd : ∀ w ∈ ball (0 : ℂ) r,
      HasDerivAt φ (deriv F (P (w + σ)))⁻¹ w := by
    intro w hw
    have h1 := hb w hw
    have hyb : w + (σ : ℂ) ∈ ball (σ : ℂ) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hw
    have hcont : ContinuousAt P (w + σ) := e.continuousAt_symm (hmain w hw).2.2
    have hd : HasDerivAt F (deriv F (P (w + σ))) (P (w + σ)) :=
      (alive_regular hV ht (hal _ h1.2)).1.differentiableAt.hasDerivAt
    have hd0 : deriv F (P (w + σ)) ≠ 0 := by
      rw [(alive_regular hV ht (hal _ h1.2)).1.deriv]
      exact Complex.exp_ne_zero _
    have h4 : HasDerivAt P (deriv F (P (w + σ)))⁻¹ (w + σ) :=
      hd.of_local_left_inverse hcont hd0
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hyb) fun y hy => (hrb y hy).1)
    have h5 : HasDerivAt (fun z => P (z + σ) - x0) (deriv F (P (w + σ)))⁻¹ w :=
      (h4.comp_add_const w (σ : ℂ)).sub_const _
    exact h5.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ball.mem_nhds hw)
      fun y hy => by simp only [hφdef, if_pos hy, mem_setOf_eq])
  refine ⟨σ, φ, r, hσ, hr, ?_, hφH, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro w (hw | hw)
      · refine DifferentiableAt.differentiableWithinAt ?_
        have h1 : DifferentiableAt ℂ (fun z => fwdMapInv V t (z + σ) - x0) w := by
          have h2 := (RS.differentiableOn_fwdMapInv hV h0 ht).differentiableAt
            ((isOpen_lt continuous_const continuous_im).mem_nhds (hσH w hw))
          exact (h2.comp w (differentiableAt_id.add_const _)).sub_const _
        refine h1.congr_of_eventuallyEq (Filter.mem_of_superset
          (isOpen_halfPlane.mem_nhds hw) fun y hy => ?_)
        show φ y = fwdMapInv V t (y + σ) - x0
        rw [← hφH y hy, add_sub_cancel_right]
      · exact (hPd w hw).differentiableAt.differentiableWithinAt
    · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
      simp only [hφdef, if_pos h1, zero_add, hPx, sub_self]
    · intro w hw
      have h1 := (hφmem w hw).1
      change 0 < (φ w + (x0 : ℂ)).im at h1
      rw [add_im, ofReal_im, add_zero] at h1
      exact h1
    · intro a ha b hb' hab
      have h1 := hφF a (hsub ha)
      have h2 := hφF b (hsub hb')
      rw [hab, h2] at h1
      exact (add_right_cancel h1).symm
    · have hd : ∀ v ∈ Ioo (-r) r, HasDerivAt (fun s : ℝ => (φ s).re)
          ((deriv F (P ((v : ℂ) + σ)))⁻¹).re v := fun v hv =>
        (hPd _ (hIoo v hv)).real_of_complex
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun v hv => (hd v hv).continuousAt.continuousWithinAt) fun v hv => ?_
      rw [interior_Ioo] at hv
      rw [(hd v hv).deriv]
      have h1 := hφreal v hv
      have h2 : P ((v : ℂ) + σ) = (((φ v).re + x0 : ℝ) : ℂ) := by
        rw [← h1.2]
        exact Complex.ext (by simp) (by simp [h1.1])
      have h3 := hderiv ((φ v).re + x0) (h2 ▸ (hb _ (hIoo v hv)).2)
      rw [h2, inv_re]
      refine div_pos h3.2 (normSq_pos.2 fun h => ?_)
      rw [h] at h3; simp at h3
    · intro v hv
      have h1 := hφreal v hv
      refine ⟨h1.1, ?_⟩
      have h2 : P ((v : ℂ) + σ) = (((φ v).re + x0 : ℝ) : ℂ) := by
        rw [← h1.2]
        exact Complex.ext (by simp) (by simp [h1.1])
      have h3 := hderiv ((φ v).re + x0) (h2 ▸ (hb _ (hIoo v hv)).2)
      set D := deriv F (((φ v).re + x0 : ℝ) : ℂ) with hD
      have hDr : D = (D.re : ℂ) := Complex.ext (by simp) (by simp [h3.1])
      refine ⟨D.re⁻¹, inv_pos.2 h3.2, ?_⟩
      rw [(hPd _ (hIoo v hv)).deriv, h2, ← hD, ofReal_inv, ← hDr]
  · intro w hw
    have hw' := hsub hw
    have h1 := (alive_regular hV ht (hφalive w hw')).1.continuousAt
    have h2 : ContinuousAt (fun z => F (z + x0) - σ) (φ w) :=
      (h1.comp (f := fun z : ℂ => z + x0) (by fun_prop)).sub continuousAt_const
    have h3 := h2.tendsto
    rw [hφF w hw', add_sub_cancel_right] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · intro w hw
    have h1 := (alive_regular hV ht (hφalive w (Or.inl hw))).1
    exact (h1.comp_add_const (φ w) (x0 : ℂ)).sub_const _
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := (alive_regular hV ht (hφalive w (Or.inl hw))).2
    exact (h1.comp (f := fun z : ℂ => z + x0) (by fun_prop)).continuousWithinAt
  · intro v hv
    have hva := hφalive v (Or.inr (hIoo v hv))
    have h1 := (alive_regular hV ht hva).2
    have h2 : ContinuousAt (fun z => (logDerivFwd V t (z + x0)).im) (φ v) :=
      continuous_im.continuousAt.comp (h1.comp (f := fun z : ℂ => z + x0) (by fun_prop))
    have h3 : (logDerivFwd V t (φ v + x0)).im = 0 := by
      have h4 : φ v + (x0 : ℂ) = (((φ v).re + x0 : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [(hφreal v hv).1])
      rw [h4] at hva ⊢
      obtain ⟨s, hs⟩ := hva
      exact logDerivFwd_real_im hV hs ⟨ht, le_rfl⟩
    have h5 := h2.tendsto
    rw [h3] at h5
    exact h5.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N27_3
