  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set T : Set ℂ := pt ⁻¹' (I.outer.region ∩ (refRay I).domain I.time) with hT
  -- the collar lies in the image of the strip
  have hsubT : points (collar I x') ⊆ T := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : pt z ∈ I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'} := interior_subset (s := pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'})) hz
    have hws : w ∈ strip I.modulus := ⟨hw.1, hw.2.trans hx.2⟩
    rw [hT, mem_preimage, ← hwz]
    show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) ∈ _
    rw [← hLpt w hws]
    exact hLV w hws
  -- a point of the strip over a point of `T`
  have hsp : ∀ z ∈ T, stripPoint I z ∈ strip I.modulus ∧
      logMap I.modulus I.map (stripPoint I z) = z := by
    intro z hz
    obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
      rw [hLim]; exact hz
    set n := ⌊w0.im / (2 * π)⌋ with hn
    set w := w0 - n * (2 * π * Complex.I) with hw
    have hwre : w.re = w0.re := by simp [hw]
    have hwim : w.im = w0.im - n * (2 * π) := by simp [hw]
    have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z := by
      refine ⟨w, hwre ▸ hw0, ?_, ?_⟩
      · rw [hwim]
        show _ ∈ Ico 0 (2 * π)
        have h2 := Real.two_pi_pos
        have h3 := Int.floor_le (w0.im / (2 * π))
        have h4 := Int.lt_floor_add_one (w0.im / (2 * π))
        rw [← hn, le_div_iff₀ h2] at h3
        rw [← hn, div_lt_iff₀ h2] at h4
        exact ⟨by linarith, by linarith⟩
      · have hexp : Complex.exp (w - (I.modulus : ℂ)) = Complex.exp (w0 - (I.modulus : ℂ)) := by
          rw [show w - (I.modulus : ℂ) = w0 - (I.modulus : ℂ) - n * (2 * π * Complex.I) by
            rw [hw]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
        show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) = pt z
        rw [hexp, ← hLpt w0 hw0, hw0z]
    have h : (stripPoint I z).re ∈ Ioo 0 I.modulus ∧ (stripPoint I z).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I z) = pt z := Classical.epsilon_spec hex
    refine ⟨h.1, ?_⟩
    show value (I.logPoint (stripPoint I z)) = z
    rw [h.2.2]
    rfl
  have hext : T ⊆ (refRay I).exterior I.time := fun z hz => hz.2
  have hdp : EqOn (diskPoint I) ((refRay I).jCoord I.time) T := fun z hz => by
    have h : I.logPoint (stripPoint I z) = pt z := by
      have h1 := hLpt _ (hsp z hz).1
      rw [(hsp z hz).2] at h1
      exact h1.symm
    show value ((refRay I).j I.time (I.logPoint (stripPoint I z))) = _
    rw [h]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((differentiableOn_jCoord hf).mono hext).congr hdp).mono hsubT
  · refine InjOn.mono hsubT fun a ha b hb h => ?_
    rw [hdp ha, hdp hb] at h
    rw [← chart_jCoord hf (hext ha), ← chart_jCoord hf (hext hb), h]
  · intro z hz
    have h := (jCoord_mem hf (hext (hsubT hz))).1
    rw [← hdp (hsubT hz)] at h
    show diskPoint I z ∈ interior (Metric.ball (0 : ℂ) 1)
    rw [Metric.isOpen_ball.interior_eq]
    exact h
  · -- the shift is a periodic function of the strip read at `stripPoint`
    obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩, hbl, -, hbp, -⟩ := ref_data hI ht
    obtain ⟨⟨hζd, -, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
    have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
      have htot : (refWord p I).total = p.ρ := by
        change ∑ _i : Fin 1, p.ρ = p.ρ
        exact Fin.sum_univ_one _
      have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
      unfold CircleWord.strength AnnularCut.γ fullTurn
      rw [htot]
      congr 1
      unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
      field_simp
      ring
    set f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
      AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hfdef
    have hfc : ContinuousOn f (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    have hfp : ∀ w ∈ strip I.modulus, f (w + (2 * π : ℝ) * Complex.I) = f w := fun w hw => by
      simp only [hfdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, hs']
      ring
    have hE : Cover I.modulus (logMap I.modulus I.map) (stripPoint I) := by
      refine ⟨hLd, fun w _ => logMap_periodic _ _ w, hLinj, fun z hz => ?_, fun z hz => ?_⟩
      · exact (hsp z (hLim ▸ hz)).1
      · exact (hsp z (hLim ▸ hz)).2
    have h := hE.continuousOn_comp hfc hfp
    rw [hLim] at h
    exact (h.mono hsubT : ContinuousOn (fun z => f (stripPoint I z)) (points (collar I x')))
