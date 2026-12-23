import IGBlueprint.Lib.N72_5FinCht
import IGBlueprint.Lib.N68_4FinCnf

/-!
# Node 72.5, the walks: the argument of the divided differences of the chart

`exists_turn`: for the chart `-i/ℓ` in the coordinate `-1/E` there is a continuous argument `A` of the divided differences on the square of the
disc, which is zero if one point is zero (the opening), and zero on the diagonal at the points of the real diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical ComplexConjugate Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin

/-- An argument read off a logarithm. -/
theorem argOf_exp {c : ℝ} (hc : 0 < c) (X : ℂ) : ArgOf X.im ((c : ℂ) * Complex.exp X) := by
  have h : (c : ℂ) * Complex.exp X = ((c * Real.exp X.re : ℝ) : ℂ) * cis X.im := by
    unfold cis
    conv_lhs => rw [← Complex.re_add_im X, Complex.exp_add]
    push_cast; ring
  rw [h]
  exact N27_1Fin.argOf_of_pos (mul_pos hc (Real.exp_pos _))

/-- The diagonal value of the logarithm of the difference quotient. -/
theorem diag_log {S : Set ℂ} (hS : IsOpen S) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ S) {L : ℂ × ℂ → ℂ} (hL : ContinuousOn L (S ×ˢ S))
    (h : ∀ z ∈ S, ∀ w ∈ S, φ z - φ w = (z - w) * Complex.exp (L (z, w))) {z : ℂ} (hz : z ∈ S) : Complex.exp (L (z, z)) = deriv φ z := by
  have h1 := (hφ.differentiableAt (hS.mem_nhds hz)).hasDerivAt.tendsto_slope
  have h2 : Tendsto (fun w => Complex.exp (L (w, z))) (𝓝[≠] z) (𝓝 (Complex.exp (L (z, z)))) := by
    have h3 : ContinuousAt (fun w : ℂ => L (w, z)) z :=
      ContinuousAt.comp (f := fun w : ℂ => (w, z)) (hL.continuousAt ((hS.prod hS).mem_nhds ⟨hz, hz⟩)) (by fun_prop)
    exact (Complex.continuous_exp.continuousAt.comp h3).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h2.congr' ?_) h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hz)] with w hw hwS
  have hw' : w - z ≠ 0 := sub_ne_zero.2 hw
  rw [slope_def_field, h w hwS z hz, mul_div_cancel_left₀ _ hw']

namespace Slt

variable {R : ℝ} {ℓ : ℂ → ℂ} (h : Slt R ℓ)
include h

theorem inj' : InjOn ℓ (ball 0 1) := fun _ ha _ hb e =>
  h.inj (ball_subset_ball h.one.le ha) (ball_subset_ball h.one.le hb) (congrArg Complex.exp e)

theorem diff' : DifferentiableOn ℂ ℓ (ball 0 1) := h.diff.mono (ball_subset_ball h.one.le)

theorem ne_zero {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (h0 : ζ ≠ 0) : ℓ ζ ≠ 0 := fun e =>
  h0 (h.inj' hζ (mem_ball_self one_pos) (e.trans h.zero.symm))

omit h in
theorem sE_ne {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (h0 : ζ ≠ 0) : sE ζ ≠ 0 := fun e =>
  h0 (sym_sE.inj hζ (mem_ball_self one_pos) (e.trans sym_sE.zero.symm))

omit h in
theorem deriv_sE_zero : deriv sE 0 = 1 := by
  have h1 : HasDerivAt sE ((1 * (1 + (0 : ℂ) ^ 2) - 0 * (2 * 0)) / (1 + (0 : ℂ) ^ 2) ^ 2) 0 := by
    have h2 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).const_add 1
    have h3 := (hasDerivAt_id (0 : ℂ)).div h2 (by simp)
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun z => sE_eq z)
  rw [h1.deriv]; norm_num

/-- The derivative at zero goes up. -/
theorem deriv_zero : ∃ θ : ℝ, 0 < θ ∧ deriv ℓ 0 = (θ : ℂ) * Complex.I := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := (h.diff'.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hne : deriv ℓ 0 ≠ 0 := N68_4Fin.deriv_ne isOpen_ball h.diff' h.inj' h0
  have hre : (deriv ℓ 0).re = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ℓ (t : ℂ)) (deriv ℓ 0) 0 := by
      have := hd
      rw [← Complex.ofReal_zero] at this
      simpa using this.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (ℓ (t : ℂ)).re) (deriv ℓ 0).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    exact h.real t ((abs_lt.2 ht).trans h.one)
  have him : 0 ≤ (deriv ℓ 0).im := by
    have h1 : HasDerivAt (fun t : ℝ => ℓ ((t : ℂ) * Complex.I)) (deriv ℓ 0 * Complex.I) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      have h3 : HasDerivAt ℓ (deriv ℓ 0) (((0 : ℝ) : ℂ) * Complex.I) := by simpa using hd
      exact h3.comp (0 : ℝ) h2
    have h2 : HasDerivAt (fun t : ℝ => (ℓ ((t : ℂ) * Complex.I)).re) (deriv ℓ 0 * Complex.I).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h4 : (deriv ℓ 0 * Complex.I).re = -(deriv ℓ 0).im := by simp
    rw [h4] at h2
    have h5 := h2.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    have h6 : -(deriv ℓ 0).im ≤ 0 := by
      refine le_of_tendsto h5 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
      rw [slope_def_field]
      have h7 : (ℓ ((t : ℂ) * Complex.I)).re < 0 := h.up _ (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.trans h.one) (by simp; exact ht.1)
      have h8 : (ℓ (((0 : ℝ) : ℂ) * Complex.I)).re = 0 := by rw [Complex.ofReal_zero, zero_mul, h.zero]; rfl
      rw [h8, sub_zero, sub_zero]
      exact (div_neg_of_neg_of_pos h7 ht.1).le
    linarith
  refine ⟨(deriv ℓ 0).im, lt_of_le_of_ne him fun e => hne (Complex.ext hre e.symm), Complex.ext (by simp [hre]) (by simp)⟩

/-- **The argument of the divided differences.** -/
theorem exists_turn : ∃ A : ℂ × ℂ → ℝ, ContinuousOn A (ball 0 1 ×ˢ ball 0 1) ∧
    (∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      ArgOf (A (ζ, ζ')) ((-Complex.I / ℓ ζ' - -Complex.I / ℓ ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹))) ∧
    (∀ ζ, A (ζ, 0) = 0) ∧ ∀ t : ℝ, |t| < 1 → A (t, t) = 0 := by
  have hc := convex_ball (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨M, hM, hM'⟩ := N68_4Fin.ratio_log isOpen_ball hc h.diff' h.inj'
  obtain ⟨N, hN, hN'⟩ := N68_4Fin.ratio_log isOpen_ball hc sym_sE.diff sym_sE.inj
  set X : ℂ × ℂ → ℂ := fun p => (M p - N p) - (M (p.1, 0) - N (p.1, 0)) - (M (p.2, 0) - N (p.2, 0)) + (M (0, 0) - N (0, 0)) with hX
  have hXc : ContinuousOn X (ball 0 1 ×ˢ ball 0 1) := by
    have c1 : ContinuousOn (fun p : ℂ × ℂ => (p.1, (0 : ℂ))) (ball 0 1 ×ˢ ball 0 1) := by fun_prop
    have c2 : ContinuousOn (fun p : ℂ × ℂ => (p.2, (0 : ℂ))) (ball 0 1 ×ˢ ball 0 1) := by fun_prop
    have m1 : MapsTo (fun p : ℂ × ℂ => (p.1, (0 : ℂ))) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := fun p hp => ⟨hp.1, h0⟩
    have m2 : MapsTo (fun p : ℂ × ℂ => (p.2, (0 : ℂ))) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := fun p hp => ⟨hp.2, h0⟩
    exact (((hM.sub hN).sub ((hM.comp c1 m1).sub (hN.comp c1 m1))).sub ((hM.comp c2 m2).sub (hN.comp c2 m2))).add continuousOn_const
  obtain ⟨θ, hθ, hd⟩ := h.deriv_zero
  have e00 : Complex.exp (M (0, 0) - N (0, 0)) = (θ : ℂ) * Complex.I := by
    rw [Complex.exp_sub, diag_log isOpen_ball h.diff' hM hM' h0, diag_log isOpen_ball sym_sE.diff hN hN' h0, deriv_sE_zero, hd, div_one]
  have eU : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ ζ' → Complex.exp (M (ζ, ζ') - N (ζ, ζ')) = (ℓ ζ - ℓ ζ') / (sE ζ - sE ζ') := fun ζ hζ ζ' hζ' hne => by
    have h2 := sub_ne_zero.2 hne
    rw [Complex.exp_sub, hM' ζ hζ ζ' hζ', hN' ζ hζ ζ' hζ', mul_div_mul_left _ _ h2]
  have e0 : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → Complex.exp (M (ζ, 0) - N (ζ, 0)) = ℓ ζ / sE ζ := fun ζ hζ hne => by
    rw [eU ζ hζ 0 h0 hne, h.zero, sym_sE.zero, sub_zero, sub_zero]
  have hexp : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      Complex.exp (X (ζ, ζ')) = (ℓ ζ - ℓ ζ') / (sE ζ - sE ζ') / (ℓ ζ / sE ζ) / (ℓ ζ' / sE ζ') * ((θ : ℂ) * Complex.I) := fun ζ hζ ζ' hζ' n1 n2 n3 => by
    rw [hX]; dsimp only
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, eU ζ hζ ζ' hζ' n3, e0 ζ hζ n1, e0 ζ' hζ' n2, e00]
  refine ⟨fun p => (X p).im, Complex.continuous_im.comp_continuousOn hXc, fun ζ hζ ζ' hζ' n1 n2 n3 => ?_, fun ζ => ?_, ?_⟩
  · have h1 := argOf_exp (inv_pos.2 hθ) (X (ζ, ζ'))
    rw [hexp ζ hζ ζ' hζ' n1 n2 n3] at h1
    have l1 := h.ne_zero hζ n1
    have l2 := h.ne_zero hζ' n2
    have s1 := sE_ne hζ n1
    have s2 := sE_ne hζ' n2
    have s3 : sE ζ - sE ζ' ≠ 0 := sub_ne_zero.2 fun e => n3 (sym_sE.inj hζ hζ' e)
    have hθ' : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hθ.ne'
    convert h1 using 1
    have s4 : -(sE ζ')⁻¹ - -(sE ζ)⁻¹ = -(sE ζ - sE ζ') / (sE ζ * sE ζ') := by field_simp; ring
    rw [s4, Complex.ofReal_inv]
    field_simp
    ring
  · show (X (ζ, 0)).im = 0
    rw [hX]; dsimp only
    ring_nf; simp
  · -- the real diameter
    set I1 : Set ℝ := Ioo (-1) 1 with hI1
    have hr : ∀ {t : ℝ}, t ∈ I1 → (t : ℂ) ∈ ball (0 : ℂ) 1 := fun {t} ht => Sym.mem_ball_real.2 (abs_lt.2 ht)
    have him : ∀ {t : ℝ}, t ∈ I1 → ℓ t = ((ℓ t).im : ℂ) * Complex.I := fun {t} ht =>
      Complex.ext (by simp [h.real t ((abs_lt.2 ht).trans h.one)]) (by simp)
    have hcr : ContinuousOn (fun p : ℝ × ℝ => X (p.1, p.2)) (I1 ×ˢ I1) := hXc.comp (by fun_prop) fun p hp => ⟨hr hp.1, hr hp.2⟩
    -- the exponential is real
    have hreal : ∀ p ∈ I1 ×ˢ I1, (Complex.exp (X (p.1, p.2))).im = 0 := by
      have h01 : (0 : ℝ) ∈ I1 := by constructor <;> norm_num
      have gen : ∀ t ∈ I1, ∀ t' ∈ I1, t ≠ 0 → t' ≠ 0 → t ≠ t' → (Complex.exp (X (t, t'))).im = 0 := fun t ht t' ht' n1 n2 n3 => by
        rw [hexp t (hr ht) t' (hr ht') (Complex.ofReal_ne_zero.2 n1) (Complex.ofReal_ne_zero.2 n2) (fun e => n3 (Complex.ofReal_injective e)),
          him ht, him ht', sym_sE.real_eq (abs_lt.2 ht), sym_sE.real_eq (abs_lt.2 ht')]
        have l1 : ((ℓ t).im : ℂ) ≠ 0 := fun e => h.ne_zero (hr ht) (Complex.ofReal_ne_zero.2 n1) (by rw [him ht, e, zero_mul])
        have l2 : ((ℓ t').im : ℂ) ≠ 0 := fun e => h.ne_zero (hr ht') (Complex.ofReal_ne_zero.2 n2) (by rw [him ht', e, zero_mul])
        have e : (((ℓ t).im : ℂ) * Complex.I - ((ℓ t').im : ℂ) * Complex.I) / (((sE t).re : ℂ) - ((sE t').re : ℂ)) /
            (((ℓ t).im : ℂ) * Complex.I / ((sE t).re : ℂ)) / (((ℓ t').im : ℂ) * Complex.I / ((sE t').re : ℂ)) * ((θ : ℂ) * Complex.I) =
            ((((ℓ t).im - (ℓ t').im) / ((sE t).re - (sE t').re) / ((ℓ t).im / (sE t).re) / ((ℓ t').im / (sE t').re) * θ : ℝ) : ℂ) := by
          push_cast
          field_simp
        rw [e, Complex.ofReal_im]
      intro p hp
      have hcl : p ∈ closure ({q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2} ∩ I1 ×ˢ I1) := by
        have hD : Dense {q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2} := by
          intro q
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨s, hs, hs0⟩ : ∃ s, dist q.1 s < ε ∧ s ≠ 0 := by
            obtain ⟨s, hs, hs'⟩ := (dense_compl_singleton (0 : ℝ)).exists_dist_lt q.1 hε
            exact ⟨s, hs', hs⟩
          obtain ⟨u, hu, hu'⟩ := ((dense_compl_singleton (0 : ℝ)).inter_of_isOpen_right (dense_compl_singleton s) isOpen_compl_singleton).exists_dist_lt q.2 hε
          exact ⟨(s, u), ⟨hs0, hu.1, fun e => hu.2 e.symm⟩, by rw [Prod.dist_eq]; exact max_lt hs hu'⟩
        exact (inter_comm _ _) ▸ (hD.open_subset_closure_inter (isOpen_Ioo.prod isOpen_Ioo) hp)
      have hcont : ContinuousWithinAt (fun p : ℝ × ℝ => (Complex.exp (X (p.1, p.2))).im) (({q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2}) ∩ I1 ×ˢ I1) p :=
        ((Complex.continuous_im.comp Complex.continuous_exp).comp_continuousOn hcr p hp).mono inter_subset_right
      have := hcont.mem_closure_image hcl
      have h3 : (fun p : ℝ × ℝ => (Complex.exp (X (p.1, p.2))).im) '' (({q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2}) ∩ I1 ×ˢ I1) ⊆ {0} := by
        rintro _ ⟨q, ⟨⟨a1, a2, a3⟩, a4⟩, rfl⟩
        exact gen q.1 a4.1 q.2 a4.2 a1 a2 a3
      simpa using closure_mono h3 this
    intro t ht
    have hsin : ∀ s ∈ I1, Real.sin ((X ((s : ℂ), (s : ℂ))).im) = 0 := fun s hs => by
      have h4 := hreal (s, s) ⟨hs, hs⟩
      rw [Complex.exp_im] at h4
      exact (mul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne'
    have hcs : ContinuousOn (fun s : ℝ => (X ((s : ℂ), (s : ℂ))).im) I1 :=
      Complex.continuous_im.comp_continuousOn (hcr.comp (f := fun s : ℝ => (s, s)) (by fun_prop) fun s hs => ⟨hs, hs⟩)
    have h00 : (X (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ))).im = 0 := by rw [hX]; simp
    by_contra hne
    have hord := (isPreconnected_Ioo.image _ hcs).ordConnected
    have h01 : (0 : ℝ) ∈ I1 := by constructor <;> norm_num
    -- between 0 and a nonzero value there is a value with nonzero sine
    obtain ⟨v, hv1, hv2⟩ : ∃ v ∈ uIcc (0 : ℝ) (X ((t : ℂ), (t : ℂ))).im, Real.sin v ≠ 0 := by
      have hpi := Real.pi_pos
      rcases lt_or_gt_of_ne (show (X ((t : ℂ), (t : ℂ))).im ≠ 0 from hne) with h5 | h5
      · refine ⟨max (X ((t : ℂ), (t : ℂ))).im (-(π / 2)), ?_, ?_⟩
        · rw [uIcc_of_ge h5.le]; exact ⟨le_max_left _ _, max_le h5.le (by linarith)⟩
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (max_lt h5 (by linarith)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))).ne
      · refine ⟨min (X ((t : ℂ), (t : ℂ))).im (π / 2), ?_, ?_⟩
        · rw [uIcc_of_le h5.le]; exact ⟨le_min h5.le (by linarith), min_le_left _ _⟩
        · exact (Real.sin_pos_of_pos_of_lt_pi (lt_min h5 (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))).ne'
    obtain ⟨s, hs, rfl⟩ := hord.uIcc_subset ⟨0, h01, h00⟩ ⟨t, abs_lt.1 ht, rfl⟩ hv1
    exact hv2 (hsin s hs)

end Slt

end IGBlueprint.Lib.N72_5Fin
