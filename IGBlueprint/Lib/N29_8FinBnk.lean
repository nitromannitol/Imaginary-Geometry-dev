import IGBlueprint.Lib.N29_8FinKn
import IGBlueprint.Lib.N29_8FinBkc
import IGBlueprint.Lib.N23_1ObserverChart

/-!
# Node 29.8: the mean of the survey at the past of the second ray

`Smp.bank`: at the sides of the past of the second ray the mean of the residual field of the survey has the values of
the mean of the second ray. The field given the past of the second ray alone (`Smp.one`) is compared with the
residual of the survey by `odd_of`, at the charts with a rational angle. `banks`: part B.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (hist rayCode)
open IGBlueprint.Lib.N23_1 (traceHullRead recordTrace measurable_traceHullRead measurable_recordTrace
  traceHullRead_record_eq CutRecord)

/-- **The chart is read from the record.** -/
theorem exists_brec (t a : ℝ) : ∃ b : CutRecord → ℂ → ℂ, Measurable b ∧
    ∀ e : PlaneRay, e.generated → ∀ ρ, ∀ w ∈ H, b (e.record ρ t) w = bch e t a w := by
  classical
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := N27_3K2.exists_chart_read
  refine ⟨fun r w => if w ∈ H then (ψ (traceHullRead t (recordTrace r), Complex.exp (Complex.I * (a + w))))⁻¹ else 0,
    measurable_pi_iff.2 fun w => ?_, fun e hg ρ w hw => ?_⟩
  · by_cases hw : w ∈ H
    · simp only [hw, ite_true]
      exact (hψ.comp (((measurable_traceHullRead t).comp measurable_recordTrace).prodMk measurable_const)).inv
    · simp only [hw, ite_false]; exact measurable_const
  · have hK := traceHullRead_record_eq hg ρ t
    have hH := N24_3Fin.hull_trace (hg t) (le_refl t)
    have hw' := exp_punc (add_mem_H (a := a) hw)
    have h1 := hψe (traceHullRead t (recordTrace (e.record ρ t)), Complex.exp (Complex.I * (a + w)))
      ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, hw'.1⟩
    show (if w ∈ H then _ else _) = Complex.exp _
    rw [ite_eq_left hw, psi_F hg t (add_mem_H hw), h1, hK, N21_3.recipChart_eq hH.spec hw', inv_inv]
    rfl

theorem bankChart_congr {A : Set ℂ} {r : ℝ} {f g : ℂ → ℂ} (h : EqOn f g (halfDisk r)) (hf : bankChart A r f) :
    bankChart A r g := by
  refine ⟨hf.1, hf.2.1.congr fun w hw => (h hw).symm, hf.2.2.1.congr h, hf.2.2.2.1.congr h, fun x hx L hL hLc => ?_⟩
  filter_upwards [hf.2.2.2.2 x hx L hL hLc, self_mem_nhdsWithin] with w h1 h2
  rwa [← h h2]

theorem bch_index {e : PlaneRay} (hg : e.generated) (n : ℤ) (hg' : (e.addIndex n).generated) (t a : ℝ) {w : ℂ}
    (hw : w ∈ H) : bch (e.addIndex n) t a w = bch e t a w := by
  unfold bch
  rw [psi_F hg t (add_mem_H hw), psi_F hg' t (add_mem_H hw)]; rfl

theorem recorded_read {Ω X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → X} (hF : AEMeasurable F P) {g : X → Y} (hg : Measurable g) :
    Recorded P (readSigma P F) (fun x => g (F x)) := by
  refine ⟨hg.comp_aemeasurable hF, fun B hB => ⟨hF.mk F ⁻¹' (g ⁻¹' B), ?_, ?_⟩⟩
  · refine N22_1Fin.mem_readSigma.2 ⟨hF.measurable_mk (hg hB), g ⁻¹' B, hg hB, ?_⟩
    filter_upwards [hF.ae_eq_mk] with x hx
    show g (hF.mk F x) ∈ B ↔ g (F x) ∈ B
    rw [hx]
  · filter_upwards [hF.ae_eq_mk] with x hx
    show g (F x) ∈ B ↔ g (hF.mk F x) ∈ B
    rw [← hx]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

omit mΩ in
/-- **The mean at the past of the second ray.** -/
theorem Smp.bank {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}
    (S : Smp P p θ h γ e j) (t : ℝ) {D : Ω → PlaneField}
    (hG1 : readSigma P (rdc e j t) ≤ G) (hG2 : G ≤ mΩ)
    (hg : GreenGiven P G D (fun _ => 0) (fun x => off (e x 0) (nu e j x) t))
    (hh : ∀ᵐ x ∂P, HarmonicDist (gr p h j x - D x) (off (e x 0) (nu e j x) t)) :
    ∀ᵐ x ∂P, BankLim p (θ 1) (e x 0) (nu e j x) t (hvalue (gr p h j x - D x)) := by
  have := S.prob
  have hJ := (N24_5.Closed.isEntrance S.good).2.1
  obtain ⟨R, M, n, hRm, hS, -, hRg, hRr⟩ := S.one t
  have hgen : ∀ᵐ x ∂P, (e x 1).generated ∧ (nu e j x).generated ∧ Nice (e x 0) ∧ Fine (e x 0) := by
    filter_upwards [S.nice, S.nu_fine] with x h1 h2
    exact ⟨(h1 1).2.gen, h2.gen, h1 0⟩
  have hbk : ∀ᵐ x ∂P, (e x 1).hasBanks p t := by
    have h1 : ∀ᵐ y ∂P.map (frm p θ h e 1), y.1.hasBanks p t := (S.law 1).2.symm ▸ hS.rep.mono fun _ h => h.1
    exact ae_of_ae_map (S.law 1).1 h1
  have hmh : ∀ᵐ x ∂P, Harmonic ((nu e j x).outside t) fun z => (nu e j x).mean p t z - θ 1 * p.σ := by
    filter_upwards [hbk, hgen] with x h1 h2 z hz
    have hO := isOpen_outside h2.1 t
    have h3 : (fun z => (e x 1).mean p t z + ((j x 1 - j x 0 : ℤ) * p.r - θ 1 * p.σ)) =ᶠ[𝓝 z]
        fun z => (nu e j x).mean p t z - θ 1 * p.σ := by
      filter_upwards [hO.mem_nhds hz] with y hy
      rw [show nu e j x = (e x 1).addIndex (j x 1 - j x 0) from rfl, N26_1Fin.mean_addIndex _ _ p S.good.1 h1 hy]
      ring
    exact (InnerProductSpace.harmonicAt_congr_nhds h3).1 ((h1.1 z hz).add (InnerProductSpace.harmonicAt_const _))
  -- the windows
  let A : Ω → Window := fun x => ⟨interior ((nu e j x).outside t), isOpen_interior⟩
  let B : Ω → Window := fun x => ⟨interior (off (e x 0) (nu e j x) t), isOpen_interior⟩
  have hA : ∀ᵐ x ∂P, points (A x) = (nu e j x).outside t := hgen.mono fun x hx => (isOpen_outside hx.2.1 t).interior_eq
  have hoo : ∀ᵐ x ∂P, IsOpen (off (e x 0) (nu e j x) t) := hgen.mono fun x hx => by
    have h1 := (slit_compl_closed hx.2.2.1 hx.2.2.2).isOpen_compl
    exact h1.sdiff (N24_3Fin.hull_trace (hx.2.1 t) (le_refl t)).comp.isClosed
  have hB : ∀ᵐ x ∂P, points (B x) = off (e x 0) (nu e j x) t := hoo.mono fun x hx => hx.interior_eq
  have hsub : ∀ x, off (e x 0) (nu e j x) t ⊆ (nu e j x).outside t := fun x z hz => hz.2
  have hdiff : ∀ᵐ x ∂P, ∃ g, Harmonic (off (e x 0) (nu e j x) t) g ∧
      Represents (gr p h j x - D x) (off (e x 0) (nu e j x) t) g ∧
      Represents (R x - D x) (off (e x 0) (nu e j x) t) fun z => g z - ((nu e j x).mean p t z - θ 1 * p.σ) := by
    filter_upwards [hh, hRr, hmh, hoo] with x h1 h2 h3 h4
    obtain ⟨g, hg1, hg2⟩ := h1
    refine ⟨g, hg1, hg2, fun φ hφ => ?_⟩
    have h5 := hg2 φ hφ
    have h6 := h2 φ (hφ.trans (hsub x))
    have c1 : ContinuousOn g (off (e x 0) (nu e j x) t) := fun z hz => (hg1 z hz).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fun z => (nu e j x).mean p t z - θ 1 * p.σ) (off (e x 0) (nu e j x) t) := fun z hz =>
      (h3 z (hsub x hz)).1.continuousAt.continuousWithinAt
    have e2 : ∫ z, (g z - ((nu e j x).mean p t z - θ 1 * p.σ)) * φ z =
        (∫ z, g z * φ z) - ∫ z, ((nu e j x).mean p t z - θ 1 * p.σ) * φ z := by
      rw [← integral_sub (integrable_mul h4 c1 hφ) (integrable_mul h4 c2 hφ)]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e2, ← h5, ← h6]
    show R x φ - D x φ = (gr p h j x φ - D x φ) - (gr p h j x φ - R x φ)
    ring
  -- the comparison at a rational chart
  have key : ∀ (a : ℚ) (ρ : ℚ), 0 < ρ → ρ ≤ 1 → ∀ᵐ x ∂P,
      MapsTo (bch (nu e j x) t a) (halfDisk ρ) (off (e x 0) (nu e j x) t) → ∀ u ∈ Ioo (0 : ℝ) ρ,
        oddAcross u (hvalue (R x - D x) ∘ bch (nu e j x) t a) := by
    intro a ρ hρ hρ1
    obtain ⟨b, hb, hbe⟩ := exists_brec t a
    have hhm : AEMeasurable (fun x => hist (p := p) (fun _ => t) (frm p θ h e 1 x)) P :=
      ((N21_3Fin.measurable_record_const p.ρ t).comp measurable_fst).comp_aemeasurable (S.law 1).1
    have hfe : ∀ᵐ x ∂P, EqOn (bch (nu e j x) t a) (b (hist (p := p) (fun _ => t) (frm p θ h e 1 x))) H := by
      filter_upwards [hgen] with x hx w hw
      rw [show nu e j x = (e x 1).addIndex (j x 1 - j x 0) from rfl, bch_index hx.1 _ hx.2.1 t a hw]
      exact (hbe _ hx.1 p.ρ w hw).symm
    have H0 : Odd (readSigma P fun x => hist (p := p) (fun _ => t) (frm p θ h e 1 x)) G mΩ P (U := ⊤) R D A B
        (fun x => b (hist (p := p) (fun _ => t) (frm p θ h e 1 x))) ρ := by
      refine ⟨(S.less t).trans hG1, hG2, ae_of_all _ fun x => ⟨interior_mono (hsub x), le_top⟩, ?_, ?_, ?_,
        recorded_read hhm hb, ?_⟩
      · refine ⟨hRg.1, hRg.2.1, fun φ => (hRg.2.2 φ).trans ?_⟩
        filter_upwards [hA] with x hx
        show _ = charGaussian _ (greenCov (points (A x)) φ φ)
        rw [hx]
      · refine ⟨hg.1, hg.2.1, fun φ => (hg.2.2 φ).trans ?_⟩
        filter_upwards [hB] with x hx
        show _ = charGaussian _ (greenCov (points (B x)) φ φ)
        rw [hx]
      · filter_upwards [hdiff, hB, hmh] with x h1 h2 h3
        obtain ⟨g, hg1, -, hg2⟩ := h1
        rw [h2]
        exact ⟨_, fun z hz => (hg1 z hz).sub (h3 z (hsub x hz)), hg2⟩
      · filter_upwards [hA, hgen, hfe] with x h1 h2 h3
        rw [h1]
        exact bankChart_congr (h3.mono inter_subset_left)
          (bch_chart h2.2.1 t a (Rat.cast_pos.2 hρ) (by exact_mod_cast hρ1))
    filter_upwards [odd_of H0, hB, hfe] with x h1 h2 h3 h4 u hu
    rw [h2] at h1
    obtain ⟨v, k1, k2, k3⟩ := h1 (h4.congr (h3.mono inter_subset_left)) u hu
    refine ⟨v, k1, fun w hw => ?_, k3⟩
    rw [k2 hw]
    exact congrArg (hvalue (R x - D x)) (h3 hw.1).symm
  have key' : ∀ᵐ x ∂P, ∀ (a : ℚ) (ρ : ℚ), 0 < ρ → ρ ≤ 1 →
      MapsTo (bch (nu e j x) t a) (halfDisk ρ) (off (e x 0) (nu e j x) t) → ∀ u ∈ Ioo (0 : ℝ) ρ,
        oddAcross u (hvalue (R x - D x) ∘ bch (nu e j x) t a) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    by_cases h1 : 0 < ρ
    · by_cases h2 : ρ ≤ 1
      · filter_upwards [key a ρ h1 h2] with x hx _ _ using hx
      · exact ae_of_all _ fun x _ h3 => absurd h3 h2
    · exact ae_of_all _ fun x h3 => absurd h3 h1
  filter_upwards [key', hdiff, hoo, hgen, hmh] with x h1 h2 h3 h4 h5 φ ρ hρ hmap
  obtain ⟨g, hg1, hg2, hg3⟩ := h2
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (show (0 : ℝ) < min ρ 1 / 2 by positivity)
  have hδ0' : (0 : ℝ) < δ := hδ0
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show φ - (δ : ℝ) / 2 < φ by linarith)
  have hδ1 : (δ : ℝ) < ρ / 2 := hδ.trans_le (by linarith [min_le_left ρ 1])
  have hδ2 : (δ : ℝ) < 1 := hδ.trans_le (by linarith [min_le_right ρ 1])
  have hm : MapsTo (bch (nu e j x) t a) (halfDisk δ) (off (e x 0) (nu e j x) t) := fun w hw => by
    refine hmap _ ⟨add_mem_H hw.1, ?_⟩
    have h6 := mem_ball_zero_iff.1 hw.2
    rw [mem_ball, dist_eq_norm]
    have h7 : ‖((a : ℝ) : ℂ) + w - φ‖ ≤ ‖w‖ + ‖((a - φ : ℝ) : ℂ)‖ := by
      rw [show ((a : ℝ) : ℂ) + w - φ = w + ((a - φ : ℝ) : ℂ) by push_cast; ring]
      exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at h7
    linarith
  have h6 := h1 a δ (by exact_mod_cast hδ0') (by exact_mod_cast hδ2.le) hm
  obtain ⟨u, hu1, hu2⟩ := exists_between (show (δ : ℝ) / 2 < δ by linarith)
  have h7 := odd_lim (h6 u ⟨by linarith, hu2⟩) (x := φ - a) (by rw [abs_of_pos (by linarith)]; linarith)
  have h8 : Tendsto (fun v : ℂ => v - ((a : ℝ) : ℂ)) (𝓝[H] (φ : ℂ)) (𝓝[H] ((φ - a : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Complex.ofReal_sub]
      exact ((by fun_prop : Continuous fun v : ℂ => v - ((a : ℝ) : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      show 0 < (v - ((a : ℝ) : ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hv
  refine (h7.comp h8).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))]
    with v hv hv2
  have h9 := hmap v ⟨hv, hv2⟩
  have h10 : bch (nu e j x) t a (v - ((a : ℝ) : ℂ)) = Complex.exp (Psi (nu e j x) t v) := by
    unfold bch; rw [add_sub_cancel]
  show hvalue (R x - D x) (bch (nu e j x) t a (v - ((a : ℝ) : ℂ))) = _
  rw [h10, N26_2.hvalue_eq h3 (subset_univ _) (fun z hz => (hg1 z hz).sub (h5 z (hsub x hz))) hg3 h9,
    N26_2.hvalue_eq h3 (subset_univ _) hg1 hg2 h9]
  have h11 : (nu e j x).mean p t (Complex.exp (Psi (nu e j x) t v)) = (nu e j x).extMean p t _ :=
    ite_eq_left (ext_Psi h4.2.1 t hv).1
  show g _ - ((nu e j x).mean p t _ - _) = _
  rw [h11]

/-- **Part B.** -/
theorem banks : Banks := fun {Ω} _ {P} {p} {θ} {h} {γ} {e} {j} S t => by
  obtain ⟨D, h1, h2, h3⟩ := S.safe t
  refine ⟨D, h1, h2, h3, S.bank t ?_ (N42_1Fin.readSigma_le (P := P) _) h2 h3⟩
  exact N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)

end IGBlueprint.Lib.N29_8Fin
