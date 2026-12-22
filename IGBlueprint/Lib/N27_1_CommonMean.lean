import IGBlueprint.Lib.N27_1_ProperPicture
import IGBlueprint.Lib.N22_1ExitRecordStop
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N24_3PrescriptionTransport
import IGBlueprint.Lib.N30_2Ker
import InteractingSLE.WangWu.UnboundedComponent

/-! Node 27.1, piece 11/c, first part: under the coupling of the two exit laws the final means of the
two rays agree through the chart. The two records generate the same σ-algebra, so the conditional
characters agree; their phases on the countable family of tests determine the mean fields. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

/-! ### Phases -/

theorem cis_eq_of_fractions {a b : ℝ}
    (h : ∀ n : ℕ, cis (((n : ℝ) + 1)⁻¹ * a) = cis (((n : ℝ) + 1)⁻¹ * b)) : a = b := by
  obtain ⟨n, hn⟩ := exists_nat_gt |a - b|
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : Complex.exp (((((n : ℝ) + 1)⁻¹ * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((((n : ℝ) + 1)⁻¹ * b : ℝ) : ℂ) * Complex.I) := h n
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have h1 : (((((n : ℝ) + 1)⁻¹ * a : ℝ) : ℂ)) * Complex.I =
      (((((n : ℝ) + 1)⁻¹ * b + (j : ℝ) * (2 * π) : ℝ) : ℂ)) * Complex.I := by
    rw [hj]
    push_cast
    ring
  have h2 : ((n : ℝ) + 1)⁻¹ * a = ((n : ℝ) + 1)⁻¹ * b + (j : ℝ) * (2 * π) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have h3 : a - b = ((n : ℝ) + 1) * ((j : ℝ) * (2 * π)) := by
    have h4 := congrArg (fun t : ℝ => ((n : ℝ) + 1) * t) h2
    simp only [mul_add] at h4
    rw [mul_inv_cancel_left₀ h0.ne', mul_inv_cancel_left₀ h0.ne'] at h4
    linarith
  have hj0 : j = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h5 : (1 : ℝ) ≤ |(j : ℝ)| * (2 * π) := by nlinarith [Real.pi_gt_three]
    have h6 : |a - b| = ((n : ℝ) + 1) * (|(j : ℝ)| * (2 * π)) := by
      rw [h3, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos Real.two_pi_pos]
    have h7 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * (|(j : ℝ)| * (2 * π)) :=
      mul_le_mul_of_nonneg_left h5 h0.le
    linarith
  rw [hj0] at h3
  simp only [Int.cast_zero, zero_mul, mul_zero] at h3
  linarith

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis]
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

theorem charGaussian_split (a v : ℝ) :
    charGaussian a v = cis a * ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  simp only [charGaussian, cis]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_of_char {a b r v w : ℝ}
    (h : charGaussian a v = cis r * charGaussian b w) : cis a = cis (b + r) := by
  rw [charGaussian_split, charGaussian_split] at h
  have hn : ∀ t : ℝ, ‖cis t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  have h1 : Real.exp (-v / 2) = Real.exp (-w / 2) := by
    have h2 := congrArg norm h
    rw [norm_mul, norm_mul, norm_mul, hn, hn, hn, one_mul, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp] at h2
    exact h2
  rw [h1, ← mul_assoc] at h
  have h2 : ((Real.exp (-w / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [add_comm, cis_add']
  exact mul_right_cancel₀ h2 h

/-! ### Conditional characters through a projection -/

/-- The conditional characters of a law read through a projection onto it. -/
theorem green_pull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {p : Ω → ExitPair U} (hp : Measurable p) {S : ExitPair U → ℝ × PlaneRay}
    (hS : AEMeasurable S (P.map p)) {N : ExitPair U → Fld U} {A : ExitPair U → Set ℂ}
    (hG : GreenGiven (P.map p) (readSigma (P.map p) S) Prod.snd N A) (φ : Test U) :
    condExp (readSigma P (S ∘ p)) P (fun ω => cis ((p ω).2 φ)) =ᵐ[P]
      fun ω => charGaussian (N (p ω) φ) (greenCov (A (p ω)) φ φ) := by
  haveI : IsProbabilityMeasure (P.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hK := N21_2.given_condDistrib hS
    (measurable_snd.aemeasurable : AEMeasurable (Prod.snd : ExitPair U → Fld U) (P.map p))
  have hf : Measurable fun h : Fld U => cis (h φ) :=
    N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)
  have hb : ∀ h : Fld U, ‖cis (h φ)‖ ≤ 1 := fun h => (Complex.norm_exp_ofReal_mul_I _).le
  have h1 := condExp_readSigma_given_ae hK hf hb
  have h2 := condExp_readSigma_given_ae (N21_2.given_pullback hp.aemeasurable _ hK) hf hb
  have h3 : ∀ᵐ x ∂P.map p, charGaussian (N x φ) (greenCov (A x) φ φ) =
      ∫ y, cis (y φ) ∂(condDistrib (Prod.snd : ExitPair U → Fld U) S (P.map p)) (S x) :=
    (hG.2.2 φ).symm.trans h1
  filter_upwards [h2, ae_of_ae_map hp.aemeasurable h3] with ω h4 h5
  exact h4.trans h5.symm

/-- The full exit clock is an exit stop. -/
theorem exitStop_exit {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)} {p : Seed}
    (hJ : ExitPrescription p m V J) : exitStop V J (fun e => e.exitTime V) := by
  haveI : IsProbabilityMeasure J := hJ.1.1
  have hc := exit_continuous hJ
  exact ⟨exit_time_recordStop (ae_ray_of_pair hc (hc.and (hJ.2.1.mono fun _ h => h.1))),
    ae_of_all _ fun _ => le_rfl⟩

/-! ### The common mean field -/

section
variable {k : ℝ} {m : ℂ → ℝ} {c : InteriorChart} {B : Window}
  {P : Measure (ExitPair c.U × ExitPair c.V)}
  {J₁ : Measure (ExitPair c.U)} {J₂ : Measure (ExitPair c.V)}

theorem common_field (hc : c.good) (h1 : P.map Prod.fst = J₁) (h2 : P.map Prod.snd = J₂)
    (hJ₁ : ExitPrescription (Seed.flow k 0 0) m B J₁)
    (hJ₂ : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B) J₂)
    (hw : ∀ᵐ x ∂P, x.2.2 = c.write k x.1.2)
    (h12 : Recovers P (fun x => x.1.1) (fun x => x.2.1))
    (h21 : Recovers P (fun x => x.2.1) (fun x => x.1.1)) :
    ∃ (N₁ : ExitPair c.U → Fld c.U) (N₂ : ExitPair c.V → Fld c.V),
      (∀ᵐ x ∂J₁, x.1.grounded (Seed.flow k 0 0) m (x.1.exitTime B) (N₁ x)) ∧
      (∀ᵐ x ∂J₂, x.1.grounded (Seed.flow k 0 0) (c.imageMean k m)
        (x.1.exitTime (c.image B)) (N₂ x)) ∧
      ∀ᵐ x ∂P, N₂ x.2 = c.write k (N₁ x.1) := by
  subst h1
  subst h2
  haveI hp1 : IsProbabilityMeasure (P.map (Prod.fst : ExitPair c.U × ExitPair c.V → _)) := hJ₁.1.1
  haveI hp2 : IsProbabilityMeasure (P.map (Prod.snd : ExitPair c.U × ExitPair c.V → _)) := hJ₂.1.1
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hp1
  have s1 := exitStop_exit hJ₁
  have s2 := exitStop_exit hJ₂
  obtain ⟨N₁, hN₁, hG₁⟩ := hJ₁.2.2 _ s1
  obtain ⟨N₂, hN₂, hG₂⟩ := hJ₂.2.2 _ s2
  refine ⟨N₁, N₂, hN₁, hN₂, ?_⟩
  let S₁ : ExitPair c.U → ℝ × PlaneRay := fun x => (x.1.exitTime B, x.1.absolute (x.1.exitTime B))
  let S₂ : ExitPair c.V → ℝ × PlaneRay := fun x =>
    (x.1.exitTime (c.image B), x.1.absolute (x.1.exitTime (c.image B)))
  have hR₁ : AEMeasurable S₁ (P.map Prod.fst) :=
    aemeasurable_oldObs (τ := fun e => e.exitTime B) (exit_continuous hJ₁) s1.1.1
  have hR₂ : AEMeasurable S₂ (P.map Prod.snd) :=
    aemeasurable_oldObs (τ := fun e => e.exitTime (c.image B)) (exit_continuous hJ₂) s2.1.1
  have f1 : ∀ᵐ x ∂P.map (Prod.fst : ExitPair c.U × ExitPair c.V → _),
      S₁ x = (x.1.exitTime B, x.1) :=
    hJ₁.2.1.mono fun x hx => Prod.ext rfl hx.1.2.2
  have f2 : ∀ᵐ x ∂P.map (Prod.snd : ExitPair c.U × ExitPair c.V → _),
      S₂ x = (x.1.exitTime (c.image B), x.1) :=
    hJ₂.2.1.mono fun x hx => Prod.ext rfl hx.1.2.2
  have hfull₁ : ∀ᵐ x ∂P, S₁ x.1 = (x.1.1.exitTime B, x.1.1) :=
    ae_of_ae_map measurable_fst.aemeasurable f1
  have hfull₂ : ∀ᵐ x ∂P, S₂ x.2 = (x.2.1.exitTime (c.image B), x.2.1) :=
    ae_of_ae_map measurable_snd.aemeasurable f2
  obtain ⟨-, F, hF, hFe⟩ := h12
  obtain ⟨-, F', hF', hFe'⟩ := h21
  have hFe : ∀ᵐ x ∂P, F x.1.1 = x.2.1 := hFe
  have hFe' : ∀ᵐ x ∂P, F' x.2.1 = x.1.1 := hFe'
  obtain ⟨T₁, hT₁, t1⟩ := s1.1.1
  obtain ⟨T₂, hT₂, t2⟩ := s2.1.1
  have t1' : ∀ᵐ x ∂P.map (Prod.fst : ExitPair c.U × ExitPair c.V → _), x.1.exitTime B = T₁ x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable t1
  have t2' : ∀ᵐ x ∂P.map (Prod.snd : ExitPair c.U × ExitPair c.V → _),
      x.1.exitTime (c.image B) = T₂ x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable t2
  have e1 : ∀ᵐ x ∂P, x.1.1.exitTime B = T₁ x.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable t1'
  have e2 : ∀ᵐ x ∂P, x.2.1.exitTime (c.image B) = T₂ x.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable t2'
  have hσ : readSigma P (S₁ ∘ Prod.fst) = readSigma P (S₂ ∘ Prod.snd) := by
    refine N24_3.chart_record_readSigma_eq
      (f := fun y : ℝ × PlaneRay => (T₂ (F y.2), F y.2))
      (g := fun y : ℝ × PlaneRay => (T₁ (F' y.2), F' y.2)) ?_ ?_ ?_ ?_
    · exact (hT₂.comp (hF.comp measurable_snd)).prodMk (hF.comp measurable_snd)
    · exact (hT₁.comp (hF'.comp measurable_snd)).prodMk (hF'.comp measurable_snd)
    · filter_upwards [hfull₁, hfull₂, hFe, e2] with x a1 a2 a3 a4
      show S₂ x.2 = (T₂ (F (S₁ x.1).2), F (S₁ x.1).2)
      rw [a1, a2]
      show (x.2.1.exitTime (c.image B), x.2.1) = (T₂ (F x.1.1), F x.1.1)
      rw [a3, ← a4]
    · filter_upwards [hfull₁, hfull₂, hFe', e1] with x a1 a2 a3 a4
      show S₁ x.1 = (T₁ (F' (S₂ x.2).2), F' (S₂ x.2).2)
      rw [a1, a2]
      show (x.1.1.exitTime B, x.1.1) = (T₁ (F' x.2.1), F' x.2.1)
      rw [a3, ← a4]
  have key : ∀ φ : Test c.V, ∀ᵐ x ∂P, cis (N₂ x.2 φ) = cis (c.write k (N₁ x.1) φ) := by
    intro φ
    have g1 := green_pull (P := P) (p := Prod.fst) measurable_fst (S := S₁) hR₁ hG₁
      (SupercriticalConformalCovariance.confPushTest (N24_3.chart_bijections hc).2 φ)
    have g2 := green_pull (P := P) (p := Prod.snd) measurable_snd (S := S₂) hR₂ hG₂ φ
    rw [hσ] at g1
    have h0 : (fun x : ExitPair c.U × ExitPair c.V => cis (x.2.2 φ)) =ᵐ[P]
        cis (∫ z, (-chi k * c.a z) * φ z) • fun x : ExitPair c.U × ExitPair c.V =>
          cis (x.1.2 (SupercriticalConformalCovariance.confPushTest (N24_3.chart_bijections hc).2 φ)) := by
      filter_upwards [hw] with x hx
      rw [hx, N24_3.chart_write_apply hc, add_comm, cis_add']
      rfl
    have g3 := (condExp_congr_ae (m := readSigma P (S₂ ∘ Prod.snd)) h0).trans
      (condExp_smul (cis (∫ z, (-chi k * c.a z) * φ z)) _ (readSigma P (S₂ ∘ Prod.snd)))
    filter_upwards [g1, g2, g3] with x k1 k2 k3
    have h : charGaussian (N₂ x.2 φ)
          (greenCov (points c.V \ x.2.1.trace (x.2.1.exitTime (c.image B))) φ φ) =
        cis (∫ z, (-chi k * c.a z) * φ z) *
          charGaussian (N₁ x.1 (SupercriticalConformalCovariance.confPushTest (N24_3.chart_bijections hc).2 φ))
            (greenCov (points c.U \ x.1.1.trace (x.1.1.exitTime B))
              (SupercriticalConformalCovariance.confPushTest (N24_3.chart_bijections hc).2 φ)
              (SupercriticalConformalCovariance.confPushTest (N24_3.chart_bijections hc).2 φ)) :=
      k2.symm.trans (k3.trans (congrArg (cis (∫ z, (-chi k * c.a z) * φ z) * ·) k1))
    rw [N24_3.chart_write_apply hc]
    exact phase_of_char h
  have hall : ∀ᵐ x ∂P, ∀ (d : CoordJ) (n : ℕ),
      cis (N₂ x.2 (((n : ℝ) + 1)⁻¹ • comb c.V d)) =
        cis (c.write k (N₁ x.1) (((n : ℝ) + 1)⁻¹ • comb c.V d)) :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun n => key _
  filter_upwards [hall] with x hx
  apply injective_pairJ c.V
  funext d
  show N₂ x.2 (comb c.V d) = c.write k (N₁ x.1) (comb c.V d)
  refine cis_eq_of_fractions fun n => ?_
  have h := hx d n
  rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h

/-! ### The harmonic representatives -/

theorem height_of_fields (hc : c.good) {e₁ e₂ : PlaneRay} {T₁ T₂ : ℝ} {M₁ N₁ : Fld c.U}
    {M₂ N₂ : Fld c.V} (r1 : ReadsFinal k c.U (T₁, e₁.absolute T₁) M₁)
    (r2 : ReadsFinal k c.V (T₂, e₂.absolute T₂) M₂)
    (a1 : e₁.grounded (Seed.flow k 0 0) m T₁ M₁) (b1 : e₁.grounded (Seed.flow k 0 0) m T₁ N₁)
    (a2 : e₂.grounded (Seed.flow k 0 0) (c.imageMean k m) T₂ M₂)
    (b2 : e₂.grounded (Seed.flow k 0 0) (c.imageMean k m) T₂ N₂)
    (hN : N₂ = c.write k N₁)
    (himg : c.g '' (points c.V \ e₂.trace T₂) = points c.U \ e₁.trace T₁) :
    ∀ z ∈ points c.V \ e₂.trace T₂,
      hvalue M₂ z = hvalue M₁ (c.g z) - chi k * c.a z := by
  have t1 : (e₁.absolute T₁).trace T₁ = e₁.trace T₁ := by rw [N22_1.trace_absolute, min_self]
  have t2 : (e₂.absolute T₂).trace T₂ = e₂.trace T₂ := by rw [N22_1.trace_absolute, min_self]
  have k1 : IsCompact (e₁.trace T₁) := by rw [← t1]; exact r1.1.2.1
  have k2 : IsCompact (e₂.trace T₂) := by rw [← t2]; exact r2.1.2.1
  have s1 : e₁.trace T₁ ⊆ points c.U := by rw [← t1]; exact r1.1.2.2.1
  have s2 : e₂.trace T₂ ⊆ points c.V := by rw [← t2]; exact r2.1.2.2.1
  have p1 : points (cutResidual c.U (T₁, e₁.absolute T₁)) = points c.U \ e₁.trace T₁ := by
    show interior (points c.U \ (e₁.absolute T₁).trace T₁) = _
    rw [t1]
    exact (c.U.isOpen.sdiff k1.isClosed).interior_eq
  have H1 : Harmonic (points c.U \ e₁.trace T₁) (hvalue M₁) := by rw [← p1]; exact r1.2.2.1
  have R1 : Represents M₁ (points c.U \ e₁.trace T₁) (hvalue M₁) := by
    rw [← p1]; exact r1.2.2.2.1
  have ho : IsOpen (points c.V \ e₂.trace T₂) := c.V.isOpen.sdiff k2.isClosed
  have hbij := (N24_3.chart_bijections hc).2
  have hmaps : MapsTo c.g (points c.V \ e₂.trace T₂) (points c.U \ e₁.trace T₁) :=
    fun z hz => himg.subset (mem_image_of_mem c.g hz)
  have Hg : Harmonic (points c.V \ e₂.trace T₂) (fun z => hvalue M₁ (c.g z)) := fun z hz =>
    N4_1.harmonicAt_comp (H1 _ (hmaps hz)) (hbij.1.analyticAt (c.V.isOpen.mem_nhds hz.1))
  have Ha : Harmonic (points c.V \ e₂.trace T₂) (fun z => chi k * c.a z) := fun z hz =>
    (N4_1.harmonicOnNhd_lift c.V.isOpen hbij.1 hc.2.2.2.2.2.2 z hz.1).const_smul (c := chi k)
  have Hd : Harmonic (points c.V \ e₂.trace T₂)
      (fun z => hvalue M₁ (c.g z) - chi k * c.a z) := fun z hz => (Hg z hz).sub (Ha z hz)
  have Rd : Represents M₂ (points c.V \ e₂.trace T₂)
      (fun z => hvalue M₁ (c.g z) - chi k * c.a z) := by
    intro φ hφ
    have hψ : tsupport (SupercriticalConformalCovariance.confPushTest hbij φ) ⊆ points c.U \ e₁.trace T₁ :=
      (InteractingSLE.WangWu.tsupport_confPushTest_subset hbij φ).trans
        ((image_mono hφ).trans himg.subset)
    have q1 : c.write k N₁ φ =
        N₁ (SupercriticalConformalCovariance.confPushTest hbij φ) + ∫ z, (-chi k * c.a z) * φ z :=
      N24_3.chart_write_apply hc k N₁ φ
    have q2 : N₁ (SupercriticalConformalCovariance.confPushTest hbij φ) = ∫ z, hvalue M₁ (c.g z) * φ z := by
      rw [← grounded_agree k1 s1 a1 b1 hψ, R1 _ hψ]
      exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hbij φ (hvalue M₁)
    have i1 : Integrable fun z => hvalue M₁ (c.g z) * φ z :=
      N30_2Ker.integrable_mul_test Hg φ hφ
    have i2 : Integrable fun z => (-chi k * c.a z) * φ z := by
      refine (N30_2Ker.integrable_mul_test Ha φ hφ).neg.congr (ae_of_all _ fun z => ?_)
      show -(chi k * c.a z * φ z) = (-chi k * c.a z) * φ z
      ring
    rw [grounded_agree k2 s2 a2 b2 hφ, hN, q1, q2, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show hvalue M₁ (c.g z) * φ z + (-chi k * c.a z) * φ z =
      (hvalue M₁ (c.g z) - chi k * c.a z) * φ z
    ring
  exact fun z hz => (hvalue_of_rep ho diff_subset Hd Rd).2.2 hz

/-- Under the coupling the final heights are the same function read through the chart. -/
theorem common_height (hc : c.good) (hm : properData c.U m)
    (h1 : P.map Prod.fst = J₁) (h2 : P.map Prod.snd = J₂)
    (hJ₁ : ExitPrescription (Seed.flow k 0 0) m B J₁)
    (hJ₂ : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B) J₂)
    (hw : ∀ᵐ x ∂P, x.2.2 = c.write k x.1.2)
    (h12 : Recovers P (fun x => x.1.1) (fun x => x.2.1))
    (h21 : Recovers P (fun x => x.2.1) (fun x => x.1.1))
    {M₁ : ExitPair c.U → Fld c.U} {M₂ : ExitPair c.V → Fld c.V}
    (hM₁ : ∀ᵐ x ∂J₁, actualMean k m (fun e => e.exitTime B) x (M₁ x) ∧
      ReadsFinal k c.U (oldObs (fun e => e.exitTime B) x) (M₁ x))
    (hM₂ : ∀ᵐ x ∂J₂, actualMean k (c.imageMean k m) (fun e => e.exitTime (c.image B)) x (M₂ x) ∧
      ReadsFinal k c.V (oldObs (fun e => e.exitTime (c.image B)) x) (M₂ x)) :
    ∀ᵐ x ∂P,
      c.g '' (points c.V \ x.2.1.trace (x.2.1.exitTime (c.image B))) =
        points c.U \ x.1.1.trace (x.1.1.exitTime B) →
      ∀ z ∈ points c.V \ x.2.1.trace (x.2.1.exitTime (c.image B)),
        hvalue (M₂ x.2) z = hvalue (M₁ x.1) (c.g z) - chi k * c.a z := by
  obtain ⟨N₁, N₂, n1, n2, hN⟩ := common_field hc h1 h2 hJ₁ hJ₂ hw h12 h21
  have hm' := N24_3.image_properData hc hm k
  have w1 := hM₁.and n1
  have w2 := hM₂.and n2
  rw [← h1] at w1
  rw [← h2] at w2
  filter_upwards [hN, ae_of_ae_map measurable_fst.aemeasurable w1,
    ae_of_ae_map measurable_snd.aemeasurable w2] with x hx k1 k2 himg
  have a1 : x.1.1.grounded (Seed.flow k 0 0) m (x.1.1.exitTime B) (M₁ x.1) := by
    simpa only [actualMean, if_neg hm.2.2.2.1] using k1.1.1
  have a2 : x.2.1.grounded (Seed.flow k 0 0) (c.imageMean k m) (x.2.1.exitTime (c.image B))
      (M₂ x.2) := by
    simpa only [actualMean, if_neg hm'.2.2.2.1] using k2.1.1
  exact height_of_fields hc k1.1.2 k2.1.2 a1 k1.2 a2 k2.2 hx himg

end

end Items

end IGBlueprint.Lib.N27_1.Q025
