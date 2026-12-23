import IGBlueprint.Lib.N34_4MovingTest
import IGBlueprint.Lib.N34_4PushCov

/-!
The Gaussian identity on the disk at a test that depends on the walls (node 34.4).
-/

open MeasureTheory Set Filter Topology Function TopologicalSpace
open scoped Distributions Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance

/-- The identity of set integrals for a fixed test, valid for the sets of walls in `E`, holds
for a test and a drift which are measurable functions of the walls. -/
theorem moving_gauss {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (J : Measure Ω) [IsFiniteMeasure J] (F : Ω → W) (hF : AEMeasurable F J)
    (X M : Ω → PlaneField) (hX : AEMeasurable X J) (hM : AEMeasurable M J)
    (V : Ω → Window) (b : Ω → ℂ) (hb : AEStronglyMeasurable b J) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (K : Compacts ℂ) (E : Set W) (hE : MeasurableSet E)
    (hV : ∀ᵐ x ∂J, F x ∈ E → (K : Set ℂ) ⊆ points (V x) ∧ ZBAdmissible (V x))
    (hvm : ∀ p : 𝓓^{⊤}_{K}(ℂ, ℝ), AEMeasurable
      (fun x => greenCov (points (V x)) (planeTest K p) (planeTest K p)) (J.restrict (F ⁻¹' E)))
    (hv0 : ∀ᵐ x ∂J, F x ∈ E → ∀ p : 𝓓^{⊤}_{K}(ℂ, ℝ),
      0 ≤ greenCov (points (V x)) (planeTest K p) (planeTest K p))
    (h : ∀ p : 𝓓^{⊤}_{K}(ℂ, ℝ), ∀ A : Set W, MeasurableSet A → A ⊆ E →
      ∫ x in F ⁻¹' A, cis (X x (planeTest K p)) * b x ∂J
        = ∫ x in F ⁻¹' A, charGaussian (M x (planeTest K p))
            (greenCov (points (V x)) (planeTest K p) (planeTest K p)) * b x ∂J)
    (τ : W → 𝓓^{⊤}_{K}(ℂ, ℝ)) [MeasurableSpace (𝓓^{⊤}_{K}(ℂ, ℝ))]
    [BorelSpace (𝓓^{⊤}_{K}(ℂ, ℝ))] (hτ : Measurable τ) (c : W → ℝ) (hc : Measurable c)
    (A : Set W) (hA : MeasurableSet A) (hAE : A ⊆ E) :
    ∫ x in F ⁻¹' A, cis (X x (planeTest K (τ (F x))) + c (F x)) * b x ∂J
      = ∫ x in F ⁻¹' A, charGaussian (M x (planeTest K (τ (F x))) + c (F x))
          (greenCov (points (V x)) (planeTest K (τ (F x))) (planeTest K (τ (F x)))) * b x ∂J := by
  set F' := hF.mk F with hF'
  have hm : Measurable F' := hF.measurable_mk
  have e : F =ᵐ[J] F' := hF.ae_eq_mk
  have hs : ∀ B : Set W, (F ⁻¹' B : Set Ω) =ᵐ[J] (F' ⁻¹' B : Set Ω) := fun B => by
    filter_upwards [e] with x hx
    change (F x ∈ B) = (F' x ∈ B)
    rw [hx]
  set μ := J.restrict (F' ⁻¹' E) with hμ
  have hJ : J.restrict (F ⁻¹' E) = μ := Measure.restrict_congr_set (hs E)
  have hμae : ∀ {q : Ω → Prop}, (∀ᵐ x ∂J, F x ∈ E → q x) → ∀ᵐ x ∂μ, q x := by
    intro q hq
    rw [hμ, ae_restrict_iff' (hm hE)]
    filter_upwards [hq, e] with x hx he hxE
    exact hx (by rw [he]; exact hxE)
  have hres : ∀ B : Set W, MeasurableSet B → B ⊆ E →
      μ.restrict (F' ⁻¹' B) = J.restrict (F ⁻¹' B) := by
    intro B hB hBE
    rw [hμ, Measure.restrict_restrict (hm hB),
      inter_eq_left.mpr (preimage_mono hBE)]
    exact (Measure.restrict_congr_set (hs B)).symm
  let f : 𝓓^{⊤}_{K}(ℂ, ℝ) × ℝ → Ω → ℂ := fun p x =>
    cis (X x (planeTest K p.1) + p.2) * b x
  let g : 𝓓^{⊤}_{K}(ℂ, ℝ) × ℝ → Ω → ℂ := fun p x =>
    charGaussian (M x (planeTest K p.1) + p.2)
      (greenCov (points (V x)) (planeTest K p.1) (planeTest K p.1)) * b x
  have hcis : ∀ u v : ℝ, cis (u + v) = cis u * cis v := fun u v => by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hchar : ∀ m r v : ℝ, charGaussian (m + r) v = charGaussian m v * cis r := fun m r v => by
    unfold charGaussian cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hev : ∀ φ : PlaneTest, Measurable fun Y : PlaneField => Y φ := fun φ =>
    (measurable_pi_apply φ).comp (comap_measurable _)
  have hbμ : AEStronglyMeasurable b μ := hb.restrict
  have hXμ : AEMeasurable X μ := hX.restrict
  have hMμ : AEMeasurable M μ := hM.restrict
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hfm : ∀ p, AEStronglyMeasurable (f p) μ := fun p => by
    have h1 : AEMeasurable (fun x => X x (planeTest K p.1) + p.2) μ :=
      ((hev _).comp_aemeasurable hXμ).add_const _
    exact (hcisc.measurable.comp_aemeasurable h1).aestronglyMeasurable.mul hbμ
  have hgm : ∀ p, AEStronglyMeasurable (g p) μ := fun p => by
    have h1 : AEMeasurable (fun x => M x (planeTest K p.1) + p.2) μ :=
      ((hev _).comp_aemeasurable hMμ).add_const _
    have h2 := hvm p.1
    rw [hJ] at h2
    have h3 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
      unfold charGaussian; fun_prop
    exact (h3.measurable.comp_aemeasurable (h1.prodMk h2)).aestronglyMeasurable.mul hbμ
  have hncis : ∀ u, ‖cis u‖ = 1 := fun u => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I u
  have hfb : ∀ᵐ x ∂μ, ∀ p, ‖f p x‖ ≤ 1 := Eventually.of_forall fun x p => by
    simp only [f, norm_mul, hncis, one_mul]
    exact hb1 x
  have hgb : ∀ᵐ x ∂μ, ∀ p, ‖g p x‖ ≤ 1 := by
    refine (hμae hv0).mono fun x hx p => ?_
    have h1 : ‖charGaussian (M x (planeTest K p.1) + p.2)
        (greenCov (points (V x)) (planeTest K p.1) (planeTest K p.1))‖ ≤ 1 := by
      unfold charGaussian
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have := hx p.1
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.div_ofNat_re]
      linarith
    simp only [g, norm_mul]
    refine (mul_le_mul h1 (hb1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hXc : ∀ Y : PlaneField,
      Continuous fun p : 𝓓^{⊤}_{K}(ℂ, ℝ) => Y (planeTest K p) := fun Y =>
    Y.continuous.comp (TestFunction.continuous_ofSupportedIn (subset_univ _))
  have hfc : ∀ᵐ x ∂μ, Continuous fun p => f p x := Eventually.of_forall fun x =>
    (hcisc.comp (((hXc (X x)).comp continuous_fst).add continuous_snd)).mul continuous_const
  have hgc : ∀ᵐ x ∂μ, Continuous fun p => g p x := by
    refine (hμae hV).mono fun x hx => ?_
    have h3 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
      unfold charGaussian; fun_prop
    exact (h3.comp ((((hXc (M x)).comp continuous_fst).add continuous_snd).prodMk
      ((continuous_greenCov_supported hx.2 K hx.1).comp continuous_fst))).mul continuous_const
  have hfg : ∀ p, ∀ B : Set W, MeasurableSet B →
      ∫ x in F' ⁻¹' B, f p x ∂μ = ∫ x in F' ⁻¹' B, g p x ∂μ := by
    intro p B hB
    have hBE : MeasurableSet (B ∩ E) := hB.inter hE
    have h0 : μ.restrict (F' ⁻¹' B) = μ.restrict (F' ⁻¹' (B ∩ E)) := by
      rw [hμ, Measure.restrict_restrict (hm hB), Measure.restrict_restrict (hm hBE),
        preimage_inter, inter_assoc, inter_self]
    rw [h0, hres _ hBE inter_subset_right]
    simp only [f, g, hcis, hchar, mul_right_comm _ (cis p.2)]
    rw [integral_mul_const, integral_mul_const, h p.1 _ hBE inter_subset_right]
  have key := setIntegral_moving_measurable μ F' hm (fun w => (τ w, c w)) (hτ.prodMk hc)
    f g hfm hgm 1 hfb hgb hfc hgc hfg A hA
  rw [hres A hA hAE] at key
  have hr : ∀ᵐ x ∂J.restrict (F ⁻¹' A), F x = F' x := ae_restrict_of_ae e
  have e1 : ∫ x in F ⁻¹' A, cis (X x (planeTest K (τ (F x))) + c (F x)) * b x ∂J
      = ∫ x in F ⁻¹' A, f (τ (F' x), c (F' x)) x ∂J :=
    integral_congr_ae (hr.mono fun x hx => by simp only [f, hx])
  have e2 : ∫ x in F ⁻¹' A, charGaussian (M x (planeTest K (τ (F x))) + c (F x))
        (greenCov (points (V x)) (planeTest K (τ (F x))) (planeTest K (τ (F x)))) * b x ∂J
      = ∫ x in F ⁻¹' A, g (τ (F' x), c (F' x)) x ∂J :=
    integral_congr_ae (hr.mono fun x hx => by simp only [g, hx])
  rw [e1, e2]
  exact key

/-- An identity of set integrals that holds on each piece of a countable cover of the walls
holds everywhere. -/
theorem setIntegral_of_pieces {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (J : Measure Ω) [IsFiniteMeasure J] (F : Ω → W) (hF : AEMeasurable F J)
    (f g : Ω → ℂ) (hf : Integrable f J) (hg : Integrable g J)
    (E : ℕ → Set W) (hE : ∀ n, MeasurableSet (E n)) (hcov : ∀ᵐ x ∂J, ∃ n, F x ∈ E n)
    (h : ∀ n, ∀ A : Set W, MeasurableSet A → A ⊆ E n →
      ∫ x in F ⁻¹' A, f x ∂J = ∫ x in F ⁻¹' A, g x ∂J)
    (A : Set W) (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A, f x ∂J = ∫ x in F ⁻¹' A, g x ∂J := by
  set F' := hF.mk F with hF'
  have hm : Measurable F' := hF.measurable_mk
  have e : F =ᵐ[J] F' := hF.ae_eq_mk
  have hs : ∀ B : Set W, (F ⁻¹' B : Set Ω) =ᵐ[J] (F' ⁻¹' B : Set Ω) := fun B => by
    filter_upwards [e] with x hx
    change (F x ∈ B) = (F' x ∈ B)
    rw [hx]
  set D := fun n => A ∩ disjointed E n with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n => hA.inter (MeasurableSet.disjointed hE n)
  have hDE : ∀ n, D n ⊆ E n := fun n => inter_subset_right.trans (disjointed_subset E n)
  have hU : (F ⁻¹' A : Set Ω) =ᵐ[J] ⋃ n, F' ⁻¹' D n := by
    filter_upwards [e, hcov] with x hx hn
    have hn' : F' x ∈ ⋃ n, disjointed E n := by
      rw [iUnion_disjointed, mem_iUnion, ← hx]
      exact hn
    obtain ⟨n, hn⟩ := mem_iUnion.mp hn'
    refine propext ⟨fun hxA => ?_, fun hxU => ?_⟩
    · refine mem_iUnion.mpr ⟨n, ?_, hn⟩
      rw [← hx]
      exact hxA
    · obtain ⟨m, hm'⟩ := mem_iUnion.mp hxU
      change F x ∈ A
      rw [hx]
      exact hm'.1
  have hdis : Pairwise (Disjoint on fun n => F' ⁻¹' D n) := fun m n hmn =>
    ((disjoint_disjointed E hmn).mono inter_subset_right inter_subset_right).preimage F'
  have hsum : ∀ u : Ω → ℂ, Integrable u J →
      ∫ x in F ⁻¹' A, u x ∂J = ∑' n, ∫ x in F ⁻¹' D n, u x ∂J := by
    intro u hu
    rw [setIntegral_congr_set hU,
      integral_iUnion (fun n => hm (hDm n)) hdis hu.integrableOn]
    exact tsum_congr fun n => (setIntegral_congr_set (hs (D n))).symm
  rw [hsum f hf, hsum g hg]
  exact tsum_congr fun n => h n (D n) (hDm n) (hDE n)

end IGBlueprint.Lib.N34_4
