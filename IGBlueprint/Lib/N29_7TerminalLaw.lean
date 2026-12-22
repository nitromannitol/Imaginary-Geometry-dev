import IGBlueprint.Lib.N29_7Marginals
import IGBlueprint.Lib.N29_7TerminalMeanConv
import IGBlueprint.Lib.N29_7TerminalGreen
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical NNReal

/-! Node 29.7, terminal field: given the whole ground ray, the field is a free field on the
slit plane with a harmonic mean. -/
namespace IGBlueprint.Lib.N29_7.Setup
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric InteractingSLE.GFF
open N29_7.Marginals

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {h : Ω → PlaneField}

theorem cut_law {t₀ : ℝ} {g : Ω → Ray} (hp : p.good) (hk : p.q < 4) (hg : OneRay p P t₀ h g) :
    ∃ G : Ω → Cont, Measurable G ∧ ∃ H : Ω → PlaneField, Measurable H ∧
    ∃ K : Kernel Cont PlaneField, IsMarkovKernel K ∧ Given P G H K ∧
    (∀ φ : PlaneTest, ∀ᵐ x ∂P, ∃ μ : ℝ, (K (G x)).map (fun y => y φ)
        = gaussianReal μ (greenCov (slitSet (G x).1) φ φ).toNNReal) ∧
    ∀ᵐ x ∂P,
      (g x).ground = (G x).1.sequence ∧ recover (g x).ground = (G x).1 ∧
      H x = shift (h x) (t₀ * p.σ + ((g x).groundIndex : ℝ) * p.r) ∧
      Slit p t₀ (G x).1.sequence = slitSet (G x).1 ∧ N29_1.TipProps (G x).1 ∧
      (G x).1.generated ∧
      ∃ m : ℂ → ℝ, Harmonic (slitSet (G x).1) m ∧
        GFF (K (G x)) (restrictField (win (slitSet (G x).1))) (fun z => m z + t₀ * p.σ) ∧
        ∀ ψ : PlaneTest, tsupport ψ ⊆ slitSet (G x).1 → (K (G x)).map (fun y => y ψ)
          = gaussianReal (∫ z, (m z + t₀ * p.σ) * ψ z)
            (greenCov (slitSet (G x).1) ψ ψ).toNNReal := by
  have : IsProbabilityMeasure P := hg.prob
  obtain ⟨G, hG, H, hH, b, hb, hcond, hae⟩ :=
    mean_limit hp hk hg (N29_7.finiteCuts_one hp hk hg)
  refine ⟨G, hG, H, hH, condDistrib H G P, inferInstance, N21_2.given_condDistrib hG.aemeasurable hH.aemeasurable, ?_⟩
  set K := condDistrib H G P with hKdef
  have hK : Given P G H K := N21_2.given_condDistrib hG.aemeasurable hH.aemeasurable
  have key (φ : PlaneTest) : ∀ᵐ x ∂P, ∃ μ,
      Tendsto (fun n => b n (cut n (G x)).1 φ) atTop (𝓝 μ) ∧
      (K (G x)).map (fun y => y φ)
        = gaussianReal μ (greenCov (slitSet (G x).1) φ φ).toNNReal := by
    have hcutG (n : ℕ) : Measurable (cut n ∘ G) := (measurable_cut n).comp hG
    set v : ℕ → Ω → ℝ := fun n x => max (greenCov ((G x).1.outside n) φ φ) 0 with hvdef
    set w : Ω → ℝ := fun x => max (greenCov (slitSet (G x).1) φ φ) 0 with hwdef
    have hint (c : ℝ) : Integrable (fun x => cis (c * H x φ)) P :=
      Integrable.of_bound (continuous_cis.measurable.comp
        (((measurable_distOn_apply φ).comp hH).const_mul c)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          simp only [cis, Complex.norm_exp_ofReal_mul_I, le_refl])
    have hZ (n : ℕ) : AEMeasurable (fun x => b n (cut n (G x)).1 φ) P :=
      ((measurable_distOn_apply φ).comp
        ((hb n).comp (measurable_subtype_coe.comp (hcutG n)))).aemeasurable
    have hv (n : ℕ) : AEMeasurable (v n) P := by
      set F : Ω → ℂ := condExp (MeasurableSpace.comap (cut n ∘ G) inferInstance) P
        (fun x => cis (1 * H x φ)) with hF
      have hFm : Measurable F :=
        (stronglyMeasurable_condExp.mono (hcutG n).comap_le).measurable
      refine ⟨fun x => -2 * Real.log ‖F x‖,
        (Real.measurable_log.comp hFm.norm).const_mul _, ?_⟩
      filter_upwards [hcond n φ 1] with x hx
      have e : ‖F x‖ = Real.exp (-(v n x) / 2) := by
        rw [hF, hx, charGaussian, Complex.norm_exp]
        congr 1
        simp [hvdef, neg_div]
      rw [e, Real.log_exp]
      ring
    have hw : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x)) := by
      filter_upwards [hae] with x hx
      have htip := hx.1
      have hgen := hx.2.1
      exact (Green.greenCov_tendsto htip.cont htip.zero
        (tendsto_norm_atTop_iff_cobounded.2 htip.infty) (fun n => hgen n) φ).max
        tendsto_const_nhds
    have hmain := N29_7.Limit.conditional_limit (P := P) (G := G) hG (ρ := cut) measurable_cut
      (fun m n hmn a => cut_cut hmn a) (comap_le_iSup_cut G) (F := H) (K := K) hK
      (X := fun y : PlaneField => y φ) (measurable_distOn_apply φ)
      (Z := fun n x => b n (cut n (G x)).1 φ) (v := v) (w := w) hZ hv
      (fun n x => le_max_right _ _) hw (fun c n =>
        (N29_7.Limit.condExp_readSigma_comap (hcutG n) _ (hint c)).trans (hcond n φ c))
    refine hmain.mono fun x hx => ?_
    obtain ⟨μ, hμ, hlaw⟩ := hx
    refine ⟨μ, hμ, ?_⟩
    have e : (w x).toNNReal = (greenCov (slitSet (G x).1) φ φ).toNNReal := by
      rcases le_total 0 (greenCov (slitSet (G x).1) φ φ) with h0 | h0
      · simp only [hwdef, max_eq_left h0]
      · simp only [hwdef, max_eq_right h0, Real.toNNReal_zero, Real.toNNReal_of_nonpos h0]
    rw [← e]
    exact hlaw
  refine ⟨fun φ => (key φ).mono fun x ⟨μ, _, h⟩ => ⟨μ, h⟩, ?_⟩
  have hall : ∀ᵐ x ∂P, ∀ q : Finset (ℚ × ℚ × ℚ) × CoordJ, ∃ μ,
      Tendsto (fun n => b n (cut n (G x)).1 (basic q.1 q.2)) atTop (𝓝 μ) ∧
      (K (G x)).map (fun y => y (basic q.1 q.2))
        = gaussianReal μ
          (greenCov (slitSet (G x).1) (basic q.1 q.2) (basic q.1 q.2)).toNNReal :=
    ae_all_iff.2 fun q => key (basic q.1 q.2)
  filter_upwards [hae, hall] with x hx hq
  obtain ⟨htip, hgen, hslit, hground, hrec, hHx, m, hm, -, hlim⟩ := hx
  refine ⟨hground, hrec, hHx, hslit, htip, hgen, m, hm, ?_⟩
  have hopen : IsOpen (slitSet (G x).1) := isOpen_slitSet htip
  have hpts : points (win (slitSet (G x).1)) = slitSet (G x).1 := hopen.interior_eq
  have hout := hgen (0 : ℝ)
  have hadm : ZBAdmissible (win (slitSet (G x).1)) := by
    refine zbAdmissible_mono ?_ (N22_1.trace_zbAdmissible_to hout)
    change interior (slitSet (G x).1) ⊆ (G x).1.outside 0
    exact interior_subset.trans (slitSet_subset_outside _ _)
  have hmc : ContinuousOn (fun z => m z + t₀ * p.σ) (points (win (slitSet (G x).1))) := by
    rw [hpts]
    exact fun z hz => ((hm z hz).1.continuousAt.add continuousAt_const).continuousWithinAt
  have hlaws : ∀ ψ : PlaneTest, tsupport ψ ⊆ points (win (slitSet (G x).1)) →
      (K (G x)).map (fun y => y ψ) = gaussianReal (∫ z, (m z + t₀ * p.σ) * ψ z)
        (greenCov (points (win (slitSet (G x).1))) ψ ψ).toNNReal := by
    intro ψ hψ
    refine all_marginals hadm hmc (fun k c hkc => ?_) ψ hψ
    obtain ⟨μ, hμ, hlaw⟩ := hq (k, c)
    have hs : tsupport (basic k c) ⊆ slitSet (G x).1 :=
      (tsupport_basic k c).trans (hkc.trans hpts.subset)
    rw [tendsto_nhds_unique hμ (hlim _ hs)] at hlaw
    rw [hpts]
    exact hlaw
  refine ⟨gff_of_marginals hadm hmc hlaws, fun ψ hψ => ?_⟩
  have h1 := hlaws ψ (hψ.trans hpts.symm.subset)
  rwa [hpts] at h1

end IGBlueprint.Lib.N29_7.Setup
