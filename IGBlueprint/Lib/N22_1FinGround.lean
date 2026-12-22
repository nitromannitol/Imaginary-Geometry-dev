import IGBlueprint.Lib.N22_1FinPiece

/-!
# Node 22.1: the conditional law at one stop of the plane ray

For a stop `σ` of the plane ray before the exit from `V` and a lift of the conditional mean which
represents the mean of the ray turned by `b`, there is a grounded field, read from the record at
`σ`, such that the integrals of the characters of the proper field on the event that the integer is
`b` are those of the Green law (`Setup.exists_stage`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

theorem trace_sub {V : Window} {a : PlaneRay} (ha : a ∈ Good) (hl : Leaves V a)
    (h0 : (0 : ℂ) ∈ points V) {s : ℝ} (hs : s ≤ a.exitTime V) : a.trace s ⊆ closure (points V) := by
  rintro z (rfl | ⟨u, hu, rfl⟩)
  · exact subset_closure h0
  · rcases (show u ≤ a.exitTime V from le_trans hu hs).lt_or_eq with hh | hh
    · exact subset_closure (hl.2 u hh)
    · rw [hh]
      have h1 : Tendsto a.η (𝓝[<] (a.exitTime V)) (𝓝 (a.η (a.exitTime V))) :=
        (ha.2.1.tendsto _).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h1 (by
        filter_upwards [self_mem_nhdsWithin] with v hv using hl.2 v hv)

theorem greenCov_nonneg {U : Window} (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsClosed K)
    (φ : Test U) : 0 ≤ greenCov (points U \ K) φ φ := by
  have h := N26_1Fin.greenCov_eq hU (N26_1Fin.sv_le hK : N26_1Fin.sv U K hK ≤ U) φ φ
  change greenCov (points U \ K) φ φ = _ at h
  rw [h]
  exact real_inner_self_nonneg

theorem meas_of_aesm {p : Seed} {ν : Measure (PlanePair p)} {τ : PlaneRay → ℝ}
    {f : PlanePair p → ℝ} (h : AEStronglyMeasurable[Fst ν τ] f ν) : Measurable[kSig ν τ] f := by
  intro B hB
  obtain ⟨-, C, hC, h1⟩ := mem_readSigma.1 (h.stronglyMeasurable_mk.measurable hB)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1, h.ae_eq_mk] with x h2 h3
  rw [← h2, mem_preimage, mem_preimage, h3]

/-- A function of the completed past is a function of the record. -/
theorem factor_of_aesm {p : Seed} {ν : Measure (PlanePair p)} {τ : PlaneRay → ℝ}
    {f : PlanePair p → ℝ} (h : AEStronglyMeasurable[Fst ν τ] f ν) :
    ∃ g : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ, Measurable g ∧ ∀ᵐ x ∂ν, f x = g (hist τ x) :=
  known_factor (F := hist τ) (M := f) fun B hB => (meas_of_aesm h) hB

/-- A random field all of whose values are read from the past is read from the record. -/
theorem factor_fld {p : Seed} {ν : Measure (PlanePair p)} {τ : PlaneRay → ℝ} {U : Window}
    {G : PlanePair p → Fld U} (h : ∀ φ : Test U, AEStronglyMeasurable[Fst ν τ] (fun x => G x φ) ν) :
    ∃ g : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → Fld U, Measurable g ∧
      ∀ᵐ x ∂ν, G x = g (hist τ x) := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hm : Measurable[kSig ν τ] G :=
    (@LQGMetric.measurable_distOn_iff U _ (kSig ν τ) G).2 fun φ => meas_of_aesm (h φ)
  exact known_factor (F := hist τ) (M := G) fun B hB => hm hB

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

/-- **The conditional law at one stop.** -/
theorem Setup.exists_stage (S : Setup p ν m V O U T M₀) {σ : PlaneRay → ℝ}
    {M : PlanePair p → PlaneField} {b : PlanePair p → ℤ} (h : StopData ν σ M b)
    (hσ : ∀ᵐ x ∂ν, σ x.1 ≤ x.1.exitTime V) :
    ∃ g : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → Fld U, Measurable g ∧
      (∀ᵐ x ∂ν, (x.1.addIndex (b x)).grounded p m (σ x.1) (g (hist σ x))) ∧
      ∀ φ : Test U, ∃ v : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ, Measurable v ∧ (∀ y, 0 ≤ v y) ∧
        (∀ᵐ x ∂ν, greenCov (points U \ x.1.trace (σ x.1)) φ φ = v (hist σ x)) ∧
        ∀ w : PlanePair p → ℂ, AEStronglyMeasurable[Fst ν σ] w ν → (∃ C, ∀ᵐ x ∂ν, ‖w x‖ ≤ C) →
          ∫ x, cis (x.2 φ) * (w x.1 * sel M x) ∂S.Q =
            ∫ x, charGaussian (g (hist σ x.1) φ) (v (hist σ x.1)) * (w x.1 * sel M x) ∂S.Q := by
  have := S.hJ.1
  obtain ⟨ψ, h1, h2, h3, W, hW, hKW, hψ1⟩ := N26_1Fin.exists_plateau (U := U) S.hOU.1 S.hOU.2
  have hψ : plateau (points O) U ψ 1 := ⟨h1, h2, h3, W, hW, subset_closure.trans hKW, hψ1⟩
  have hUne : (points U).Nonempty := S.hU.1.1
  have htr : ∀ᵐ x ∂ν, x.1.trace (σ x.1) ⊆ closure (points V) := by
    filter_upwards [S.ae_good_plane, S.hleave, hσ] with x h4 h5 h6
    exact trace_sub h4 h5.1 S.h0V h6
  have hcl : ∀ᵐ x ∂ν, IsClosed (x.1.trace (σ x.1)) := by
    filter_upwards [S.ae_good_plane, S.hJ.2.2.1] with x h4 h5
    exact isClosed_trace _ _ (h5.2 0).1.1 h4.2.1.continuousOn
  have hpl : ∀ x : PlanePair p, x.1.trace (σ x.1) ⊆ closure (points V) →
      plateau ((x.1.addIndex (b x)).trace (σ x.1)) U ψ 1 := fun x hx =>
    ⟨h1, h2, h3, W, hW, (hx.trans S.hVO.2).trans (subset_closure.trans hKW), hψ1⟩
  have hbk : ∀ᵐ x ∂ν, (x.1.addIndex (b x)).hasBanks p (σ x.1) := by
    filter_upwards [h.rep, hcl] with x h4 h5
    exact N26_1Fin.hasBanks_addIndex x.1 (b x) p S.hp.1 h4.1 h5.isOpen_compl
  have hrep : ∀ᵐ x ∂ν, Represents (M x) ((x.1.addIndex (b x)).outside (σ x.1))
      ((x.1.addIndex (b x)).mean p (σ x.1)) := by
    filter_upwards [h.rep] with x h4 φ hφ
    rw [h4.2 φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * φ z = _ * φ z
    by_cases hz : z ∈ x.1.outside (σ x.1)
    · rw [N26_1Fin.mean_addIndex x.1 (b x) p S.hp.1 h4.1 hz]
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hφ hh), mul_zero, mul_zero]
  have hex : ∀ᵐ x ∂ν, ∃ G : Fld U,
      IsGrd (x.1.addIndex (b x)) p (σ x.1) m (pl_smooth hψ) (M x) G := by
    filter_upwards [hcl, hbk, htr] with x h4 h5 h6
    exact exists_grd (e := x.1.addIndex (b x)) h4 S.hU.2.2.2.2 h5.1 S.hU.1.2 hUne (hpl x h6) (M x)
  obtain ⟨G, hG⟩ := hex.choice
  have hgr : ∀ᵐ x ∂ν, (x.1.addIndex (b x)).grounded p m (σ x.1) (G x) := by
    filter_upwards [hcl, hbk, htr, hrep, hG] with x h4 h5 h6 h7 h8
    exact grd_grounded (e := x.1.addIndex (b x)) h4 S.hU.2.2.2.2 h5.1 S.hU.1.2 (hpl x h6) h5 h7 h8
  have hint : (interior (closure (points V))).Nonempty :=
    ⟨0, interior_maximal subset_closure V.isOpen S.h0V⟩
  have key := key_char S.hp S.hJ S.hsnd S.hU S.hOU S.h0 S.hVO.1 hint S.hVO.2 hψ h htr hG
  obtain ⟨g, hg, hgG⟩ := factor_fld fun φ => (key φ).1
  refine ⟨g, hg, ?_, fun φ => ?_⟩
  · filter_upwards [hgr, hgG] with x h4 h5
    rwa [← h5]
  · obtain ⟨-, k2, k3⟩ := key φ
    obtain ⟨v, hv, hvG⟩ := factor_of_aesm k2
    have hv' : ∀ᵐ x ∂ν, greenCov (points U \ x.1.trace (σ x.1)) φ φ = max (v (hist σ x)) 0 := by
      filter_upwards [hvG, hcl] with x h4 h5
      rw [← h4, max_eq_left (greenCov_nonneg S.hU.1.2 h5 φ)]
    refine ⟨fun y => max (v y) 0, hv.max measurable_const, fun y => le_max_right _ _, hv',
      fun w hw hC => (k3 w hw hC).trans ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [S.ae_of_plane hgG, S.ae_of_plane hv'] with x h4 h5
    rw [← h4, h5]

end IGBlueprint.Lib.N22_1Fin
