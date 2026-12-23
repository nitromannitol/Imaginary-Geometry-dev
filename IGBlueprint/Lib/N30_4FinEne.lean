import IGBlueprint.Lib.N30_4FinEneLim
import IGBlueprint.Lib.N30_4FinAsm

/-!
# Node 30.4: the boundary values away from the observed set

`energyOf`: almost surely, for every plateau `g` near the observed set, `(1 - g) (M - m)` is in the Dirichlet space of the
complement. The conditional mean minus `m` has pairings of finite second moment, so it extends to the Dirichlet space of the
window after a cut from a countable family (`rep_of_limits`), and one such cut serves all plateaus (`member_of_rep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint IGBlueprint.Lib.N26_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CountableCutoffs N30_4FinEne InteractingSLE.Sobolev

/-- The support of the gradient of an exterior cutoff. -/
theorem tsupport_fderiv_sub {ψ : ℂ → ℝ} {O : Set ℂ} (h : EqOn ψ 1 Oᶜ) : tsupport (fderiv ℝ ψ) ⊆ closure O := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hzO
  refine hz ?_
  have h1 : ψ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzO] with w hw
    exact h fun hwO => hw (subset_closure hwO)
  rw [h1.fderiv_eq]
  simp

/-- **One sample.** -/
theorem member_of_limits {U A : Window} (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {M : Fld U} (hM : HarmonicDist M (points A)) {f : ℕ × ℕ → ℕ → zsSub (U : Set ℂ)}
    (hf : ∀ j n, ‖testVector (distGen U j - cmTestOn (f j n))‖ ≤ (1 / 2 : ℝ) ^ n)
    (hlim : ∀ i : CutoffIdx, ∀ j, Tendsto (fun n => (M - regular U m)
      (cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0))
    {g : ℂ → ℝ} (hg : plateau (points U \ points A) U g 1) :
    dirichletMember A fun z => (1 - g z) * (hvalue M z - m z) := by
  have hmi : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  obtain ⟨k, hk, hkM⟩ := hM
  -- the difference
  set u : ℂ → ℝ := fun z => k z - m z with hu
  have huA : Harmonic (points A) u := fun z hz => (hk z hz).sub (hm z (hAU hz))
  have hT : Represents (M - regular U m) (points A) u := fun φ hφ => by
    show M φ - regular U m φ = _
    rw [hkM φ hφ, N25_2.regular_apply hmi]
    let φ' : Test A := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have i1 : Integrable fun z => k z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := A)
      (fun z hz => (hk z hz).1.continuousAt.continuousWithinAt) φ'
    have i2 : Integrable fun z => m z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := U)
      (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) φ
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)
  -- the observed set is compact, as a plateau exists
  have hK : IsCompact (points U \ points A) := by
    obtain ⟨-, g2, g3, V, -, hKV, hgV⟩ := id hg
    have hs : points U \ points A ⊆ tsupport g := fun z hz => subset_tsupport g (by
      show g z ≠ 0
      rw [hgV (hKV hz)]; exact one_ne_zero)
    have e : points U \ points A = tsupport g ∩ (points A)ᶜ :=
      Subset.antisymm (fun z hz => ⟨hs hz, hz.2⟩) fun z hz => ⟨g3 hz.1, hz.2⟩
    rw [e]
    exact g2.isCompact.inter_right A.isOpen.isClosed_compl
  obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK U.isOpen sdiff_subset
  obtain ⟨i, hi, hiO⟩ := exists_cutoff_index hK hO hKO
  set c := fixedCutoff i with hc
  have hcl : closure (ratUnion i.1.2 : Set ℂ) ⊆ closure O := closure_mono hiO
  have hs : tsupport c.ψ ∩ points U ⊆ points A := fun z hz => by
    by_contra hzA
    exact c.supported hz.1 (interior_subset (hi ⟨hz.2, hzA⟩))
  obtain ⟨v, hv⟩ := rep_of_limits hne hU hAU huA hT c.smooth hs c.gradCompact
    ((tsupport_fderiv_sub c.outside).trans (hcl.trans hOU)) hf (hlim i)
  obtain ⟨C, hC, h⟩ := member_of_rep hne hU hAU huA c.smooth (hOc.of_isClosed_subset isClosed_closure hcl)
    (hcl.trans hOU) c.outside hv hg
  refine ⟨C, hC, fun φ => le_of_eq_of_le ?_ (h φ)⟩
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (1 - g z) * (hvalue M z - m z) * φ z = (1 - g z) * (k z - m z) * φ z
  by_cases hz : z ∈ points A
  · rw [N26_2.hvalue_eq A.isOpen hAU hk hkM hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]

variable {n m : ℕ}

/-- **The boundary values away from the observed set.** -/
theorem energyOf {d : Survey n} : EnergyOf d m := by
  intro Ω _ P r M hfit hM hU
  obtain ⟨-, -, -, -, -, c6, c7, -⟩ := hM
  have hs := hfit.1.2.2.2
  have hP : IsProbabilityMeasure P := hs.2.1
  obtain ⟨-, U, m₀, hb, h1, h2, -⟩ | ⟨h, -⟩ := N25_1Fin.bg_cases hs.1
  swap
  · exact absurd h hU
  have hlaw : HasLawOn P r.h (gffLaw d.b.U d.b.m) := by
    have h3 := hs.2.2.1
    unfold Background.law at h3
    rwa [ite_eq_right hU] at h3
  have hG : Greenian d.b.U := by rw [hb]; exact h1
  have hm : Harmonic (points d.b.U) d.b.m := by rw [hb]; exact h2
  have hmi : LocallyIntegrableOn d.b.m (points d.b.U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn d.b.U.isOpen.measurableSet
  have hfield : r.field = r.h := funext fun x => by
    have h0 : r.origin x = 0 := by
      unfold SurveyRun.origin Request.origin
      rw [ite_eq_right hU]
    unfold SurveyRun.field
    rw [h0]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply]; simp
  rw [hfield] at c7
  have hC : ∀ x, r.complement x ≤ d.b.U := fun x z hz => by
    have h3 : z ∈ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) := hz
    rw [N25_1Fin.points_outside] at h3
    exact h3.1
  choose f hf using fun j => exists_approx (U := d.b.U) hG.1 hG.2 (distGen d.b.U j)
  have hlim : ∀ᵐ x ∂P.restrict r.positive, ∀ i : CutoffIdx, ∀ j, Tendsto (fun n => (M x - regular d.b.U d.b.m)
      (cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen d.b.U j - cmTestOn (f j n)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    obtain ⟨D, hD0, hD⟩ := tv_cut (U := d.b.U) hG.1 hG.2 (fixedCutoff i).smooth (fixedCutoff i).gradCompact zero_le_one
      fun z => by rw [abs_of_nonneg ((fixedCutoff i).bounds z).1]; exact ((fixedCutoff i).bounds z).2
    refine ae_tendsto_mean hG.2 hmi hlaw (N42_1Fin.readSigma_le _) hC c7 (D := D) fun n => (hD _).trans ?_
    exact mul_le_mul_of_nonneg_left (hf j n) hD0
  filter_upwards [hlim, c6] with x h3 h4 g hg
  have he : points d.b.U \ points (r.complement x) = Schedule.union d.b.U d.z (r.γ x) (r.s x) := by
    rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, N25_1Fin.points_outside,
      Set.sdiff_sdiff_right_self]
    rfl
  exact member_of_limits hG.1 hG.2 (hC x) hm h4 hf h3 (he ▸ hg)

end IGBlueprint.Lib.N30_4Fin
