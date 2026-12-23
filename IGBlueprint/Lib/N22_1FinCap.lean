import IGBlueprint.Lib.N22_1FinEqv
import IGBlueprint.Lib.N22_1FinPathDef
import IGBlueprint.Lib.N22_1FinIdxB
import IGBlueprint.Lib.N22_1FinDictB
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 22.1, uniqueness: the exit law at a fixed time

The time `t` stopped at the exit from `V` is a stop (`exitStop_cap`). At this stop the conditional
mean of the proper field is a measurable function of the record (`exists_mean`), and the centred
field is conditionally Gaussian.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {e : PlaneRay}

theorem cap_le (V : Window) (t : ℝ) (e : PlaneRay) : cap V t e ≤ e.exitTime V := min_le_right _ _

theorem Adm.compact_trace (h : Adm p V e) (s : ℝ) : IsCompact (e.trace s) :=
  N25_1Fin.isCompact_trace' h.continuous_η h.tendsto s

/-- The trace of a stopped admissible ray is a pit. -/
theorem Adm.pit (h : Adm p V e) {s : ℝ} (hs : s ≤ e.exitTime V) : Pit (e.outside s) := by
  have hg := h.geometricTo_le le_rfl
  have hr : reciprocalDisk (e.trace s) s (e.inv s) := (hg.2.2.2 s hs).2.1.1
  have h0 : (0 : ℂ) ∈ e.trace s := mem_insert _ _
  have e1 : (e.outside s)ᶜ = e.trace s := compl_compl _
  have hK : IsCompact (e.trace s) := h.compact_trace s
  have hc : IsConnected (e.trace s) := trace_isConnected hg.1 h.continuous_η.continuousOn
  refine ⟨by rw [e1]; exact hK.isClosed, by rw [e1]; exact hc, by rw [e1]; exact h0,
    by rw [e1]; exact exists_ne_zero_of_reciprocalDisk hr h0, ?_⟩
  by_contra hh
  rw [not_nonempty_iff_eq_empty] at hh
  have : e.trace s = univ := by rw [← e1, hh, compl_empty]
  exact noncompact_univ ℂ (this ▸ hK)

theorem Adm.exit_le_iff (h : Adm p V e) (s : ℝ) : e.exitTime V ≤ s ↔ e.η s ∉ points V := by
  constructor
  · intro hs
    rw [(h.eq_min s).2.2, min_eq_left hs]
    exact h.leaves.1
  · intro hs
    by_contra hh
    exact hs (h.leaves.2 s (not_le.1 hh))

variable {J : Measure (ExitPair U)}

theorem ae_map_adm (hJ : ExitPrescription p m V J) : ∀ᵐ e ∂J.map Prod.fst, Adm p V e := by
  have := hJ.1.1
  exact ae_map_fst (ae_good hJ) (ae_adm hJ)

/-- **A fixed time stopped at the exit is a stop.** -/
theorem exitStop_cap (hJ : ExitPrescription p m V J) (t : ℝ) : exitStop V J (cap V t) := by
  have hadm := ae_map_adm hJ
  refine ⟨⟨aemeasurable_const.min (aemeasurable_exitTime (hadm.mono fun _ h => h.good) V),
    fun s => ?_⟩, ae_of_all _ fun x => cap_le V t x.1⟩
  rcases le_or_gt t s with hs | hs
  · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun e =>
      ⟨fun _ => trivial, fun _ => (min_le_left t (e.exitTime V)).trans hs⟩⟩
  · refine known_iff.2 ⟨{b | b.η s ∉ points V}, ?_, ?_⟩
    · exact ((measurable_rayη s) V.isOpen.measurableSet).compl
    · filter_upwards [hadm] with e he
      show min t (e.exitTime V) ≤ s ↔ (e.absolute s).η s ∉ points V
      have e1 : (e.absolute s).η s = e.η s := by
        show e.η (min s s) = _
        rw [min_self]
      rw [e1, ← he.exit_le_iff s, min_le_iff]
      exact ⟨fun h => h.resolve_left (not_le.2 hs), Or.inr⟩

/-- the completed record of the ray at the stopped time -/
@[instance_reducible] def Rec (J : Measure (ExitPair U)) (V : Window) (t : ℝ) :
    MeasurableSpace (ExitPair U) := readSigma J fun x : ExitPair U => capRec V t x.1

theorem rec_le (J : Measure (ExitPair U)) (V : Window) (t : ℝ) :
    Rec J V t ≤ (inferInstance : MeasurableSpace (ExitPair U)) := N21_3.readSigma_le J _

theorem aem_capRec (hJ : ExitPrescription p m V J) (t : ℝ) :
    AEMeasurable (fun x : ExitPair U => capRec V t x.1) J := by
  have hg : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good := (ae_map_adm hJ).mono fun _ h => h.good
  have h1 := (exitStop_cap hJ t).1.1
  exact (h1.prodMk (aemeasurable_absolute hg h1)).comp_measurable measurable_fst

/-- A measurable function of the record is read from it. -/
theorem aesm_rec (hJ : ExitPrescription p m V J) (t : ℝ) {E : Type} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ × PlaneRay → E} (hf : Measurable f) :
    AEStronglyMeasurable[Rec J V t] (fun x : ExitPair U => f (capRec V t x.1)) J := by
  have hm := hf.comp_aemeasurable (aem_capRec hJ t)
  refine ⟨hm.mk _, ?_, hm.ae_eq_mk⟩
  refine Measurable.stronglyMeasurable fun B hB => ?_
  refine mem_readSigma.2 ⟨hm.measurable_mk hB, f ⁻¹' B, hf hB, ?_⟩
  filter_upwards [hm.ae_eq_mk] with x hx
  exact ⟨fun h => by rw [mem_preimage, ← hx] at h; exact h, fun h => by
    rw [mem_preimage, ← hx]; exact h⟩

/-- the domain off the trace at the stopped time -/
def slitU (U V : Window) (t : ℝ) (e : PlaneRay) : Set ℂ := points U \ e.trace (cap V t e)

theorem Adm.slit (h : Adm p V e) (hU : properData U m) (hV : exitWindow V U) (t : ℝ) :
    ∃ A : Opens ℂ, (A : Set ℂ) = slitU U V t e ∧ Anch A ∧ (A : Set ℂ).Nonempty := by
  have hp := h.pit (cap_le V t e)
  have hsub := h.trace_subset hV.1 (cap_le V t e)
  have e1 : slitU U V t e = points U ∩ e.outside (cap V t e) := rfl
  refine ⟨U ⊓ hp.op, rfl, hp.anch.mono inf_le_right, ?_⟩
  exact ne_diff (U := U) ⟨0, hU.2.2.1⟩ (h.compact_trace _)
    (hsub.trans hV.2.2.2)

/-- **The conditional mean at a fixed time.** -/
theorem exists_mean (hU : properData U m) (hV : exitWindow V U) (hJ : ExitPrescription p m V J)
    (t : ℝ) : ∃ g : ℝ × PlaneRay → Fld U, Measurable g ∧
      (∀ᵐ x ∂J, x.1.grounded p m (cap V t x.1) (g (capRec V t x.1))) ∧
      ∀ φ : Test U, CG J (Rec J V t) (fun x => x.2 φ - g (capRec V t x.1) φ)
        fun x => greenCov (slitU U V t x.1) φ φ := by
  have := hJ.1.1
  have hG := rec_le J V t
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := hJ.2.2 _ (exitStop_cap hJ t)
  obtain ⟨g, hg, hgM⟩ := known_factor (P := J) (F := fun x : ExitPair U => capRec V t x.1)
    (M := M) fun B hB => known_read (hM3 B hB)
  refine ⟨g, hg, ?_, fun φ => ?_⟩
  · filter_upwards [hM1, hgM] with x h1 h2
    rwa [← h2]
  have hev : ∀ ψ : Test U, Measurable fun f : Fld U => f ψ := fun ψ => measurable_distOn_apply ψ
  have hgm : AEStronglyMeasurable[Rec J V t] (fun x => g (capRec V t x.1) φ) J :=
    aesm_rec hJ t ((hev φ).comp hg)
  have hxm : ∀ ψ : Test U, Measurable fun x : ExitPair U => x.2 ψ := fun ψ =>
    (hev ψ).comp measurable_snd
  have key : ∀ s : ℝ, J[fun x => cis (x.2 (s • φ)) | Rec J V t] =ᵐ[J]
      fun x => charGaussian (s * g (capRec V t x.1) φ) (s ^ 2 * greenCov (slitU U V t x.1) φ φ) :=
    fun s => by
      filter_upwards [hM4 (s • φ), hgM, ae_adm hJ] with x h1 h2 h3
      refine h1.trans ?_
      rw [h2, map_smul, smul_eq_mul]
      congr 1
      have hs := N26_1Fin.sv_le (U := U) (h3.compact_trace (cap V t x.1)).isClosed
      have e1 := N26_1Fin.greenCov_smul_left hU.1.2 hs s φ (s • φ)
      have e2 := N26_1Fin.greenCov_smul_left hU.1.2 hs s φ φ
      have e3 := N26_1Fin.greenCov_comm hU.1.2 hs φ (s • φ)
      show greenCov (points (N26_1Fin.sv U _ (h3.compact_trace (cap V t x.1)).isClosed)) _ _ =
        s ^ 2 * greenCov (points (N26_1Fin.sv U _ (h3.compact_trace (cap V t x.1)).isClosed)) _ _
      rw [e1, e3, e2]; ring
  have hvm : AEStronglyMeasurable[Rec J V t] (fun x => greenCov (slitU U V t x.1) φ φ) J := by
    have h1 : StronglyMeasurable[Rec J V t] (J[fun x => cis (x.2 ((1 : ℝ) • φ)) | Rec J V t]) :=
      stronglyMeasurable_condExp
    refine ⟨fun x => -2 * Real.log ‖(J[fun x => cis (x.2 ((1 : ℝ) • φ)) | Rec J V t]) x‖, ?_, ?_⟩
    · exact ((Real.measurable_log.comp h1.norm.measurable).const_mul (-2)).stronglyMeasurable
    · filter_upwards [key 1] with x hx
      rw [hx, norm_charGaussian, Real.log_exp]; ring
  refine ⟨((hxm φ).aemeasurable).sub (hgm.mono hG).aemeasurable, hvm, ?_, fun s S hS => ?_⟩
  · filter_upwards [ae_adm hJ] with x h3
    exact N26_1Fin.greenCov_nonneg hU.1.2
      (N26_1Fin.sv_le (U := U) (h3.compact_trace (cap V t x.1)).isClosed) φ
  · have hu : AEStronglyMeasurable[Rec J V t] (fun x => cis (-(s * g (capRec V t x.1) φ))) J := by
      have hc : Continuous fun x : ℝ => cis (-(s * x)) :=
        continuous_cis'.comp (continuous_const.mul continuous_id).neg
      exact hc.comp_aestronglyMeasurable hgm
    have hchm : AEStronglyMeasurable (fun x : ExitPair U => cis (x.2 (s • φ))) J :=
      (continuous_cis'.measurable.comp (hxm _)).aestronglyMeasurable
    have hch : Integrable (fun x : ExitPair U => cis (x.2 (s • φ))) J :=
      Integrable.of_bound hchm 1 (Eventually.of_forall fun ω => (norm_cis1 _).le)
    have e1 : ∀ x : ExitPair U, cis (s * (x.2 φ - g (capRec V t x.1) φ)) =
        ContinuousLinearMap.mul ℝ ℂ (cis (-(s * g (capRec V t x.1) φ))) (cis (x.2 (s • φ))) :=
      fun x => by
        rw [mul_sub, cis_sub', map_smul, smul_eq_mul]; rfl
    have hprod : Integrable (fun x : ExitPair U => ContinuousLinearMap.mul ℝ ℂ
        (cis (-(s * g (capRec V t x.1) φ))) (cis (x.2 (s • φ)))) J := by
      refine Integrable.of_bound ((hu.mono hG).mul hchm) 1 (Eventually.of_forall fun ω => ?_)
      rw [← e1]; exact (norm_cis1 _).le
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu
      hprod hch
    simp only [e1]
    rw [← setIntegral_condExp hG hprod hS]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpull, key s] with x h1 h2
    rw [h1, h2]
    show cis (-(s * g (capRec V t x.1) φ)) * charGaussian _ _ = _
    unfold cis charGaussian
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast; ring

end IGBlueprint.Lib.N22_1Fin
