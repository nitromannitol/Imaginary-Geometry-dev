import IGBlueprint.Lib.N33_2_ReverseChar
import IGBlueprint.Lib.N33_2_FiniteGaussian

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 14: the conditional law of the field given the tail sigma field. -/

namespace IGBlueprint.Lib.N33_2

theorem TailGaussian {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W)
    (hu : Greenian U) (hm : Harmonic (points U) m) (hh : letI := mΩ; GFF P h m)
    (ht : letI := mΩ; ProjectionTest P G h m (points ∘ W)) :
    ∃ B : MeasurableSpace Ω, G ≤ B ∧ B ≤ mΩ ∧
    ∀ φ : Test U, condExp B P (fun x => cis (h x φ)) =ᵐ[P] fun x =>
      charGaussian (condExp B P (fun y => h y φ) x) (greenCov (points (W x)) φ φ) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨d, v, r, hc⟩ := Cores P U m h G W hG hw hr hu
  have hE := Erase P U m h G W hG hw hr hu hm hh ht d v r hc
  have hF := FiniteGaussian P U m h G W hG hw hr hu hm hh ht d v r hc
  set R := fun n x => remainder (v (r n x)) m (h x) with hR
  set J := fun n => G ⊔ readSigma P (R n) with hJ
  obtain ⟨hanti, hGJ, hJle⟩ : Antitone J ∧ (∀ n, G ≤ J n) ∧ (∀ n, J n ≤ mΩ) := hE
  refine ⟨⨅ n, J n, le_iInf hGJ, (iInf_le J 0).trans (hJle 0), fun φ => ?_⟩
  have hF' : ∀ n, (condExp (J n) P (fun x => h x φ) =ᵐ[P] fun x => R n x φ) ∧
      (condExp (J n) P (fun x => cis (h x φ)) =ᵐ[P] fun x =>
        charGaussian (R n x φ) (∑ i, (against (v (r n x) i) φ)^2)) := fun n => hF n φ
  have hY : MemLp (fun x => h x φ) 2 P := memLp_field hh φ
  have hcm : MemLp (fun x => cis (h x φ)) 2 P :=
    MemLp.of_bound (continuous_cis.measurable.comp
      ((N25_2.measurable_eval φ).comp hh.2.1)).aestronglyMeasurable 1
      (.of_forall fun x => (norm_cis _).le)
  have h1 := ReverseL2 P J hanti hJle _ hY
  have h2 := ReverseChar P J hanti hJle _ hcm
  obtain ⟨ns, hns, ha1⟩ := h1.exists_seq_tendsto_ae
  have h2' : TendstoInMeasure P (fun k => condExp (J (ns k)) P (fun x => cis (h x φ))) atTop
      (condExp (⨅ n, J n) P (fun x => cis (h x φ))) := fun ε hε => (h2 ε hε).comp hns.tendsto_atTop
  obtain ⟨ms, hms, ha2⟩ := h2'.exists_seq_tendsto_ae
  have hv := hc.2.2.2 φ
  have hall : ∀ᵐ x ∂P, ∀ n, (condExp (J n) P (fun x => h x φ)) x = R n x φ ∧
      (condExp (J n) P (fun x => cis (h x φ))) x =
        charGaussian (R n x φ) (∑ i, (against (v (r n x) i) φ)^2) :=
    ae_all_iff.2 fun n => (hF' n).1.and (hF' n).2
  filter_upwards [ha1, ha2, hv, hall] with x k1 k2 k3 k4
  have hsub : Tendsto (fun k => ns (ms k)) atTop atTop :=
    hns.tendsto_atTop.comp hms.tendsto_atTop
  have e1 : Tendsto (fun k => R (ns (ms k)) x φ) atTop
      (𝓝 ((condExp (⨅ n, J n) P (fun y => h y φ)) x)) :=
    (k1.comp hms.tendsto_atTop).congr fun k => (k4 _).1
  have e2 := k3.comp hsub
  have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian
    fun_prop
  have e3 := (hcont.tendsto _).comp (e1.prodMk_nhds e2)
  refine tendsto_nhds_unique k2 (e3.congr fun k => ?_)
  exact (k4 _).2.symm

end IGBlueprint.Lib.N33_2
