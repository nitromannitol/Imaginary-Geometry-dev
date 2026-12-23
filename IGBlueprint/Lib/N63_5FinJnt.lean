import IGBlueprint.Lib.N63_5FinStr
import IGBlueprint.Lib.N50_2FinTyp

/-!
# Node 63.5: the stops at the random target of a clean host

`every_prod`: a property which holds almost surely at each random target independent of the field holds almost surely for each clean host. `jntStep`: the step `JntStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd plaw)
open IGBlueprint.Lib.N36_2Fin (Two flw J inR lawR rwa' cel_of inR_null law_const dd)
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N50_2Fin (tgt tgt_meas fin_R neg_J lk_ae siteStep q_tgt)

variable {K : ℝ} {z w : ℂ} {L R : PlaneField → Ray} {p : ℂ × HField → Prop}

theorem join_prod (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ)
    (h : ∀ ν : Measure ℂ, IsFiniteMeasure ν → (∀ᵐ v ∂ν, v ∈ H) → ∀ᵐ x ∂ν.prod (J K), p x) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) z w → p (tgt (dual K) z w (wls (L h) (R h)), -(rwa' (dual K) z w L R h)) := by
  have hk := flw hK.1
  have := fin_R hK z w
  have hC := cel_of I.h343 I.h344 hk T w
  have hnull := inR_null hk T w
  have hp := N34_5FinDsk.prob_plain (dual K)
  obtain ⟨m1, m2⟩ := tgt_meas I hK T w
  obtain ⟨φ, hφ, e⟩ := m1
  have hH : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have h0 := h (((lawR (dual K) z w).map fun h => wls (L h) (R h)).map φ) inferInstance
    ((ae_map_iff hφ.aemeasurable hH).2 (by filter_upwards [m2, e] with W h3 h4; rw [← h4]; exact h3))
  have hJ : IsProbabilityMeasure (J K) := N7_1F.isProb_word K _
  obtain ⟨E, hE1, hE, hE2⟩ := h0.exists_measurable_mem
  have h1 := ae_of_ae_map hφ.aemeasurable (Measure.ae_ae_of_ae_prod hE1)
  have hF : Measurable fun a : Walls × HField => (φ a.1, -a.2) := (hφ.comp measurable_fst).prodMk (N34_5FinDsk.meas_neg.comp measurable_snd)
  have h2 : ∀ᵐ a ∂((lawR (dual K) z w).map fun h => wls (L h) (R h)).prod (plainHeights (dual (dual K))).law, (φ a.1, -a.2) ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae (hF hE)).2 ?_
    filter_upwards [h1] with W h3
    exact neg_J hK.1 (Φ := fun g => (φ W, g) ∈ E) h3
  rw [← law_const hC.given] at h2
  have h5 := ae_of_ae_map (hC.given.1.prodMk hC.given.2.1) h2
  have h6 := ae_of_ae_map hC.given.1 e
  refine (ae_restrict_iff'₀ hnull).1 ?_
  filter_upwards [h5, h6] with h h7 h8
  rw [h8]; exact hE2 _ h7

/-- **From a random target independent of the field to the hosts.** -/
theorem every_prod (I : Inp) {Φ : ℝ → ℂ → HField → Prop}
    (h : ∀ K, narrow K → ∀ ν : Measure ℂ, IsFiniteMeasure ν → (∀ᵐ v ∂ν, v ∈ H) → ∀ᵐ x ∂ν.prod (J K), Φ K x.1 x.2) :
    Every fun d => Φ d.K d.q d.g := by
  intro K z L R hK hR
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hij]; exact lt_irrefl _
  filter_upwards [join_prod (p := fun x => Φ K x.1 x.2) I hK (hR.two i) (z j) (h K hK), lk_ae I hK hR hij, siteStep I K z L R hK hR] with h h2 h3 h4 hc
  have h5 := h2 (h3.iff.2 hc.1)
  rw [q_tgt hc (h4 i j hc)]
  exact h5

/-- **The step `JntStep`.** -/
theorem jntStep : JntStep := fun I _ h66 h67 =>
  every_prod I (Φ := Stp) fun _ hK _ _ h => stp_prod I.h353 h66 h67 hK h

end IGBlueprint.Lib.N63_5Fin
