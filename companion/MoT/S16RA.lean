import MoT.S16RAA
import MoT.S16RAC
import MoT.S16RAD

/-!
# 16.Ra: a cone in any embedding is a sample in another chart

`(h, c)` has the law of the slit cone on invariant events (`law_invariant`); `J` is a Borel function of the orbit which separates almost all orbits
(`exists_invariant`, with the radius of area one, `ae_rad`); `κ` is the conditional law of the sample of `coneSlit γ W` given `J`, at the value `J (h, c)`.
28.J1 is `every_presentation` in `S16RAJ.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RA

theorem act_eq (γ : ℝ) {n : ℕ} {a : ℂ} (ha : a ≠ 0) (p : Dec ⊤ n) : act γ a p = mulDec γ a p := by unfold act; rw [nz_eq ha]

/-- **16.Ra** (text 22-zip, lines 771 to 793): if the surface of `h` is the cone of weight `W` and the ray `c` is independent of `h`, then on an extension of the space there is a sample of
`coneSlit γ W` which is `(h, c)` in another chart `z ↦ a z`. -/
theorem any_embedding : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → PlaneField} {c : Ω → Fin 1 → Curve}
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (MoT.Sk16.outLaw γ W)))),
    ∃ κ : Kernel Ω (Dec ⊤ 1), IsMarkovKernel κ ∧ P.bind κ = coneSlit γ W ∧
      ∀ᵐ ω ∂P, ∀ᵐ q ∂κ ω, ∃ a : ℂ, a ≠ 0 ∧ q = mulDec γ a (h ω, c ω) := by
  intro γ W hγ hW Ω _ P _ h c hh hc
  have := std_plane 1
  have := ray_prob hγ hW
  have : IsProbabilityMeasure (coneSlit γ W) := inferInstanceAs (IsProbabilityMeasure ((coneField γ W).prod (oneCurve (Sk16.outLaw γ W))))
  obtain ⟨J, E, hJ, hE, h2, h3, h4⟩ := exists_invariant (X := Dec ⊤ 1) (act := act γ) (r := fun p => rad γ p.1) (measurable_act γ 1)
    (fun a b ha hb p => act_act γ ha hb p) (fun p => by rw [act_eq γ one_ne_zero, mulDec_one]) (measurable_rad.comp measurable_fst) fun p => rad_pos _
  have hE1 : ∀ᵐ q ∂coneSlit γ W, q ∈ E :=
    (Measure.quasiMeasurePreserving_fst (μ := coneField γ W) (ν := oneCurve (Sk16.outLaw γ W)) |>.ae (ae_rad hγ hW)).mono fun q hq =>
      h3 q fun s hs => by rw [act_eq γ hs]; exact hq s hs
  have inv : ∀ D : Set (Dec ⊤ 1), MeasurableSet D → (∀ s : ℂ, s ≠ 0 → ∀ p, act γ s p ∈ D ↔ p ∈ D) → P.map (fun ω => (h ω, c ω)) D = coneSlit γ W D :=
    fun D hD hi => law_invariant hγ hW hh hc hD fun s hs p => by rw [← act_eq γ hs]; exact hi s hs p
  have hE2 : ∀ᵐ ω ∂P, (h ω, c ω) ∈ E := by
    refine ae_of_ae_map hc.1 ?_
    have := inv Eᶜ hE.compl fun s hs p => not_congr (h2 s hs p).2
    exact measure_eq_zero_iff_ae_notMem.1 (this.trans (measure_eq_zero_iff_ae_notMem.2 (hE1.mono fun q hq h' => h' hq))) |>.mono fun q hq => not_not.1 hq
  have hJl : (P.map fun ω => (h ω, c ω)).map J = (coneSlit γ W).map J := Measure.ext fun B hB => by
    rw [Measure.map_apply hJ hB, Measure.map_apply hJ hB]
    exact inv _ (hJ hB) fun s hs p => by rw [mem_preimage, mem_preimage, (h2 s hs p).1]
  let S : Ω → Dec ⊤ 1 := hc.1.mk _
  have hS : Measurable S := hc.1.measurable_mk
  have hSe : ∀ᵐ ω ∂P, (h ω, c ω) = S ω := hc.1.ae_eq_mk
  have hJS : P.map (J ∘ S) = (coneSlit γ W).map J := by
    rw [← Measure.map_map hJ hS, ← hJl, Measure.map_congr hSe]
  let κ := condDistrib id J (coneSlit γ W)
  refine ⟨κ.comap (J ∘ S) (hJ.comp hS), inferInstance, ?_, ?_⟩
  · have e : P.bind (κ.comap (J ∘ S) (hJ.comp hS)) = (P.map (J ∘ S)).bind κ := by
      ext B hB
      rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_map (Kernel.measurable_coe κ hB) (hJ.comp hS)]
      rfl
    rw [e, hJS]
    exact (condDistrib_comp_map hJ.aemeasurable aemeasurable_id).trans Measure.map_id
  · have h5 := ae_fibre (μ := coneSlit γ W) hJ measurable_id hE1
    rw [← hJS] at h5
    filter_upwards [ae_of_ae_map (hJ.comp hS).aemeasurable h5, hE2, hSe] with ω h6 h7 h8
    rw [Kernel.comap_apply]
    filter_upwards [h6] with q hq
    have h9 : J q = J (S ω) := hq.2
    obtain ⟨a, ha, e⟩ := h4 _ h7 q hq.1 (by rw [h9, h8])
    exact ⟨a, ha, e.trans (act_eq γ ha _)⟩

end MoT.S16RA
