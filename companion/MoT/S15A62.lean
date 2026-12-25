import MoT.S15A6J
import MoT.S15A1

/-!
# 15.A62, row 15.A6 (d): the Poisson reading (`21-thin` 129-202, Lemma `l:pointzoom`)

The records of the chain at the contact, for the field `h + b_N`, tend to those of the thin wedge `W_w`. The limit at a fixed label is `label_limit` (Corollary 8.2, the trivial germ at label `0`, the shift of the wedge); here it is
integrated over the labels, which have finite total mass by 15.A1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15

theorem leb_pos : ∀ᵐ s ∂Lev.leb, 0 < s := by
  unfold Lev.leb
  refine (ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi).2 ((ae_restrict_iff' measurableSet_Ici).2 ?_)
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs hs'
  exact Real.toNNReal_pos.2 (lt_of_le_of_ne hs' (Ne.symm hs))

/-- **15.A62, the Poisson reading** (Lemma `l:pointzoom`). -/
theorem poisson_reading {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {ℓ : Stage → ℝ≥0 → ℝ≥0} (hℓ : ContactClock γ w ℓ) :
    Reads γ w ℓ (wedge γ w) := by
  intro L _ f hf ⟨C₀, hC₀⟩
  have := prob_fwd hγ hw
  have hC : ∀ x, |f x| ≤ |C₀| + 1 := fun x => (hC₀ x).trans ((le_abs_self C₀).trans (by linarith))
  have hC0 : 0 < |C₀| + 1 := by positivity
  set C := |C₀| + 1
  obtain ⟨-, C₁, -, hA⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  have hfin := (hA ℓ hℓ).2.1.2
  have : IsFiniteMeasure (contactLaw γ w ℓ) := ⟨hfin⟩
  -- the event, made measurable
  have hQn : NullMeasurableSet {q : ℝ≥0 × Stage | cX ℓ q.2 q.1 < 1} (Lev.leb.prod (fwdLaw γ w)) :=
    nullMeasurableSet_lt (measurable_fst.comp_aemeasurable (aem_seg hγ hw hℓ)) aemeasurable_const
  obtain ⟨Q, hQ, hQe⟩ : ∃ Q, MeasurableSet Q ∧ Q =ᵐ[Lev.leb.prod (fwdLaw γ w)] {q : ℝ≥0 × Stage | cX ℓ q.2 q.1 < 1} :=
    ⟨_, measurableSet_toMeasurable _ _, hQn.toMeasurable_ae_eq⟩
  have hc : contactLaw γ w ℓ = (Lev.leb.prod (fwdLaw γ w)).restrict Q := (Measure.restrict_congr_set hQe).symm
  have hcp : (contactLaw γ w ℓ).prod (modelH (w / γ)) = ((Lev.leb.prod (fwdLaw γ w)).prod (modelH (w / γ))).restrict (Q ×ˢ univ) := by
    rw [hc, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the labels apart from the chord and the field
  have hψ := (measurePreserving_prodAssoc Lev.leb (fwdLaw γ w) (modelH (w / γ))).symm
  set ψ : ℝ≥0 × (Stage × HField) ≃ᵐ (ℝ≥0 × Stage) × HField := MeasurableEquiv.prodAssoc.symm
  have hfm : AEStronglyMeasurable (fun q => f (tall γ ℓ L q)) (((Lev.leb.prod (fwdLaw γ w)).prod (modelH (w / γ))).prod volume) :=
    (hf.comp_aemeasurable (aem_tall hγ hw hℓ L (w / γ))).aestronglyMeasurable
  have hF1 : AEStronglyMeasurable (fun q : (ℝ≥0 × (Stage × HField)) × ℝ => f (tall γ ℓ L (ψ q.1, q.2)))
      ((Lev.leb.prod ((fwdLaw γ w).prod (modelH (w / γ)))).prod volume) :=
    hfm.comp_measurePreserving (hψ.prod (MeasurePreserving.id volume))
  have hF2 := (hF1.comp_measurePreserving
    (measurePreserving_prodAssoc Lev.leb ((fwdLaw γ w).prod (modelH (w / γ))) (volume : Measure ℝ)).symm).prodMk_left
  have hset : MeasurableSet (Q ×ˢ (univ : Set HField)) := hQ.prod MeasurableSet.univ
  have hm1 : ((Lev.leb.prod (fwdLaw γ w)).prod (modelH (w / γ))) (Q ×ˢ univ) = contactLaw γ w ℓ univ := by
    rw [Measure.prod_prod, measure_univ, mul_one, hc, Measure.restrict_apply_univ]
  have hm2 := hψ.measure_preimage hset.nullMeasurableSet
  have key := mix (σ := Lev.leb) (μ := (fwdLaw γ w).prod (modelH (w / γ))) (Q := ψ ⁻¹' (Q ×ˢ univ)) (C := C)
    (W := ∫ c, f (record γ L c) ∂wedge γ w) (F := fun N q => ∫ b, f (tall γ ℓ L (ψ q, b)) ∂heightLaw N)
    (ψ.measurable hset) (by rw [hm2, hm1]; exact hfin.ne) (fun N hN => avg_meas hF1 hN)
    (fun N hN q => height_bound (fun _ => hC _) hN) (by
      filter_upwards [leb_pos, hF2] with s hs hm S hS
      exact label_limit hγ hw hw' hℓ hf hC0 hC hs hm hS)
  rw [measureReal_def, hm2, hm1] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := S15A52.height_prob hN
  have hac : ((contactLaw γ w ℓ).prod (modelH (w / γ))).prod (heightLaw N) ≪
      ((Lev.leb.prod (fwdLaw γ w)).prod (modelH (w / γ))).prod volume := by
    rw [hcp]; exact Measure.restrict_le_self.absolutelyContinuous.prod (height_ac N)
  rw [integral_prod _ (Integrable.of_bound (hfm.mono_ac hac) C (ae_of_all _ fun q => hC _)), hcp]
  exact hψ.setIntegral_preimage_emb ψ.measurableEmbedding (fun q => ∫ b, f (tall γ ℓ L (q, b)) ∂heightLaw N) (Q ×ˢ univ)

end MoT.S15A6
