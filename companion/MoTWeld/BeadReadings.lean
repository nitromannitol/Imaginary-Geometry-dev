import MoTWeld.CircleLimit
import MoTWeld.EdgeLimit
import MoTWeld.LabelledPoints

/-!
# Almost every bead has all readings of Section 76

`beadReadings`: the strip form `k` of a bead `h` has circle averages and an area, and inward averages and lengths on both shores, all along all radii;
they are the area and the bank lengths of `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Readings

open MoT.Anc

theorem flat_half : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

/-! ## The chosen limit on a shore -/

/-- Under `InwardPatch` the approximate lengths of a compact set are finite for small radii. -/
theorem strip_fin {γ : ℝ} {g : Fld quantumStrip} (H : InwardPatch g) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), stripLengthApprox γ g ε K < ⊤ := by
  obtain ⟨δ, hδ, hc, -⟩ := H K hK
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
  have h1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
  have hc' : ContinuousOn (fun y => inwardAverage g y ε) K :=
    hc.comp (f := fun y : ℝ => (y, ε)) (by fun_prop) fun y hy => ⟨hy, hε⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun y => ε ^ (γ^2/4) * Real.exp (γ * inwardAverage g y ε / 2))
    (continuousOn_const.mul ((hc'.const_mul γ).div_const 2).rexp)
  unfold stripLengthApprox weight
  rw [ite_eq_left h1, withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC x hx))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A limit of the lengths along all radii is the chosen dyadic limit. -/
theorem stripLimit_eq {γ : ℝ} {g : Fld quantumStrip} (H : InwardPatch g) {ν : Measure ℝ} (h : StripLengthLimit γ g ν) :
    stripLengthLimit γ g = ν :=
  Lib.N76_1Fin.dyadicMeasure_eq isOpen_univ ⟨h.1, h.2.1, fun _ _ hB => Lib.N76_1Fin.tendsto_dyadic.eventually (strip_fin H hB),
    fun f h1 h2 h3 => (h.2.2 f h1 h2 h3).comp Lib.N76_1Fin.tendsto_dyadic⟩

/-! ## The area of the strip form -/

/-- The area of the strip form is carried by `exp` to the area of the bead. -/
theorem area_exp {γ : ℝ} {h : HField} (R : AreaRule γ hWin h) :
    diffuseSupport (points quantumStrip) (qArea γ (chg γ quantumStrip Complex.exp h)) ∧
      (qArea γ (chg γ quantumStrip Complex.exp h)).map Complex.exp = qArea γ h := by
  have e0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [Lib.N25_2.regular_zero, add_zero]
  have h1 := R (fun _ => 0) continuousOn_const quantumStrip Complex.exp conf_exp
  rw [e0] at h1
  have hi : Conf (id : ℂ → ℂ) hWin hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩
  have h2 := (R (fun _ => 0) continuousOn_const hWin id hi).1.1
  rw [e0, chg_id] at h2
  refine ⟨h1.2.1, ?_⟩
  ext B hB
  have mS : MeasurableSet (points quantumStrip) := quantumStrip.isOpen.measurableSet
  have mH : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have me : Measurable Complex.exp := Complex.measurable_exp
  rw [Measure.map_apply me hB, ← measure_inter_add_sdiff (Complex.exp ⁻¹' B) mS,
    measure_mono_null (show Complex.exp ⁻¹' B \ points quantumStrip ⊆ (points quantumStrip)ᶜ from fun z hz => hz.2) h1.1.1, add_zero,
    h1.2.2 _ inter_subset_right ((me hB).inter mS)]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [image_preimage_inter, confOnto_exp.2.image_eq, ← measure_inter_add_sdiff B mH,
    measure_mono_null (show B \ points hWin ⊆ (points hWin)ᶜ from fun z hz => hz.2) h2, add_zero]

/-! ## One field -/

/-- What is used of a bead `h`, for the strip form `k`. -/
theorem readings_of {γ : ℝ} {h : HField} (RA : AreaRule γ hWin h) (RE : EdgeRule γ hWin {0}ᶜ h)
    (hq : qArea γ (chg γ quantumStrip Complex.exp h) = areaLimit γ (chg γ quantumStrip Complex.exp h))
    (hA : CirclePatch (chg γ quantumStrip Complex.exp h) (points quantumStrip) ∧
      AreaLimit γ (chg γ quantumStrip Complex.exp h) (qArea γ (chg γ quantumStrip Complex.exp h)))
    (hE : ∀ s, InwardPatch (chg γ quantumStrip (shoreChart s) h) ∧
      StripLengthLimit γ (chg γ quantumStrip (shoreChart s) h) (edgeLen γ univ (chg γ quantumStrip (shoreChart s) h)))
    (hT : 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) :
    let k := chg γ quantumStrip Complex.exp h
    StripReadings γ k ∧ (∀ s, (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s) ∧
      (areaLimit γ k).map Complex.exp = qArea γ h := by
  intro k
  obtain ⟨a1, a2⟩ := area_exp RA
  have hs : ∀ s, stripLengthLimit γ (stripShore k s) = edgeLen γ univ (stripShore k s) := fun s => by
    rw [stripShore_exp]; exact stripLimit_eq (hE s).1 (hE s).2
  have hb : ∀ s, (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s := fun s => by
    rw [hs]; exact edgeLen_shore RE s
  have ha : (areaLimit γ k).map Complex.exp = qArea γ h := by rw [← hq]; exact a2
  refine ⟨⟨hA.1, ?_, ?_, ?_, fun s => ?_⟩, hb, ha⟩
  · rw [← hq]; exact hA.2
  · rw [← hq]; exact a1
  · have : areaLimit γ k univ = qArea γ h univ := by
      rw [← ha, Measure.map_apply Complex.measurable_exp MeasurableSet.univ, preimage_univ]
    rw [this]; exact ⟨hT.1, hT.2.1⟩
  · have e0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [Lib.N25_2.regular_zero, add_zero]
    have h1 := (RE (fun _ => 0) continuousOn_const quantumStrip (shoreChart s) univ _ (edgeChart_shore s)).2.1
    rw [e0, ← stripShore_exp] at h1
    have h2 : stripLengthLimit γ (stripShore k s) univ = bankTotal γ h s := by
      unfold bankTotal
      rw [← hb s, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
    have h3 := hE s
    rw [← stripShore_exp] at h3
    refine ⟨h3.1, ?_, ?_, ?_⟩
    · rw [hs]; exact h3.2
    · rw [hs]; exact h1
    · rw [h2]; exact hT.2.2 s

/-- **The strip form of a bead has all readings**, and they are the area and the bank lengths of the bead. -/
theorem beadReadings :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ c > 0, ∀ᵐ h ∂beadMeasure γ c,
    let k := chg γ quantumStrip Complex.exp h
    StripReadings γ k ∧ (∀ s, (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s) ∧
      (areaLimit γ k).map Complex.exp = qArea γ h := by
  intro γ hγ c hc
  obtain ⟨f1, f2⟩ := (MoT.Sk03.text_fields hγ).2.2.2.2.2.2.1 c hc
  have r := anc_3_1 hγ
  have k1 : LocGFF quantumStrip ((beadMeasure γ c).map (chg γ quantumStrip Complex.exp)) := (MoT.S03S2.closed γ).2.1 _ conf_exp f1
  have k2 : ∀ s, LocGFFEdge quantumStrip univ ((beadMeasure γ c).map (chg γ quantumStrip (shoreChart s))) := fun s =>
    (MoT.S03S2.closed γ).2.2 _ _ _ _ flat_half (edgeChart_shore s) f2
  have m1 := (measurable_chg γ conf_exp).aemeasurable (μ := beadMeasure γ c)
  have m2 := fun s => (measurable_chg γ (conf_shoreChart s)).aemeasurable (μ := beadMeasure γ c)
  filter_upwards [r.1 _ _ f1, r.2.1 _ _ _ flat_half f2, ae_of_ae_map m1 (r.2.2.2.2.1 _ _ k1), ae_of_ae_map m1 (AllRadii.circleAll γ hγ _ _ k1),
    ae_all_iff.2 fun s => ae_of_ae_map (m2 s) (Edge.edgeAll γ hγ _ (k2 s)), ((anc_4_text_tails hγ).2.2.2.2 c hc).1] with h h1 h2 h3 h4 h5 h6
  exact readings_of h1 h2 h3 h4 h5 h6

end MoT.Weld.Readings
