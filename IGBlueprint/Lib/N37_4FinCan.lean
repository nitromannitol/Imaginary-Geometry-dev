import IGBlueprint.Lib.N37_4FinDefs
import IGBlueprint.Lib.N37_2FinRun
import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 37.4: the canonical sample, the conditional laws

`AeSample.fibre`: an almost sure property of all samples holds almost surely under the conditional law of the second ray and the field,
for almost every first ray. `exists_kernels`: the conditional laws `L` and `K` of the statement, with the mixture.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]

/-- The space of a sample. -/
abbrev Spc (U : Window) := Ray × MaxPair U

/-- The sample on this space. -/
def can (U : Window) (p : Seed) (θ : Fin 2 → ℝ) : ConeSample p U (Spc U) := ⟨fun z => z.2.2, fun z => ![z.1, z.2.1], θ⟩

variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω}

theorem aem_first (hd : d.valid P m) : AEMeasurable d.first P := (measurable_pi_apply 0).comp_aemeasurable (N37_2Fin.ae_rg hd).1

theorem aem_second (hd : d.valid P m) : AEMeasurable d.second P := (measurable_pi_apply 1).comp_aemeasurable (N37_2Fin.ae_rg hd).1

theorem aem_h (hd : d.valid P m) : AEMeasurable d.h P := hd.2.2.2.2.2.2.2.2.1.1

theorem isProb (hd : d.valid P m) : IsProbabilityMeasure P := hd.2.2.2.2.2.2.2.1

theorem aem_pair (hd : d.valid P m) : AEMeasurable (fun x => (d.second x, d.h x)) P := (aem_second hd).prodMk (aem_h hd)

theorem aem_all (hd : d.valid P m) : AEMeasurable (fun x => (d.first x, d.second x, d.h x)) P := (aem_first hd).prodMk (aem_pair hd)

theorem measurable_can (θ : Fin 2 → ℝ) : Measurable (can U p θ).γ := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd

/-- **The canonical sample is a sample.** -/
theorem valid_can (hd : d.valid P m) : (can U p d.θ).valid (P.map fun x => (d.first x, d.second x, d.h x)) m := by
  have hT := aem_all hd
  have hprob := isProb hd
  have hUt := N37_2Fin.ne_top hd
  obtain ⟨h1, h2, h3, h4, h5, h6, hfit, hP, hh, hs, hi⟩ := hd
  have hg : ∀ x, (can U p d.θ).γ (d.first x, d.second x, d.h x) = d.γ x := fun x => by
    funext i; fin_cases i <;> rfl
  have hhm : Measurable (can U p d.θ).h := measurable_snd.comp measurable_snd
  refine ⟨h1, h2, h3, h4, h5, h6, hfit, (Measure.isProbabilityMeasure_map_iff hT).2 hP, ⟨hhm.aemeasurable, ?_⟩, fun i => ?_, ?_⟩
  · exact (AEMeasurable.map_map_of_aemeasurable hhm.aemeasurable hT).trans hh.2
  · obtain ⟨a1, a2, a3⟩ := hs i
    refine ⟨a1, ((measurable_pi_apply i).comp (measurable_can d.θ)).aemeasurable, ?_⟩
    dsimp only at a3 ⊢
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at a3 ⊢
    have hm : Measurable fun z : Spc U => ((can U p d.θ).γ z i,
        moveField (around U 0) 0 (d.θ i * p.σ) ((can U p d.θ).h z)) :=
      ((measurable_pi_apply i).comp (measurable_can d.θ)).prodMk
        ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp hhm)
    refine ⟨hm.aemeasurable, ?_⟩
    refine (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hT).trans ?_
    refine Eq.trans ?_ a3.2
    refine congrArg (fun f => P.map f) (funext fun x => ?_)
    show ((can U p d.θ).γ (d.first x, d.second x, d.h x) i, _) = _
    rw [hg x]; rfl
  · obtain ⟨K, hK, hK'⟩ := hi
    have hfst : (P.map fun x => (d.first x, d.second x, d.h x)).map (can U p d.θ).h = P.map d.h :=
      AEMeasurable.map_map_of_aemeasurable hhm.aemeasurable hT
    refine ⟨K, ?_, Eq.mpr (congrArg (fun ν => ∀ᵐ x ∂ν, iIndepFun (fun (i : Fin 2) (z : Fin 2 → Ray) => z i) (K x)) hfst) hK'⟩
    have e : (P.map fun x => (d.first x, d.second x, d.h x)) = P.map (hT.mk _) := Measure.map_congr hT.ae_eq_mk
    rw [e]
    refine (N9_4Fin.given_map hT.measurable_mk hhm (measurable_can d.θ)).2 ?_
    refine N27_1Fin.given_congr (F := d.h) ?_ (hT.ae_eq_mk.mono fun x hx => by
      show d.h x = (can U p d.θ).h (hT.mk _ x)
      rw [← hx]; rfl)
    refine N25_1Fin.given_congr hK (hT.ae_eq_mk.mono fun x hx => ?_)
    show d.γ x = (can U p d.θ).γ (hT.mk _ x)
    rw [← hx, hg x]

/-- **An almost sure property of all samples holds in almost every fibre.** -/
theorem AeSample.fibre {R : (p : Seed) → (U : Window) → (Fin 2 → ℝ) → Ray → Ray → Fld U → Prop} (hR : AeSample R)
    (hd : d.valid P m) {K : Ray → Measure (MaxPair U)} (hK : Given P d.first (fun x => (d.second x, d.h x)) K) :
    ∀ᵐ a ∂P.map d.first, ∀ᵐ y ∂K a, R p U d.θ a y.1 y.2 := by
  have hP := isProb hd
  have h1 := hR (can U p d.θ) m _ (valid_can hd)
  have : Nonempty (MaxPair U) := ⟨(default, 0)⟩
  obtain ⟨κ, hκ, hκK, he⟩ := N1_1.map_pair_eq_compProd hK
  have hf : IsProbabilityMeasure (P.map d.first) := (Measure.isProbabilityMeasure_map_iff (aem_first hd)).2 hP
  have h2 : ∀ᵐ z ∂(P.map d.first) ⊗ₘ κ, R p U d.θ z.1 z.2.1 z.2.2 := by rw [← he]; exact h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, hκK] with a h3 h4
  rw [← h4]; exact h3

/-- The conditional laws are probability measures. -/
theorem ae_prob {K : Ray → Measure (MaxPair U)} (hK : Given P d.first (fun x => (d.second x, d.h x)) K) :
    ∀ᵐ a ∂P.map d.first, IsProbabilityMeasure (K a) := hK.2.2.2.1

end IGBlueprint.Lib.N37_4Fin
