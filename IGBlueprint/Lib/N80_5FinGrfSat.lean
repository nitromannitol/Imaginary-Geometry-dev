import IGBlueprint.Lib.N22_1FinCons
import IGBlueprint.Lib.N80_5FinFix

/-!
# Node 80.5: what is a function of the stopped ray and measurable on the histories is read from the stopped ray

* `read_of_function`: if a measurable `f` is almost surely some function (not known to be measurable) of `X`, it is almost
  surely a measurable function of `X`: integrate `f` against the conditional law given `X`.
* `read_stop`: the same for a function of an exit pair which reads only the stopped ray.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 N22_1Fin
open scoped NNReal ENNReal Real Classical

theorem read_of_function {Ω S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S]
    [StandardBorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → S} (hX : AEMeasurable X P) {f : Ω → ℂ}
    (hf : AEStronglyMeasurable f P) (h : S → ℂ) (hfh : ∀ᵐ ω ∂P, f ω = h (X ω)) :
    ∃ h' : S → ℂ, Measurable h' ∧ ∀ᵐ ω ∂P, f ω = h' (X ω) := by
  set Y := hX.mk X with hY
  have hYm : Measurable Y := hX.measurable_mk
  set F := hf.mk f with hF
  have hFm : StronglyMeasurable F := hf.stronglyMeasurable_mk
  have hall : ∀ᵐ ω ∂P, F ω = h (Y ω) := by
    filter_upwards [hfh, hX.ae_eq_mk, hf.ae_eq_mk] with ω h1 h2 h3
    exact h3.symm.trans (h1.trans (congrArg h h2))
  obtain ⟨D, hDs, hDm, hD0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have h1 := compProd_map_condDistrib (X := Y) (Y := (id : Ω → Ω)) (μ := P) hYm.aemeasurable measurable_id.aemeasurable
  have h2 : ∀ᵐ q ∂P.map (fun ω => (Y ω, id ω)), q.2 ∉ D ∧ Y q.2 = q.1 := by
    refine (ae_map_iff (hYm.prodMk measurable_id).aemeasurable
      ((hDm.compl.preimage measurable_snd).inter (measurableSet_eq_fun (hYm.comp measurable_snd) measurable_fst))).2 ?_
    exact (measure_eq_zero_iff_ae_notMem.1 hD0).mono fun ω hω => ⟨hω, rfl⟩
  rw [← h1] at h2
  have h3 := ae_of_ae_map hYm.aemeasurable (Measure.ae_ae_of_ae_compProd h2)
  refine ⟨fun s => ∫ ω, F ω ∂condDistrib (id : Ω → Ω) Y P s, (hFm.integral_kernel (κ := condDistrib (id : Ω → Ω) Y P)).measurable, ?_⟩
  filter_upwards [h3, hall, hX.ae_eq_mk, hf.ae_eq_mk] with ω h4 h5 h6 h7
  rw [h7, h6]
  have h8 : ∀ᵐ x ∂condDistrib (id : Ω → Ω) Y P (Y ω), F x = F ω := by
    filter_upwards [h4] with x hx
    have h9 : F x = h (Y x) := by
      by_contra hc
      exact hx.1 (hDs hc)
    rw [h9, hx.2, h5]
  show F ω = ∫ x, F x ∂condDistrib (id : Ω → Ω) Y P (Y ω)
  rw [integral_congr_ae h8, integral_const, probReal_univ, one_smul]

theorem good_absolute {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : e.absolute t ∈ Good := by
  have h1 : Continuous (min t) := continuous_const.min continuous_id
  exact ⟨h.1.comp h1, h.2.1.comp h1, h.2.2.comp h1⟩

/-- A function of the stopped ray which is measurable on the histories is known from the stopped ray. -/
theorem read_stop {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {U : Window} (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ExitPair U} (hf : AEMeasurable f P) (hgood : ∀ᵐ ω ∂P, (f ω).1 ∈ Good)
    {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ ((P.map f).map Prod.fst)) {g : ExitPair U → ℂ} (h : ℝ × PlaneRay → ℂ)
    (hgh : ∀ y, g y = h (stopRead τ y)) (hgm : AEStronglyMeasurable (fun ω => g (f ω)) P) :
    AEStronglyMeasurable[readSigma (P.map f) (stopRead τ)] g (P.map f) := by
  set f₁ := hf.mk f with hf₁
  have hf₁m : Measurable f₁ := hf.measurable_mk
  have hff : ∀ᵐ ω ∂P, f ω = f₁ ω := hf.ae_eq_mk
  have hJ : P.map f = P.map f₁ := Measure.map_congr hff
  have hgJ : ∀ᵐ y ∂P.map f, y.1 ∈ Good := by
    rw [hJ]
    refine (ae_map_iff hf₁m.aemeasurable (measurableSet_good.preimage measurable_fst)).2 ?_
    filter_upwards [hff, hgood] with ω h1 h2
    rwa [← h1]
  have hrec : AEMeasurable (stopRead τ) (P.map f) := aemeasurable_record hgJ hτ
  have hcode : Measurable (fun q : ℝ × PlaneRay => (q.1, rayCode q.2)) :=
    measurable_fst.prodMk (measurable_rayCode.comp measurable_snd)
  have hX : AEMeasurable (fun ω => ((stopRead τ (f ω)).1, rayCode (stopRead τ (f ω)).2)) P :=
    hcode.comp_aemeasurable (hrec.comp_aemeasurable hf)
  obtain ⟨h', hh', hae⟩ := read_of_function P hX hgm (fun q => h (q.1, rayDecode q.2)) (by
    filter_upwards [hgood] with ω h1
    rw [hgh]
    refine congrArg h (Prod.ext rfl ?_)
    exact (rayDecode_rayCode (good_absolute h1 _)).symm)
  have hstd : StdAe P := ⟨Ω, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hJ' : ∀ᵐ y ∂P.map f, g y = h' ((stopRead τ y).1, rayCode (stopRead τ y).2) := by
    rw [hJ]
    refine ae_map_of_ae' hf₁m hstd (hJ ▸ stdAe_pair hgJ) ?_
    filter_upwards [hae, hff] with ω h1 h2
    rw [← h2]; exact h1
  set F := hrec.mk (stopRead τ) with hF
  refine ⟨fun y => h' ((F y).1, rayCode (F y).2), Measurable.stronglyMeasurable ?_, ?_⟩
  · intro B hB
    refine mem_readSigma.2 ⟨(hh'.comp (hcode.comp hrec.measurable_mk)) hB, _, (hh'.comp hcode) hB, ?_⟩
    filter_upwards [hrec.ae_eq_mk] with y hy
    rw [hy]; exact Iff.rfl
  · filter_upwards [hJ', hrec.ae_eq_mk] with y h1 h2
    exact h1.trans (congrArg (fun q : ℝ × PlaneRay => h' (q.1, rayCode q.2)) h2)

end IGBlueprint.Lib.N80_5FinGrf

end
