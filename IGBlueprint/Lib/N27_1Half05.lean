import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N25_6TerminalCommonField

/-! Piece 4.05 of the first half of node 27.1: the joint law of the cut sample and the word field,
equivalent to the word field on the second coordinate, with the common observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

/-- A common observation whose two laws are equivalent keeps the second marginal equivalent. -/
theorem exists_common_observation_equiv {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X → Z) (hf : Measurable f) (g : Y → Z) (hg : Measurable g)
    (hobs : μ.map f ≪ ν.map g) (hback : ν.map g ≪ μ.map f) :
    ∃ J : Measure (X × Y), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
      J.map Prod.snd ≪ ν ∧ ν ≪ J.map Prod.snd ∧ ∀ᵐ z ∂J, f z.1 = g z.2 := by
  let Ψ := fun y => (g y, y)
  have hΨ : Measurable Ψ := hg.prodMk measurable_id
  let Q := ν.map Ψ
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let K := Q.condKernel
  haveI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel Q.condKernel)
  have hQ1 : Q.fst = ν.map g := by
    rw [Measure.fst, Measure.map_map measurable_fst hΨ]
    rfl
  have hQ2 : Q.snd = ν := by
    rw [Measure.snd, Measure.map_map measurable_snd hΨ]
    exact Measure.map_id
  have hdis : (ν.map g) ⊗ₘ K = Q := by
    rw [← hQ1]
    exact Q.disintegrate Q.condKernel
  have hae : ∀ᵐ z ∂ν.map g, ∀ᵐ y ∂K z, g y = z := by
    have hm : MeasurableSet {p : Z × Y | g p.2 = p.1} :=
      measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    refine (Measure.ae_compProd_iff hm).1 ?_
    rw [hdis]
    exact (ae_map_iff hΨ.aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
  haveI : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let J := μ ⊗ₘ (K.comap f hf)
  have hsnd : J.map Prod.snd = ((μ.map f) ⊗ₘ K).snd := by
    refine Measure.ext fun A hA => ?_
    rw [show J.map Prod.snd = J.snd from rfl, Measure.snd_apply hA, Measure.snd_apply hA,
      Measure.compProd_apply (measurable_snd hA), Measure.compProd_apply (measurable_snd hA),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_snd hA)) hf]
    rfl
  have hν : ((ν.map g) ⊗ₘ K).snd = ν := by rw [hdis, hQ2]
  refine ⟨J, inferInstance, Measure.fst_compProd _ _, ?_, ?_, ?_⟩
  · rw [hsnd]
    refine (Measure.AbsolutelyContinuous.map (hobs.compProd_left K) measurable_snd).trans ?_
    exact (show ((ν.map g) ⊗ₘ K).snd ≪ ν by rw [hν])
  · rw [hsnd]
    refine (show ν ≪ ((ν.map g) ⊗ₘ K).snd by rw [hν]).trans ?_
    exact Measure.AbsolutelyContinuous.map (hback.compProd_left K) measurable_snd
  · have hm : MeasurableSet {p : X × Y | f p.1 = g p.2} :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
    refine (Measure.ae_compProd_iff hm).2 ?_
    have h := ae_of_ae_map hf.aemeasurable (hobs.ae_le hae)
    filter_upwards [h] with x hx
    exact hx.mono fun y hy => hy.symm

variable {k y : ℝ} {e : Side} {r : Rec} {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window}
    {μ : Measure WallSample}

theorem jointLaw [IsProbabilityMeasure μ]
    (hfit : (Corridor.mk hWin obs 0 y f a).fits (cutResidual WallU r))
    (hlaw : (μ.map Prod.snd).map (restrictField (cutResidual WallU r)) =
      gffLaw (cutResidual WallU r) m)
    (hc : (Corridor.mk hWin obs 0 y f a).comparison (cutResidual WallU r) k (wallWordA k e y) m) :
    ∃ L, Joint k e r y f a obs μ L := by
  set A := cutResidual WallU r with hA
  have hAU : A ≤ WallU := fun z hz => (interior_subset hz).1
  set w := wallWordA k e y with hw
  haveI := N7_1F.isProb_word k w
  obtain ⟨_,_,hH,_,_,_,hobs,_,_,_,hd,hi,hmap,hLift,_⟩ := hfit
  dsimp only at hH hobs hd hi hmap hLift
  have hmd : Measurable (coordField obs f a (chi k) : Fld A → Fld obs) :=
    measurable_pullAdd_window (hd.mono hobs) (hi.mono hobs) (hmap.mono_left hobs)
      (continuousOn_const.mul (hLift.1.mono hobs))
  let F (x : WallSample) := coordField obs f a (chi k) (restrictField A x.2)
  have hF : Measurable F := hmd.comp ((N25_2.measurable_restrictField hAU).comp measurable_snd)
  have hg : Measurable (restrictField (U:=hWin) obs) :=
    N25_2.measurable_restrictField (hobs.trans hH)
  have hobsLaw : μ.map F = (gffLaw A m).map (coordField obs f a (chi k)) := by
    rw [← hlaw, Measure.map_map (N25_2.measurable_restrictField hAU) measurable_snd,
      Measure.map_map hmd ((N25_2.measurable_restrictField hAU).comp measurable_snd)]
    rfl
  obtain ⟨L, hL, h1, h2, h3, h4⟩ := exists_common_observation_equiv μ (w.field k) F hF _ hg
    (hobsLaw.symm ▸ hc.1) (hobsLaw.symm ▸ hc.2)
  exact ⟨L, ⟨hL, h1, ⟨h2, h3⟩, h4⟩⟩

end IGBlueprint.Lib.N27_1.Q025.Half
