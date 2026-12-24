import IGBlueprint.Lib.N78_MufMid
import IGBlueprint.Lib.N78_MufRed
import IGBlueprint.Lib.N78_MufMix

/-!
# Node 78.1: `LawStep` from the parts (a), (b), (c)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

theorem lawStep_of_plane (hkm : KeptMeas) (hP : PlaneLaw) (hb : ChamberStep) : LawStep := by
  intro p P _ hp hR u hu j k m
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨G, hG, hch⟩ := hb p P hp hR u hu j k m
  have hk := hkm p P hp hR u hu j k m
  filter_upwards [hG, hP p P hp hR u hu j k m, ae_of_ae_map hk (redraw_same hk hG)] with x hxG hpl hsame
  intro I B h1 h2 h3 h4 h5 h6 h7 h9 D₀ hD₀ hD₁ hD₂ c hc hcr
  obtain ⟨hlaw, hind⟩ := hpl h9
  obtain ⟨n, hinj, hn, hD⟩ := hch x hxG I B h1 h2 h3 h4 h5 h6 h7 h9 D₀ hD₀ hD₁ hD₂
  choose ψ hψ hψl hψp using hD
  set S := orderedPrefix x.1 (u - (k : ℝ)) with hS
  set κ := redraw P j (u - (k : ℝ)) m (kept j (u - (k : ℝ)) m x) with hκ
  have hmk : IsMarkovKernel (redraw P j (u - (k : ℝ)) m) := by unfold redraw; infer_instance
  have hpr : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (redraw P j (u - (k : ℝ)) m _))
  have hread : ∀ᵐ y ∂κ, ∀ D : full I (pr B j) (!j), D.1.piece (c y) = ψ D (fam (pr x j) j S (n D) (pr y (!j))) := by
    filter_upwards [hsame, hcr] with y hy hB D
    obtain ⟨B', b1, b2, b3⟩ := hB
    rw [b3]
    exact hψp D y hy.2 hy.1 B' b1 b2
  have hpc : ∀ D : Chamber, Measurable fun B : Curve => D.piece B := fun D => N79_1Rul.measurable_piece D
  refine ⟨?_, fun D hDf => ⟨(hpc D).aemeasurable, ?_⟩, ?_⟩
  · have hord : ∀ᵐ y ∂κ, I.ordered (if (!j) then (pr B j, c y) else (c y, pr B j)) := by
      filter_upwards [hcr] with y ⟨B', b1, b2, b3⟩
      have e1 : (if (!j) then (pr B j, c y) else (c y, pr B j) : DirectedPair) = B' := by
        rw [b3, ← b2]
        cases j <;> rfl
      rw [e1]
      exact b1.1.1
    exact E3.ae_map_code κ c hc.aemeasurable id measurable_id (fun C : Curve => I.ordered (if (!j) then (pr B j, C) else (C, pr B j))) hord
  · rw [Measure.map_map (hpc D) hc]
    have e1 : ((fun B : Curve => D.piece B) ∘ c) =ᵐ[κ] ψ ⟨D, hDf⟩ ∘ fun y => fam (pr x j) j S (n ⟨D, hDf⟩) (pr y (!j)) :=
      hread.mono fun y hy => hy ⟨D, hDf⟩
    have hl := hlaw _ (hn ⟨D, hDf⟩)
    rw [Measure.map_congr e1, ← AEMeasurable.map_map_of_aemeasurable (hψ ⟨D, hDf⟩).aemeasurable hl.1, hl.2]
    exact hψl ⟨D, hDf⟩
  · have i1 : iIndepFun (fun (D : full I (pr B j) (!j)) (y : DirectedPair) => fam (pr x j) j S (n D) (pr y (!j))) κ :=
      hind.precomp (g := fun D => (⟨n D, hn D⟩ : Mid (pr x j) m j S)) fun a b h => hinj (congrArg Subtype.val h)
    have i2 := i1.comp (fun D => ψ D) hψ
    have i3 : iIndepFun (fun (D : full I (pr B j) (!j)) (y : DirectedPair) => D.1.piece (c y)) κ :=
      i2.congr fun D => hread.mono fun y hy => (hy D).symm
    have hm : ∀ D : full I (pr B j) (!j), Measurable fun B : Curve => D.1.piece B := fun D => hpc D.1
    have hmc : IsProbabilityMeasure (κ.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_
    have i4 := (iIndepFun_iff_map_fun_eq_infinitePi_map fun D => (hm D).comp hc).1 i3
    rw [Measure.map_map (Measurable.of_eval hm) hc]
    refine i4.trans (congrArg Measure.infinitePi (funext fun D => ?_))
    exact (Measure.map_map (hm D) hc).symm

/-- **`LawStep` from its three parts.** -/
theorem lawStep_of (hkm : KeptMeas) (ha : LensStep) (hb : ChamberStep) (hc : TipStep) : LawStep := lawStep_of_plane hkm (ha hc hkm) hb

end IGBlueprint.Lib.N78_Muf
