import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 62.6, `CopiesStep`: small general lemmas

Copies, with their proofs, of `N65_4Fin.part_one`, `N47_4Fin.line_end`, `N63_3Fin.meas_cut`, `N65_3Fin.sub_clock` and `N61_3Fin.given_on`, so that node 62.6
does not import the files of the nodes 47.4, 61.3, 63.3 and 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib

/-- The part from the end on is a point. -/
theorem part_one (c : Curve) : c.part 1 1 = Curve.const (c.run 1) := by
  show Curve.ofFun _ = Curve.ofFun _
  congr 1; funext s; norm_num

theorem line_end (x y : ℝ) : (linePiece x y).finish = realPt y := by
  obtain ⟨p, hp, hpu⟩ := N43_3Fin.line_eq x y
  rw [hp, N4_3Rep.finish_ofRaw, hpu]; simp

theorem meas_cut (p r : ℝ) : Measurable fun c : Curve => c.part p r :=
  CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := (p, r))))

/-- The clock of a part, with its order. -/
theorem sub_clock (c : Curve) (u w : ℝ) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ SurjOn κ unitInterval unitInterval ∧ MapsTo κ unitInterval unitInterval ∧
    MonotoneOn κ unitInterval ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (c.part u w).part (κ a) (κ b) = c.part (u + (w - u) * a) (u + (w - u) * b) := by
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => c.run (u + (w - u) * s)) ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  refine ⟨κ, hκ.zero, hκ.one, hκ.surj, hκ.maps, hκ.mono, fun a b ha hab hb => ?_⟩
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine (N47_2Fin.part_of (d := c.part u w) (G := fun s => c.run (u + (w - u) * s)) hab (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht =>
    hκ.run t (hs ht)).trans ?_
  refine N1_2.ofFun_congr fun s _ => ?_
  show c.run _ = c.run _
  congr 1; ring

/-- A conditional law on an event of the condition. -/
theorem given_on {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y}
    {S : Set X} (h : Given P F G κ) (hS : MeasurableSet S) : Given (P.restrict (F ⁻¹' S)) F G κ := by
  have hE : NullMeasurableSet (F ⁻¹' S) P := h.1.nullMeasurable hS
  have hac : P.restrict (F ⁻¹' S) ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hmap : (P.restrict (F ⁻¹' S)).map F ≪ P.map F := by
    rw [← Measure.restrict_map_of_aemeasurable h.1 hS]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine ⟨h.1.mono_ac hac, h.2.1.mono_ac hac, h.2.2.1.mono_ac hmap, hmap.ae_le h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [Measure.restrict_apply₀' hE, Measure.restrict_restrict₀' hE, ← preimage_inter]
  have := h.2.2.2.2 (A ∩ S) B (hA.inter hS) hB
  rw [← this]
  congr 1
  ext y
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

end IGBlueprint.Lib.N62_6Fin.QC
