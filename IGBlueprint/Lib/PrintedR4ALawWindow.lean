import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N35_1Inversion
import IGBlueprint.Lib.N4_1CorrH

/-!
# The law of the field of a sheet on a window off the singular point

On a window whose closure avoids the singular point the added terms are harmonic. So the field of a sheet on a
window compactly inside it has a law which is absolutely continuous to the law of the restriction of an ordinary
field of the larger window. The larger window is needed: the field of the small window itself, with zero boundary
values, is too small near its boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF

/-- A field with harmonic mean plus a function harmonic on a larger window `W`, seen on `B`, has a law
absolutely continuous to the one of the free field of `W` seen on `B`. -/
theorem restrict_add_ac {V B W : Window} (hV : ZBAdmissible V) {m f : ℂ → ℝ}
    (hm : Harmonic (points V) m) (hWV : W ≤ V) (hc : IsCompact (closure (points B)))
    (hBW : closure (points B) ⊆ points W) (hne : (points W).Nonempty) (hf : Harmonic (points W) f) :
    (gffLaw V m).map (fun h => restrictField B h + regular B f) ≪
      (gffLaw W fun _ => 0).map (restrictField B) := by
  have hBW' : B ≤ W := fun w hw => hBW (subset_closure hw)
  have hBV : B ≤ V := hBW'.trans hWV
  have hW : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hWV hV
  have hfl : LocallyIntegrableOn f (points W) :=
    (N25_2.continuousOn_of_harmonic hf).locallyIntegrableOn W.isOpen.measurableSet
  have hR : ∀ {U : Window}, B ≤ U → Measurable (restrictField (U := U) B) := by
    intro U hBU
    have e : restrictField (U := U) B = restrictDist B := funext fun T => N25_2.restrictField_eq hBU T
    rw [e]
    exact measurable_restrictDist B
  have hτ : Measurable fun T : Fld B => T + regular B f := N25_2.measurable_add_fld _
  have h1 := (N25_2.proper_equiv_ref (U := V) (W := W) (V := B) hV hm hWV hc hBW hne).1.map hτ
  have h2 := (N25_2.proper_equiv_ref (U := W) (W := W) (V := B) hW hf le_rfl hc hBW hne).1
  have e1 : (gffLaw V m).map (fun h => restrictField B h + regular B f)
      = ((gffLaw V m).map (restrictField (U := V) B)).map (fun T => T + regular B f) := by
    rw [Measure.map_map hτ (hR hBV)]
    rfl
  have e2 : ((gffLaw W fun _ => 0).map (restrictField (U := W) B)).map (fun T => T + regular B f)
      = (gffLaw W f).map (restrictField (U := W) B) := by
    rw [N35_1.gffLaw_eq_map_regular hW hfl, Measure.map_map hτ (hR hBW'),
      Measure.map_map (hR hBW') (N25_2.measurable_add_fld _)]
    congr 1
    funext T
    simp only [Function.comp_apply]
    rw [N4_1.restrictField_add hBW', N4_1.restrictField_regular hBW' hfl]
  rw [e1]
  rw [e2] at h1
  exact h1.trans h2

/-- The field of a sheet on a window off the singular point has a law which is absolutely continuous to the law
of the restriction to that window of the free field with mean zero on a larger window. -/
theorem sheet_field_ac (k α β : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (O O' : Window) (hO : IsConnected (points O)) (hO' : IsConnected (points O'))
    (hin : insideCompactly O O') (hc : insideCompactly O' (around hWin z))
    (h0 : (0 : ℂ) ∉ closure (points O'))
    (l : Sheet) (hl0 : l.z = 0) (hl : l.«over» O') :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    moved.law.map (fun h => l.field O (Seed.flow k α β) h) ≪
      ((Background.proper O' 0).law).map (restrictField O) := by
  intro moved
  have hm := harmonic_mirrorMean hb α β hz
  obtain ⟨hHG, hHt, hHc, -⟩ := Lib.N43_1Fin.half_greenian
  have hbv : (Background.proper hWin (mirrorMean b α β z)).valid := Or.inl ⟨hHG, hHt, hm, rfl⟩
  obtain ⟨h1, -, -, h4, h5⟩ := Lib.N25_1.properData_around hbv hHc hHt (show z ∈ points hWin from hz) 0
  simp only [add_zero] at h5
  have hBc : IsCompact (closure (points O)) := hin.1
  have hBW : closure (points O) ⊆ points O' := hin.2
  have hOO' : points O ⊆ points O' := subset_closure.trans hBW
  have hWV : O' ≤ around hWin z := fun w hw => hc.2 (subset_closure hw)
  have hWne : (points O').Nonempty := hO'.nonempty
  have hW0 : O' ≠ ⊤ := by
    intro h
    exact h0 (subset_closure (by rw [h]; trivial))
  have hlawm : moved.law = gffLaw (around hWin z) (fun w => mirrorMean b α β z (w + z)) := ite_eq_right h4
  have hlawW : (Background.proper O' 0).law = gffLaw O' (fun _ => 0) := ite_eq_right hW0
  set p : Seed := Seed.flow k α β with hp
  have hld : DifferentiableOn ℂ l.log (points O') := hl.1
  have hf : Harmonic (points O') (l.insertion p) := by
    intro w hw
    have ha : AnalyticAt ℂ l.log w := hld.analyticAt (O'.isOpen.mem_nhds hw)
    exact (ha.harmonicAt_im.const_smul (c := -p.A)).sub (ha.harmonicAt_re.const_smul (c := p.b))
  rw [hlawm, hlawW]
  exact restrict_add_ac h1.2 h5 hWV hBc hBW hWne hf

end IGBlueprint.PrintedIV.R4A
