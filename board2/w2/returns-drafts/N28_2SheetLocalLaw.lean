import IGBlueprint.Lib.N28_2HarmonicLocalLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The actual sheet field of either a proper background or the
canonical plane background is absolutely continuous on the buffered
observation with respect to the ordinary Dirichlet reference in V. -/
theorem sheet_local_ac {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p)
    {V O : Window} {l : Sheet} (hV : Greenian V) (hO : (points O).Nonempty)
    (hVU : V ≤ b.U) (hOV : insideCompactly O V) (hl : l.«over» V) :
    b.law.map (l.field O p) ≪ (gffLaw V fun _ => 0).map (restrictField (U := V) O) := by
  let μ := (gffLaw V fun _ => 0).map (restrictField (U := V) O)
  let ν := b.law.map (restrictField (U := b.U) O)
  have hOV' : O ≤ V := fun z hz => hOV.2 (subset_closure hz)
  have hVne : (points V).Nonempty := hO.mono hOV'
  have hOU := hOV'.trans hVU
  have hν : ν ≪ μ := by
    rcases hb.1 with hProper | hPlane
    · obtain ⟨hU,hUtop,hm,hg⟩ := hProper
      dsimp only [ν,Background.law]
      rw [if_neg hUtop]
      exact (N25_2.proper_equiv_ref hU.2 hm hVU hOV.1 hOV.2 hVne).1
    · obtain ⟨hU,hm,hg⟩ := hPlane
      have hg' := hb.2.2 hU
      have hr := N21_2.seed_r_pos hp
      -- Transport the dependent field space along the actual plane window.
      cases b with
      | mk W m G =>
        dsimp at hU hg' hVU hOU ⊢
        subst W
        subst G
        dsimp [ν,Background.law]
        exact plane_local_ac hr hV hO hOV (fun _ _ => InnerProductSpace.harmonicAt_const 0)
  have hshift := harmonic_shift_equiv hV hO hOV (sheet_insertion_harmonic (p := p) hl)
  have hR := N25_2.measurable_restrictField hOU
  have hAdd := N25_2.measurable_add_fld (regular O (l.insertion p))
  have he : b.law.map (l.field O p) = ν.map (fun h => h + regular O (l.insertion p)) := by
    rw [Measure.map_map hAdd hR]
    rfl
  rw [he]
  have hAC : ν.map (fun h => h + regular O (l.insertion p)) ≪
      μ.map (fun h => h + regular O (l.insertion p)) := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
    rw [Measure.map_apply hAdd hS] at hzero ⊢
    exact hν hzero
  exact hAC.trans hshift.1

end IGBlueprint.Lib.N28_2
