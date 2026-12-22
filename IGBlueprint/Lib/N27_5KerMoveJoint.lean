import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N43_1FinLoc

/-!
# Node 27.5: the joint law behind `cl`, and the exit law of an image, read at physical windows

`rdC z c w`: the field on `w.2` and the curve of the ray from `z` stopped at the exit from `w.1`, read from
the exit pair of the windows moved to the origin. `cl_joint`: its law is, up to null sets, the law of the
field times the kernel `cl`. `rdC_push`: a conformal chart moves this reading by the pull back of the field
and by the action on curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5KerMove

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N28_2Fin (around_maps maps_around measurable_moveField move_back_self move_forth)
open IGBlueprint.Lib.N43_1Fin (Pair Conf imW exit_around inside_around restrict_move)
open IGBlueprint.Lib.N27_5FinLR (mapOn measurable_mapOn mapOn_eq trace_exitCurve)
open IGBlueprint.Lib.N24_3Fin (Ctx push imgM path_img imgM_eq fldI starts_adm adm_ray)

/-- The field on `w.2` and the curve stopped at the exit from `w.1`. -/
def rdC {D : Window} (z : ℂ) (c : ℝ) (w : Window × Window) (x : ExitPair (around D z)) : Fld w.2 × Curve :=
  (moveField w.2 (-z) (-c) (restrictField (around w.2 z) x.2), (exitCurve (around w.1 z) x.1).map (translate z))

section Joint

variable {D : Window} {z : ℂ} {c : ℝ} {w : Window × Window}

theorem around_le {O : Window} (hO : O ≤ D) (z : ℂ) : around O z ≤ around D z := fun _ hv =>
  mem_around.2 (hO (mem_around.1 hv))

theorem meas_rdC (hO : w.2 ≤ D) : Measurable (rdC (D := D) z c w) :=
  (((measurable_moveField maps_around).comp (N25_2.measurable_restrictField (around_le hO z))).comp
    measurable_snd).prodMk ((measurable_tr z).comp ((measurable_exitCurve _).comp measurable_fst))

theorem Pair.exits (hw : Pair (points D) w) (hz : z ∈ points w.1) :
    exitWindow (around w.1 z) (around D z) ∧ exitWindow (around w.2 z) (around D z) := by
  have h2 : w.2 ≤ D := subset_closure.trans hw.sub
  exact ⟨exit_around hz hw.c1 ⟨hw.ins.1, hw.ins.2.trans h2⟩,
    exit_around (hw.ins.2 (subset_closure hz)) hw.c2 ⟨hw.cpt, hw.sub⟩⟩

/-- **The joint law of the field and the stopped curve.** -/
theorem cl_joint {p : Seed} (hp : p.good) {m : ℂ → ℝ} (hdat : properData (around D z) m)
    (hw : Pair (points D) w) (hz : z ∈ points w.1) :
    Equivalent ((exitJoint p m (around w.1 z) (around D z)).map (rdC z c w))
      (((exitJoint p m (around w.1 z) (around D z)).map fun x => (rdC z c w x).1) ⊗ₘ
        cl p z c w.1 w.2) := by
  obtain ⟨hWe, hOe⟩ := Pair.exits hw hz
  have hO : w.2 ≤ D := subset_closure.trans hw.sub
  have hle := around_le hO z
  have hi := inside_around (z := z) hw.ins
  have hK := kc_spec hp hWe.1 hWe.2.1 hi (cpt_around hw.cpt z)
  have := hK.markov
  have hL := hK.law (around D z) m hdat hOe.2.2
  have := (joint_pres hp hdat hWe).1.1
  set J := exitJoint p m (around w.1 z) (around D z)
  have m2 : Measurable (moveField (around w.2 z) z c : Fld w.2 → _) := measurable_moveField around_maps
  have m3 : Measurable (moveField w.2 (-z) (-c) : Fld (around w.2 z) → _) := measurable_moveField maps_around
  have m1 : Measurable fun x : ExitPair (around D z) => (rdC z c w x).1 := (meas_rdC hO).fst
  have m5 : Measurable fun y : Fld (around w.2 z) × Curve =>
      (moveField w.2 (-z) (-c) y.1, y.2.map (translate z)) :=
    (m3.comp measurable_fst).prodMk ((measurable_tr z).comp measurable_snd)
  have e1 : (J.map fun x => (rdC z c w x).1).map (moveField (around w.2 z) z c) =
      J.map fun x => restrictField (around w.2 z) x.2 := by
    rw [Measure.map_map m2 m1]
    exact congrArg (fun f => J.map f) (funext fun x => move_forth _)
  have e2 := compProd_move (ν := J.map fun x => (rdC z c w x).1) (κ := kc p (around w.1 z) (around w.2 z))
    m2 m3 (fun x => move_back_self x) (measurable_tr z)
  rw [e1] at e2
  have e3 : (J.map (obs (around w.1 z) (around w.2 z))).map (fun y : Fld (around w.2 z) × Curve =>
      (moveField w.2 (-z) (-c) y.1, y.2.map (translate z))) = J.map (rdC z c w) :=
    Measure.map_map m5 (measurable_obs hle)
  have e4 : cl p z c w.1 w.2 = ((kc p (around w.1 z) (around w.2 z)).comap (moveField (around w.2 z) z c)
    m2).map fun e => e.map (translate z) := rfl
  rw [e4, ← e2, ← e3]
  exact ⟨hL.1.map m5, hL.2.map m5⟩

theorem maps_closure (W : Window) (z : ℂ) :
    MapsTo (fun u => u + z) (closure (points (around W z))) (closure (points W)) :=
  MapsTo.closure (fun _ hv => mem_around.1 hv) (continuous_id.add continuous_const)

/-- The curve stays in the closed window. -/
theorem trace_rdC {p : Seed} (hc : IsCompact (closure (points (around w.1 z)))) (hz : z ∈ points w.1)
    {x : ExitPair (around D z)} (hx : Adm p (around w.1 z) x.1) :
    (rdC z c w x).2.trace ⊆ pt '' closure (points w.1) := by
  have h1 := trace_exitCurve hx (N43_1Fin.zero_around hz)
  refine N17_2Comp.trace_map_subset (N27_5FinLR.isCompact_pt hc) h1 (N5_2.continuous_translate z).continuousOn
    ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u + z, maps_closure _ z hu, rfl⟩
  · have hc' : IsCompact (closure (points w.1)) := by
      refine (hc.image (f := fun u => u + z) (continuous_id.add continuous_const)).of_isClosed_subset
        isClosed_closure (closure_minimal (fun u hu => ?_) (hc.image (continuous_id.add continuous_const)).isClosed)
      exact ⟨u - z, subset_closure (mem_around.2 (by rwa [sub_add_cancel])), sub_add_cancel u z⟩
    exact (N27_5FinLR.isCompact_pt hc').isClosed

/-- The law of the local field. -/
theorem law_fld {p : Seed} (hp : p.good) (hD : Greenian D) {m₀ : ℂ → ℝ} (hm : Harmonic (points D) m₀)
    (hdat : properData (around D z) fun u => m₀ (u + z) + c) (hw : Pair (points D) w) (hz : z ∈ points w.1) :
    ((exitJoint p (fun u => m₀ (u + z) + c) (around w.1 z) (around D z)).map fun x => (rdC z c w x).1) =
      (gffLaw D m₀).map (restrictField w.2) := by
  have hO : w.2 ≤ D := subset_closure.trans hw.sub
  have hE := joint_pres hp hdat (Pair.exits hw hz).1
  have m3 : Measurable fun y : Fld (around D z) => moveField w.2 (-z) (-c) (restrictField (around w.2 z) y) :=
    (measurable_moveField maps_around).comp (N25_2.measurable_restrictField (around_le hO z))
  have e1 := N22_1Fin.gff_map_eq hdat hE.1
  rw [← N28_2Fin.moveField_law hD (N25_2.continuousOn_of_harmonic hm)] at e1
  refine (Measure.map_map m3 measurable_snd).symm.trans ?_
  rw [e1, Measure.map_map m3 (measurable_moveField around_maps)]
  refine congrArg (fun f => (gffLaw D m₀).map f) (funext fun g => ?_)
  show moveField w.2 (-z) (-c) (restrictField (around w.2 z) (moveField (around D z) z c g)) = _
  rw [restrict_move hO, move_back_self]

end Joint

end IGBlueprint.Lib.N27_5KerMove
