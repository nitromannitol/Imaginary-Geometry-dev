import IGBlueprint.Lib.N29_8PropRead
import IGBlueprint.S27CommonData

/-!
# Node 29.8, proper domains: the local field and the shifted sample

`pfp p O h`: the field in `O` up to the period, as a field. `pfp_ac`: the law of the proper field is absolutely
continuous with respect to the law of the plane field in `O`. `onSheet_shift`: a proper sample with a constant added
to the field and removed from the angle.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin

variable {p : Seed} {U O : Window} {m : ℂ → ℝ}

/-- The field in a window up to the period. -/
def pfp (p : Seed) {U : Window} (O : Window) (h : Fld U) : Fld O := (Gauge.turns p.r).localize O h

theorem pfp_rel (hp : p.good) (hne : (points O).Nonempty) (h : Fld U) :
    fieldCongr p.r (restrictField O h) (pfp p O h) := by
  have hr := N21_2.seed_r_pos hp
  have : Fact (points O).Nonempty := ⟨hne⟩
  have h1 : pfp p O h = _ := N21_2Fin.rep_reduce hr (restrictField O h)
  rw [h1]; exact N21_2Fin.canon_rel _ _

theorem fields_rel (hp : p.good) (hne : (points O).Nonempty) {U' : Window} {h : Fld U} {g : Fld U'}
    (e : pfp p O g = pfp p O h) : ∃ N : ℤ, restrictField O h = shift (restrictField O g) (N * p.r) :=
  N29_12Fin.fc_trans (e ▸ pfp_rel hp hne g) (N29_12Fin.fc_symm (pfp_rel hp hne h))

theorem reduce_eq (hp : p.good) (hne : (points O).Nonempty) {U' : Window} {h : Fld U} {g : Fld U'}
    (e : pfp p O g = pfp p O h) : reduceField p.r (restrictField O h) = reduceField p.r (restrictField O g) := by
  obtain ⟨N, hN⟩ := fields_rel hp hne e
  rw [hN, reduce_shift_int]

theorem measurable_pfp (hp : p.good) (hne : (points O).Nonempty) (h : O ≤ U) :
    Measurable (pfp p O : Fld U → Fld O) :=
  (N25_2Pin.measurable_pin hne (g := .turns p.r) (N21_2.seed_r_pos hp)).comp (N2_3R.measurable_restrictField h)

theorem pfp_ac (hp : p.good) (hU : Greenian U) (hm : Harmonic (points U) m) (hO : insideCompactly O U)
    (hne : (points O).Nonempty) : (gffLaw U m).map (pfp p O) ≪ (plaw p).map (pfp p O) := by
  have hr := N21_2.seed_r_pos hp
  have h2 : (plaw p).map (pfp p O) = (Gauge.turns p.r).planeLaw O := by
    rw [plaw, N28_3.plane_background_law hp,
      Measure.map_map (measurable_pfp hp hne le_top) (N21_2.measurable_rep hr)]
    rfl
  rw [h2]
  exact (N25_2.clause_one (g := .turns p.r) hr hU hm hO).1

theorem gffLaw_shift (hU : Greenian U) (hm : ContinuousOn m (points U)) (d : ℝ) :
    (gffLaw U m).map (fun h => shift h d) = gffLaw U (fun w => m w + d) := by
  have h1 := moveField_law (z := 0) (c := d) hU hm
  rw [N25_6Fin.around_zero] at h1
  have h2 : (moveField U 0 d : Fld U → Fld U) = fun h => shift h d := by
    funext h
    refine N25_2.fld_ext fun φ => ?_
    have h3 : ∀ w ∈ points U, w + 0 ∈ points U := fun w hw => by rwa [add_zero]
    rw [moveField_apply h3, N25_2Pin.shift_apply]
    congr 2
    refine TestFunction.ext fun w => ?_
    show φ (w - 0) = φ w
    rw [sub_zero]
  rw [h2] at h1
  simpa only [add_zero] using h1

theorem moveField_shift {z : ℂ} {V : Window} (hV : ∀ w ∈ points V, w + z ∈ points U) (h : Fld U) (c d : ℝ) :
    moveField V z c (shift h d) = moveField V z (c + d) h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N29_12Fin.move_shift hV, N25_2Pin.shift_apply, moveField_apply hV, moveField_apply hV]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem properFits (hU : properData U m) : (Background.proper U m).fits p :=
  ⟨Or.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩

theorem properData_add (hU : properData U m) (d : ℝ) : properData U fun w => m w + d :=
  ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, fun x hx =>
    (hU.2.2.2.2 x hx).add (InnerProductSpace.harmonicAt_const d)⟩

/-- **A constant moved from the angle to the field.** -/
theorem onSheet_shift (hp : p.good) (hU : properData U m) {θ θ' d : ℝ} (hθ : θ' * p.σ + d = θ * p.σ) {h : Ω → Fld U}
    {γ : Ω → Ray} (hh : HasLawOn P h (gffLaw U m)) (hs : RaySample (.proper U m) p P 0 θ h γ) {l : Sheet}
    (hl : l.z = 0) (hO : O ≤ U) (hlO : l.over O) :
    OnSheet P p.q (.proper U fun w => m w + d) p θ' (fun x => shift (h x) d) γ O l := by
  have hUt := hU.2.2.2.1
  have hsm : Measurable fun h : Fld U => shift h d := N25_2.measurable_add_fld _
  refine ⟨hp, rfl, properFits (properData_add hU d), ⟨hsm.comp_aemeasurable hh.1, ?_⟩, ?_, hO, hlO⟩
  · show P.map (fun x => shift (h x) d) = (Background.proper U fun w => m w + d).law
    have h2 : (Background.proper U fun w => m w + d).law = gffLaw U fun w => m w + d := ite_eq_right hUt
    rw [h2, ← gffLaw_shift hU.1 (N25_2.continuousOn_of_harmonic hU.2.2.2.2), ← hh.2,
      AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hh.1]
    rfl
  · rw [hl]
    refine ⟨hs.1, hs.2.1, ?_⟩
    have h1 := hs.2.2
    dsimp only at h1 ⊢
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    rw [ite_eq_right (show ¬ (Background.proper U fun w => m w + d).U = ⊤ from hUt)]
    have e1 : (fun x => (γ x, moveField (around U 0) 0 (θ' * p.σ) (shift (h x) d))) =
        fun x => (γ x, moveField (around U 0) 0 (θ * p.σ) (h x)) := by
      funext x
      rw [moveField_shift around_maps, hθ]
    have e2 : (fun w => m (w + 0) + d + θ' * p.σ) = fun w => m (w + 0) + θ * p.σ := by
      funext w; rw [add_assoc, add_comm d, hθ]
    show HasLawOn P (fun x => (γ x, moveField (around U 0) 0 (θ' * p.σ) (shift (h x) d)))
      (maximal p (around U 0) fun w => m (w + 0) + d + θ' * p.σ)
    rw [e1, e2]
    exact h1

theorem planeFits (hp : p.good) : (Background.plane p.r).fits p := by
  refine ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos hp⟩, ?_, fun _ => rfl⟩
  rw [show points (Background.plane p.r).U = univ from rfl]
  exact isConnected_univ

/-- The plane sample on a sheet. -/
theorem onSheet_plane (hp : p.good) {θ : ℝ} {S : PlaneField → Ray}
    (hs : RaySample (.plane p.r) p (plaw p) 0 θ id S) {l : Sheet} (hl : l.z = 0) (hlO : l.over O) :
    OnSheet (plaw p) p.q (.plane p.r) p θ id S O l := by
  refine ⟨hp, rfl, planeFits hp, ⟨aemeasurable_id, Measure.map_id⟩, ?_, le_top, hlO⟩
  rw [hl]; exact hs

end IGBlueprint.Lib.N29_8Prop
