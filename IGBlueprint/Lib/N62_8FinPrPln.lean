import IGBlueprint.Lib.N62_8FinPrRoot

/-!
# Node 62.8: the ray from `z` as a ray from zero

`exists_root`: for every background and every root there are a background, a field and a lift of the ray with the root zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} {z : ℂ}

theorem add_zero_index (γ : Ray) : γ.addIndex 0 = γ := by
  funext n
  show (⟨fun s => (γ n).U s + ((0 : ℤ) : ℝ) * fullTurn, (γ n).X, (γ n).η⟩ : PlaneRay) = γ n
  simp

/-- The number of periods between the moved field and its representative. -/
def turnsOf (r : ℝ) (z : ℂ) (h : PlaneField) : ℤ := -⌊moveField ⊤ z 0 h (unitTest ⊤) / r⌋

theorem rep_turns {r : ℝ} (hr : 0 < r) (z : ℂ) (h : PlaneField) :
    (nf r z 0 h).rep = shift (moveField ⊤ z 0 h) (turnsOf r z h * r) := by
  show (reduceField r (moveField ⊤ z 0 h)).rep = _
  rw [N21_2.rep_reduce hr]; rfl

theorem measurable_turns (r : ℝ) (z : ℂ) : Measurable (turnsOf r z) := by
  have h1 : Measurable fun h : PlaneField => moveField ⊤ z 0 h (unitTest ⊤) :=
    (N25_2.measurable_eval _).comp (measurable_moveField (maps_top z))
  exact (Int.measurable_floor.comp (h1.div_const r)).neg

theorem ae_generated {p : Seed} (hp : p.good) : ∀ᵐ y ∂entrance p, y.1.generated := by
  exact (N22_1Fin.ae_entrance_starts hp (N24_5.Closed.map_fst_entrance hp)).mono fun _ h => h.2.1

theorem shift_move {V : Window} (hV : ∀ w ∈ points V, w + -z ∈ points (⊤ : Window)) (c : ℝ) (h : PlaneField) :
    moveField V (-z) (-c) (shift (moveField ⊤ z 0 h) c) = restrictField V h := by
  have h0 : shift (moveField (⊤ : Window) z 0 h) c = moveField ⊤ z c h := by
    rw [← N29_1.moveField_plane_zero, move_move (maps_top z) (maps_top 0), zero_add, zero_add]
  rw [h0, move_move (maps_top z) hV, neg_add_cancel, add_neg_cancel]
  exact move_zero le_top h

/-- `exists_root` for a proper window. -/
theorem root_proper {U : Window} {m : ℂ → ℝ} (hU : U ≠ ⊤) (h1 : Greenian U) (h2 : Harmonic (points U) m)
    (h3 : IsConnected (points U)) {h : Ω → Fld U} {γ : Ω → Ray} (hh : HasLawOn P h (gffLaw U m))
    (hs : RaySample (.proper U m) (sd k) P z θ h γ) :
    ∃ (b' : Background) (h' : Ω → Fld b'.U) (n : Ω → ℤ), b'.U = around U z ∧ b'.fits (sd k) ∧ HasLawOn P h' b'.law ∧
      RaySample b' (sd k) P 0 θ h' (fun x => (γ x).addIndex (n x)) ∧
      ∀ x, ∀ V ≤ U, moveField V (-z) (-(n x * (sd k).r)) (h' x) = restrictField V (h x) := by
  have hp := N30_2Around.properData_around (z := z) 0 h1 hU h3 h2 hs.1
  have ht : around U z ≠ ⊤ := hp.2.2.2.1
  have hz0 : (0 : ℂ) ∈ points (around U z) := hp.2.2.1
  have hs2 := hs.2.2
  dsimp only at hs2
  rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hU)] at hs2
  have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
    (maximal (sd k) (around U z) (fun w => m (w + z) + θ * (sd k).σ)) := hs2
  refine ⟨.proper (around U z) (fun w => m (w + z) + 0), fun x => moveField (around U z) z 0 (h x), fun _ => 0, rfl,
    ⟨Or.inl ⟨hp.1, ht, hp.2.2.2.2, rfl⟩, hp.2.1, fun h => absurd h ht⟩, ?_, ⟨hz0, ?_, ?_⟩, fun x V hV => ?_⟩
  · have : (Background.proper (around U z) fun w => m (w + z) + 0).law = gffLaw (around U z) fun w => m (w + z) + 0 :=
      ite_eq_right ht
    rw [this]
    have hM : Measurable (moveField (around U z) z 0 : Fld U → Fld (around U z)) := measurable_moveField around_maps
    refine ⟨hM.comp_aemeasurable hh.1, ?_⟩
    rw [← moveField_law h1 (N25_2.continuousOn_of_harmonic h2), ← hh.2, AEMeasurable.map_map_of_aemeasurable hM.aemeasurable hh.1]
    rfl
  · simp only [add_zero_index]; exact hs.2.1
  · simp only [add_zero_index]
    refine (ite_eq_right (show ¬ (Background.proper (around U z) _).U = ⊤ from ht)).mpr ?_
    have e1 : around (around U z) 0 = around U z := by rw [around_around, zero_add]
    refine law_window e1 ?_ (fun x => ?_) hs'
    · funext w
      show m (w + 0 + z) + 0 + θ * (sd k).σ = _
      rw [add_zero, add_zero]
    · have e2 := move_move (U := U) (V := around U z) (W := around (around U z) 0) (u := z) (v := 0) (c := 0)
        (d := θ * (sd k).σ) around_maps around_maps (h x)
      exact (heq_of_eq e2).trans (move_heq e1 (zero_add _) (zero_add _) _)
  · have hb' : ∀ y ∈ points V, y + -z ∈ points (around U z) := fun y hy => maps_around y (hV hy)
    have e2 := move_move (U := U) (V := around U z) (W := V) (u := z) (v := -z) (c := 0)
      (d := -(((0 : ℤ) : ℝ) * (sd k).r)) around_maps hb' (h x)
    refine e2.trans ?_
    rw [neg_add_cancel, Int.cast_zero, zero_mul, neg_zero, add_zero]
    exact move_zero hV (h x)

/-- `exists_root` for the plane. -/
theorem root_plane (hk : flowing k) {h : Ω → PlaneField} {γ : Ω → Ray} (hh : HasLawOn P h (plaw (sd k)))
    (hs : RaySample (.plane (sd k).r) (sd k) P z θ h γ) :
    ∃ (h' : Ω → PlaneField) (n : Ω → ℤ), HasLawOn P h' (plaw (sd k)) ∧
      RaySample (.plane (sd k).r) (sd k) P 0 θ h' (fun x => (γ x).addIndex (n x)) ∧
      ∀ x, ∀ V : Window, moveField V (-z) (-(n x * (sd k).r)) (h' x) = restrictField V (h x) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hm : Measurable fun g : PlaneField => (nf (sd k).r z 0 g).rep := (N21_2.measurable_rep hr).comp (measurable_nf _ _ _)
  refine ⟨fun x => (nf (sd k).r z 0 (h x)).rep, fun x => turnsOf (sd k).r z (h x), ⟨hm.comp_aemeasurable hh.1, ?_⟩,
    ⟨trivial, ?_, ?_⟩, fun x V => ?_⟩
  · rw [← law_rep_nf (good hk) z 0]
    conv_rhs => rw [← hh.2]
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hh.1]; rfl
  · have h1 : Measurable fun y : Ray × ℤ => y.1.addIndex y.2 :=
      measurable_from_prod_countable_left fun j => PlaneTurn.measurable_ray_addIndex j
    exact h1.comp_aemeasurable (hs.2.1.prodMk ((measurable_turns _ z).comp_aemeasurable hh.1))
  · have hs2 := hs.2.2
    simp only [show (Background.plane (sd k).r).U = ⊤ from rfl, ite_true] at hs2 ⊢
    obtain ⟨e, he, hal⟩ := hs2
    have key : ∀ g : PlaneField, moveField ⊤ 0 (θ * (sd k).σ) (nf (sd k).r z 0 g).rep =
        shift (moveField ⊤ z (θ * (sd k).σ) g) (turnsOf (sd k).r z g * (sd k).r) := fun g => by
      rw [rep_turns hr, N29_1.moveField_plane_zero, N25_2Pin.shift_shift, ← N29_1.moveField_plane_zero,
        ← N29_1.moveField_plane_zero, move_move (maps_top z) (maps_top 0), move_move (maps_top z) (maps_top 0)]
      congr 1; ring
    refine ⟨e, ?_, ?_⟩
    · have e1 : (fun x => (e x, reduceField (sd k).r (moveField ⊤ 0 (θ * (sd k).σ) (nf (sd k).r z 0 (h x)).rep))) =
          fun x => (e x, reduceField (sd k).r (moveField ⊤ z (θ * (sd k).σ) (h x))) := funext fun x => by
        rw [key]
        exact Prod.ext rfl (N21_2.reduce_eq_iff.2 ⟨_, rfl⟩).symm
      show HasLawOn P (fun x => (e x, reduceField (sd k).r (moveField ⊤ 0 (θ * (sd k).σ) (nf (sd k).r z 0 (h x)).rep))) _
      rw [e1]; exact he
    · have hg : ∀ᵐ x ∂P, (e x).generated := by
        refine ae_of_ae_map he.1 (p := fun y : PlanePair (sd k) => y.1.generated) ?_
        rw [he.2]; exact ae_generated (good hk)
      filter_upwards [hal, hg] with x ⟨i, x1, x2⟩ x3
      refine ⟨i + turnsOf (sd k).r z (h x), ?_, ?_⟩
      · have x4 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated x3 0).1 x1 (turnsOf (sd k).r z (h x))
        exact (congrArg (fun H => ((e x).addIndex (i + turnsOf (sd k).r z (h x))).aligned (sd k) H) (key (h x))).mpr x4
      · rw [x2, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  · show moveField V (-z) (-(turnsOf (sd k).r z (h x) * (sd k).r)) (nf (sd k).r z 0 (h x)).rep = _
    rw [rep_turns hr]
    exact shift_move (fun _ _ => trivial) _ (h x)

/-- **A ray with the root zero.** -/
theorem exists_root (hk : flowing k) {b : Background} (hb : b.fits (sd k)) {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hh : HasLawOn P h b.law) (hs : RaySample b (sd k) P z θ h γ) :
    ∃ (b' : Background) (h' : Ω → Fld b'.U) (n : Ω → ℤ), b'.U = around b.U z ∧ b'.fits (sd k) ∧ HasLawOn P h' b'.law ∧
      RaySample b' (sd k) P 0 θ h' (fun x => (γ x).addIndex (n x)) ∧
      ∀ x, ∀ V ≤ b.U, moveField V (-z) (-(n x * (sd k).r)) (h' x) = restrictField V (h x) := by
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hU' : U ≠ ⊤ := hU
    have : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
    exact root_proper hU' h1 h2 h3 (this ▸ hh) hs
  · obtain ⟨h', n, x1, x2, x3⟩ := root_plane hk hh hs
    refine ⟨.plane (sd k).r, h', n, ?_, fits_plane hk, x1, x2, fun x V _ => x3 x V⟩
    show (⊤ : Window) = around ⊤ z
    rw [N25_1Fin.around_top rfl]

end IGBlueprint.Lib.N62_8Fin
