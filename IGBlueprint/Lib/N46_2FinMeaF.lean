import IGBlueprint.Lib.N46_2FinMeaE
import IGBlueprint.Lib.N46_2FinLocG

/-!
# Node 46.2: the two rays and their marks are measurable (`MeasStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_12Fin (Pt part_one frozen27_3 frozen27_5 fits_conic)

/-- The path of a ray, `0` if it is not continuous. -/
def pathOf (a : OffRay) : Pt := by
  classical exact if h : Continuous a.u then ⟨a.u, h⟩ else 0

theorem pathOf_ray {a : OffRay} (h : Continuous a.u) : rayOf (pathOf a) = a := by
  unfold pathOf rayOf
  rw [dite_eq_left h]; rfl

theorem measurable_pathOf : Measurable pathOf := by
  classical
  have h0 : Measurable fun a : OffRay => (a.u, decide (Continuous a.u)) := Measurable.of_comap_le le_rfl
  have h1 : MeasurableSet {a : OffRay | Continuous a.u} := by
    have := (measurable_snd.comp h0) (measurableSet_singleton true)
    convert this using 1
    ext a; simp
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun a => pathOf a t) = fun a : OffRay => if Continuous a.u then a.u t else 0 := by
    funext a
    unfold pathOf
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite h1 ((measurable_pi_apply t).comp (measurable_fst.comp h0)) measurable_const

def deckPath (n : ℤ) (y : Pt) : Pt := y + ContinuousMap.const ℝ (fullTurn * n * Complex.I : ℂ)

theorem ray_deck (n : ℤ) (y : Pt) : rayOf (deckPath n y) = (rayOf y).translated n := rfl

theorem measurable_shift_fld {U : Window} (c : ℝ) : Measurable fun h : Fld U => shift h c :=
  N25_1Fin.measurable_shift.comp (measurable_id.prodMk measurable_const)

/-- A map known on a measurable set of full measure. -/
theorem aem_of_good {X A B C : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [Inhabited C] {μ : Measure X} {T : Set A} (hT : MeasurableSet T) {F : T × B → C} (hF : Measurable F) {y : X → A}
    (hy : Measurable y) {h : X → B} (hh : Measurable h) {G : X → C} (hG : ∀ᵐ x ∂μ, ∃ hx : y x ∈ T, G x = F (⟨y x, hx⟩, h x)) :
    AEMeasurable G μ := by
  classical
  refine ⟨fun x => if hx : y x ∈ T then F (⟨y x, hx⟩, h x) else default, ?_, ?_⟩
  · exact Measurable.dite (s := {x | y x ∈ T}) (f := fun x : {x | y x ∈ T} => F (⟨y x.1, x.2⟩, h x.1)) (g := fun _ => default)
      (hF.comp (((hy.comp measurable_subtype_coe).subtype_mk).prodMk (hh.comp measurable_subtype_coe))) measurable_const
      (hy hT)
  · filter_upwards [hG] with x ⟨hx, h⟩
    rw [h, dite_eq_left hx]

/-- One ray on one sheet. -/
theorem ray_measurable (p : Seed) (hp : p.good) (hk : p.q < 4) (u : ℂ) (v : ℝ) (n : ℤ) :
    ∃ y : WPField p.r → Pt, Measurable y ∧ ∀ᵐ g ∂wpField p.r,
      Arcy (rayOf (y g)) ∧ regularStart p (shift g.rep (n * p.r)) u v = rayOf (y g) := by
  have hr := N21_2.seed_r_pos hp
  have h1 := (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hk (fits_conic hp) (u := deck (-n) u) v
    trivial).1
  obtain ⟨F', hG, φ, hv, h2⟩ := ae_graph p hp hk u v
  have hd : Continuous (deckPath n) := by unfold deckPath; fun_prop
  refine ⟨fun g => deckPath n (pathOf (offGraph (.plane p.r) p (deck (-n) u) v g.rep)),
    hd.measurable.comp (measurable_pathOf.comp (h1.comp (N21_2.measurable_rep hr))), ?_⟩
  filter_upwards [h2] with g ⟨_, g2⟩
  have h3 := arcy_of_cont (g2 (-n)).1
  rw [start_shift hr, ray_deck, pathOf_ray h3.1]
  exact ⟨arcy_translated h3 n, rfl⟩

instance : Inhabited RegularMark := ⟨(fun _ => none, fun _ _ _ _ => none)⟩

theorem mark_measurable (p : Seed) (hp : p.good) (hk : p.q < 4) (u : ℂ) (v : ℝ) (n : ℤ) :
    AEMeasurable (fun g : WPField p.r => (regularStart p (shift g.rep (n * p.r)) u v).mark p (shift g.rep (n * p.r)))
      (wpField p.r) ∧
    (∀ t : ℝ, AEMeasurable (fun g : WPField p.r => (regularStart p (shift g.rep (n * p.r)) u v).pos t) (wpField p.r)) ∧
    ∀ᵐ g ∂wpField p.r, Continuous (regularStart p (shift g.rep (n * p.r)) u v).pos := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨y, h1, h2⟩ := ray_measurable p hp hk u v n
  refine ⟨?_, fun t => ?_, ?_⟩
  · refine aem_of_good measurable_arcy (measurable_mark p) h1
      ((measurable_shift_fld (n * p.r)).comp (N21_2.measurable_rep hr)) ?_
    filter_upwards [h2] with g ⟨g1, g2⟩
    exact ⟨g1, by rw [g2]; rfl⟩
  · refine ⟨fun g => Complex.exp (y g t), Complex.measurable_exp.comp ((ContinuousMap.measurable_eval t).comp h1), ?_⟩
    filter_upwards [h2] with g ⟨g1, g2⟩
    rw [g2]; rfl
  · filter_upwards [h2] with g ⟨g1, g2⟩
    rw [g2]; exact Complex.continuous_exp.comp g1.1

/-- **`MeasStep`.** -/
theorem measStep : MeasStep := by
  intro p hp hk u n
  have h1 := mark_measurable p hp hk u (period p.q/4) n
  have h2 := mark_measurable p hp hk u (3*period p.q/4) n
  refine ⟨h1.1.prodMk h2.1, fun t => ⟨h1.2.1 t, h2.2.1 t⟩, ?_⟩
  filter_upwards [h1.2.2, h2.2.2] with g g1 g2
  exact ⟨g1, g2⟩

end IGBlueprint.Lib.N46_2Fin
