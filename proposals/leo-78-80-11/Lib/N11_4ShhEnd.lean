import IGBlueprint.Lib.N11_4ShhHst

/-! # Node 11.4, the middle of a walk: `BackStep`

**From the path the reference reads the last stroke and the number of strokes**, for both walks. Uniqueness: `count_same`, `last_same` (`N11_4ShhUnq`);
Borel: the relations are analytic (`N11_4ShhHst`) and single valued (`sel_ana`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Env Ref see meas_see Rule)
open IGBlueprint.Lib.N11_4Sdp (resX resY)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {n : ℕ} {B : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap}
  {f : View × Sph → Sph} {r : Rule Ref} {F : Set (Ref × Curve)}

/-- The number of strokes, as a Borel function. -/
theorem exists_cnt (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hE : Ana (envS Φ G w φ)) (K : RuleOK Φ G w φ r F) :
    ∃ c : Ref × Curve → ℕ, Measurable c ∧ ∀ y ∈ envS Φ G w φ, ∀ j m, Hist Φ r y j m → c (see y, m) = j := by
  have h1 : Ana {o : ((Ref × Curve) × ℕ) × Env | ∃ j, o ∈ {o : ((Ref × Curve) × ℕ) × Env | (o.1.2 = j ∧ see o.2 = o.1.1.1) ∧
      o.2 ∈ envS Φ G w φ ∧ Hist Φ r o.2 j o.1.1.2}} := ana_iUnion fun j =>
    ((measurable_fst.snd (measurableSet_singleton j)).inter (measurableSet_eq_fun (meas_see.comp measurable_snd) measurable_fst.fst.fst)).ana.inter
      ((ana_hist T hE j).preimage (f := fun o : ((Ref × Curve) × ℕ) × Env => (o.2, o.1.1.2)) (measurable_snd.prodMk measurable_fst.fst.snd))
  obtain ⟨c, mc, hc⟩ := sel_ana h1.proj (by
    rintro ⟨z, m⟩ j j' ⟨y, k, ⟨e1, e2⟩, hy, h⟩ ⟨y', k', ⟨e1', e2'⟩, hy', h'⟩
    exact e1.trans ((count_same T X K hy hy' (e2.trans e2'.symm) h h').trans e1'.symm))
  exact ⟨c, mc, fun y hy j m h => hc _ _ ⟨y, j, ⟨rfl, rfl⟩, hy, h⟩⟩

/-- The last stroke and the path before it, as a Borel function. -/
theorem exists_prv (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hE : Ana (envS Φ G w φ)) (K : RuleOK Φ G w φ r F) :
    ∃ c : Ref × Curve → Curve × Curve, Measurable c ∧ ∀ y ∈ envS Φ G w φ, ∀ j m σ, Hist Φ r y j m → Stp Φ y m σ →
      c (see y, r.nx ((see y, m), σ)) = (m, σ) := by
  have m1 : Measurable fun o : ((Ref × Curve) × (Curve × Curve)) × Env => r.nx ((o.1.1.1, o.1.2.1), o.1.2.2) :=
    r.mnx.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd)
  have h1 : Ana {o : ((Ref × Curve) × (Curve × Curve)) × Env | ∃ j, o ∈ {o : ((Ref × Curve) × (Curve × Curve)) × Env |
      (see o.2 = o.1.1.1 ∧ o.1.1.2 = r.nx ((o.1.1.1, o.1.2.1), o.1.2.2)) ∧ (o.2 ∈ envS Φ G w φ ∧ Hist Φ r o.2 j o.1.2.1) ∧
        o.2 ∈ envS Φ G w φ ∧ Stp Φ o.2 o.1.2.1 o.1.2.2}} := ana_iUnion fun j =>
    ((measurableSet_eq_fun (meas_see.comp measurable_snd) measurable_fst.fst.fst).inter (measurableSet_curve_eq measurable_fst.fst.snd m1)).ana.inter
      (((ana_hist T hE j).preimage (f := fun o : ((Ref × Curve) × (Curve × Curve)) × Env => (o.2, o.1.2.1))
        (measurable_snd.prodMk measurable_fst.snd.fst)).inter
        ((ana_stp T hE).preimage (f := fun o : ((Ref × Curve) × (Curve × Curve)) × Env => ((o.2, o.1.2.1), o.1.2.2))
          ((measurable_snd.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd)))
  obtain ⟨c, mc, hc⟩ := sel_ana h1.proj (by
    rintro ⟨z, R⟩ ⟨m, σ⟩ ⟨m', σ'⟩ ⟨y, j, ⟨e1, e2⟩, ⟨hy, h⟩, -, hs⟩ ⟨y', j', ⟨e1', e2'⟩, ⟨hy', h'⟩, -, hs'⟩
    simp only at e1 e2 h hs e1' e2' h' hs'
    have eR : r.nx ((see y, m), σ) = r.nx ((see y', m'), σ') := by rw [e1, e1', ← e2, ← e2']
    obtain ⟨a, b⟩ := last_same T X K hy hy' (e1.trans e1'.symm) h hs h' hs' eR
    exact Prod.ext a b)
  exact ⟨c, mc, fun y hy j m σ h hs => hc _ _ ⟨y, j, ⟨rfl, rfl⟩, ⟨hy, h⟩, hy, hs⟩⟩

/-- **From the path the reference reads the last stroke.** -/
theorem back_site (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hE : Ana (envS Φ G w φ)) (K : RuleOK Φ G w φ r F) :
    Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ ∃ j, Hist Φ r q.1 j q.2} ∧ ∃ b : N11_4Sdm.Back r, ∀ y ∈ envS Φ G w φ,
      (∀ j m, Hist Φ r y j m → b.cnt (see y, m) = j) ∧
      ∀ j m σ, Hist Φ r y j m → m.finish ∉ Φ.V Φ.b → Keep Φ (resY Φ.i y.1) y.2 m → Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ →
        b.prv (see y, r.nx ((see y, m), σ)) = (m, σ) := by
  constructor
  · refine (congrArg Ana (Set.ext fun q => ?_)).mp (ana_iUnion (ana_hist (r := r) T hE))
    exact ⟨fun ⟨j, h1, h2⟩ => ⟨h1, j, h2⟩, fun ⟨h1, j, h2⟩ => ⟨j, h1, h2⟩⟩
  obtain ⟨c, mc, hc⟩ := exists_cnt T X hE K
  obtain ⟨p, mp, hp⟩ := exists_prv T X hE K
  have m0 : MeasurableSet {z : Ref × Curve | z.2 = r.ini z.1} := measurableSet_curve_eq measurable_snd (r.mini.comp measurable_fst)
  refine ⟨⟨p, fun z => if z.2 = r.ini z.1 then 0 else c z, mp, Measurable.ite m0 measurable_const mc, fun x => ite_eq_left rfl⟩, fun y hy => ⟨fun j m h => ?_,
    fun j m σ h h1 h2 h3 => hp y hy j m σ h ⟨h1, h2, h3⟩⟩⟩
  show (if m = r.ini (see y) then 0 else c (see y, m)) = j
  split_ifs with e
  · rw [e] at h
    exact count_same T X K hy hy rfl .zero h
  · exact hc y hy j m h

/-- **`BackStep`**, for both walks. -/
theorem backStep (i : Bool) (k : ℝ) (p : Profile) : BackStep i k p := fun _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ⟨(), 0, fun _ _ _ _ T _ _ _ _ X hE _ _ K => back_site T X hE K⟩

end IGBlueprint.Lib.N11_4Shh
