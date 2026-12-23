import IGBlueprint.Lib.N72_7FinFtuDefs
import IGBlueprint.Lib.N42_1FinMOStep
import IGBlueprint.Lib.N47_3FinPln
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N2_8Transfer

/-!
# Node 72.7, `TurnStep`: the readings after one more stage

The readings `L`, `p`, `W` of a link at the stage `n` give those at the stage `n + 1` (`nL`, `nP`, `nW`), read from the last event, and they are measurable.
`nt`: the turn whose tests at the stage `n` are replaced.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N2_3 (optCode measurable_optCode)
open IGBlueprint.Lib.N30_2Rec (entry measurable_list_of)

instance : Inhabited Side := ⟨.left⟩

/-- The strand of an event, if any. -/
def act (x : WordEvent) : Stage := (optCode x.active).2
def isA (x : WordEvent) : Bool := (optCode x.active).1
def sd (x : WordEvent) : Side := (optCode x.direction).2
/-- The signed length of a stage on the line. -/
def sl (x : WordEvent) : ℝ := (sd x).sign * x.duration.toReal

theorem meas_active : Measurable fun x : WordEvent => x.active := measurable_fst.comp (measurable_snd.comp N47_3Fin.measurable_event)
theorem meas_theta : Measurable fun x : WordEvent => x.θ := measurable_fst.comp N47_3Fin.measurable_event
theorem meas_act : Measurable act := measurable_snd.comp (measurable_optCode.comp meas_active)
theorem meas_isA : Measurable isA := measurable_fst.comp (measurable_optCode.comp meas_active)
theorem meas_sd : Measurable sd := measurable_snd.comp (measurable_optCode.comp N47_3Fin.measurable_dir)
theorem meas_sign : Measurable fun s : Side => s.sign := fun _ _ => trivial
theorem meas_sl : Measurable sl := (meas_sign.comp meas_sd).mul (ENNReal.measurable_toReal.comp N47_3Fin.measurable_dur)
theorem setA : MeasurableSet {x : WordEvent | isA x = true} := meas_isA (measurableSet_singleton true)

/-- The old event. -/
def oE (R : ((ℝ × ℝ) × Word) × Stage → Stage) (q : ℝ × ℝ) (v : Word) (x : WordEvent) : WordEvent :=
  let a := R ((q, v), act x)
  if isA x = true then ⟨x.θ, some a, x.direction, a.life, x.naturalEnd, x.used⟩
  else ⟨x.θ, none, x.direction, vc q.1 q.2 (sd x) x.duration, x.naturalEnd, x.used⟩

def nL (k : ℝ) (R : ((ℝ × ℝ) × Word) × Stage → Stage) (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ) (W : WordLog → Word × ℝ) (n : ℕ) (r : WordLog) : WordLog :=
  let o := L (r.take n)
  let x := entry r n
  o ++ [oE R (p o) (turnW k (W o).1 (x.θ - (W o).2)) x]

def nP (F : (ℝ × ℝ) × Stage → ℝ × ℝ) (p : WordLog → ℝ × ℝ) (n : ℕ) (r : WordLog) : ℝ × ℝ :=
  let q := p (r.take n)
  let x := entry r n
  if isA x = true then F (q, act x) else (q.1 - sl x, q.2 * (q.1 - sl x) ^ 2 / q.1 ^ 2)

def nW (k : ℝ) (W : WordLog → Word × ℝ) (n : ℕ) (r : WordLog) : Word × ℝ :=
  let o := W (r.take n)
  let x := entry r n
  let v := turnW k o.1 (x.θ - o.2)
  (if isA x = true then (act x).reword v (⌈(act x).life.toNNReal⌉₊ : ℝ≥0) else v.atNewRoot k (sl x), x.θ)

/-- The turn with new tests at the stage `n`. -/
def nt (n : ℕ) (τ : WordLog → Stage → ℝ≥0∞) (ω : WordLog → Side → ℝ≥0∞) (i : BoundaryTurn) : BoundaryTurn :=
  ⟨i.θ, i.atTie, fun r a => if r.length = n then τ r a else i.test r a, fun r s => if r.length = n then ω r s else i.walk r s⟩

/-! ### Measurability -/

variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_mkE {θ : Ω → ℝ} {a : Ω → Option Stage} {d : Ω → Option Side} {t : Ω → ℝ≥0∞} {x y : Ω → Bool} (h0 : Measurable θ) (h1 : Measurable a)
    (h2 : Measurable d) (h3 : Measurable t) (h4 : Measurable x) (h5 : Measurable y) :
    Measurable fun ω => WordEvent.mk (θ ω) (a ω) (d ω) (t ω) (x ω) (y ω) :=
  measurable_comap_iff.2 (h0.prodMk (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))))

theorem meas_ne : Measurable fun x : WordEvent => x.naturalEnd :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N47_3Fin.measurable_event))))
theorem meas_us : Measurable fun x : WordEvent => x.used :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N47_3Fin.measurable_event))))

theorem meas_vc {e κ : Ω → ℝ} {s : Ω → Side} {t : Ω → ℝ≥0∞} (h1 : Measurable e) (h2 : Measurable κ) (h3 : Measurable s) (h4 : Measurable t) :
    Measurable fun ω => vc (e ω) (κ ω) (s ω) (t ω) := by
  have h5 := meas_sign.comp h3
  have h6 := h4.ennreal_toReal
  exact ENNReal.measurable_ofReal.comp (((h1.mul h2).mul h6).div (h1.add ((h5.mul h2).mul h6)))

theorem meas_cv {e κ : Ω → ℝ} {s : Ω → Side} {t : Ω → ℝ≥0∞} (h1 : Measurable e) (h2 : Measurable κ) (h3 : Measurable s) (h4 : Measurable t) :
    Measurable fun ω => cv (e ω) (κ ω) (s ω) (t ω) := by
  have h5 := meas_sign.comp h3
  have h6 := h4.ennreal_toReal
  exact Measurable.ite ((h4 (measurableSet_singleton ⊤)).union (measurableSet_le h1 (h5.mul h6))) measurable_const
    (ENNReal.measurable_ofReal.comp ((h6.mul h1).div (h2.mul (h1.sub (h5.mul h6)))))

theorem meas_oE {R : ((ℝ × ℝ) × Word) × Stage → Stage} (hR : Measurable R) {q : Ω → ℝ × ℝ} {v : Ω → Word} {x : Ω → WordEvent} (hq : Measurable q)
    (hv : Measurable v) (hx : Measurable x) : Measurable fun ω => oE R (q ω) (v ω) (x ω) := by
  have h1 : Measurable fun ω => R ((q ω, v ω), act (x ω)) := hR.comp ((hq.prodMk hv).prodMk (meas_act.comp hx))
  exact Measurable.ite (hx setA) (meas_mkE (meas_theta.comp hx) (measurable_some₁ h1) (N47_3Fin.measurable_dir.comp hx)
    (PathMeasurable.measurable_life.comp h1) (meas_ne.comp hx) (meas_us.comp hx))
    (meas_mkE (meas_theta.comp hx) measurable_const (N47_3Fin.measurable_dir.comp hx)
      (meas_vc (measurable_fst.comp hq) (measurable_snd.comp hq) (meas_sd.comp hx) (N47_3Fin.measurable_dur.comp hx)) (meas_ne.comp hx) (meas_us.comp hx))

variable {L : WordLog → WordLog} {p : WordLog → ℝ × ℝ} {W : WordLog → Word × ℝ}

theorem meas_tr (hW : Measurable W) (k : ℝ) {r : Ω → WordLog} (hr : Measurable r) {θ : Ω → ℝ} (hθ : Measurable θ) :
    Measurable fun ω => turnW k (W (r ω)).1 (θ ω - (W (r ω)).2) :=
  measurable_turnW (measurable_fst.comp (hW.comp hr)) k (hθ.sub (measurable_snd.comp (hW.comp hr)))

theorem meas_nL (k : ℝ) {R : ((ℝ × ℝ) × Word) × Stage → Stage} (hR : Measurable R) (hL : Measurable L) (hp : Measurable p) (hW : Measurable W) (n : ℕ) :
    Measurable (nL k R L p W n) := by
  have h1 : Measurable fun r : WordLog => L (r.take n) := hL.comp (measurable_take measurable_id n)
  have h2 : Measurable fun r : WordLog => entry r n := measurable_getD measurable_id n
  exact measurable_append h1 (measurable_cons (meas_oE hR (hp.comp h1) (meas_tr hW k h1 (meas_theta.comp h2)) h2) measurable_nil)

theorem meas_nP {F : (ℝ × ℝ) × Stage → ℝ × ℝ} (hF : Measurable F) (hp : Measurable p) (n : ℕ) : Measurable (nP F p n) := by
  have h1 : Measurable fun r : WordLog => p (r.take n) := hp.comp (measurable_take measurable_id n)
  have h2 : Measurable fun r : WordLog => entry r n := measurable_getD measurable_id n
  have h3 := measurable_fst.comp h1
  have h4 := h3.sub (meas_sl.comp h2)
  exact Measurable.ite (h2 setA) (hF.comp (h1.prodMk (meas_act.comp h2)))
    (h4.prodMk (((measurable_snd.comp h1).mul (h4.pow_const 2)).div (h3.pow_const 2)))

theorem meas_side {a : Ω → Stage} {v : Ω → Word} (ha : Measurable a) (hv : Measurable v) (s : Side) (t : ℝ≥0) :
    Measurable fun ω => (List.ofFn fun i : Fin ((v ω).atSide s).length => ((a ω).V s i t - (a ω).W t, (((v ω).atSide s).get i).2) : Marks) := by
  refine measurable_list_of fun j => ?_
  have hl := measurable_atSide hv s
  have e : (fun ω => (List.ofFn fun i : Fin ((v ω).atSide s).length => ((a ω).V s i t - (a ω).W t, (((v ω).atSide s).get i).2) : Marks)[j]?) = fun ω =>
      if j < ((v ω).atSide s).length then some ((a ω).V s j t - (a ω).W t, (entry ((v ω).atSide s) j).2) else none := by
    funext ω
    rw [List.getElem?_ofFn]
    split_ifs with h
    · unfold entry; rw [List.getElem?_eq_getElem h]; rfl
    · rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_length.comp hl))
    (measurable_some₁ ((((N37_3Stage.measurable_V_at s j t).comp ha).sub (((measurable_pi_apply t).comp N2_8Transfer.measurable_W).comp ha)).prodMk
      (measurable_snd.comp (measurable_getD hl j)))) measurable_const

theorem meas_rw {a : Ω → Stage} {v : Ω → Word} (ha : Measurable a) (hv : Measurable v) (t : ℝ≥0) : Measurable fun ω => (a ω).reword (v ω) t :=
  measurable_word (meas_side ha hv .left t) (meas_side ha hv .right t)

theorem meas_nW (k : ℝ) (hW : Measurable W) (n : ℕ) : Measurable (nW k W n) := by
  have h1 : Measurable fun r : WordLog => r.take n := measurable_take measurable_id n
  have h2 : Measurable fun r : WordLog => entry r n := measurable_getD measurable_id n
  have h3 := meas_tr hW k h1 (meas_theta.comp h2)
  have h4 := meas_act.comp h2
  refine (Measurable.ite (h2 setA) ?_ (measurable_atNewRoot h3 k (meas_sl.comp h2))).prodMk (meas_theta.comp h2)
  exact measurable_cases (n := fun r : WordLog => ⌈(act (entry r n)).life.toNNReal⌉₊)
    (F := fun N r => (act (entry r n)).reword (turnW k (W (r.take n)).1 ((entry r n).θ - (W (r.take n)).2)) (N : ℝ≥0))
    (Nat.measurable_ceil.comp (PathMeasurable.measurable_life.comp h4).ennreal_toNNReal) fun N => meas_rw h4 h3 N

theorem valid_nt {n : ℕ} {τ : WordLog → Stage → ℝ≥0∞} {ω : WordLog → Side → ℝ≥0∞} {i : BoundaryTurn} (hi : i.valid) (h1 : Measurable (Function.uncurry τ))
    (h2 : ∀ r a b (t : ℝ≥0), Stage.readAt a t = b.readAt t → (τ r a ≤ (t : ℝ≥0∞) ↔ τ r b ≤ (t : ℝ≥0∞))) (h3 : Measurable (Function.uncurry ω)) :
    (nt n τ ω i).valid := by
  have hn : MeasurableSet {r : WordLog | r.length = n} := measurable_length (measurableSet_singleton n)
  refine ⟨Measurable.ite (measurable_fst hn) h1 hi.1, Measurable.ite (measurable_fst hn) h3 hi.2.1, fun r a b t h => ?_⟩
  show (if r.length = n then τ r a else i.test r a) ≤ _ ↔ (if r.length = n then τ r b else i.test r b) ≤ _
  split_ifs
  · exact h2 r a b t h
  · exact hi.2.2 r a b t h

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
