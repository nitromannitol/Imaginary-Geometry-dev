import IGBlueprint.Lib.N30_4FinOwPDefs
import IGBlueprint.Lib.BankTest

/-!
# Node 30.4, `PlaneCont`: the opening is legal in a small cap, and the graph property is a Borel property

`Fr w v ρ R`: the mark of the opening at the angles `w`, `v` is not in the ring where the height is read. Then the opening is legal
(`valid_far`) and the interval of the reading only depends on the side (`interval_far`), so that the reading, and with it the graph
property modulo the period, is a Borel property of the ray, the field and the time (`exists_cg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn

/-- The target of the opening at the tip. -/
def Zz (w v : ℝ) : ℂ := if 1 ≤ ‖cis v + cis w‖ then Complex.I else 1 + Complex.I

/-- The point of the opening at the tip where the height is read. -/
def Xx (w v ρ R : ℝ) : ℝ := if v + 2 * π - w < (before w v ρ (Zz w v) R 0).pivot then -7 * R / 4 else 7 * R / 4

/-- The place of the mark. -/
def Lo (w v ρ : ℝ) : ℝ := ((before w v ρ (Zz w v) 0 0).inv (cis v)).re

/-- The mark is not in the ring where the height is read. -/
def Fr (w v ρ R : ℝ) : Prop := Lo w v ρ = 0 ∨ 2 * R ≤ |Lo w v ρ|

theorem tz_Zz (e : PlaneRay) (s : ℝ) : tz e s = Zz (-e.U s) (-e.V s) := rfl

theorem tx_Xx (e : PlaneRay) (p : Seed) (s R : ℝ) : tx e p s R = Xx (-e.U s) (-e.V s) p.ρ R := by
  have h : fullTurn - e.X s = -e.V s + 2 * π - -e.U s := by unfold PlaneRay.V fullTurn; ring
  rw [tx_eq, h]; rfl

variable {p : Seed} {e : PlaneRay} {s R : ℝ}

theorem ev_far (w v ρ : ℝ) : ∀ᶠ j in atTop, Fr w v ρ (rad j) := by
  by_cases h : Lo w v ρ = 0
  · exact Eventually.of_forall fun j => Or.inl h
  · filter_upwards [ev_rad (c := |Lo w v ρ| / 2) (by positivity)] with j hj
    exact Or.inr (by linarith)

theorem abs_tx (hR : 0 < R) : |tx e p s R| = 7 * R / 4 := by
  rw [tx_eq]
  split_ifs
  · rw [show -7 * R / 4 = -(7 * R / 4) by ring, abs_neg, abs_of_pos (by positivity)]
  · exact abs_of_pos (by positivity)

theorem marks_far (hR : 0 < R) (h : Fr (-e.U s) (-e.V s) p.ρ R) {y : ℝ} (hy : y ∈ (e.tipChart p s R).word.marks) :
    |y| ∉ Ioo (3 * R / 2) (2 * R) := by
  have h2 : y = 0 ∨ y = Lo (-e.U s) (-e.V s) p.ρ := marks_word _ _ _ _ _ _ hy
  intro hm
  rcases h2 with rfl | rfl
  · rw [abs_zero] at hm; linarith [hm.1]
  · rcases h with h | h
    · rw [h, abs_zero] at hm; linarith [hm.1]
    · linarith [hm.2]

/-- **The opening is legal.** -/
theorem valid_far (hp : p.good) (hX : e.X s ∈ Icc 0 fullTurn) (hR : 0 < R) (hR' : 8 * R < 1)
    (h : Fr (-e.U s) (-e.V s) p.ρ R) : (e.tipChart p s R).valid ∧ (e.tipChart p s R).unforced := by
  have hx : |tx e p s R| = 7 * R / 4 := abs_tx hR
  have hI : 7 * R / 4 ∈ Ioo (3 * R / 2) (2 * R) := by constructor <;> linarith
  constructor
  · refine ⟨legal_lifted hp hX, hR, ?_, v_ne_pole p _, ?_, fun hm => ?_⟩
    · show 8 * R < (tz e s).im
      rw [tz_im]; exact hR'
    · show |tx e p s R| ∈ _
      rw [hx]; exact hI
    · refine marks_far hR h hm ?_
      show |tx e p s R| ∈ _
      rw [hx]; exact hI
  · intro i
    have hg : (e.tipChart p s R).a.gap i = fullTurn - e.X s := by
      refine (gap_eq (-e.U s) (-e.V s) p.ρ i).trans ?_
      unfold PlaneRay.V fullTurn; ring
    rw [hg]
    show (_ → tx e p s R < 0) ∧ (_ → 0 < tx e p s R)
    rw [tx_eq]
    constructor
    · intro h; rw [ite_eq_left h]; linarith
    · intro h; rw [ite_eq_right (not_lt.2 h.le)]; positivity

/-- The interval of the reading on one side. -/
def Iv (R x : ℝ) : Set ℝ :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (x-d) (x+d), |y| ∈ Ioo (3*R/2) (2*R)
  Ioo (x-δ) (x+δ)

theorem interval_far (hR : 0 < R) (h : Fr (-e.U s) (-e.V s) p.ρ R) : (e.tipChart p s R).interval = Iv R (tx e p s R) := by
  have h1 : (fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (tx e p s R - d) (tx e p s R + d),
      |y| ∈ Ioo (3 * R / 2) (2 * R) ∧ y ∉ (e.tipChart p s R).word.marks) =
      fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (tx e p s R - d) (tx e p s R + d), |y| ∈ Ioo (3 * R / 2) (2 * R) := by
    funext d
    refine propext (and_congr Iff.rfl (forall₂_congr fun y _ => ⟨fun h => h.1, fun h2 => ⟨h2, fun hm => marks_far hR h hm h2⟩⟩))
  show Ioo (tx e p s R - Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (tx e p s R - d) (tx e p s R + d),
      |y| ∈ Ioo (3 * R / 2) (2 * R) ∧ y ∉ (e.tipChart p s R).word.marks) (tx e p s R + Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (tx e p s R - d) (tx e p s R + d), |y| ∈ Ioo (3 * R / 2) (2 * R) ∧ y ∉ (e.tipChart p s R).word.marks) = _
  rw [h1]
  rfl

/-- The test of the reading. -/
theorem reads_far (hR : 0 < R) (h : Fr (-e.U s) (-e.V s) p.ρ R) (a : Fld (hCap (2 * R))) :
    (e.tipChart p s R).reads p.q a ↔
      Tendsto (fun n => a (bankTest (hCap (2 * R)) (bumpIn (Iv R (tx e p s R))) n) -
        (e.tipChart p s R).word.heights p.q (tx e p s R)) atTop (𝓝 0) := by
  rw [← interval_far hR h]
  exact tendsto_sub_nhds_zero_iff.symm

/-! ### Measurability -/

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ}

variable (p) in
theorem measurable_side (hU : Measurable fun ω => (e ω).U (s ω)) (hX : Measurable fun ω => (e ω).X (s ω)) (R : ℝ) :
    MeasurableSet {ω | fullTurn - (e ω).X (s ω) < ((e ω).tipChart p (s ω) R).pivot} :=
  measurableSet_lt (measurable_const.sub hX) (measurable_pivot p R hU hX)

theorem measurableSet_reads (hU : Measurable fun ω => (e ω).U (s ω)) (hX : Measurable fun ω => (e ω).X (s ω)) {R : ℝ}
    (hR : 0 < R) (hf : ∀ ω, Fr (-(e ω).U (s ω)) (-(e ω).V (s ω)) p.ρ R) {a : Ω → Fld (hCap (2 * R))} (ha : Measurable a) :
    MeasurableSet {ω | ((e ω).tipChart p (s ω) R).reads p.q (a ω)} := by
  have hs := measurable_side p hU hX R
  have hx : Measurable fun ω => tx (e ω) p (s ω) R := by
    simp only [tx_eq]
    exact Measurable.ite hs measurable_const measurable_const
  have hT : ∀ n, Measurable fun ω => a ω (bankTest (hCap (2 * R)) (bumpIn (Iv R (tx (e ω) p (s ω) R))) n) := fun n => by
    have h1 : (fun ω => a ω (bankTest (hCap (2 * R)) (bumpIn (Iv R (tx (e ω) p (s ω) R))) n)) = fun ω =>
        if fullTurn - (e ω).X (s ω) < ((e ω).tipChart p (s ω) R).pivot
          then a ω (bankTest (hCap (2 * R)) (bumpIn (Iv R (-7 * R / 4))) n)
          else a ω (bankTest (hCap (2 * R)) (bumpIn (Iv R (7 * R / 4))) n) := by
      funext ω; rw [tx_eq]; split_ifs <;> rfl
    rw [h1]
    exact Measurable.ite hs (N2_3R.measurable_fld_iff.1 ha _) (N2_3R.measurable_fld_iff.1 ha _)
  have h2 : {ω | ((e ω).tipChart p (s ω) R).reads p.q (a ω)} = {ω | Tendsto (fun n =>
      a ω (bankTest (hCap (2 * R)) (bumpIn (Iv R (tx (e ω) p (s ω) R))) n) -
        ((e ω).tipChart p (s ω) R).word.heights p.q (tx (e ω) p (s ω) R)) atTop (𝓝 0)} :=
    Set.ext fun ω => reads_far hR (hf ω) (a ω)
  rw [h2]
  exact measurableSet_tendsto _ fun n => (hT n).sub (N42_1Fin.measurable_heights (measurable_tipWord p R hU hX) p.q hx)

/-- The graph property over the lifts of the field. -/
theorem cg_int {e : PlaneRay} {s R : ℝ} {W : Window} {k : Fld W} : Cg p e k s R ↔ ∀ n : ℤ,
    (e.tipChart p s R).reads p.q (shift (e.capField p s R 0 0 k) (n * p.r)) →
      (e.tipChart p s R).cut (e.inward s) = capGraph p.q ((e.tipChart p s R).word, R,
        ⟨hCap (2 * R), shift (e.capField p s R 0 0 k) (n * p.r)⟩) := by
  rw [cg_iff]
  constructor
  · intro h n
    exact h _ (N25_2Pin.reduce_eq_iff.2 ⟨n, rfl⟩).symm
  · intro h a ha
    obtain ⟨n, hn⟩ := N25_2Pin.reduce_eq_iff.1 ha.symm
    rw [hn]; exact h n

theorem measurableSet_cg (hG : Measurable (capGraph p.q)) (he : Measurable e) (hs : Measurable s)
    (hr : ∀ ω, Rr (e ω) (s ω)) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) {B : Window}
    (hm : ∀ ω, Maps p B 0 R (e ω) (s ω)) (hf : ∀ ω, Fr (-(e ω).U (s ω)) (-(e ω).V (s ω)) p.ρ R)
    {h : Ω → Fld B} (hh : Measurable h) : MeasurableSet {ω | Cg p (e ω) (h ω) (s ω) R} := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  have h1 : Measurable fun ω => (e ω).capField p (s ω) R 0 0 (h ω) :=
    measurable_pair (F := fun k ω => (e ω).capField p (s ω) R 0 0 k) (measurable_capField p he hs hr hR hR' 0 0 hm) hh
  have h2 : ∀ n : ℤ, Measurable fun ω => shift ((e ω).capField p (s ω) R 0 0 (h ω)) (n * p.r) := fun n =>
    (N25_2.measurable_add_fld _).comp h1
  simp only [cg_int, ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  have h3 : Measurable fun ω => ((((e ω).tipChart p (s ω) R).word, R,
      ⟨hCap (2 * R), shift ((e ω).capField p (s ω) R 0 0 (h ω)) (n * p.r)⟩) : Word × ℝ × Patch) :=
    (measurable_tipWord p R hU hX).prodMk (measurable_const.prodMk
      ((N5_3Fin.measurable_mkPatch (hCap (2 * R))).comp (h2 n)))
  exact (measurableSet_reads hU hX hR hf (h2 n)).imp (measurableSet_eq_fun (measurable_cut p he hs hr hR hR') (hG.comp h3))

end Meas

/-- **One radius.** The graph property is the trace of a Borel set. -/
theorem exists_cg (hG : Measurable (capGraph p.q)) (B : Window) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B 0 R e s →
      Fr (-e.U s) (-e.V s) p.ρ R → ((e, h, s) ∈ S ↔ Cg p e h s R) := by
  have h := measurableSet_cg (Ω := {x : PlaneRay × Fld B × ℝ // Rr x.1 x.2.2 ∧ Maps p B 0 R x.1 x.2.2 ∧
      Fr (-x.1.U x.2.2) (-x.1.V x.2.2) p.ρ R})
    (e := fun ω => ω.1.1) (s := fun ω => ω.1.2.2) hG (measurable_fst.comp measurable_subtype_coe)
    ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe) (fun ω => ω.2.1) hR hR' (fun ω => ω.2.2.1)
    (fun ω => ω.2.2.2) (h := fun ω => ω.1.2.1) ((measurable_fst.comp measurable_snd).comp measurable_subtype_coe)
  obtain ⟨S, hS, hSe⟩ := h
  exact ⟨S, hS, fun e h s h4 h5 h6 => Set.ext_iff.1 hSe ⟨(e, h, s), h4, h5, h6⟩⟩

end IGBlueprint.Lib.N30_4FinOwG
