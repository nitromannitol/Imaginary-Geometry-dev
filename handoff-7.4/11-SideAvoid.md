# 7.4/11 · SideAvoid

File `IGBlueprint/Lib/N7_4SideAvoid.lean` (1038 lines). Requires: 7.4/09, 7.4/10.

**State.** About 60 errors in the old census, 28 of them in `exists_newRecord_of_finite_life`.

## Statements (exact, copied from the file)

```lean
theorem exists_chordal_reader {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∃ G : HField → Curve, Measurable G ∧
      (w.field k).map (fun h => (G h, h)) = paired k w ∧
      ∀ᵐ z ∂paired k w, G z.2 = z.1 := by

theorem ae_avoid_side_marks_chord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks, x ∈ sd.ray → crit k < w.cum sd |x| → x ∉ c.realTrace := by

theorem ae_avoid_open_reading_ge {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side)
    {O : Set ℝ} (hOo : IsOpen O) (hOsub : O ⊆ sd.ray) (hOge : ∀ x ∈ O, avoid k ≤ w.cum sd |x|) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace O := by

theorem run_Ioo_eq_eta_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hpos : 0 < a.life) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ τ : ℝ≥0, 0 < τ ∧ (τ : ℝ≥0∞) < a.life ∧ a.path.run t = pt (a.η τ) ∧
      StrongMarkov.cl a τ = t := by

theorem finite_life_endpoint_on_side {k : ℝ} {w : Word} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hk : 0 < k) (hw : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r)
    (hfr : a.toDrive.frozen w) (hgn : a.generated)
    (hs : N2_8.SimpleStage a)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    (hfin : a.life ≠ ⊤) :
    let T := a.life.toNNReal
    ∃ x₀ ∈ s.ray, a.path.finish = realPt x₀ ∧ a.η T = (x₀ : ℂ) ∧
      N2_8.NewRecord a s T ∧ w.cum s |x₀| ≤ -2 := by

theorem ae_trace_ne_bad_and_marks {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (sd : Side) :
    ∀ᵐ p : Stage × HField ∂coupled k w,
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, p.1.path.run t = realPt z →
        -2 < w.cum sd |z| ∧ z ∉ w.marks := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
1. `ae_avoid_side_marks_chord`: a chordal path a.s. avoids each mark whose heights allow avoiding, countable intersection over the finite marks.
2. Do NOT repair `exists_newRecord_of_finite_life` (245 lines, 28 errors) before trying this: the accepted `ZipConj.recStage_of_gen`, `ZipConj.endpoint_of_gen` and `ZipConj.path_simple_of_gen` give the record, the end point `x₀ ∈ s.ray` with `w.cum s |x₀| ≤ -2`, and simplicity of the path, from `a ∈ N4_6Gen.Gen`, `a ∈ N2_8Transfer.G8`, `0 < a.life`, disjointness from `s.opp.ray`, `w.ordered`, `∀ r ≥ 0, -2 < w.cum s.opp r`, `Lands a w`. All of these are supplied by `ambGood_active` where Compare1 and StepMatch use the lemma. If so, `finite_life_endpoint_on_side`, `stage_path_simple_of_sle`, `injOn_eta_le_life` and `exists_newRecord_of_finite_life` can go and the users call ZipConj.
3. `reword_cum_at_newRecord`: the `frontImg` lemmas of ZipConj.

## Useful lemmas

- `N2_8Transfer.simpleStage_of_mem`, `N4_6Gen.generated_of_mem`, `injOn_of_G8`.
- `life_pos_of_path hw hp`, `ae_coupled_regular hk hw` (ActiveFresh).

## Traps

- `IsForwardSol` needs `QuantumZipper.IsForwardSol`.
- `linarith` does not see through `set` variables.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py SideAvoid` shows 0 errors after `dev.sh SideAvoid`, no `sorry`, then the acceptance steps of PLAN.md.
