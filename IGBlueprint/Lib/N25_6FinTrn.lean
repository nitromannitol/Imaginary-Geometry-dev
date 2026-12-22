import IGBlueprint.Lib.N25_6FinMea
import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 25.6: the opening with the recorded word

The frozen comparison uses the lifted word of the plane ray; the restart property gives the disk law
for the word with the normalized angle. The two words differ by whole turns. `turned`: the two
openings have the same map, chordal word and exit data, and the correction terms differ by a multiple
of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

/-- Two openings which are the same up to whole turns of the word. -/
structure SameOp (o o₀ : Opening) : Prop where
  pole : o.poleImage = o₀.poleImage
  z : o.z = o₀.z
  word : o.word = o₀.word
  valid : o.valid ↔ o₀.valid
  unf : o.unforced ↔ o₀.unforced
  str : ∀ q, o.a.strength q = o₀.a.strength q

namespace SameOp

variable {o o₀ o₁ : Opening}

theorem refl (o : Opening) : SameOp o o := ⟨rfl, rfl, rfl, Iff.rfl, Iff.rfl, fun _ => rfl⟩

theorem symm (h : SameOp o o₀) : SameOp o₀ o :=
  ⟨h.pole.symm, h.z.symm, h.word.symm, h.valid.symm, h.unf.symm, fun q => (h.str q).symm⟩

theorem trans (h : SameOp o o₀) (h' : SameOp o₀ o₁) : SameOp o o₁ :=
  ⟨h.pole.trans h'.pole, h.z.trans h'.z, h.word.trans h'.word, h.valid.trans h'.valid,
    h.unf.trans h'.unf, fun q => (h.str q).trans (h'.str q)⟩

theorem f (h : SameOp o o₀) : o.f = o₀.f := by
  funext w; unfold Opening.f; rw [h.pole, h.z]

theorem inv (h : SameOp o o₀) : o.inv = o₀.inv := by
  funext w; unfold Opening.inv; rw [h.pole, h.z]

theorem usable (h : SameOp o o₀) {N : Nest} : o.usable N ↔ o₀.usable N := by
  unfold Opening.usable; rw [h.z, h.valid]

theorem toEdge (h : SameOp o o₀) (N : Nest) : o.toEdge N = o₀.toEdge N := by
  funext r
  unfold Opening.toEdge Opening.exitClock
  rw [h.inv]

theorem model (h : SameOp o o₀) : o.model = o₀.model := by
  unfold Opening.model; rw [h.word]

end SameOp

section Turn

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

theorem strength_reciprocal (w v ρ q : ℝ) :
    (CircleWord.reciprocal w v ρ).strength q = (CircleWord.reciprocal 0 0 ρ).strength q := rfl

theorem sameOp_nat (n : ℕ) : SameOp
    ⟨CircleWord.reciprocal (w - n * (2 * π)) (v - n * (2 * π)) ρ, z, R, x⟩
    ⟨CircleWord.reciprocal w v ρ, z, R, x⟩ := by
  induction n with
  | zero => simpa using SameOp.refl _
  | succ n ih =>
    refine SameOp.trans ?_ ih
    have e : ∀ u : ℝ, u - ((n + 1 : ℕ) : ℝ) * (2 * π) = u - n * (2 * π) - 2 * π := fun u => by
      push_cast; ring
    rw [e, e]
    exact ⟨PlaneTurn.poleImage_turn _ _ _ _ _ _, rfl, PlaneTurn.word_turn _ _ _ _ _ _,
      PlaneTurn.valid_turn _ _ _ _ _ _, PlaneTurn.unforced_turn _ _ _ _ _ _, fun _ => rfl⟩

theorem sameOp_int (n : ℤ) : SameOp
    ⟨CircleWord.reciprocal (w - n * (2 * π)) (v - n * (2 * π)) ρ, z, R, x⟩
    ⟨CircleWord.reciprocal w v ρ, z, R, x⟩ := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using sameOp_nat w v ρ z R x k
  · have h := (sameOp_nat (w + k * (2 * π)) (v + k * (2 * π)) ρ z R x k).symm
    simpa [sub_neg_eq_add] using h

end Turn

/-- the opening with the normalized word -/
def norm0 (p : Seed) (e : PlaneRay) (s : ℝ) (o : Opening) : Opening :=
  ⟨e.initial p.ρ s, o.z, o.R, o.x⟩

variable {p : Seed} {e : PlaneRay} {s : ℝ} {U : Window} {o : Opening} {N : Nest}

/-- **The opening with the recorded word.** -/
theorem PlRec.turned (h : PlRec p e s U o N) : SameOp o (norm0 p e s o) ∧
    (norm0 p e s o).calibration p.q p.b p.C = 0 ∧
    ∃ n : ℤ, ∀ z ∈ points N.middle.inside, (norm0 p e s o).windowTerm N p.q p.b z =
      o.windowTerm N p.q p.b z + n * p.r := by
  set n := N22_1Fin.turn (e.U s) with hn
  have hU : e.U s = fracTurn (e.U s) + n * fullTurn := N22_1Fin.turn_spec _
  have ha : o.a = CircleWord.reciprocal (e.w s - n * (2 * π)) (e.v s - n * (2 * π)) p.ρ := by
    rw [h.a]
    unfold PlaneRay.lifted PlaneRay.V PlaneRay.v PlaneRay.w
    have e1 : -e.U s = -fracTurn (e.U s) - n * (2 * π) := by
      have := hU; unfold fullTurn at this; linarith
    rw [show -(e.U s + e.X s) = -e.U s - e.X s by ring, e1]
    congr 1; ring
  have hso : SameOp o (norm0 p e s o) := by
    have h1 := sameOp_int (e.w s) (e.v s) p.ρ o.z o.R o.x n
    rw [← ha] at h1
    exact h1
  have hu0 := hso.usable.1 h.use
  have hc0 : (norm0 p e s o).calibration p.q p.b p.C = 0 := by
    refine calibration_zero h.hp hu0.1 (hso.unf.1 h.unf) (U := fracTurn (e.U s)) (X := e.X s)
      (((h.gen s).2.2.2 s le_rfl).1) ?_
    show CircleWord.reciprocal (e.w s) (e.v s) p.ρ = _
    unfold PlaneRay.v PlaneRay.w
    congr 1; ring
  refine ⟨hso, hc0, n, fun z hz => ?_⟩
  obtain ⟨l, hl, h0, hw⟩ := exists_branch h.use
  have hN := h.use.2.1
  have hzO : z ∈ N4_1Chain.clos N.outer := clos_mono hN.2.2.2.2 (subset_closure ⟨z, hz, rfl⟩)
  have hzi := middle_le hN hz
  have h1 := windowTerm_eq h.use hl h0 hw p.q p.b p.C hzO hzi
  have h2 := windowTerm_eq hu0 hl h0 hw p.q p.b p.C hzO hzi
  rw [h.calib, sub_zero] at h1
  rw [hc0, sub_zero, ← hso.word, ← hso.str, ← hso.f] at h2
  have h3 : o.a.harmonic p.q p.C (o.f z) =
      (norm0 p e s o).a.harmonic p.q p.C (o.f z) + n * p.r := by
    show _ = (CircleWord.reciprocal (e.w s) (e.v s) p.ρ).harmonic p.q p.C (o.f z) + _
    rw [ha, N26_1Fin.harmonic_reciprocal, N26_1Fin.harmonic_reciprocal]
    have hc : ∀ u : ℝ, cis (-(u - n * (2 * π))) = cis (-u) := fun u => by
      rw [show -(u - n * (2 * π)) = -u + 2 * π * (n : ℝ) by ring, N21_2.cis_add, N21_2.cis_int,
        mul_one]
    have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 h.hp.1).ne'
    rw [hc, hc]
    unfold Seed.r lam InteractingSLE.sleLambda
    field_simp
    ring
  rw [h1, h2, h3]
  ring

end IGBlueprint.Lib.N25_6Fin
