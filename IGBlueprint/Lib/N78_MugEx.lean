import IGBlueprint.Lib.N78_MugCor
import IGBlueprint.Lib.N78_2Words
import IGBlueprint.Lib.N78_2Passes

/-!
# Node 78.1: `terminalWord_exists`

`term_side`: the tight terminal word of a chart whose sides meet the edge from some point on or never (the proof is that of `term_exists` in `N78_MugTrm`).
`word_ready`: the word of the banks is ready, for both paths. `terminalWord_exists` has the exact words of the other group (commit 8e0a8bb3a3db,
`MeansFlowRoot.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib

variable {I : AnnularCut} {A B : Curve} {D : Chamber} {p : PairParameters}

/-- **A terminal word without idle marks**, whatever the exit is. -/
theorem term_side (hp : p.good) (hI : I.marked) (s : Bool) (C : Chamber) (ch : StripChart C.chart C.U C.enter C.leave) (hpole : pole ∉ closure C.U)
    (ent0 : C.enter ∉ N78_2Host.line I.modulus)
    (hup : ∀ x t : ℝ, C.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → C.chart (realPt (t*x)) ∈ I.oneEdge)
    (vready : (I.word p s A C).ready) : ∃ w : Word, I.terminalWord p s A C w ∧ Tgt w := by
  have hlam : lam p.q = π / Real.sqrt p.q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hlam0 : 0 < lam p.q := by
    rw [hlam]
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have thr : ∀ σ : Side, (∃ T > 0, ∀ r, 0 ≤ r → (C.chart (realPt (σ.sign*r)) ∈ N78_2Host.line I.modulus ↔ T ≤ r)) ∨
      ∀ r, 0 ≤ r → C.chart (realPt (σ.sign*r)) ∉ N78_2Host.line I.modulus := fun σ => side_cases ch hpole ent0 σ hup
  obtain ⟨cont, mono, per, er⟩ := Root782.edge_facts I hI
  have hbv : ∀ x x', x ≤ x' → (∀ a ∈ I.outer.boundary.changes, a ∉ Ioc x x') →
      I.outer.boundary.value x' = I.outer.boundary.value x := by
    intro x x' hxx h
    show (I.outer.jumps.map fun m => if m.1 ≤ x' then m.2 else 0).sum =
      (I.outer.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have mem : m.1 ∈ I.outer.boundary.changes := List.mem_toFinset.2 (List.mem_map_of_mem hm)
    by_cases h1 : m.1 ≤ x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hxx)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h _ mem ⟨not_le.1 h1, h2⟩]
  have hC0 : (0:ℝ) ∈ I.rightBank.changes := Finset.mem_insert_self _ _
  have hC : ∀ t ∈ Ico (0:ℝ) (2*π), I.edgeAngle t ∈ I.outer.boundary.changes → t ∈ I.rightBank.changes := by
    intro t ht hb
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨I.edgeAngle t, hb, ?_⟩)
    have h : ∃ y, y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = I.edgeAngle t := ⟨t, ht, rfl⟩
    exact mono.injective (Classical.epsilon_spec h).2
  have bank := N78_2Sits.bank_facts cont mono I.outer.boundary.changes I.outer.boundary.value hbv
    I.rightBank.changes hC0 hC
  set Ch : Set ℝ := {u | u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ I.rightBank.changes} with hCh
  have fin : ∀ R, (Ch ∩ Icc (-R) R).Finite := bank.1
  have step : ∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → ⌊y'/(2*π)⌋ = ⌊y/(2*π)⌋ ∧
      I.outer.boundary.value (I.edgeAngle (y' - 2*π*(⌊y'/(2*π)⌋ : ℤ))) =
        I.outer.boundary.value (I.edgeAngle (y - 2*π*(⌊y/(2*π)⌋ : ℤ))) := bank.2.1
  have ins : ∀ u ∉ Ch, u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ Ioo 0 (2*π) := bank.2.2
  have rh : ∀ u ∉ Ch, I.rightHeight p u =
      I.outer.boundary.value (I.edgeAngle (u - 2*π*(⌊u/(2*π)⌋ : ℤ))) - (⌊u/(2*π)⌋ : ℤ)*p.r := by
    intro u hu
    have h : u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn := ins u hu
    show (if u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn then
      I.outer.boundary.value (I.edgeAngle (u - fullTurn*(⌊u/fullTurn⌋ : ℤ))) else 0) - _ = _
    rw [ite_eq_left h]
    rfl
  set F : Side → ℝ → ℝ := fun σ u => σ.sign*(I.rightHeight p u + (if s then p.d else 0) -
      chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 with hFdef
  have hF : ∀ σ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F σ y' = F σ y := by
    intro σ y y' h
    have q := step y y' h
    have e : I.rightHeight p y' = I.rightHeight p y := by
      rw [rh y (h y left_mem_uIcc), rh y' (h y' right_mem_uIcc), q.2, q.1]
    simp only [hFdef, e]
  obtain ⟨w₀, wr₀, wnear₀, wfar₀⟩ := exists_farWord' ch hpole Ch fin F hF thr _ vready
  obtain ⟨w, wt, we⟩ := exists_tight wr₀.1
  have wr : w.ready := ready_same wr₀ wt.ordered fun s => we s 0
  have wfar : ∀ (s : Side) (r u : ℝ), 0 ≤ r → C.chart (realPt (s.sign * r)) = pt ((I.modulus : ℂ) + u * Complex.I) → u ∉ Ch →
      w.cum s r = F s u := fun s r u h1 h2 h3 => (we s r).trans (wfar₀ s r u h1 h2 h3)
  refine ⟨w, ⟨wr, fun σ r hr h => (we σ r).trans (wnear₀ σ r hr h), ?_⟩, wt⟩
  intro x hx y hxy hy
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [Word.breaks])
  have yCh : y ∉ Ch := hy
  rw [N78_2Mark.heights_eq_cum wr.1 p.q hx]
  have key : ∀ σ : Side, σ.sign*(σ.sign*x) = x → 0 ≤ σ.sign*x → w.cum σ (σ.sign*x) = F σ y := by
    intro σ e h0
    refine wfar σ (σ.sign*x) y h0 ?_ yCh
    rw [e]
    exact hxy
  rcases lt_or_gt_of_ne x0 with h | h
  · have k := key .left (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .left * x = -x := by simp [Side.sign]
    rw [e] at k
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), k, ← hlam]
    simp only [hFdef, Side.sign, reduceCtorEq, ite_false]
    field_simp
    ring
  · have k := key .right (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .right * x = x := by simp [Side.sign]
    rw [e] at k
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, k, ← hlam]
    simp only [hFdef, Side.sign, ite_true]
    field_simp
    ring

/-- **The word of the banks is ready.** The base points of the first chamber lie on their sides. -/
theorem word_ready (hp : p.good) (hI : I.marked) {s : Bool} (o : I.ordered (if s then (A, B) else (B, A))) (hD : D ∈ I.disks A s) :
    (I.word p s A D).ready := by
  refine N5_2.ready_of_legal ⟨?_, fun s r hr => N79_1RulMov.cum_word hp s hr⟩
  cases s
  swap
  · unfold AnnularCut.word
    simp only [ite_true]
    exact Root782.two_ordered _ _ _ _ le_rfl le_rfl
  by_cases he : D.enter = I.start false
  · have hc := N79_1Rul.chart_strip hD.2.1
    have val : ∀ σ : Side, 0 ≤ σ.sign * (value (InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)))).re := fun σ => by
      obtain ⟨x, h0, hx⟩ := N78_Mto.base_side hI o rfl hD he σ
      have q := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ D.chart z = pt ((I.nearestBase A σ : ℂ) * Complex.I))
        ⟨_, N78_2Mark.realPt_mem_closure x, hx⟩
      have e : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)) = realPt x :=
        hc.2 q.1 (N78_2Mark.realPt_mem_closure _) (q.2.trans hx.symm)
      rw [e]; exact h0
    have l := val .left
    have r := val .right
    simp only [Side.sign, neg_mul, one_mul, Left.nonneg_neg_iff] at l r
    unfold AnnularCut.word
    simp only [Bool.false_eq_true, ite_false, he, ite_true]
    exact Root782.two_ordered _ _ _ _ l r
  · unfold AnnularCut.word
    simp only [Bool.false_eq_true, ite_false, he]
    exact Root782.two_ordered _ _ _ _ le_rfl le_rfl

end IGBlueprint.Lib.N78_Mug

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Mug

variable (p : PairParameters)

/-- **`terminalWord_exists`**: every chamber at the outer edge has a tight terminal word. -/
theorem terminalWord_exists (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second)
    (hE : (closure D.U ∩ I.oneEdge).Nonempty) : ∃ v, I.terminalWord p second A D v ∧ TightWord v := by
  obtain ⟨B, o⟩ := hA
  have lf := Lib.N78_Mto.last_facts hI o hD hE
  obtain ⟨w, h1, h2⟩ := term_side hp hI second D (Lib.N79_1Rul.chart_strip hD.2.1) lf.2.2.2
    (IGBlueprint.PassesProof.passes_at I hI (Lib.N78_Mhd.exists_seat hI o).1 A B second o _ hD.2.2.2.1).2 lf.2.1 (word_ready hp hI o hD)
  exact ⟨w, h1, (tight_iff.2 h2).2⟩

end IGBlueprint.E3
