import IGBlueprint.Lib.N42_4FinSnc
import IGBlueprint.Lib.N40_1FinStage

/-!
# Node 42.4: one field, all plans

`Pk`: what holds for the lines of all offered plans. `Rdy`: with the own tests `T u` of the plans in the gap. For such a field:
`Rdy.flw` (the plan is a program on its arc), `Rdy.full` (all changes of an available prefix are in the gap), `Rdy.hit` (density of
the next change), `Rdy.step` (one more change), `Rdy.tip` (the tip is on the line).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line follows)
open IGBlueprint.Lib.N40_4Fin (Btw)
open IGBlueprint.Lib.N40_1Fin (Al al_append tip run_append)

variable {D : PlaneDictionary} {p : Seed} {d : Walls} {l : Lens} {h : PlaneField} {T : StrictPlan → ℕ → OwnTest} {u : StrictPlan}
  {θ' : ℝ}

/-- The offered plans with first angle `3`. -/
def C3 (D : PlaneDictionary) : Set StrictPlan := {u | D.offers rationalAngles u ∧ u.first = 3}

structure Pk (D : PlaneDictionary) (p : Seed) (d : Walls) (l : Lens) (h : PlaneField) : Prop where
  btw : ∀ u ∈ C3 D, Btw u p d h
  crs : ∀ u ∈ C3 D, l.crosses (line u p h).packedLine
  dns : ∀ u ∈ C3 D, (run u p h).done = false → ∀ a b, a < b → (∀ i ∈ (run u p h).stages, i.2 ≤ a) →
    ∃ n, ∃ t ∈ Ioo a b, D (run u p h).angle n (run u p h).stages (run u p h).e = some t

/-- The program of a plan in the gap. -/
abbrev prg (T : StrictPlan → ℕ → OwnTest) (u : StrictPlan) : ℕ → Switch := ins u (T u) 0

structure Rdy (D : PlaneDictionary) (p : Seed) (d : Walls) (l : Lens) (T : StrictPlan → ℕ → OwnTest) (h : PlaneField) : Prop where
  val : l.valid
  vld : ∀ u ∈ C3 D, u.valid
  pk : Pk D p d l h
  alt : ∀ u ∈ C3 D, (NoEarly u p l h ∧ follows u p l h (T u)) ∨ (¬ NoEarly u p l h ∧ ∀ n, T u n = fun _ _ => ⊤)
  fair : ∀ u ∈ C3 D, Fair p.q (prg T u) (l.field p 0 h)

/-- The next plan: one more change by the stop `n` of the dictionary. -/
def nxt (D : PlaneDictionary) (u : StrictPlan) (θ' : ℝ) (n : ℕ) : StrictPlan := snc u (D (u.angle u.changes.length) n) θ'

theorem bas_mem (hu : u ∈ C3 D) : bas u = ⟨3, []⟩ ∧ bas u ∈ C3 D := by
  have h1 : bas u = ⟨3, []⟩ := by unfold bas; rw [hu.2]
  exact ⟨h1, h1 ▸ ⟨offers_three D, rfl⟩⟩

theorem nxt_mem (hu : u ∈ C3 D) (hθ : θ' ∈ rationalAngles) (n : ℕ) : nxt D u θ' n ∈ C3 D := by
  refine ⟨⟨hu.1.1, fun i => ?_⟩, hu.2⟩
  obtain ⟨i, hi⟩ := i
  have hl : (nxt D u θ' n).changes = u.changes ++ [(D (u.angle u.changes.length) n, θ')] := rfl
  have hl' : (nxt D u θ' n).changes.length = u.changes.length + 1 := by rw [hl, List.length_append]; rfl
  have h1 : (nxt D u θ' n).angle i = u.angle i := angle_snc (by omega)
  show ((nxt D u θ' n).changes.get ⟨i, hi⟩).2 ∈ rationalAngles ∧ ∃ m, ((nxt D u θ' n).changes.get ⟨i, hi⟩).1 = D ((nxt D u θ' n).angle i) m
  rw [h1]
  rcases Nat.lt_or_ge i u.changes.length with h2 | h2
  · have e : (nxt D u θ' n).changes.get ⟨i, hi⟩ = u.changes.get ⟨i, h2⟩ := by
      simp only [List.get_eq_getElem, hl]
      exact List.getElem_append_left h2
    rw [e]; exact hu.1.2 ⟨i, h2⟩
  · have h3 : i = u.changes.length := by omega
    subst h3
    have e : (nxt D u θ' n).changes.get ⟨u.changes.length, hi⟩ = (D (u.angle u.changes.length) n, θ') := by
      simp only [List.get_eq_getElem, hl]
      simp
    rw [e]; exact ⟨hθ, n, rfl⟩

namespace Rdy

/-- The parameter of the entry. -/
theorem base (R : Rdy D p d l T h) : ∃ S S', Crs l (line ⟨3, []⟩ p h).pos S S' :=
  crs_of R.val (R.pk.btw _ ⟨offers_three D, rfl⟩).hb (R.pk.crs _ ⟨offers_three D, rfl⟩)

/-- **The plan is a program on its arc.** -/
theorem flw (R : Rdy D p d l T h) {S S₀ : ℝ} (C : Crs l (line ⟨3, []⟩ p h).pos S S₀) (hu : u ∈ C3 D) (hE : NoEarly u p l h) :
    ∃ S', Crs l (line u p h).pos S S' ∧
      Flw p.q (prg T u) (l.field p 0 h) (Gam l (line u p h).pos) S S' (cuts (run u p h).stages S') ∧
      ∀ x ∈ (run u p h).stages, S < ck x.2 := by
  have B := R.pk.btw u hu
  obtain ⟨e, he⟩ := bas_mem hu
  have B₀ := R.pk.btw _ he
  rw [← e] at C
  obtain ⟨S₁, S', C'⟩ := crs_of R.val B.hb (R.pk.crs u hu)
  have h1 := same_entry (R.vld u hu) B₀ B C C' hE
  subst h1
  have h2 := (early_iff B₀.hb C).1 hE
  rcases R.alt u hu with ⟨-, hf⟩ | ⟨h3, -⟩
  · exact ⟨S', C', flw_of R.val B.hb C' hf h2, h2⟩
  · exact absurd hE h3

theorem top_not {c : SwitchState} {k θ : ℝ} : ¬ c.available k (θ, fun _ _ => ⊤) := fun h => absurd h.2.2.1 (not_lt.2 le_top)

/-- **All changes of an available prefix are in the gap.** -/
theorem full (R : Rdy D p d l T h) {S S₀ : ℝ} (C : Crs l (line ⟨3, []⟩ p h).pos S S₀) (hu : u ∈ C3 D)
    (hA : Al p.q (gst p.q (l.field p 0 h)) (seg (prg T u) u.changes.length)) :
    ∃ S', NoEarly u p l h ∧ Crs l (line u p h).pos S S' ∧
      Flw p.q (prg T u) (l.field p 0 h) (Gam l (line u p h).pos) S S' (cuts (run u p h).stages S') ∧
      (cuts (run u p h).stages S').length = u.changes.length ∧ (run u p h).done = false ∧
      (run u p h).angle = u.angle u.changes.length ∧ (∀ x ∈ (run u p h).stages, S < ck x.2 ∧ ck x.2 < S') := by
  have hE : NoEarly u p l h := by
    rcases R.alt u hu with ⟨hE, -⟩ | ⟨-, ht⟩
    · exact hE
    · rcases hc : u.changes with _ | ⟨j, v⟩
      · intro s _ x hx
        have e : u = ⟨u.first, []⟩ := by rw [← hc]
        rw [e] at hx
        exact absurd hx List.not_mem_nil
      · rw [hc] at hA
        have h1 : seg (prg T u) (j :: v).length = prg T u 0 :: (seg (prg T u) (j :: v).length).tail := by
          unfold seg
          rw [List.length_cons, List.range_succ_eq_map]; rfl
        rw [h1] at hA
        have h2 := hA.1
        have h3 : prg T u 0 = (u.angle 0, fun _ _ => ⊤) := by
          show (u.angle (0 + 0), T u 0) = _; rw [ht 0]
        rw [h3] at h2
        exact absurd h2 top_not
  obtain ⟨S', C', F, h1⟩ := R.flw C hu hE
  have hs := stg (p := p) (h := h) u (R.vld u hu)
  have h2 : (cuts (run u p h).stages S').length ≤ (run u p h).stages.length := by
    unfold cuts; exact (List.length_filter_le _ _).trans (by rw [List.length_map])
  have h3 : u.changes.length ≤ (cuts (run u p h).stages S').length := by
    by_contra h4
    have h5 : (cuts (run u p h).stages S').length + 1 ≤ u.changes.length := by omega
    have h6 := F.last.1
    have h7 : seg (prg T u) u.changes.length = seg (prg T u) ((cuts (run u p h).stages S').length + 1) ++
        (seg (prg T u) u.changes.length).drop ((cuts (run u p h).stages S').length + 1) := by
      conv_lhs => rw [← List.take_append_drop ((cuts (run u p h).stages S').length + 1) (seg (prg T u) u.changes.length)]
      rw [seg_take _ h5]
    -- the last cut of the prefix is not available after the end
    obtain ⟨h8, -⟩ := al_append.1 (h7 ▸ hA)
    rw [seg_succ] at h8
    have h9 := (al_append.1 h8).2.1
    have h10 := N40_1Fin.step_cut h9
    change (sta p.q (prg T u) (l.field p 0 h) (cuts (run u p h).stages S').length).step p.q _ = _ at h10
    rw [← sta_succ] at h10
    rw [h10] at h6
    exact Bool.noConfusion h6
  have h4 : u.changes.length ≤ (run u p h).stages.length := h3.trans h2
  have hd := hs.alive h4
  have h5 := cuts_len (L := (run u p h).stages) (S' := S') (by rw [(hs.live hd).1]; exact h3)
  exact ⟨S', hE, C', F, le_antisymm (h2.trans hs.len) h3, hd, (hs.live hd).2, fun x hx => ⟨h1 x hx, h5 x hx⟩⟩

end Rdy

end IGBlueprint.Lib.N42_4Fin
