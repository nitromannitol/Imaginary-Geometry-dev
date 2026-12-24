import IGBlueprint.Lib.PrintedP8bRule

/-!
# Two lines started away from the singularity do not cross back after a contact

The two last clauses of clause (i) of Theorem 1.7 of Imaginary Geometry IV for such lines, from
the local rule of the two lines at every meeting (`offMeetRuleAe`, from `conic_off_rule_every`)
and the topological step, taken as a hypothesis:

* `OffContactStays`: the topological step for a later crossing with the same number of turns;
* `OffContactStaysNonneg`: the same for any number of turns, for `α ≥ 0`.

Neither of the two is proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Real Classical

namespace IGBlueprint.PrintedIV

/-- The first line, read with `m` turns and the integer `j`. -/
def offRecv (p : Seed) (v : ℝ) (F : OffRay) (j m : ℤ) : Passage :=
  { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }

/-- The second line. -/
def offInc (v' : ℝ) (G : OffRay) : Passage := { G.passage with offset := -v' }

/-- The contact rule at every meeting of the two lines, with the integer `j`. -/
def OffMeetRule (p : Seed) (v v' : ℝ) (F G : OffRay) (j : ℤ) : Prop :=
  ∀ m : ℤ, ∀ s t, 0 < s → 0 < t → deck m (F.u s) = G.u t →
    ((offRecv p v F j m).sameIn (offInc v' G) s t →
      (offRecv p v F j m).matchedIn (offInc v' G) p.q s t ∧
      (offRecv p v F j m).matchedOut (offInc v' G) p.q s t) ∧
    (¬ (offRecv p v F j m).sameIn (offInc v' G) s t →
      (offRecv p v F j m).rule (offInc v' G) p.q s t)

/-- Almost surely the contact rule holds at every meeting, for one integer `j`. -/
def OffMeetRuleAe : Prop :=
  ∀ (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ),
    p.good → p.q < 4 → b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
    Complex.exp u' ∈ points b.U → Complex.exp u ≠ Complex.exp u' →
    ∀ᵐ h ∂b.law, ∃ j : ℤ,
      OffMeetRule p v v' (offGraph b p u v h) (offGraph b p u' v' h) j

/-- After a contact with difference in `(0, π χ]` there is no later crossing with the same number
of turns. -/
def OffContactStays : Prop :=
  ∀ (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ),
    p.good → p.q < 4 → b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
    Complex.exp u' ∈ points b.U → Complex.exp u ≠ Complex.exp u' →
    ∀ᵐ h ∂b.law, ∀ j : ℤ,
      OffMeetRule p v v' (offGraph b p u v h) (offGraph b p u' v' h) j →
      ∀ m : ℤ,
        let F := offGraph b p u v h
        let G := offGraph b p u' v' h
        let A := offRecv p v F j m
        let B := offInc v' G
        ∀ s t e d, A.freshAt B s t → deck m (F.u s) = G.u t → A.signed B p.q s t e d →
          e.sign * d ∈ Ioc 0 (π * chi p.q) →
            ∀ s' t' e', s < s' ∨ t < t' → deck m (F.u s') = G.u t' → ¬ A.crossesAt B s' t' e'

/-- The same for `α ≥ 0`, with no crossing for any number of turns. -/
def OffContactStaysNonneg : Prop :=
  ∀ (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ),
    p.good → p.q < 4 → b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
    Complex.exp u' ∈ points b.U → Complex.exp u ≠ Complex.exp u' → 0 ≤ p.A →
    ∀ᵐ h ∂b.law, ∀ j : ℤ,
      OffMeetRule p v v' (offGraph b p u v h) (offGraph b p u' v' h) j →
      ∀ m : ℤ,
        let F := offGraph b p u v h
        let G := offGraph b p u' v' h
        let A := offRecv p v F j m
        let B := offInc v' G
        ∀ s t e d, A.freshAt B s t → deck m (F.u s) = G.u t → A.signed B p.q s t e d →
          e.sign * d ∈ Ioc 0 (π * chi p.q) →
            ∀ s' t' e', s < s' ∨ t < t' → ¬ A.crossesAt B s' t' e'

/-- The contact rule holds at every meeting. -/
theorem offMeetRuleAe : OffMeetRuleAe := fun b p u u' v v' hp hk hb h₀ hu hu' hne =>
  conic_off_rule_every b p u u' v v' hp hk hb h₀ hu hu' hne

/-- A time fresh for a line started away from the singularity is positive. -/
private theorem pos_of_fresh {a : OffRay} {x : ℝ} (h : a.passage.fresh x) : 0 < x := by
  obtain ⟨⟨d, hd, hI, -⟩, -⟩ := h
  have : x - d / 2 ∈ Ioi (0 : ℝ) := hI ⟨by linarith, by linarith⟩
  have := mem_Ioi.1 this
  linarith

/-- The rule at every meeting gives the rule at the fresh ones. -/
private theorem rule_fresh {p : Seed} {v v' : ℝ} {F G : OffRay} {j : ℤ}
    (h : OffMeetRule p v v' F G j) (m : ℤ) (s t : ℝ)
    (hfr : (offRecv p v F j m).freshAt (offInc v' G) s t) (hm : deck m (F.u s) = G.u t) :
    ((offRecv p v F j m).sameIn (offInc v' G) s t →
      (offRecv p v F j m).matchedIn (offInc v' G) p.q s t ∧
      (offRecv p v F j m).matchedOut (offInc v' G) p.q s t) ∧
    (¬ (offRecv p v F j m).sameIn (offInc v' G) s t →
      (offRecv p v F j m).rule (offInc v' G) p.q s t) :=
  h m s t (pos_of_fresh (a := F) hfr.1) (pos_of_fresh (a := G) hfr.2.1) hm

/-- **After a contact with a gap at most `π χ` the lines do not cross back with the same number of
turns.** Clause (iii) of Theorem 1.7 at the time of the hit is the first conjunct, the local
rule. The second conjunct concerns all later times and says more than that reading; it rests on
the hypothesis `OffContactStays`. -/
theorem conic_off_bounce_stays_of (hT : OffContactStays)
    (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hne : Complex.exp u ≠ Complex.exp u') :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      (∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      ∀ s t e d, A.freshAt B s t → deck m (F.u s) = G.u t → A.signed B p.q s t e d →
        e.sign * d ∈ Ioc 0 (π * chi p.q) →
          ∀ s' t' e', s < s' ∨ t < t' → deck m (F.u s') = G.u t' → ¬ A.crossesAt B s' t' e' := by
  filter_upwards [offMeetRuleAe b p u u' v v' hp hk hb h₀ hu hu' hne,
    hT b p u u' v v' hp hk hb h₀ hu hu' hne] with h ⟨j, hj⟩ top
  exact ⟨j, fun m => ⟨rule_fresh hj m, top j hj m⟩⟩

/-- **For `α ≥ 0` there is no crossing at all after a contact with a gap at most `π χ`.**
Clause (iii) of Theorem 1.7 at the time of the hit is the first conjunct, the local rule. The
second conjunct concerns all later times and says more than that reading; it rests on the
hypothesis `OffContactStaysNonneg`. -/
theorem conic_off_bounce_stays_of_nonneg_of (hT : OffContactStaysNonneg)
    (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hne : Complex.exp u ≠ Complex.exp u') (ha : 0 ≤ p.A) :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      (∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      ∀ s t e d, A.freshAt B s t → deck m (F.u s) = G.u t → A.signed B p.q s t e d →
        e.sign * d ∈ Ioc 0 (π * chi p.q) →
          ∀ s' t' e', s < s' ∨ t < t' → ¬ A.crossesAt B s' t' e' := by
  filter_upwards [offMeetRuleAe b p u u' v v' hp hk hb h₀ hu hu' hne,
    hT b p u u' v v' hp hk hb h₀ hu hu' hne ha] with h ⟨j, hj⟩ top
  exact ⟨j, fun m => ⟨rule_fresh hj m, top j hj m⟩⟩

end IGBlueprint.PrintedIV
