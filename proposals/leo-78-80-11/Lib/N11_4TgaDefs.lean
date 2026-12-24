import IGBlueprint.Lib.N11_4TrimGateStmt
import IGBlueprint.Lib.N11_4TgaSeat

/-! # Node 11.4, `TrimGateStmt`: the cut into parts

Everything at the first end `J`, in base coordinates (`dilation (exp (sign * D₀))` leads back).
* `backN J κ`: the true hull, what the tip must not see: the levels beyond `6L`, the line up to the level `-9/2 L`, and for the box and for each flank with a label the middle of
  its side `v` and all ways through its broad tube (`wayBack`).
* `arcA J κ k`, `arcB J κ k t`: the crossing, and the flank `t` up to its first `-20L`, each after its last visit of `backN`; functions of the key `k` of the end.
  `cutB J κ k t`: the flank `t` after its cut, which the trimmed record keeps.
* `HullStep` (labels): finitely many pairs `N i`, `C i` and a Borel index of the key which serve all keys (`Fits`); compactness of `K`, `midK`, `edgeK`.
* `ArcStep`: measurability, and the trimmed flanks give the same arcs.
* `SiteStep`, `OrderStep`, `ExitStep`: the clauses of `Seat` at one chord; without `order` and `far`; `order`; `far`.
* `FaceStep`, `ShutStep` (`N11_4TgaSeat`): no labels. `ReadStep`: the clauses of `TrimGateAt` from two gates.
The curve of `LabelRoom` is not used, only its first clause `FarArc`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Lies Setup Ini)

variable (J : Junction) (κ : Shape)

/-! ## The hull and the arcs -/

/-- What a piece may see before its last crossing, in the closed half plane. The curves need not end at the end point (the path of a `MidChord` need not begin there). -/
def wayBack (Q : Piece) : Set Sph := dilation (Real.exp (J.e.sign * Q.off)) '' (vMid Q.X.B ∪
  closure half ∩ ⋃ r ∈ {r : Curve | r.start ∈ Q.X.B.v ∧ Q.X.broad.follows r ∧ Q.X.B.exterior r.rev}, r.trace)

/-- **The hull**, in base coordinates. -/
def backN : Set Sph := closure (closure half ∩ J.e.near (6 * J.L) ∪ (closure half \ half) ∩ J.e.near (-(9 / 2 * J.L)) ∪ wayBack J (J.box κ) ∪
  ⋃ t, ⋃ Q ∈ J.flank κ t, wayBack J Q)

/-- The levels which no gate reaches. -/
def farC : Set Sph := closure half \ J.e.near (-(14 * J.L))

/-- What follows the last visit of `S`. -/
def tailOf (S : Set Sph) (c : Curve) : Curve := (c.rev.through S).rev

/-- The key's crossing in base coordinates. -/
def crossA (k : Key) : Curve := movedTo J.e (J.box κ).off k.2
/-- The key's flank `t` in base coordinates. -/
def flankB (k : Key) (t : Side) : Curve := movedTo J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (k.1 t)

/-- The flank after its cut: all that the trimmed record keeps of it near this end. -/
def cutB (k : Key) (t : Side) : Curve := tailOf (cutOf J κ t 0) (flankB J k t)

/-- What the pair of sets may depend on. -/
def slim (k : Key) : Curve × (Side → Curve) := (k.2, cutB J κ k)

def arcA (k : Key) : Curve := tailOf (backN J κ) (crossA J κ k)
def arcB (k : Key) (t : Side) : Curve := tailOf (backN J κ) (cutB J κ k t)

/-- The keys which occur: the crossing is one of the box, the flanks are flanks. -/
def Fits (k : Key) : Prop := k.2 ∈ (J.box κ).F.K ∧ ∀ t, ∃ (c : Curve) (D : ℝ), halfChord c ∧ c.Simple ∧
  J.flankOK (J.flank κ t) t D (D + (J.box κ).off) c ∧ k.1 t = J.nearArc (J.deep D) c

/-! ## The sets -/

/-- A continuation of the crossing `a` in the frame of the box, as the arcs of a stroke are (`MidChord.Arc`). -/
structure Goes (a m : Curve) : Prop where
  simple : m.Simple
  start : m.start = a.finish
  inside : m.openTrace ⊆ half
  central : startIn (J.box κ).K J.e (20 * J.L) (15 * J.L) (a.join m)
  center : Disjoint m.trace (interior ((J.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))

/-- **What the sets `N`, `C` have for the key `k`**, base coordinates. -/
structure Hull (k : Key) (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve) : Prop where
  back : backN J κ ⊆ N
  /-- each way comes to the line or to the levels beyond `6L`; the middle of `v` is met by a way (`Models.routed`) -/
  conn : IsPreconnected (backN J κ)
  far : farC J ⊆ C
  iniA : Ini KA (arcA J κ k)
  iniB : ∀ t, Ini (KB t) (arcB J κ k t)
  isA : Arc N C (arcA J κ k)
  isB : ∀ t, Arc N C (arcB J κ k t)
  /-- the arcs leave the hull at once -/
  leaveA : ∀ r ∈ Ioc (0 : ℝ) 1, (arcA J κ k).run r ∉ backN J κ
  leaveB : ∀ t, ∀ r ∈ Ioc (0 : ℝ) 1, (arcB J κ k t).run r ∉ backN J κ
  /-- before that they lie in `N` -/
  earlyA : (crossA J κ k).trace ⊆ N ∪ (arcA J κ k).trace
  earlyB : ∀ t, (flankB J k t).trace ⊆ N ∪ (arcB J κ k t).trace
  /-- the crossing meets no flank; the arc of one flank does not meet the other flank before the level `-14L` -/
  apart : ∀ t, Disjoint (crossA J κ k).trace (flankB J k t).trace
  sides : ∀ t, Disjoint ((arcB J κ k t).trace \ (N ∪ C)) (flankB J k t.opp).trace
  /-- all continuations of the crossing lie in `C` -/
  goes : ∀ m, Goes J κ k.2 m → (movedTo J.e (J.box κ).off m).trace ⊆ C
  /-- a way out from the tip: off the hull, the crossing and the flanks, beyond the level `-20L` of the shields -/
  exit : ∃ q : Curve, q.start = (crossA J κ k).finish ∧ q.trace ⊆ half ∩ C ∧ q.finish ∉ J.e.near (((max J.a J.b : ℕ) : ℝ) * J.L - 20 * J.L) ∧
    (∀ r ∈ Ioc (0 : ℝ) 1, q.run r ∉ (crossA J κ k).trace) ∧ Disjoint q.trace (backN J κ) ∧ ∀ t, Disjoint q.trace (flankB J k t).trace
  /-- A flank may come back after its first visit of `-20L`, but not within `-6L` (`Staged`); the key does not see this. All that may follow the cut arc
  in the closed half plane lies in `C` (`Central` does not keep all members of `edgeK` there). -/
  turns : ∀ t, ∀ Q ∈ J.flank κ t, ∀ y ∈ Q.K, y.trace ⊆ closure half → ∀ a ∈ unitInterval, movedTo J.e Q.off (y.part 0 a) = cutB J κ k t → (movedTo J.e Q.off (y.part a 1)).trace ⊆ C

/-- **L1. The sets.** Labels only. The arcs of a key near a given one, the ways and the levels beyond `-14L` are compact and apart; so small neighbourhoods serve all keys
close to that one, and finitely many serve all. `ix` is the first of finitely many balls which holds `slim J κ k`. If no key fits, any pair will do. -/
def HullStep : Prop := ∀ J : Junction, J.OK → J.LabelRoom κ → ∃ (n : ℕ) (N C : Fin n → Set Sph) (KA : Set Curve) (KB : Side → Set Curve) (ix : Curve × (Side → Curve) → Fin n),
  Measurable ix ∧ (∀ i t, Setup (N i) (C i) KA (KB t)) ∧ ∀ k, Fits J κ k → Hull J κ k (N (ix (slim J κ k))) (C (ix (slim J κ k))) KA KB

/-! ## The arcs are functions of the trimmed record -/

/-- From base coordinates to the strip. -/
def scl (x : MidChord) : ℝ := Real.exp (J.e.sign * x.D₀)

/-- The key of the first end, read from the trimmed record. -/
def trimKey (z : (ℝ × ℝ) × Key) : Key := (fun t => J.nearArc (J.deep z.1.1) (z.2.1 t), z.2.2)

/-- **L2. The arcs are Borel functions of the trimmed record**, and the trimmed flanks have the arcs of the flanks. -/
def ArcStep : Prop := ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
  Measurable (trimKey J₀) ∧ Measurable (slim J₀ κ) ∧ Measurable (arcA J₀ κ) ∧ (∀ t, Measurable fun k => arcB J₀ κ k t) ∧
  ∀ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    slim J₀ κ (trimKey J₀ (trim J₀ J₁ κ x)) = slim J₀ κ (x.key J₀ J₁ κ).2.1 ∧
    ∀ t, dilation (scl J₀ x) '' (arcB J₀ κ (x.key J₀ J₁ κ).2.1 t).trace ⊆ ((trim J₀ J₁ κ x).2.1 t).trace

/-! ## One chord -/

/-- The flank on the side `s` of the chord. -/
def flk (x : MidChord) (s : Side) : Set Sph := (x.c (departSide J.e s)).trace

/-- A statement about one chord with its two sets. -/
def OneX (P : Junction → Junction → MidChord → Key → Set Sph → Set Sph → Prop) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom κ →
  ∀ (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Fits J₀ κ (x.key J₀ J₁ κ).2.1 →
    ∀ (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), Pair N C → Hull J₀ κ (x.key J₀ J₁ κ).2.1 N C KA KB →
      P J₀ J₁ x (x.key J₀ J₁ κ).2.1 N C

/-- **L0. The key of a chord fits.** -/
def FitsStep : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => ∀ (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
  Fits J₀ κ (x.key J₀ J₁ κ).2.1

/-- **L3. The clauses of `Seat` but the last two**, and what the reading needs. -/
def SiteStep : Prop := OneX κ fun J₀ _ x k N C => ∀ s,
  (∀ p ∈ (arcA J₀ κ k).trace, p ∉ N ∪ C → dilation (scl J₀ x) p ∉ flk J₀ x s ∪ flk J₀ x s.opp) ∧
  (∀ p ∈ (arcB J₀ κ k (departSide J₀.e s)).trace, p ∉ N ∪ C → dilation (scl J₀ x) p ∉ flk J₀ x s.opp ∪ x.P.trace) ∧
  dilation (scl J₀ x) '' (arcA J₀ κ k).trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∩ x.P.trace ∧
  half ∩ (flk J₀ x s ∪ x.P.trace) ⊆ dilation (scl J₀ x) '' (N ∪ C ∪ (arcA J₀ κ k).trace ∪ (arcB J₀ κ k (departSide J₀.e s)).trace) ∧
  (∀ v ∈ insert (0 : ℝ) x.d.w.marks, x.d.f (realPt v) ∉ dilation (scl J₀ x) '' (((arcA J₀ κ k).trace ∪ (arcB J₀ κ k (departSide J₀.e s)).trace) \ (N ∪ C)))

/-- **L4. The order on the line of the chord**, on the side `s`: the crossing backwards from the tip, `N`, the flank, `C`. -/
def OrderStep : Prop := OneX κ fun J₀ _ x k N C => ∀ s, ∃ ρ σ : ℝ → ℝ, ContinuousOn ρ unitInterval ∧ StrictAntiOn ρ unitInterval ∧ ρ 1 = 0 ∧
  (∀ r ∈ unitInterval, x.d.f (realPt (s.sign * ρ r)) = dilation (scl J₀ x) ((arcA J₀ κ k).run r)) ∧
  ContinuousOn σ unitInterval ∧ StrictMonoOn σ unitInterval ∧ ρ 0 ≤ σ 0 ∧
  (∀ r ∈ unitInterval, x.d.f (realPt (s.sign * σ r)) = dilation (scl J₀ x) ((arcB J₀ κ k (departSide J₀.e s)).run r)) ∧
  (∀ y ∈ Icc (ρ 0) (σ 0), x.d.f (realPt (s.sign * y)) ∈ dilation (scl J₀ x) '' N) ∧
  ∀ y, σ 1 ≤ y → x.d.f (realPt (s.sign * y)) ∈ dilation (scl J₀ x) '' C

/-- **L5. The tip and the goal are joined over `C`**: along the way out up to the level `-20L` or a flank, then along the line. -/
def ExitStep : Prop := OneX κ fun J₀ _ x _ _ C => ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧
  (∀ p ∈ D, x.d.f p ∈ dilation (scl J₀ x) '' C) ∧ pt 0 ∈ D ∧ pole ∈ D

/-- **L6. The clauses of `TrimGateAt` from two gates**: levels, the arcs, what the hull is made of. -/
def ReadStep : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom κ → ∀ (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
  ∀ (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), Pair N C → Hull J₀ κ (x.key J₀ J₁ κ).2.1 N C KA KB →
    ∀ (C' : Side → Set Sph) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph), (∀ s, C ⊆ C' s) →
      dilation (scl J₀ x) '' (arcA J₀ κ (x.key J₀ J₁ κ).2.1).trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∩ x.P.trace →
      (∀ t, dilation (scl J₀ x) '' (arcB J₀ κ (x.key J₀ J₁ κ).2.1 t).trace ⊆ ((trim J₀ J₁ κ x).2.1 t).trace) →
      (∀ i, EqOn (W (trim J₀ J₁ κ x) i) (phys (x.key J₀ J₁ κ) i) withRails) →
      Shut x.d (scl J₀ x) (backN J₀ κ) C' (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (fun s => arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)) (phys (x.key J₀ J₁ κ)) →
        TrimGateAt J₀ J₁ κ phys W x

end IGBlueprint.Lib.N11_4Tga
