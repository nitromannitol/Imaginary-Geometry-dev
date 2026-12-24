import IGBlueprint.Lib.N11_4GeoSep

/-!
# Node 11.4: the data of one end from the labels of its families

`Fams`: the labels of the middle family and of the families of the active shields, with their clauses.
`Fams.data`: the used ones among them, a shield label being a choice for each active side.
`geom`, `tight`, `held_all`: the clauses of `Geom` but the routes, `Data.Tight` and `Data.Held`.
From the draft `geom_labels` of the other group, cut into parts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

/-- The active sides at the end `e`. -/
abbrev Active (p : Profile) (e : End) : Type := {s : Side // e.wallValue (p.wall s) ≠ 0}

/-- The middle and the active shields. -/
abbrev Kind (p : Profile) (e : End) : Type := Option (Active p e)

instance : Finite Side := Finite.of_injective (fun s => s.select false true) (by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [Side.select]))

section
variable {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests}

def famOf (p : Profile) (e : End) (T : BandTests) (k : Kind p e) : Set Curve :=
  k.elim T.middle (fun s => T.edge s.1)

def lvl (k : Kind p e) : ℝ := k.elim 8 (fun _ => 12)
def top (k : Kind p e) : ℝ := k.elim 12 (fun _ => 15)

/-- The labels of the families of one end. -/
structure Fams (p : Profile) (e : End) (L ρ : ℝ) (T : BandTests) where
  J : Kind p e → Type
  fin : ∀ k, Finite (J k)
  lab : ∀ k, J k → ArcLabel
  G : ∀ k, J k → BoxData
  P : ∀ k, J k → Set Curve
  N : ℕ
  ok : ∀ k j, LabelOK e L ρ (lvl k) 16 (top k) (famOf p e T k) N (lab k j) (G k j) (P k j)
  got : ∀ k c, halfChord c → c.Simple → subarcIn (famOf p e T k) (40 * L) T.margin c →
    (∀ i, noReturn (gates i * L) (L / 10) c) → ∃ j, (lab k j).uses e false c ∧ (lab k j).uses e true c

namespace Fams
variable (A : Fams p e L ρ T)

/-- The labels which a chord uses. -/
def U (k : Kind p e) : Type := {j : A.J k // ∃ c, halfChord c ∧ c.Simple ∧ (A.lab k j).uses e k.isNone c}

/-- A label for each active side. -/
def W : Type := ∀ a : Active p e, A.U (some a)

instance (k : Kind p e) : Finite (A.U k) := by
  have := A.fin k
  unfold U
  infer_instance

instance : Finite A.W := by unfold W; infer_instance

def em : A.U none ≃ Fin (Nat.card (A.U none)) := Finite.equivFin _
def ew : A.W ≃ Fin (Nat.card A.W) := Finite.equivFin _

open Classical in
/-- The data of the end. -/
def data : Data where
  m := Nat.card (A.U none)
  w := Nat.card A.W
  N := A.N
  H := L / 2
  mid := fun i => A.lab none (A.em.symm i).1
  edge := fun h s => if hs : e.wallValue (p.wall s) ≠ 0 then
    A.lab (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1 else ⟨default, ∅, default, default⟩
  midF := fun i => A.G none (A.em.symm i).1
  edgeF := fun h s => if hs : e.wallValue (p.wall s) ≠ 0 then
    A.G (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1
      else ⟨default, e, default, default, ∅, ⟨Word.bare, id⟩⟩
  midK := fun i => A.P none (A.em.symm i).1
  edgeK := fun h s => if hs : e.wallValue (p.wall s) ≠ 0 then
    A.P (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1 else ∅

theorem edge_eq (h : Fin A.data.w) (s : Side) (hs : e.wallValue (p.wall s) ≠ 0) :
    A.data.edge h s = A.lab (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1 := dite_eq_left hs

theorem edgeF_eq (h : Fin A.data.w) (s : Side) (hs : e.wallValue (p.wall s) ≠ 0) :
    A.data.edgeF h s = A.G (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1 := dite_eq_left hs

theorem edgeK_eq (h : Fin A.data.w) (s : Side) (hs : e.wallValue (p.wall s) ≠ 0) :
    A.data.edgeK h s = A.P (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1 := dite_eq_left hs

theorem okm (i : Fin A.data.m) : LabelOK e L ρ 8 16 12 T.middle A.N (A.data.mid i)
    (A.data.midF i) (A.data.midK i) := A.ok none (A.em.symm i).1

theorem oke (h : Fin A.data.w) (s : Side) (hs : e.wallValue (p.wall s) ≠ 0) :
    LabelOK e L ρ 12 16 15 (T.edge s) A.N (A.data.edge h s) (A.data.edgeF h s) (A.data.edgeK h s) := by
  rw [A.edge_eq h s hs, A.edgeF_eq h s hs, A.edgeK_eq h s hs]
  exact A.ok (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩).1

/-- Routes for each used label. -/
def Single (δ : ℝ) : Prop := ∀ k (u : A.U k), ∀ x ∈ (A.G k u.1).K, ∃ r,
  Route (if k.isNone then (A.lab k u.1).longer else (A.lab k u.1).broad) e (A.lab k u.1).B δ x r

theorem geom {δ : ℝ} (hT : T.valid p e 40 L (fun i => gates i * L)) (hR : A.Single δ) :
    Geom A.data p e L δ where
  midCheck := fun i => (A.okm i).check
  edgeCheck := fun h s hs => (A.oke h s hs).check
  midBasic := fun i => (A.okm i).basic
  edgeBasic := fun h s hs => ⟨(A.oke h s hs).basic.1, (A.oke h s hs).basic.2.1, (A.oke h s hs).basic.2.2.1⟩
  midNear := fun i => (A.okm i).near
  edgeNear := fun h s hs => (A.oke h s hs).near _ (Or.inl rfl)
  midBox := fun i => (A.okm i).box _ le_rfl
  edgeBox := fun h s hs => (A.oke h s hs).box _ le_rfl
  midInner := fun i => (A.okm i).inner
  edgeInner := fun h s hs => (A.oke h s hs).inner
  midThrough := fun i => (A.okm i).through
  narrower := fun i => (A.okm i).narrower
  edgeThrough := fun h s hs => (A.oke h s hs).through.1
  midEnd := fun i => (A.okm i).ends
  edgeEnd := fun h s hs => (A.oke h s hs).ends.1
  midCompact := fun i => by
    refine ⟨(A.okm i).compact, fun x hx => ?_⟩
    have a := (A.okm i).arcs x hx
    obtain ⟨c, hc, hxc⟩ := (A.okm i).under x hx
    exact ⟨a.1, hxc.trans (hT.2.2.2.2.1 c hc), a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩
  edgeCompact := fun h s hs => by
    refine ⟨(A.oke h s hs).compact, fun x hx => ?_⟩
    have a := (A.oke h s hs).arcs x hx
    obtain ⟨c, hc, hxc⟩ := (A.oke h s hs).under x hx
    exact ⟨a.1, wallShape_mono hxc ((hT.2.2.2.2.2.1 s).2 c hc), a.2.1, a.2.2.2.1, a.2.2.2.2⟩
  midRoute := fun i => hR none (A.em.symm i)
  edgeRoute := fun h s hs x hx => by
    rw [A.edgeF_eq h s hs] at hx
    rw [A.edge_eq h s hs]
    exact hR (some ⟨s, hs⟩) (A.ew.symm h ⟨s, hs⟩) x hx

theorem tight : A.data.Tight ρ p e L where
  mid := fun i => (A.okm i).tight.1
  long := fun i => (A.okm i).tight.2
  edge := fun h s hs => (A.oke h s hs).tight.1

theorem held_all : A.data.Held p e L where
  lane := fun i => (A.okm i).lane
  mid := fun i => (A.okm i).held
  long := fun i => by
    have h := (A.okm i).climbs.2
    have h13 := h 7 (by norm_num [gates]) (by norm_num [gates])
    have h14 := h 8 (by norm_num [gates]) (by norm_num [gates])
    rw [show gates 7 = 13 by norm_num [gates]] at h13
    rw [show gates 8 = 14 by norm_num [gates]] at h14
    exact ⟨h13, h14⟩
  edge := fun j s hs => by
    have h := (A.oke j s hs).climbs.1
    have h8 := h 3 (by norm_num [gates]) (by norm_num [gates])
    have h9 := h 4 (by norm_num [gates]) (by norm_num [gates])
    rw [show gates 3 = 8 by norm_num [gates]] at h8
    rw [show gates 4 = 9 by norm_num [gates]] at h9
    exact ⟨(A.oke j s hs).held, h8, h9⟩

/-- Every good configuration uses a middle label. -/
theorem got_mid (hT : T.valid p e 40 L (fun i => gates i * L)) (V : Visible) (hV : Good T V) :
    ∃ i, (A.data.mid i).uses e true V.1 := by
  obtain ⟨-, m1, -, -, -, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have hc := hV.1 V.1 (Or.inl rfl)
  obtain ⟨j, -, hj⟩ := A.got none V.1 hc.1 hc.2 m1 (fun i => hret i _ (Or.inl rfl))
  let u : A.U none := ⟨j, V.1, hc.1, hc.2, hj⟩
  exact ⟨A.em u, (congrArg (fun u : A.U none => (A.lab none u.1).uses e true V.1)
    (A.em.symm_apply_apply u)).mpr hj⟩

/-- Every good configuration uses a shield label. -/
theorem got_edge (hT : T.valid p e 40 L (fun i => gates i * L)) (V : Visible) (hV : Good T V) :
    ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 → (A.data.edge h s).uses e false (shieldArc V s) := by
  obtain ⟨-, -, -, el, er, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have pick : ∀ a : Active p e, ∃ u : A.U (some a), (A.lab (some a) u.1).uses e false (shieldArc V a.1) := by
    rintro ⟨s, hs⟩
    cases s
    · have hc := hV.1 V.2.1.1 (Or.inr (Or.inl rfl))
      obtain ⟨j, hj, -⟩ := A.got (some ⟨.left, hs⟩) V.2.1.1 hc.1 hc.2 el
        (fun i => hret i _ (Or.inr (Or.inl rfl)))
      exact ⟨⟨j, V.2.1.1, hc.1, hc.2, hj⟩, hj⟩
    · have hc := hV.1 V.2.1.2 (Or.inr (Or.inr (Or.inl rfl)))
      obtain ⟨j, hj, -⟩ := A.got (some ⟨.right, hs⟩) V.2.1.2 hc.1 hc.2 er
        (fun i => hret i _ (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨⟨j, V.2.1.2, hc.1, hc.2, hj⟩, hj⟩
  choose f hf using pick
  let w : A.W := f
  refine ⟨A.ew w, fun s hs => ?_⟩
  rw [A.edge_eq (A.ew w) s hs]
  exact (congrArg (fun w : A.W => (A.lab (some ⟨s, hs⟩) (w ⟨s, hs⟩).1).uses e false (shieldArc V s))
    (A.ew.symm_apply_apply w)).mpr (hf ⟨s, hs⟩)

end Fams
end

/-- The labels of all families of one end, from the statement on one family. -/
theorem exists_fams (hF : FamilyStep) (p : Profile) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∀ ρ : ℝ, 0 < ρ → Nonempty (Fams p e L ρ T) := by
  filter_upwards [hF] with L hF e T hT ρ hρ
  have fam : ∀ k : Kind p e, FamOK (famOf p e T k) := by
    rintro (_ | s)
    · exact ⟨hT.2.2.2.1.1, fun c hc => ⟨(hT.2.2.2.1.2 c hc).1, (hT.2.2.2.1.2 c hc).2.trans
        inter_subset_left⟩, Or.inl hT.2.2.2.2.1⟩
    · obtain ⟨hK, hw⟩ := hT.2.2.2.2.2.1 s.1
      refine ⟨hK.1, fun c hc => ⟨(hK.2 c hc).1, (hK.2 c hc).2.trans inter_subset_left⟩,
        Or.inr ⟨s.1, fun c hc => ?_⟩⟩
      have hd : e.displacement (p.wall s.1) ≠ 0 := by
        have := s.2
        cases e <;> simpa [End.wallValue, End.displacement] using this
      have w := hw c hc
      unfold WallShape at w
      rwa [ite_eq_right hd] at w
  have lev : ∀ k : Kind p e, Levels (lvl k) 16 (top k) := by
    rintro (_ | s)
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl⟩]
  choose J fin lab G P N0 ok got using fun k : Kind p e =>
    hF e (famOf p e T k) (fam k) _ _ _ (lev k) ρ hρ T.margin hT.1
  obtain ⟨N, hN⟩ : ∃ N, ∀ k, N0 k ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range N0).bddAbove
    exact ⟨N, fun k => hN ⟨k, rfl⟩⟩
  exact ⟨⟨J, fin, lab, G, P, N, fun k j =>
    { ok k j with box := fun M hM => (ok k j).box M ((hN k).trans hM) }, got⟩⟩

end IGBlueprint.Lib.N11_4Geo
