import IGBlueprint.Lib.N11_4JnsDefs

/-! # Node 11.4: the middle comparison between the walls is a case of the one between the shields

At an end where both walls read `0` the flanks of the shape `.redraw` have no labels, and the box is the middle one: this is the shape `.free`. The walls
of a junction enter its clauses only through the sides where the wall does not read `0`, so a junction stays admissible when its profile is replaced by
the one with zero walls, and when only its own triple is declared (`blank`). The one clause which gives something for the middle and asks for crossings of
the active shields is `Routed`; there the shield labels must be used (`EdgesUsed`). Hence `middleFree : MiddleAt .redraw → MiddleAtU .free`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Jns
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-- The profile with zero walls. -/
def zeroWalls : Profile := twoWalls (Wall.constant 0) (Wall.constant 0)

theorem zero_value (e : End) (s : Side) : e.wallValue (zeroWalls.wall s) = 0 := by
  cases e <;> cases s <;> simp [zeroWalls, twoWalls, End.wallValue, Wall.constant, Wall.top, Side.select] <;> rfl

theorem no_side {e : End} {s : Side} {P : Prop} (h : e.wallValue (zeroWalls.wall s) ≠ 0) : P := absurd (zero_value e s) h

/-- The labels, with one triple declared, and the triple with the two middles exchanged. -/
def oneTriple (J : Junction) : Labels :=
  { J.A with fits := fun i h j a b => (i = J.i ∧ h = J.h ∧ j = J.j ∧ a = J.a ∧ b = J.b) ∨ (i = J.j ∧ h = J.h ∧ j = J.i ∧ a = J.b ∧ b = J.a) }

/-- The junction with zero walls, and with its own triple alone. -/
def blank (J : Junction) : Junction := { J with A := oneTriple J, p := zeroWalls }

theorem fits_of {J : Junction} (h : J.OK) {i : Fin J.A.m} {i' : Fin J.A.w} {j : Fin J.A.m} {a b : ℕ} (hf : (oneTriple J).fits i i' j a b) :
    i' = J.h ∧ J.A.fits i J.h j a b := by
  rcases hf with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, h.fits⟩
  · exact ⟨rfl, (h.valid.2.2 _ _ _ _ _).1 h.fits⟩

theorem blank_ok {J : Junction} (h : J.OK) (hu : EdgesUsed J) : (blank J).OK where
  pos := h.pos
  valid := ⟨h.valid.1, fun _ _ hs => no_side hs, fun _ _ _ _ _ =>
    ⟨fun q => q.elim (fun ⟨a, b, c, d, e⟩ => Or.inr ⟨c, b, a, e, d⟩) fun ⟨a, b, c, d, e⟩ => Or.inl ⟨c, b, a, e, d⟩,
      fun q => q.elim (fun ⟨a, b, c, d, e⟩ => Or.inr ⟨c, b, a, e, d⟩) fun ⟨a, b, c, d, e⟩ => Or.inl ⟨c, b, a, e, d⟩⟩⟩
  models :=
    { pos := h.models.pos
      midBox := h.models.midBox
      edgeBox := fun _ _ hs => no_side hs
      midInner := h.models.midInner
      edgeInner := fun _ _ hs => no_side hs
      apart := fun _ _ _ _ _ _ _ hs => no_side hs
      midThrough := h.models.midThrough
      narrower := h.models.narrower
      edgeThrough := fun _ _ hs => no_side hs
      clear := fun _ _ _ _ _ _ _ hs => no_side hs
      routed := fun i i' j a b hf x hx _ _ => by
        obtain ⟨rfl, hf'⟩ := fits_of h hf
        have hy : ∀ s, ∃ y, J.e.wallValue (J.p.wall s) ≠ 0 → y ∈ (J.edge J.h s).K := fun s => by
          by_cases hs : J.e.wallValue (J.p.wall s) ≠ 0
          · obtain ⟨c, c1, c2, c3⟩ := hu s hs
            exact ⟨_, fun _ => (h.models.edgeBox J.h s hs).crossing c c1 c2 c3⟩
          · exact ⟨default, fun q => absurd q hs⟩
        choose y hy using hy
        obtain ⟨r, q, hr, -⟩ := h.models.routed i J.h j a b hf' x hx y hy
        exact ⟨r, q, hr, fun _ hs => no_side hs, fun _ hs => no_side hs, fun _ _ _ hs => no_side hs⟩ }
  central :=
    { pos := h.central.pos
      midArc := h.central.midArc
      edgeArc := fun _ _ hs => no_side hs
      midCompact := h.central.midCompact
      edgeCompact := fun _ _ hs => no_side hs
      mixed := fun _ _ _ _ _ _ _ hs => no_side hs
      shields := fun _ _ _ _ _ _ _ _ _ hs => no_side hs }
  small := h.small
  fits := Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem blank_ends {J₀ J₁ : Junction} (h : MidChord.Ends J₀ J₁) (h₀ : EdgesUsed J₀) (h₁ : EdgesUsed J₁) :
    MidChord.Ends (blank J₀) (blank J₁) :=
  ⟨blank_ok h.ok₀ h₀, blank_ok h.ok₁ h₁, rfl, h.scale, h.other⟩

theorem blank_flank (J : Junction) (t : Side) : (blank J).flank .redraw t = none := by
  show (if J.e.wallValue (zeroWalls.wall t) ≠ 0 then _ else none) = none
  exact ite_eq_right fun h => h (zero_value _ _)

theorem blank_chord {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}
    (h : x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) : x.OK (blank J₀) (blank J₁) .redraw r₀ r₁ ρ N₀ B₀ where
  apart := h.apart
  good := h.good
  bounded := h.bounded
  path_simple := h.path_simple
  path_half := h.path_half
  tip := h.tip
  goal := h.goal
  front := h.front
  flanks₀ := fun t => by rw [blank_flank]; exact h.flanks₀ t
  flanks₁ := fun t => by rw [blank_flank]; exact h.flanks₁ t
  region := h.region
  banks := h.banks
  meets₀ := h.meets₀
  meets₁ := h.meets₁
  readings₀ := h.readings₀
  readings₁ := h.readings₁
  off_path := h.off_path
  off_flanks := h.off_flanks
  clean₀ := h.clean₀
  clean₁ := h.clean₁

theorem blank_arc {J₀ J₁ : Junction} {x : MidChord} {m : Curve} : x.Arc (blank J₀) (blank J₁) .redraw m ↔ x.Arc J₀ J₁ .free m :=
  ⟨fun h => ⟨h.simple, h.start, h.inside, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀, h.center₁⟩,
    fun h => ⟨h.simple, h.start, h.inside, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀, h.center₁⟩⟩

/-- **The middle comparison between the walls from the one between the shields**, where the shield labels are used. -/
theorem middleFree (h : MiddleAt .redraw) : MiddleAtU .free := by
  intro J₀ J₁ E u₀ u₁ _ _ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, hB, hδ, C, alt, place, h1, h2, h3, h4⟩ :=
    h (blank J₀) (blank J₁) (blank_ends E u₀ u₁) trivial trivial r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  simp only [blank_arc] at h2 h3
  refine ⟨N, B, δ, hB, hδ, C, alt, place, h1, fun k hk => ?_, fun x hx hs => h3 x (blank_chord hx) hs,
    fun x y hx hy hsx hsy e => h4 x y (blank_chord hx) (blank_chord hy) hsx hsy e⟩
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h2 k hk
  exact ⟨R, rd, phys, Kp, f1, f2, f3, f4, fun x hx hs => f5 x (blank_chord hx) hs⟩

end IGBlueprint.Lib.N11_4Jns
