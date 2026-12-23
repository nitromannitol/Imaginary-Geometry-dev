import IGBlueprint.Lib.N11_4RdrDefs

/-! # Node 11.4: the parts 3, 4, 5 of the arrival for ANY path back (text change)

`sd` and `dA` read the domain after `u` and `m` through `gateBack k d Z`. This is an unspecified choice (`Classical.epsilon`) of a way back, one for
EACH chord `d`; it is right only off a null set, and nothing is known on how this null set depends on `d`. So no analytic set of points
(record, `u`, `m`), one for all walks, can be shown to avoid the bad points: `GoodStep` of `N11_4RdrDefs` cannot be proved. `ArrPartS` is not hurt: it speaks of almost every
point for each walk.

Correction: the domain `d` after `u` and the path back `y` of `m` are variables, with the same relations as before. For `d = sd ..`, `y = gateBack ..` the new
words are the old ones by definition (`placedBy_iff`, `ok_of_A`, `carry_of_A`, `goodA_of`). `N11_4RgdRoot` has the assembly. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.StrongMarkov

/-- The slit data after the half-plane path `y`: `gateData k g Z z` is `slit g (gateBack k g Z z)`. -/
def slit (g : ChordData) (y : Curve) : ChordData := ⟨segWord g.w y, g.f ∘ segChart y⟩

/-- `Gate` for the path back `y`. -/
structure GateBy (g : ChordData) (Z : Set Sph) (z y : Curve) : Prop where
  good : (slit g y).good
  bounded : ∀ (N : ℕ) (B : ℝ), g.bounded N B → (slit g y).bounded N B
  stage : IGBlueprint.Lib.N11_4Gate.StageOf g.w y
  img : N14_4.mapOnTrace (closure half) g.f y = z
  sub : y.trace ⊆ closure half
  launch : (slit g y).launch = z.finish
  goal : (slit g y).goal = g.goal
  finish : z.finish ∈ Z
  first : z.trace ∩ Z ⊆ {z.finish}

section
variable (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) (d : ChordData) (y : Curve)

/-- The middle chord with the domain `d` after the path `u`. -/
def mcd : MidChord := ⟨D₀, D₁, d, flanks w, zoomEnd J₀.e (-(h₀ J₀ D₀)) u⟩

/-- The domain after the domain `d` and the path back `y`, in the coordinates of the chords. -/
def aft : ChordData := zoomData J₁.e (-(h₁ J₁ D₁)) (slit (zoomData J₁.e (h₁ J₁ D₁) d) y)

/-- The arrival chord with the domains `d` after `u` and `aft J₁ D₁ d y` after `m`. -/
def acd : ArrChord := ⟨D₁, aft J₁ D₁ d y, flanks w, (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m⟩

/-- The law of the arrival in the domain `aft J₁ D₁ d y`, in the coordinates of the top box, through its outer tube. -/
def awl (k : ℝ) : Measure Curve := (box₁ J₁).outer.complete (zoomData J₁.e (h₁ J₁ D₁) (aft J₁ D₁ d y)) k

end

/-- `Placed` for the domain `d` after `u` and the path back `y` of `m`. -/
structure PlacedBy {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve)
    (d : ChordData) (y : Curve) : Prop where
  test : w ∈ C.wTest p L D
  dep : Rdm.Departed J₀ (redrawData k p (shields w)) D₀ u d
  arc : (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m
  gate : GateBy (zoomData J₁.e (h₁ J₁ D₁) d) (box₁ J₁).box.v (zoomEnd J₁.e (h₁ J₁ D₁) m) y
  thin : ∀ a b : ℝ, a < b → ∃ v ∈ Ioo a b, (aft J₁ D₁ d y).f (realPt v) ∉ (acd J₀ J₁ D₀ D₁ w u m d y).P.trace ∨
    (aft J₁ D₁ d y).f (realPt v) ∉ ⋃ t, (flanks w t).trace

/-- `Fine` for the domain `d` after `u` and the path back `y` of `m`. -/
structure FineBy (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) (d : ChordData) (y : Curve) : Prop where
  ok : (acd J₀ J₁ D₀ D₁ w u m d y).OK J₁ .redraw (wt k p) 1 (wB k p)
  whole : Whole (acd J₀ J₁ D₀ D₁ w u m d y) (wt k p)
  slit : J₁.nearSlit (h₁ J₁ D₁) (acd J₀ J₁ D₀ D₁ w u m d y).P = J₁.nearSlit (h₁ J₁ D₁) m

/-- **Part 3**, for any path back. -/
def OkStepA (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ (w : Walks) (u m : Curve) (d : ChordData) (y : Curve),
      PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y → FineBy k p J₀ J₁ D₀ D₁ w u m d y

/-- **Part 4**, for any path back: the points of the analytic set `G` have SOME domain after `u` and path back of `m`, and there `κ` is the law of the arrival
in that domain. For each walk almost every point is in `G`, and there `κ` is `arrLaw`. -/
def GoodStepA (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (κ : Kernel ((Rec × Curve) × Curve) Curve) (G : Set ((Rec × Curve) × Curve)), IsFiniteKernel κ ∧ Ana G ∧
        (∀ w ∈ N11_4Rdl.liveS C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
          ((recEnds C p L D w, u), m) ∈ G ∧ κ ((recEnds C p L D w, u), m) = arrLaw k p J₀ J₁ D₀ D₁ w u m) ∧
        ∀ w u m, ((recEnds C p L D w, u), m) ∈ G → w ∈ C.wTest p L D →
          ∃ d y, PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y ∧ κ ((recEnds C p L D w, u), m) = awl J₁ D₁ d y k

/-- **Part 5**, for any path back. -/
def CarryStepA (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm Rc : ℝ, 0 < Rc ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ R : ℝ, 0 ≤ R →
      p.clearEnds (D - 2*(R + Rc)) → ∀ (w w' : Walks) (u m m' : Curve) (d d' : ChordData) (y y' : Curve),
      PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y → PlacedBy C p k L D J₀ J₁ D₀ D₁ w' u m' d' y' →
      (recEnds C p L D w).2 = (recEnds C p L D w').2 →
      C.matchEnds p L D (R + Rc) ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
        ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
      (∀ t, OrderedMatch (J₁.e.near (h₁ J₁ D₁ - R)) (flanks w t) (flanks w' t)) ∧
      OrderedMatch (J₁.e.near (h₁ J₁ D₁ - R)) (acd J₀ J₁ D₀ D₁ w u m d y).P (acd J₀ J₁ D₀ D₁ w' u m' d' y').P ∧
      keyOf J₁ D₁ w m = keyOf J₁ D₁ w' m'

/-! ### The old words are the new ones at the chosen paths back -/

section
variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {D₀ D₁ : ℝ} {w : Walks} {u m : Curve}

/-- The chosen path back of `m`. -/
def bk₁ (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) : Curve :=
  N11_4Gate.gateBack k (zoomData J₁.e (h₁ J₁ D₁) (sd k J₀ (redrawData k p (shields w)) D₀ u)) (box₁ J₁).box.v (zoomEnd J₁.e (h₁ J₁ D₁) m)

theorem chd_eq : chd k p J₀ J₁ D₀ D₁ w u m =
    acd J₀ J₁ D₀ D₁ w u m (sd k J₀ (redrawData k p (shields w)) D₀ u) (bk₁ k p J₀ J₁ D₀ D₁ w u m) := rfl

theorem arrLaw_eq : arrLaw k p J₀ J₁ D₀ D₁ w u m =
    awl J₁ D₁ (sd k J₀ (redrawData k p (shields w)) D₀ u) (bk₁ k p J₀ J₁ D₀ D₁ w u m) k := rfl

theorem placedBy_iff {A : Scheme} {C : Copy A} {L D : ℝ} : Placed C p k L D J₀ J₁ D₀ D₁ w u m ↔
    PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m (sd k J₀ (redrawData k p (shields w)) D₀ u) (bk₁ k p J₀ J₁ D₀ D₁ w u m) := by
  constructor
  · rintro ⟨h1, h2, h3, ⟨a, b, c, d, e, f, g, h, i⟩, h5⟩
    exact ⟨h1, h2, h3, ⟨a, b, c, d, e, f, g, h, i⟩, h5⟩
  · rintro ⟨h1, h2, h3, ⟨a, b, c, d, e, f, g, h, i⟩, h5⟩
    exact ⟨h1, h2, h3, ⟨a, b, c, d, e, f, g, h, i⟩, h5⟩

theorem ok_of_A (h : OkStepA k p) : OkStep k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨Dm, h⟩ := h A hA J₀ J₁ hB
  refine ⟨Dm, fun C D D₀ D₁ hD ht w u m hp => ?_⟩
  obtain ⟨a, b, c⟩ := h C D D₀ D₁ hD ht w u m _ _ (placedBy_iff.1 hp)
  exact ⟨a, b, c⟩

theorem carry_of_A (h : CarryStepA k p) : CarryStep k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨Dm, Rc, hR, h⟩ := h A hA J₀ J₁ hB
  exact ⟨Dm, Rc, hR, fun C D D₀ D₁ hD ht R hR hc w w' u m m' hp hp' =>
    h C D D₀ D₁ hD ht R hR hc w w' u m m' _ _ _ _ (placedBy_iff.1 hp) (placedBy_iff.1 hp')⟩

/-- The old part 4 is stronger. -/
theorem goodA_of (h : GoodStep k p) : GoodStepA k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨Dm, h⟩ := h A hA J₀ J₁ hB
  refine ⟨Dm, fun C D D₀ D₁ hD ht => ?_⟩
  obtain ⟨κ, G, h1, h2, h3, h4⟩ := h C D D₀ D₁ hD ht
  exact ⟨κ, G, h1, h2, fun w hw => (h3 w hw).mono fun u hu => hu.mono fun m hm => ⟨hm, (h4 w u m hm hw.1).2⟩,
    fun w u m hm hw => ⟨_, _, placedBy_iff.1 (h4 w u m hm hw).1, (h4 w u m hm hw).2⟩⟩

end

end IGBlueprint.Lib.N11_4Rgd
