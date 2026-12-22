/-
Root file, not part of the library: it derives `wideRoom` from the pieces below; the open ones carry `sorry`.

Open: `pocket_lens` (not refereed).
All other pieces are proved: `N34_3_Orient` `orientation`, `N34_3_RoomData`, `N34_3_PocketMap`, `N34_3_StripChart`;
`N34_3_Room` `wideRoom_of_pocket` has `wideRoom` with `pocket_lens` as its only open hypothesis.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_3_RoomTools`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.ContourCells
import IGBlueprint.S28Graph
import IGBlueprint.S29Banks
import IGBlueprint.S29Cones
import IGBlueprint.S31Winding
import IGBlueprint.S32Walls
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N34_3Defs
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N34_3_Separated
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N34_3_GapPockets
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_7Branches

/-! Node 34.3, card 05 (wideRoom): sub-root. The leaves are sorried; `wideRoom` is
assembled from them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

/-- R2. The right side of the contour is the moved `exp` image of the right wall gap. -/
theorem orientation_right (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h31_6 : type_of% @IGBlueprint.n31_6) (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P,
      (fun w => pt (Complex.exp w + z)) ''
          ((incidentPair k (wallData L R x) .right).1.gapRegion
            (incidentPair k (wallData L R x) .right).2)
        = onSphere ((ordinaryContour k (h x)).openSide z .right) := by
  sorry

/-- The wall lines: `a0 = A 0`, `a1 = A 1`, `b` the next deck copy of `B 0`. -/
theorem room_data (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P,
      let p := Seed.flow k 0 0
      let a0 := sheets p (π/2) (wallData L R x).1 0
      let a1 := sheets p (π/2) (wallData L R x).1 1
      let B := sheets p (-π/2) (wallData L R x).2 0
      let b := deckBy 1 B
      StripData a0 b a1 ∧
      a0.arg = logSecants univ a0.pos ∧ b.arg = logSecants univ b.pos ∧
      a1.arg = logSecants univ a1.pos ∧ B.I = univ ∧ a0.I = univ ∧
      (∃ l : Lens, l.incident a0 a1) ∧
      Disjoint (range b.pos) (range a0.pos) ∧ Disjoint (range b.pos) (range a1.pos) ∧
      Disjoint (range B.pos) (range a0.pos) ∧ ProperLine B ∧ ProperLine a0 ∧
      IsConnected (a0.gapRegion a1) ∧ IsConnected (b.gapRegion a1) ∧
      IsConnected (B.gapRegion a0) ∧ InjOn Complex.exp (closure (B.gapRegion a0)) := by
  sorry

/-- The conformal map of the half plane onto the part of it left of the crosscut
which the lens `j` cuts from the middle line. -/
theorem pocket_map (a0 b a1 : Passage) (hs : StripData a0 b a1)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (j : Lens) (hj : j.incident a0 a1) :
    ∃ (G : SphereMap) (g : ℂ → ℂ),
      ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧ MapsTo G half half ∧
      MapsTo G (closure half) (closure half) ∧ G (pt 0) = pt 0 ∧ G pole = pole ∧
      (∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) ∧
      MapsTo g (closure H \ {(0:ℂ)}) (closure H \ {(0:ℂ)}) ∧ DifferentiableOn ℂ g H ∧
      BijOn (j.liftMap ∘ g) H (b.gapRegion a1) ∧
      g '' {z | z.im = 0 ∧ z.re < 0} = {z | z.im = 0 ∧ z.re < 0} ∧
      j.liftMap '' (g '' {z | z.im = 0 ∧ 0 < z.re}) = range b.pos := by
  sorry

/-- R3. A calibrated lens of the pocket between the middle line and the upper wall. -/
theorem pocket_lens (a0 b a1 : Passage) (hs : StripData a0 b a1)
    (h0 : a0.arg = logSecants univ a0.pos) (h1 : b.arg = logSecants univ b.pos)
    (h2 : a1.arg = logSecants univ a1.pos)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (hex : ∃ l : Lens, l.incident a0 a1) :
    ∃ m : Lens, m.incident b a1 ∧ m.calibrated b a1 := by
  sorry

/-- Every lens at these walls has the window and the strip chart of the pocket. -/
theorem strip_chart (a c : Passage) (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos)) (hcon : IsConnected (a.gapRegion c))
    (hinj : InjOn Complex.exp (closure (a.gapRegion c))) (z : ℂ) (V : Window)
    (hV : (fun w => pt (Complex.exp w + z)) '' a.gapRegion c = onSphere V)
    (l : Lens) (h : l.incident a c) :
    l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole := by
  sorry

/-- Card 05, from the leaves above. -/
theorem wideRoom (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h31_6 : type_of% @IGBlueprint.n31_6) (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, WideRoom k z (wallData L R x) (ordinaryContour k (h x)) := by
  filter_upwards [Future k P z h L R h32_2 h32_3 hk hu hp hl hr,
    room_data k P z h L R h28_3 h29_5 h29_7 h29_8 hk hu hp hl hr,
    orientation_right k P z h L R h28_3 h29_5 h29_7 h29_8 h31_6 h32_2 h32_3 hk hu hp hl hr]
    with x hF hD hO
  obtain ⟨hA, hM, -, hdense⟩ := hF
  obtain ⟨hs, h0, h1, h2, hBI, haI, hex, hd0, hd1, hdB, hB, ha, hc0, hcb, hcB, hinj⟩ := hD
  set p := Seed.flow k 0 0 with hpd
  set a0 := sheets p (π/2) (wallData L R x).1 0 with ha0
  set a1 := sheets p (π/2) (wallData L R x).1 1 with ha1
  set B := sheets p (-π/2) (wallData L R x).2 0 with hBd
  have e1 : (incidentPair k (wallData L R x) .right).1 = B := rfl
  have e2 : (incidentPair k (wallData L R x) .right).2 = a0 := rfl
  rw [e1, e2] at hO
  set V := (ordinaryContour k (h x)).openSide z .right with hVd
  have hchart : ∀ l : Lens, l.incident B a0 →
      l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole :=
    fun l hl => strip_chart B a0 hB ha hdB hcB hinj z V hO l hl
  have hconn : IsConnected (onSphere V) := by
    rw [← hO]
    exact hcB.image _ (OnePoint.continuous_coe.comp
      (Complex.continuous_exp.add continuous_const)).continuousOn
  obtain ⟨m, hm, hmc⟩ := pocket_lens a0 (deckBy 1 B) a1 hs h0 h1 h2 hd0 hd1 hc0 hcb hex
  have hbB : ∀ t, B.pos t = deck (-1) ((deckBy 1 B).pos t) := fun t => by
    show B.pos t = deck (-1) (deck 1 (B.pos t))
    exact (deck_neg_deck 1 _).symm
  have haa : ∀ t, a0.pos t = deck (-1) (a1.pos t) := fun t => by
    have e : a1.pos t = deck 1 (a0.pos t) := by
      have := congrFun hs.2.2.2.1 t
      exact this
    rw [e]
    exact (deck_neg_deck 1 _).symm
  have hbP : ProperLine (deckBy 1 B) := ProperLine.shift (g := 1) hB (fun t => rfl)
  have haP : ProperLine a1 := ProperLine.shift (g := 1) ha (fun t => by
    exact congrFun hs.2.2.2.1 t)
  have haarg : a0.arg = a1.arg := by
    rw [h0, h2, show a1.pos = fun t => deck 1 (a0.pos t) from hs.2.2.2.1, logSecants_deck]
  obtain ⟨l0, hl0, hl0c⟩ := shift_calibrated (deckBy 1 B) a1 B a0 (-1) hbP haP hd1 hbB haa
    rfl rfl (by show a0.I = a1.I; rfl) haarg m hm hmc
  obtain ⟨l1, hl1, hl1c, hl1s⟩ := scaled_calibrated B a0 l0 hl0 hl0c
  refine ⟨hA, hM, hconn, hdense, ⟨l1, ⟨hl1, hl1c⟩, hl1s⟩, fun l hl => ?_⟩
  exact hchart l hl.1

end IGBlueprint.Lib.N34_3
