import IGBlueprint.Lib.N48_2FinFwd
import IGBlueprint.Lib.N48_2FinDet
import IGBlueprint.Lib.N48_2FinKer

/-!
# Node 48.2: the rays at the two marks determine the domain

`Dw`: the domain of the piece in the plane, empty off the event `EE`. `det_rec`: the record of the four rays determines the walls, the sides, the event
and the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp Good recd gfld sideStep measStep kernelStep side_read)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- **The domain of the piece in the plane.** -/
def Dw (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Window :=
  if h ∈ EE K b q L R i m then win (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)) else ⊥

/-- The record of the four rays. -/
abbrev rc (K : ℝ) (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) :=
  rec4 F (q i) (q m) (L i) (R i) (L m) (R m)

namespace Env
variable (E : Env K G F q L R)
include E

/-- The scenes, on one event of full measure. -/
theorem sc_all (b i : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m →
    Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) := by
  filter_upwards [ae_imp_of_ae_restrict (E.sc_ae b i)] with h h1 m hm using (h1 hm.1).2 m hm.2

theorem tw_all (b i : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m →
    ∀ a, q a ∈ Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) →
      swp (dual K) h ∈ act (dual K) (q a) q m ∧
      Tw (dual K) q (q b) (L · h) (R · h) (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) i m
        (lE K b q L R i h) (len (dual K) (q a) q L R m (swp (dual K) h)) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) := by
  filter_upwards [ae_imp_of_ae_restrict (E.tw_ae b i)] with h h1 m hm using (h1 hm.1).2 m hm.2

/-- The walls at a mark determine the sides of the contour. -/
theorem side_eq (a : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D, wal L R a x = wal L R a y →
    ∀ s, (ctr (dual K) x).openSide (q a) s = (ctr (dual K) y).openSide (q a) s := by
  choose f _ hfe using fun s => (side_read E.flow E.ver ((E.base a).left a).2 ((E.base a).right a).2 sideStep measStep kernelStep s).2
  refine ⟨{h | ∀ s, f s (recd (L a) (R a) h) = (ctr (dual K) h).openSide (q a) s}, eventually_all.2 hfe, fun x hx y hy h s => ?_⟩
  have h' : recd (L a) (R a) x = recd (L a) (R a) y := h
  rw [← hx s, ← hy s, h']

/-- **The record of the four rays determines the disk, the event and the domain.** -/
theorem det_rec (b i m : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧
    ∀ x ∈ D, ∀ y ∈ D, rc K F q L R i m x = rc K F q L R i m y →
      (wal L R i x = wal L R i y ∧ wal L R m x = wal L R m y ∧ wal L R m (swp (dual K) x) = wal L R m (swp (dual K) y)) ∧
      ((L m x).groundIndex - (L i x).groundIndex = (L m y).groundIndex - (L i y).groundIndex ∧
        (R m x).groundIndex - (L i x).groundIndex = (R m y).groundIndex - (L i y).groundIndex) ∧
      (∀ s, (ctr (dual K) x).openSide (q i) s = (ctr (dual K) y).openSide (q i) s) ∧
      (∀ s, (ctr (dual K) x).openSide (q m) s = (ctr (dual K) y).openSide (q m) s) ∧
      (x ∈ EE K b q L R i m ↔ y ∈ EE K b q L R i m) ∧ Dw K G b q L R i m x = Dw K G b q L R i m y := by
  have B := E.base b
  obtain ⟨D₁, a1, a2⟩ := E.side_eq i
  obtain ⟨D₂, b1, b2⟩ := E.side_eq m
  refine ⟨{h | h ∈ D₁ ∧ h ∈ D₂ ∧ Good (dual K) F (q i) (L i) (R i) h ∧ Good (dual K) F (q m) (L m) (R m) h ∧ Turn (dual K) (q m) (L m) (R m) h ∧
    Geo (dual K) q (L · h) (R · h) (ctr (dual K) h) ∧ (h ∈ EE K b q L R i m → Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m
      (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)))}, ?_, ?_⟩
  · filter_upwards [a1, b1, E.good i, E.good m, E.turn m, B.geo, E.sc_all b i] with h c1 c2 c3 c4 c5 c6 c7 using ⟨c1, c2, c3, c4, c5, c6, c7 m⟩
  rintro x ⟨x1, x2, x3, x4, x5, x6, x7⟩ y ⟨y1, y2, y3, y4, y5, y6, y7⟩ hxy
  obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
  obtain ⟨e3, e4⟩ := Prod.mk.inj e2
  obtain ⟨e5, e6⟩ := Prod.mk.inj e4
  obtain ⟨e7, e8⟩ := Prod.mk.inj e6
  obtain ⟨r1, r2⟩ := Prod.mk.inj e1
  obtain ⟨s1, s2⟩ := Prod.mk.inj e3
  have w1 : wal L R i x = wal L R i y := (wls_iff x3 y3).2 ⟨r1, r2, e5⟩
  have w2 : wal L R m x = wal L R m y := (wls_iff x4 y4).2 ⟨s1, s2, by omega⟩
  have w3 : wal L R m (swp (dual K) x) = wal L R m (swp (dual K) y) := (turn_iff x5 y5).2 w2
  have o1 := a2 x x1 y y1 w1
  have o2 := b2 x x2 y y2 w2
  have hl := lE_eq (K := K) (b := b) (q := q) w1
  have hE : x ∈ EE K b q L R i m ↔ y ∈ EE K b q L R i m := by
    have p1 : x ∈ act (dual K) (q b) q i ↔ q b ∈ points ((ctr (dual K) x).openSide (q i) .right) := x6.prj_act B.sites i
    have p2 : y ∈ act (dual K) (q b) q i ↔ q b ∈ points ((ctr (dual K) y).openSide (q i) .right) := y6.prj_act B.sites i
    refine and_congr ?_ ?_
    · rw [p1, p2, o1 .right]
    · rw [hl]
  refine ⟨⟨w1, w2, w3⟩, ⟨e7, e8⟩, o1, o2, hE, ?_⟩
  unfold Dw
  by_cases hx : x ∈ EE K b q L R i m
  · have hy := hE.1 hx
    have S := x7 hx
    have S₁ := y7 hy
    rw [ite_eq_left hx, ite_eq_left hy]
    unfold AA
    rw [← hl] at S₁ ⊢
    rw [dm_det S S₁ (congrArg points (o2 .left))]
  · rw [ite_eq_right hx, ite_eq_right (hE.not.1 hx)]

end Env
end IGBlueprint.Lib.N48_2Fin
