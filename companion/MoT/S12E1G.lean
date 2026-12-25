import MoT.S12E1F
import MoT.S12E1D
import MoT.S12E1E

/-!
# 12-E1, part G: the changes of time carry contacts to contacts, and pieces to pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open scoped ENNReal

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side} {J : Set ℕ} {P Q : ℕ → Piece}

/-- Lists of the pieces on the side `s` with the same fields and the same order (`match_lists`). -/
structure Lists (γ : ℝ) (x y : Weld) (s : Side) (J : Set ℕ) (P Q : ℕ → Piece) : Prop where
  left : ∀ m ∈ J, PieceOf x s (P m)
  right : ∀ m ∈ J, PieceOf y s (Q m)
  field : ∀ m ∈ J, chg γ hWin (localCoord (P m).F) x.h = chg γ hWin (localCoord (Q m).F) y.h
  allL : ∀ p', PieceOf x s p' → ∃ m ∈ J, (P m).U = p'.U
  allR : ∀ q', PieceOf y s q' → ∃ m ∈ J, (Q m).U = q'.U
  injL : InjOn (fun m => (P m).U) J
  injR : InjOn (fun m => (Q m).U) J
  ord : ∀ m ∈ J, ∀ m' ∈ J, (P m).a s.opp < (P m').a s.opp ↔ (Q m).a s.opp < (Q m').a s.opp

theorem Lists.symm (h : Lists γ x y s J P Q) : Lists γ y x s J Q P :=
  ⟨h.right, h.left, fun m hm => (h.field m hm).symm, h.allR, h.allL, h.injR, h.injL,
    fun m hm m' hm' => (h.ord m hm m' hm').symm⟩

theorem exists_lists (hx : Weldable γ R x) (hy : Weldable γ R' y) (h : x.sides γ = y.sides γ) (s : Side) :
    ∃ J P Q, Lists γ x y s J P Q := by
  obtain ⟨J, P, Q, h1, h2, h3, h4, h5, h6⟩ := match_lists hx hy h s
  exact ⟨J, P, Q, fun m hm => (h1 m hm).1, fun m hm => (h1 m hm).2.1, fun m hm => (h1 m hm).2.2, h2, h3, h4, h5, h6⟩

/-- Contacts with the same pieces before them are at the same lengths, on both walls. -/
theorem sum_eq (hx : Weldable γ R x) (hy : Weldable γ R' y) (h : Lists γ x y s J P Q) {w w' : Side → ℝ}
    (hw : Contact x s w) (hw' : Contact y s w')
    (he : ∀ m ∈ J, (P m).a s.opp < w s.opp ↔ (Q m).a s.opp < w' s.opp) (t : Side) :
    len (N x (arcOf s t)) (G x (arcOf s t)) (w t) = len (N y (arcOf s t)) (G y (arcOf s t)) (w' t) := by
  rw [contact_sum hx h.left h.allL h.injL hw t, contact_sum hy h.right h.allR h.injR hw' t]
  rw [← (Equiv.subtypeEquivRight fun i : J => he i i.2).tsum_eq
    (fun i : {i : J // (Q i).a s.opp < w' s.opp} =>
      N y (arcOf s t) ((G y (arcOf s t)).run '' Ioo ((Q i).a t) ((Q i).b t)))]
  refine tsum_congr fun i => ?_
  rw [← bank_total hx (h.left _ i.1.2) t, h.field _ i.1.2, bank_total hy (h.right _ i.1.2) t]
  rfl

theorem total_eq (hx : Weldable γ R x) (hy : Weldable γ R' y) (h : ∀ s, ∃ J P Q, Lists γ x y s J P Q)
    (i : Option Side) : len (N x i) (G x i) 1 = len (N y i) (G y i) 1 := by
  have key : ∀ s t, len (N x (arcOf s t)) (G x (arcOf s t)) 1 = len (N y (arcOf s t)) (G y (arcOf s t)) 1 := by
    intro s t
    obtain ⟨J, P, Q, hl⟩ := h s
    refine sum_eq hx hy hl (contact_one hx s) (contact_one hy s) (fun m hm => ?_) t
    exact iff_of_true ((mem_times (hl.left m hm)).2.1.trans_le (mem_times (hl.left m hm)).2.2)
      ((mem_times (hl.right m hm)).2.1.trans_le (mem_times (hl.right m hm)).2.2)
  cases i with
  | none => have := key .left .right; rwa [show Side.right = Side.left.opp from rfl, arc_opp] at this
  | some s => have := key s s; rwa [arc_self] at this

/-- The change of time on the arc `i`. -/
def sh (x y : Weld) (i : Option Side) : ℝ → ℝ := shift (N x i) (N y i) (G x i) (G y i)

section

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hl : ∀ s, ∃ J P Q, Lists γ x y s J P Q)
include hx hy hl

theorem sh_eq (i : Option Side) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : len (N x i) (G x i) t = len (N y i) (G y i) t') : sh x y i t = t' :=
  shift_eq (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i) ht ht' e

theorem sh_mono (i : Option Side) : StrictMonoOn (sh x y i) (Icc 0 1) :=
  shift_mono (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

theorem sh_mem (i : Option Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sh x y i t ∈ Icc (0 : ℝ) 1 :=
  (shift_spec (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i) ht).1

/-- The marks of the pieces correspond. -/
theorem sh_marks (h : Lists γ x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) :
    sh x y (arcOf s t) ((P m).a t) = (Q m).a t ∧ sh x y (arcOf s t) ((P m).b t) = (Q m).b t := by
  have hp := h.left m hm
  have hq := h.right m hm
  have ha := sum_eq hx hy h (contact_a hp) (contact_a hq) (fun m' hm' => h.ord m' hm' m hm) t
  refine ⟨sh_eq hx hy hl _ ((contact_a hp).1 t) ((contact_a hq).1 t) ha,
    sh_eq hx hy hl _ ((contact_b hp).1 t) ((contact_b hq).1 t) ?_⟩
  have h1 := mem_times (t := t) hp
  have h2 := mem_times (t := t) hq
  rw [len_add (arc_all hx _) h1.1 h1.2.1.le h1.2.2, len_add (arc_all hy _) h2.1 h2.2.1.le h2.2.2, ha,
    ← bank_total hx hp t, h.field m hm, bank_total hy hq t]

/-- The points of the banks correspond. -/
theorem sh_bank (h : Lists γ x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) {r : ℝ} (hr : 0 < r) :
    sh x y (arcOf s t) ((P m).u t r) = (Q m).u t r := by
  have hp := h.left m hm
  have hq := h.right m hm
  have ha := sum_eq hx hy h (contact_a hp) (contact_a hq) (fun m' hm' => h.ord m' hm' m hm) t
  have mem : ∀ {x : Weld} {p : Piece}, PieceOf x s p → p.u t r ∈ Ioo (p.a t) (p.b t) := fun hp =>
    (hp.2 t).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  have h1 := mem_times (t := t) hp
  have h2 := mem_times (t := t) hq
  have m1 := mem hp
  have m2 := mem hq
  refine sh_eq hx hy hl _ ⟨h1.1.trans m1.1.le, m1.2.le.trans h1.2.2⟩ ⟨h2.1.trans m2.1.le, m2.2.le.trans h2.2.2⟩ ?_
  rw [len_add (arc_all hx _) h1.1 m1.1.le (m1.2.le.trans h1.2.2),
    len_add (arc_all hy _) h2.1 m2.1.le (m2.2.le.trans h2.2.2), ha,
    ← bank_part hx hp t hr, h.field m hm, bank_part hy hq t hr]

/-- **The length preserving maps agree at the intersections** of the chord with a ray. -/
theorem contact_transfer {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : x.c.run t = (rayCurve s).run v) :
    y.c.run (sh x y none t) = (rayCurve s).run (sh x y (some s) v) := by
  obtain ⟨J, P, Q, h⟩ := hl s
  have hmono := sh_mono hx hy hl none
  have ht' := sh_mem hx hy hl none ht
  have hmark : ∀ m ∈ J, sh x y none ((P m).a s.opp) = (Q m).a s.opp ∧
      sh x y none ((P m).b s.opp) = (Q m).b s.opp := fun m hm => by
    have := sh_marks hx hy hl h hm s.opp; rwa [arc_opp] at this
  have hshore : y.c.run (sh x y none t) ∈ shore s := by
    by_contra hn
    obtain ⟨q', hq', hu⟩ := chord_cover hy ht' hn
    obtain ⟨m, hm, hU⟩ := h.allR q' hq'
    obtain ⟨e1, e2⟩ := same_times hy (h.right m hm) hq' hU
    rw [← e1, ← e2, ← (hmark m hm).1, ← (hmark m hm).2] at hu
    have hp := h.left m hm
    refine chord_gap hx hp ⟨(hmono.lt_iff_lt ((contact_a hp).1 _) ht).1 hu.1,
      (hmono.lt_iff_lt ht ((contact_b hp).1 _)).1 hu.2⟩ (e ▸ ray_mem_shore s hv)
  obtain ⟨v', hv', e'⟩ := ray_time hshore
  -- the two contacts, as times on both walls
  have hso : s.opp ≠ s := by cases s <;> simp [Side.opp]
  let w : Side → ℝ := fun r => if r = s then v else t
  let w' : Side → ℝ := fun r => if r = s then v' else sh x y none t
  have w1 : w s = v := ite_eq_left rfl
  have w2 : w s.opp = t := ite_eq_right hso
  have w1' : w' s = v' := ite_eq_left rfl
  have w2' : w' s.opp = sh x y none t := ite_eq_right hso
  have hw : Contact x s w := ⟨fun r => by
    rcases side_cases s r with rfl | rfl
    exacts [w1 ▸ hv, w2 ▸ ht], by rw [w1, w2, e]⟩
  have hw' : Contact y s w' := ⟨fun r => by
    rcases side_cases s r with rfl | rfl
    exacts [w1' ▸ hv', w2' ▸ ht'], by rw [w1', w2', e']⟩
  have h3 := sum_eq hx hy h hw hw' (fun m hm => by
    rw [w2, w2', ← (hmark m hm).1]
    exact (hmono.lt_iff_lt ((contact_a (h.left m hm)).1 _) ht).symm) s
  rw [arc_self, w1, w1'] at h3
  rw [← e', sh_eq hx hy hl (some s) hv hv' h3]

end

end MoT.S12E1
