import IGBlueprint.Lib.N40_1FinApprox
import IGBlueprint.Lib.N4_6PostPhys

/-!
# Node 40.1: the states of a program

The explicit state after a cut at an interior tip, its representation by marks, a conformal map and an
additive term, and the translation of programs of constant times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {c : SwitchState} {i : Switch} {ρ : Side → List ℝ} {h : HField} {x : Mks} {G : ℂ → ℂ}
  {A : ℂ → ℝ}

/-- The time of a cut. -/
def tm (c : SwitchState) (k : ℝ) (i : Switch) : ℝ≥0 := (i.2 c.record (c.strand k i.1)).toNNReal

/-- The state after a cut. -/
def cut (c : SwitchState) (k : ℝ) (i : Switch) : SwitchState :=
  ⟨⟨c.chart ∘ (c.strand k i.1).zipChart (tm c k i), (c.strand k i.1).reword (c.turn k i.1) (tm c k i),
    (c.strand k i.1).active k c.h (tm c k i),
    c.past.join (((c.strand k i.1).segment (tm c k i)).map c.chart), false⟩, i.1,
    c.record ++ [(i.1, RootData.stopped (c.strand k i.1) (tm c k i))]⟩

theorem tm_coe (ha : c.available k i) : (tm c k i : ℝ≥0∞) = i.2 c.record (c.strand k i.1) :=
  ENNReal.coe_toNNReal ha.2.2.1.ne_top

theorem step_cut (ha : c.available k i) : c.step k i = cut c k i := by
  have h1 : c.runs k i.1 := ha.1
  have h3 : i.2 c.record (c.strand k i.1) < (c.strand k i.1).life := ha.2.2.1
  unfold SwitchState.step
  rw [ite_eq_left h1]
  unfold SwitchState.advance
  have h4 : min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life = i.2 c.record (c.strand k i.1) :=
    min_eq_left h3.le
  simp only
  rw [h4, ite_eq_right h3.ne_top]
  have h5 : decide ((c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1)) = false :=
    decide_eq_false (not_le.2 h3)
  rw [h5]
  rfl

/-- The current tip. -/
def tip (c : SwitchState) : Sph := c.chart (pt 0)

/-- The representation of a state. -/
structure Rep (k : ℝ) (ρ : Side → List ℝ) (h : HField) (c : SwitchState) (x : Mks) (G : ℂ → ℂ)
    (A : ℂ → ℝ) : Prop where
  dn : c.done = false
  w : c.w = wo ρ x
  f : ∀ z ∈ IGBlueprint.H, c.chart (pt z) = pt (G z)
  h : c.h = pullAdd hWin G A h
  conf : Conf G
  cont : ContinuousOn A IGBlueprint.H

/-- The turn parameter. -/
def dl (k : ℝ) (c : SwitchState) (θ : ℝ) : ℝ := (θ - c.last) * chi k / lam k

theorem Rep.turn (hr : Rep k ρ h c x G A) (θ : ℝ) : c.turn k θ = wd (dl k c θ) ρ x := by
  unfold SwitchState.turn
  rw [hr.w]
  rfl

theorem Rep.strand (hr : Rep k ρ h c x G A) (θ : ℝ) :
    c.strand k θ = str k (dl k c θ) ρ (x, shift c.h (θ * chi k)) := by
  unfold SwitchState.strand str
  rw [hr.turn θ]

theorem Rep.cut (hr : Rep k ρ h c x G A) (ha : c.available k i)
    (hg : Reg (c.turn k i.1) (c.strand k i.1)) :
    Rep k (sh (dl k c i.1) ρ) h (cut c k i) (ps ((c.strand k i.1).reword (c.turn k i.1) (tm c k i)))
      (G ∘ (c.strand k i.1).unzip (tm c k i))
      (fun z => A ((c.strand k i.1).unzip (tm c k i) z) + ad k (c.strand k i.1) (tm c k i) z) := by
  have ht : ((tm c k i : ℝ≥0) : ℝ≥0∞) ≤ (c.strand k i.1).life := by rw [tm_coe ha]; exact ha.2.2.1.le
  have hc := conf_unzip hg ht
  refine ⟨rfl, ?_, fun z hz => ?_, ?_, conf_comp hr.conf hc, (hr.cont.comp hc.hol.continuousOn hc.maps).add
    (cont_ad hg _)⟩
  · show (c.strand k i.1).reword (c.turn k i.1) (tm c k i) = _
    rw [hr.turn i.1, wo_reword]
  · show c.chart ((c.strand k i.1).zipChart (tm c k i) (pt z)) = _
    rw [(hg.unzip ht).1 z hz, hr.f _ (hc.maps hz)]
    rfl
  · show (c.strand k i.1).active k c.h (tm c k i) = _
    rw [active_eq, hr.h, hr.conf.pullAdd_comp hc hr.cont (cont_ad hg _) h]

theorem tm_pos (ha : c.available k i) : 0 < tm c k i := by
  have h1 := ha.2.1
  rw [← tm_coe ha] at h1
  exact_mod_cast h1

theorem tm_lt (ha : c.available k i) : ((tm c k i : ℝ≥0) : ℝ≥0∞) < (c.strand k i.1).life := by
  rw [tm_coe ha]; exact ha.2.2.1

theorem im_tm (ha : c.available k i) : 0 < ((c.strand k i.1).η (tm c k i)).im := ha.2.2.2

theorem Rep.tip_cut (hr : Rep k ρ h c x G A) (ha : c.available k i)
    (hg : Reg (c.turn k i.1) (c.strand k i.1)) :
    tip (N40_1Fin.cut c k i) = pt (G ((c.strand k i.1).η (tm c k i))) := by
  show c.chart ((c.strand k i.1).zipChart (tm c k i) (pt 0)) = _
  rw [(N4_6PostPhys.zipChart_geom hg.gen hg.fr.1 hg.zero (tm_pos ha) (tm_lt ha)).2.2.2]
  exact hr.f _ (im_tm ha)

/-! ### Programs with all cuts at interior tips -/

/-- All cuts are at interior tips. -/
def Al (k : ℝ) : SwitchState → List Switch → Prop
  | _, [] => True
  | c, i :: v => c.available k i ∧ Al k (cut c k i) v

theorem run_cons (c : SwitchState) (i : Switch) (v : List Switch) :
    c.run k (i :: v) = (c.step k i).run k v := rfl

theorem run_append (c : SwitchState) (u v : List Switch) : c.run k (u ++ v) = (c.run k u).run k v :=
  List.foldl_append

theorem al_append {v : List Switch} : ∀ {u : List Switch} {c : SwitchState},
    Al k c (u ++ v) ↔ Al k c u ∧ Al k (c.run k u) v := by
  intro u
  induction u with
  | nil => intro c; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons i u ih =>
    intro c
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ih.1 h2
      refine ⟨⟨h1, h3.1⟩, ?_⟩
      rw [run_cons, step_cut h1]; exact h3.2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [run_cons, step_cut h1] at h3
      exact ⟨h1, ih.2 ⟨h2, h3⟩⟩

theorem al_single : Al k c [i] ↔ c.available k i := ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem al_iff : ∀ {p : List Switch} {c : SwitchState},
    Al k c p ↔ ∀ u i v, p = u ++ i :: v → (c.run k u).available k i := by
  intro p c
  constructor
  · rintro hp u i v rfl
    exact (al_append.1 hp).2.1
  · intro hp
    induction p generalizing c with
    | nil => trivial
    | cons i p ih =>
      have h1 : c.available k i := hp [] i p rfl
      refine ⟨h1, ih fun u j v he => ?_⟩
      have h2 := hp (i :: u) j v (by rw [he]; rfl)
      rwa [run_cons, step_cut h1] at h2

/-- The strands of the program are regular, as long as all earlier cuts are at interior tips. -/
def Rg (k : ℝ) (c : SwitchState) (p : List Switch) : Prop :=
  ∀ u i v, p = u ++ i :: v → Al k c u → (c.run k u).runs k i.1 →
    Reg ((c.run k u).turn k i.1) ((c.run k u).strand k i.1) ∧ 0 < ((c.run k u).strand k i.1).life

theorem Rg.head {v : List Switch} (hp : Rg k c (i :: v)) (hr : c.runs k i.1) :
    Reg (c.turn k i.1) (c.strand k i.1) ∧ 0 < (c.strand k i.1).life := hp [] i v rfl trivial hr

theorem Rg.tail {v : List Switch} (hp : Rg k c (i :: v)) (ha : c.available k i) : Rg k (cut c k i) v := by
  intro u j w he hu hr
  have h1 := hp (i :: u) j w (by rw [he]; rfl) ⟨ha, hu⟩
  rw [run_cons, step_cut ha] at h1
  exact h1 hr

/-- The switches of constant times. -/
def cs (l : List (ℝ × ℝ≥0)) : List Switch := l.map fun p => (p.1, fun _ _ => (p.2 : ℝ≥0∞))

/-- **Programs of constant times** in terms of the representation. -/
theorem const_run (l : List (ℝ × ℝ≥0)) : ∀ (θ : ℝ) (q : ℝ≥0) (c : SwitchState) (ρ : Side → List ℝ)
    (x : Mks) (G : ℂ → ℂ) (A : ℂ → ℝ), Rep k ρ h c x G A → (∀ δ, (wd δ ρ x).ordered) →
    (∀ s, ∀ i : Fin (ρ s).length, x s i ≠ 0) → |dl k c θ| < 2 → sm k θ l → Rg k c (cs ((θ, q) :: l)) →
    (Al k c (cs ((θ, q) :: l)) ↔ av k (dl k c θ) ρ θ q l (x, shift c.h (θ * chi k))) ∧
      (Al k c (cs ((θ, q) :: l)) → tip (c.run k (cs ((θ, q) :: l))) =
        pt (tp k (dl k c θ) ρ θ q l (x, shift c.h (θ * chi k)) G)) := by
  induction l with
  | nil =>
    intro θ q c ρ x G A hr ho hx hδ _ hg
    have h1 : c.runs k θ := ⟨hr.dn, by rw [hr.turn θ]; exact ready_wd hδ (ho _) hx⟩
    have h2 := hg.head (i := (θ, fun _ _ => (q : ℝ≥0∞))) h1
    have e : Al k c (cs [(θ, q)]) ↔ c.available k (θ, fun _ _ => (q : ℝ≥0∞)) := al_single
    constructor
    · rw [e]
      unfold av
      rw [← hr.strand θ]
      constructor
      · intro h3; exact ⟨h3.2.2.1, h3.2.2.2⟩
      · rintro ⟨h3, h4⟩
        refine ⟨h1, ?_, h3, h4⟩
        refine pos_iff_ne_zero.2 fun h5 => ?_
        have h6 : q = 0 := ENNReal.coe_eq_zero.1 h5
        rw [h6, h2.1.gen.1.1] at h4
        simp at h4
    · intro h3
      rw [e] at h3
      show tip (c.step k _) = _
      rw [step_cut h3, hr.tip_cut h3 h2.1]
      unfold tp
      rw [← hr.strand θ]
      rfl
  | cons j l ih =>
    obtain ⟨θ', q'⟩ := j
    intro θ q c ρ x G A hr ho hx hδ hs hg
    set i : Switch := (θ, fun _ _ => (q : ℝ≥0∞)) with hi
    have e0 : cs ((θ, q) :: (θ', q') :: l) = i :: cs ((θ', q') :: l) := rfl
    have h1 : c.runs k θ := ⟨hr.dn, by rw [hr.turn θ]; exact ready_wd hδ (ho _) hx⟩
    rw [e0] at hg ⊢
    have h2 := hg.head h1
    have h2' : Reg (wd (dl k c θ) ρ x) (str k (dl k c θ) ρ (x, shift c.h (θ * chi k))) ∧
        0 < (str k (dl k c θ) ρ (x, shift c.h (θ * chi k))).life := by
      rw [← hr.turn θ, ← hr.strand θ]; exact h2
    have ea : c.available k i ↔ (q : ℝ≥0∞) < (str k (dl k c θ) ρ (x, shift c.h (θ * chi k))).life ∧
        0 < ((str k (dl k c θ) ρ (x, shift c.h (θ * chi k))).η q).im := by
      rw [← hr.strand θ]
      constructor
      · intro h3; exact ⟨h3.2.2.1, h3.2.2.2⟩
      · rintro ⟨h3, h4⟩
        refine ⟨h1, ?_, h3, h4⟩
        refine pos_iff_ne_zero.2 fun h5 => ?_
        have h6 : q = 0 := ENNReal.coe_eq_zero.1 h5
        rw [h6, h2.1.gen.1.1] at h4
        simp at h4
    have main : ∀ ha : c.available k i,
        (Al k (cut c k i) (cs ((θ', q') :: l)) ↔ av k ((θ' - θ) * chi k / lam k) (sh (dl k c θ) ρ) θ' q' l
          (nx k (dl k c θ) ρ q (x, shift c.h (θ * chi k)),
            ng k (dl k c θ) ρ q (θ' - θ) (x, shift c.h (θ * chi k)))) ∧
        (Al k (cut c k i) (cs ((θ', q') :: l)) → tip ((cut c k i).run k (cs ((θ', q') :: l))) =
          pt (tp k ((θ' - θ) * chi k / lam k) (sh (dl k c θ) ρ) θ' q' l
          (nx k (dl k c θ) ρ q (x, shift c.h (θ * chi k)),
            ng k (dl k c θ) ρ q (θ' - θ) (x, shift c.h (θ * chi k)))
            (G ∘ (str k (dl k c θ) ρ (x, shift c.h (θ * chi k))).unzip q))) := fun ha => by
      have hq : tm c k i = q := rfl
      have h3 := hr.cut ha h2.1
      obtain ⟨m1, m2⟩ := ea.1 ha
      have hm := marks_tip h2'.1 (ho _) m1 m2
      have h4 := ih θ' q' _ _ _ _ _ h3 (by rw [hr.turn, hr.strand]; exact fun δ => (hm δ).1)
        (by rw [hr.turn, hr.strand]; exact (hm 0).2) hs.1 hs.2 (hg.tail ha)
      have e1 : ps ((c.strand k i.1).reword (c.turn k i.1) (tm c k i)) =
          nx k (dl k c θ) ρ q (x, shift c.h (θ * chi k)) := by
        rw [nx_eq h2'.1 h2'.2 m1, hr.turn, hr.strand]; rfl
      have e2 : shift (cut c k i).h (θ' * chi k) =
          ng k (dl k c θ) ρ q (θ' - θ) (x, shift c.h (θ * chi k)) := by
        rw [ng_eq h2'.1 h2'.2 m1, active_shift h2'.1 m1.le, shift_shift, ← add_mul, add_sub_cancel,
          ← hr.strand θ]; rfl
      rw [e1, e2, hr.strand] at h4
      exact h4
    constructor
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨ea.1 ha, (main ha).1.1 hb⟩
      · rintro ⟨ha, hb⟩
        exact ⟨ea.2 ha, (main (ea.2 ha)).1.2 hb⟩
    · rintro ⟨ha, hb⟩
      rw [run_cons, step_cut ha]
      exact (main ha).2 hb

end IGBlueprint.Lib.N40_1Fin
