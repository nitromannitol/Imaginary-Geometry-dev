import IGBlueprint.Lib.N7_3FinPass
import IGBlueprint.Lib.N7_3FinArc
import IGBlueprint.Lib.N4_5PointMean
import IGBlueprint.Lib.StrongMarkovLive

/-!
# Node 7.3: the end of a pass, for a fixed field

`st_end`: from the last cursor, the arc of the pass is a simple chord with the stated properties, and
its noise is an affine image of the field in the last chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

def lastPocket (k : ℝ) (s : Side) (c : Cursor) : Pocket :=
  incident (sampleStage (k, c.w, c.h)).path s.opp.sign

/-- The last chart. -/
def lastChart (k : ℝ) (s : Side) (c : Cursor) : SphereMap :=
  if c.w.ready then (lastPocket k s c).chart else id

/-- The field in the last chart. -/
def lastField (k : ℝ) (s : Side) (c : Cursor) : HField :=
  if c.w.ready then (lastPocket k s c).inPocket k c.h else c.h

/-- The boundary heights in the last chart. -/
def lastHeights (k : ℝ) (s : Side) (c : Cursor) : ℝ → ℝ :=
  if c.w.ready then (lastPocket k s c).pocketHeights c.w k else c.w.heights k

theorem Side1.of_opp {A : Curve} {r : Pocket} (hr : Side1 s A r) {y : ℝ}
    (hy : r.chart (realPt y) ∈ s.opp.physicalRay) : y ∈ s.opp.ray := by
  have h1 := hr.base
  rw [Pocket.base, bank, hr.side] at h1
  rw [← h1] at hy
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hy
  rw [← realPt_inj (hr.emb.inj (realPt_mem x) (realPt_mem y) e)]
  exact hx

theorem Side1.to_opp {A : Curve} {r : Pocket} (hr : Side1 s A r) {y : ℝ} (hy : y ∈ s.opp.ray) :
    r.chart (realPt y) ∈ s.opp.physicalRay := by
  have h1 := hr.base
  rw [Pocket.base, bank, hr.side] at h1
  rw [← h1]
  exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem Side1.frel {A : Curve} {r : Pocket} (hr : Side1 s A r) (g : HField) :
    FRel k s r.chart g (r.inPocket k g) :=
  FRel.inPocket hr.chord.2.2.2.2.2.2.2.2.2 hr.side g fun _ hy => hr.of_opp hy

/-- **The heights in the last pocket.** -/
theorem hgt_pocket {f : SphereMap} {P A : Curve} {r : Pocket} {w : Word} (hT : Trav s f P)
    (hb : Hgt k s u f (w.heights k)) (hr : Side1 s A r)
    (hc : ∀ a b : ℝ, a < b → ∃ x ∈ Icc a b, realPt x ∉ A.trace) :
    Hgt k s u (f ∘ r.chart) (r.pocketHeights w k) := by
  refine hb.comp hT hr.last.piece hc ⟨{0}, finite_singleton 0, fun y hy => ⟨fun z hz hn => ?_,
    fun hm => ?_⟩⟩
  · have hy1 : y ∈ s.opp.ray := by
      rcases lt_trichotomy (s.sign * y) 0 with h1 | h1 | h1
      · show 0 < s.opp.sign * y
        rw [sign_opp]
        linarith
      · exact absurd ((mul_eq_zero.1 h1).resolve_left (sign_ne s)) hy
      · exact absurd (hz ▸ hr.right h1.le) hn
    unfold Pocket.pocketHeights
    rw [hr.side, ite_eq_left hy1]
    congr 1
    exact Emb.re_eq hz
  · have hy1 : y ∉ s.opp.ray := fun h1 => disjoint_left.1 hr.walk.off hm (hr.to_opp h1)
    unfold Pocket.pocketHeights
    rw [hr.side, ite_eq_right hy1, sign_opp]
    ring

theorem low_pocket {f : SphereMap} {P A : Curve} {r : Pocket} {w : Word} (hT : Trav s f P)
    (hb : Hgt k s u f (w.heights k)) (hr : Side1 s A r)
    (hc : ∀ a b : ℝ, a < b → ∃ x ∈ Icc a b, realPt x ∉ A.trace) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (f ∘ r.chart) (realPt y) ∉ s.opp.physicalRay →
      seen s u (f ∘ r.chart) y ≤ 0 := by
  obtain ⟨S, hS, h1⟩ := hgt_pocket hT hb hr hc
  refine ⟨insert 0 S, hS.insert 0, fun y hy hn => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  rcases lt_or_ge (s.sign * y) 0 with h2 | h2
  · exact (h1 y hy.2).2.2 h2 hn
  · have h3 : r.chart (realPt y) ≠ pt 0 := fun e => hy.1 (by
      rw [← hr.ends.1, ← realPt_zero] at e
      exact realPt_inj (hr.emb.inj (realPt_mem y) (realPt_mem 0) e))
    exact (ite_eq_right (not_near_comp hT.emb hr.last.piece hc hy.1 h3 (hr.right h2))).le

theorem low_ray {f : SphereMap} {w : Word} (hk : ordinary k) (hw : w.ordered)
    (hb : Hgt k s u f (w.heights k)) (hn : ¬ w.ready) (hE : w.sites s ∩ s.ray = ∅) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, f (realPt y) ∉ s.opp.physicalRay → seen s u f y ≤ 0 := by
  obtain ⟨S, hS, h1⟩ := id hb
  obtain ⟨S', hS', h2⟩ := hb.low hk hw (hb.thr hk hw hn)
  refine ⟨S ∪ S', hS.union hS', fun y hy ho => ?_⟩
  rw [mem_union, not_or] at hy
  rcases lt_or_ge (s.sign * y) 0 with h3 | h3
  · exact (h1 y hy.1).2.2 h3 ho
  · refine h2 y hy.2 h3 (fun m hm _ => ?_) ho
    by_contra hp
    have : m.1 ∈ w.sites s ∩ s.ray := ⟨⟨m.2, hm⟩, not_le.1 hp⟩
    rw [hE] at this
    exact this

/-- The last piece in one statement. -/
theorem last_facts (hk : ordinary k) (hS : St k s u h c)
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : isLast k s c) :
    Last s (lastChart k s c) (lastCurve k s c) ∧
    (∃ J : Finset ℝ, ∀ y ∉ J, ∀ᶠ z in 𝓝 y, lastHeights k s c z = lastHeights k s c y) ∧
    Hgt k s u (c.chart ∘ lastChart k s c) (lastHeights k s c) ∧
    (∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
      (c.chart ∘ lastChart k s c) (realPt y) ∉ s.opp.physicalRay →
        seen s u (c.chart ∘ lastChart k s c) y ≤ 0) ∧
    FRel k s (c.chart ∘ lastChart k s c) h (lastField k s c) ∧
    ∀ y : ℝ, lastChart k s c (realPt y) ∈ s.opp.physicalRay → y ∈ s.opp.ray := by
  unfold isLast at hl
  unfold lastChart lastCurve lastHeights lastField
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    have hF := hfit hr
    have hfin : (sampleStage (k, c.w, c.h)).path.finish = pole := StrongMarkov.path_finish' hF.gen hl
    obtain ⟨-, h1⟩ := side1_incident hF.walk hF.simple hfin
    refine ⟨h1.last, ⟨_, N4_5PointMean.piecewiseConstant_heights h1.chord k c.w⟩,
      hgt_pocket hS.trav hS.hgt h1 hF.thin, low_pocket hS.trav hS.hgt h1 hF.thin, ?_,
      fun y hy => h1.of_opp hy⟩
    exact FRel.comp hS.trav.emb h1.emb hS.rel (h1.frel c.h) fun y hy =>
      hS.trav.of_opp (h1.emb.maps (realPt_mem y)) hy
  · simp only [hr, ite_false] at hl ⊢
    refine ⟨last_alongRay s, ⟨c.w.breaks, fun y hy => ?_⟩, hS.hgt, low_ray hk hS.ord hS.hgt hr hl,
      hS.rel, fun y hy => ?_⟩
    · exact breaks_valid c.w k y hy
    · obtain ⟨x, hx, e⟩ := hy
      rw [← realPt_inj e]
      exact hx

/-- **The end of a pass.** -/
theorem st_end (hk : ordinary k) (hS : St k s u h c)
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : isLast k s c)
    {p : Pass} (hpk : p.k = k) (hps : p.side = s) (hpu : p.data = u) (hph : p.field = h)
    (harc : p.arc = c.past.join ((lastCurve k s c).map c.chart)) :
    (halfChord p.arc ∧ p.arc.Simple ∧ Disjoint p.arc.trace p.side.opp.physicalRay ∧
      p.retained.ofChord p.arc ∧ p.retained.base = p.side.opp.physicalRay ∧
      p.describes p.remaining ∧ (∀ x, 0 ≤ x → p.remaining.val x ≤ 0)) ∧
    ∃ a b : ℝ, 0 < a ∧
      EqOn p.retained.chart (c.chart ∘ lastChart k s c ∘ aff a b) (closure half) ∧
      p.noise = pullAdd hWin (fun z => (a : ℂ) * z + b) (fun _ => 0) (lastField k s c) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
        (passWord k s p.remaining).heights k y = lastHeights k s c (a * y + b) := by
  subst hpk hps hpu hph
  obtain ⟨h1, ⟨J, hJ⟩, h2, h3, h4, h5⟩ := last_facts hk hS hfit hl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, a, b, ha, -, he, hv⟩ :=
    pass_end hk.1 hS.trav h1 harc hJ h2 h3
  refine ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, a, b, ha, he, ?_, hv⟩
  set F := c.chart ∘ lastChart p.k p.side c with hF
  have hEF : Emb F := hS.trav.emb.comp h1.emb
  have h6 := h4.comp hEF (Emb.aff ha b) (FRel.scale ha b (lastField p.k p.side c)) fun y hy => by
    rw [aff_realPt] at hy ⊢
    have h7 := hS.trav.of_opp (h1.emb.maps (realPt_mem _)) hy
    exact ⟨_, h5 _ h7, rfl⟩
  have h7 : FRel p.k p.side p.retained.chart p.field
      (pullAdd hWin (fun z => (a : ℂ) * z + b) (fun _ => 0) (lastField p.k p.side c)) := h6.congr he
  refine FRel.unique (g9.frel p.field) h7 ⟨p.side.opp.sign, g9.to_opp ?_⟩
  show 0 < p.side.opp.sign * p.side.opp.sign
  rw [sign_sq]
  exact one_pos

end IGBlueprint.Lib.N7_3Fin
