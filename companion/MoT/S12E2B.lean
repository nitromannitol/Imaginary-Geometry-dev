import IGBlueprint.Lib.N8_2ArcCloseSet
import MoT.S12E2A
import MoT.S12E1H

/-!
# 12-E2, part B: the maps of the components and the map of the three arcs are one map of the closed half-plane

`Paired`: the lists of `S12E1.PieceMatch` of both sides in one list. `paste` is the map: on the three arcs the map of
12-E1, on a component the change from the first chart to the second one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12E1
open scoped Classical

namespace MoT.S12E2

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side} {p : Piece} {φ : SphereMap} {τ ρ : ℝ → ℝ}
  {ι : Type} {P Q : ι → Piece}

/-! ## One configuration -/

theorem piece_comp (hp : PieceOf x s p) : IsComp (half \ x.c.trace) p.U := by
  have h := hp.1; rwa [half_walls] at h

theorem piece_sub (hp : PieceOf x s p) : p.U ⊆ half \ x.c.trace := by
  obtain ⟨z, -, e⟩ := piece_comp hp
  rw [e]; exact connectedComponentIn_subset _ _

theorem piece_chart (hp : PieceOf x s p) : ∃ a b, ChordChart p.F p.U a b := ⟨_, _, (piece_in hp).1⟩

theorem comp_eq {A U V : Region} (hU : IsComp A U) (hV : IsComp A V) {z : Sph} (hz : z ∈ U) (hz' : z ∈ V) : U = V := by
  obtain ⟨u, -, rfl⟩ := hU
  obtain ⟨v, -, rfl⟩ := hV
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

theorem arcs_closed (x : Weld) : IsClosed (arcs x) := by
  rw [arcs_eq]; exact isClosed_iUnion_of_finite fun i => (Lib.N19_2.isCompact_trace _).isClosed

theorem arcs_sub (hx : Weldable γ R x) : arcs x ⊆ closure half := by
  rintro z (h | rfl | ⟨a, rfl⟩)
  · exact hx.chord.2.2 h
  · exact Lib.N1_1.pole_mem_closure_half
  · exact Lib.N9_8.realPt_mem_closure_half a

theorem real_not_half (a : ℝ) : realPt a ∉ half := (Lib.N4_5B.realPt_mem_frontier a).2

theorem pole_not_half : pole ∉ half := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw

theorem arcs_half {z : Sph} (hz : z ∈ arcs x) (h : z ∈ half) : z ∈ x.c.trace := by
  rcases hz with h' | rfl | ⟨a, rfl⟩
  · exact h'
  · exact absurd h pole_not_half
  · exact absurd h (real_not_half a)

theorem piece_off (hp : PieceOf x s p) {z : Sph} (hz : z ∈ p.U) : z ∉ arcs x := fun h =>
  (piece_sub hp hz).2 (arcs_half h (piece_sub hp hz).1)

/-- The boundary of a component lies on the arcs. -/
theorem piece_bdry (hp : PieceOf x s p) {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) : p.F z ∈ arcs x := by
  have hb : ∀ t : Side, ∀ r > 0, p.F (realPt (t.sign * r)) ∈ arcs x := fun t r hr => by
    obtain ⟨p0, -, p2, -, -, pi, pf⟩ := (hp.2 t).2
    have hu : p.u t r ∈ Ioo (p.a t) (p.b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
    rw [pf r hr, wall_eq, arcs_eq]
    exact mem_iUnion.2 ⟨_, _, ⟨p0.trans hu.1.le, hu.2.le.trans p2⟩, rfl⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, x.c.run t ∈ arcs x := fun t ht => Or.inl ⟨t, ht, rfl⟩
  obtain ⟨m0, m1, m2⟩ := mem_times (t := s.opp) hp
  rcases Lib.N53_1Fin.closure_half_cases hz with h | rfl | ⟨r, rfl⟩
  · exact absurd h hn
  · rw [(piece_in hp).1.2.2]; exact hc _ ⟨m0.trans m1.le, m2⟩
  · rcases lt_trichotomy r 0 with h | rfl | h
    · simpa [Side.sign] using hb .left (-r) (neg_pos.2 h)
    · rw [show realPt 0 = pt 0 by simp [realPt], (piece_in hp).1.2.1]; exact hc _ ⟨m0, m1.le.trans m2⟩
    · simpa [Side.sign] using hb .right r h

/-! ## Two configurations -/

/-- All components of `x` and of `y` in one list, with the same fields in the charts, and with the values of `φ` on
the boundaries. -/
structure Paired (γ : ℝ) (x y : Weld) (φ : SphereMap) (P Q : ι → Piece) : Prop where
  left : ∀ i, ∃ s, PieceOf x s (P i)
  right : ∀ i, ∃ s, PieceOf y s (Q i)
  field : ∀ i, chg γ hWin (localCoord (P i).F) x.h = chg γ hWin (localCoord (Q i).F) y.h
  bdry : ∀ i, ∀ r, φ ((P i).F (realPt r)) = (Q i).F (realPt r)
  injL : Function.Injective fun i => (P i).U
  injR : Function.Injective fun i => (Q i).U
  coverL : ∀ U, IsComp (half \ x.c.trace) U → ∃ i, (P i).U = U
  coverR : ∀ U, IsComp (half \ y.c.trace) U → ∃ i, (Q i).U = U

theorem exists_paired (hx : Weldable γ R x) (hy : Weldable γ R' y) (h : PieceMatch γ x y φ) :
    ∃ (ι : Type) (_ : Countable ι) (P Q : ι → Piece), Paired γ x y φ P Q := by
  choose J p q h1 h2 h3 h4 h5 using h
  have inj : ∀ {R : Measure ℂ → HField} {x : Weld} {p : Side → ℕ → Piece}, Weldable γ R x →
      (∀ s, ∀ m ∈ J s, PieceOf x s (p s m)) → (∀ s, InjOn (fun m => (p s m).U) (J s)) →
      Function.Injective fun i : Σ s, J s => (p i.1 i.2).U := by
    rintro R x p hx hp hi ⟨s, m, hm⟩ ⟨s', m', hm'⟩ e
    obtain rfl := side_unique hx (hp s m hm) (hp s' m' hm') e
    obtain rfl := hi s hm hm' e
    rfl
  refine ⟨Σ s, J s, inferInstance, fun i => p i.1 i.2, fun i => q i.1 i.2, ?_⟩
  exact
    { left := fun i => ⟨i.1, (h1 i.1 i.2 i.2.2).1⟩
      right := fun i => ⟨i.1, (h1 i.1 i.2 i.2.2).2.1⟩
      field := fun i => (h1 i.1 i.2 i.2.2).2.2.1
      bdry := fun i => (h1 i.1 i.2 i.2.2).2.2.2
      injL := inj hx (fun s m hm => (h1 s m hm).1) h4
      injR := inj hy (fun s m hm => (h1 s m hm).2.1) h5
      coverL := fun U hU => by
        obtain ⟨s, p', hp', rfl⟩ := hx.pieces U hU
        obtain ⟨m, hm, e⟩ := h2 s p' hp'
        exact ⟨⟨s, m, hm⟩, e⟩
      coverR := fun U hU => by
        obtain ⟨s, p', hp', rfl⟩ := hy.pieces U hU
        obtain ⟨m, hm, e⟩ := h3 s p' hp'
        exact ⟨⟨s, m, hm⟩, e⟩ }

/-- **The pasted map.** -/
def paste (x : Weld) (φ : SphereMap) (P Q : ι → Piece) (z : Sph) : Sph :=
  if z ∈ arcs x then φ z else if h : ∃ i, z ∈ (P i).U then (Q h.choose).F (InverseOn (P h.choose).F half z) else z

theorem paste_arcs {z : Sph} (hz : z ∈ arcs x) : paste x φ P Q z = φ z := ite_eq_left hz

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hφ : ArcMatch x y φ τ ρ) (hP : Paired γ x y φ P Q)
include hP

theorem disjL {i j : ι} {z : Sph} (hi : z ∈ (P i).U) (hj : z ∈ (P j).U) : i = j := by
  obtain ⟨s, hs⟩ := hP.left i
  obtain ⟨t, ht⟩ := hP.left j
  exact hP.injL (comp_eq (piece_comp hs) (piece_comp ht) hi hj)

theorem disjR {i j : ι} {z : Sph} (hi : z ∈ (Q i).U) (hj : z ∈ (Q j).U) : i = j := by
  obtain ⟨s, hs⟩ := hP.right i
  obtain ⟨t, ht⟩ := hP.right j
  exact hP.injR (comp_eq (piece_comp hs) (piece_comp ht) hi hj)

theorem in_piece {z : Sph} (hz : z ∈ half) (hn : z ∉ x.c.trace) : ∃ i, z ∈ (P i).U := by
  obtain ⟨i, hi⟩ := hP.coverL _ ⟨z, ⟨hz, hn⟩, rfl⟩
  exact ⟨i, hi ▸ mem_connectedComponentIn ⟨hz, hn⟩⟩

theorem in_piece' {z : Sph} (hz : z ∈ half) (hn : z ∉ y.c.trace) : ∃ i, z ∈ (Q i).U := by
  obtain ⟨i, hi⟩ := hP.coverR _ ⟨z, ⟨hz, hn⟩, rfl⟩
  exact ⟨i, hi ▸ mem_connectedComponentIn ⟨hz, hn⟩⟩

include hφ in
/-- The value at the end of a component. -/
theorem bdry_pole (i : ι) : φ ((P i).F pole) = (Q i).F pole := by
  obtain ⟨s, hs⟩ := hP.left i
  obtain ⟨t, ht⟩ := hP.right i
  obtain ⟨_, _, c1⟩ := piece_chart hs
  obtain ⟨_, _, c2⟩ := piece_chart ht
  have lim : Tendsto (fun r : ℝ => realPt r) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨Lib.N8_2Arc.tendsto_realPt_atTop, Eventually.of_forall Lib.N9_8.realPt_mem_closure_half⟩
  have hp := Lib.N1_1.pole_mem_closure_half
  have l1 := (c1.1.2 pole hp).tendsto.comp lim
  have l2 := (c2.1.2 pole hp).tendsto.comp lim
  have l3 := (hφ.cont _ (piece_bdry hs hp pole_not_half)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l1,
    Eventually.of_forall fun r => piece_bdry hs (Lib.N9_8.realPt_mem_closure_half r) (real_not_half r)⟩)
  exact tendsto_nhds_unique l3 (l2.congr fun r => (hP.bdry i r).symm)

include hφ in
/-- **On the closure of a component the pasted map is the change of charts.** -/
theorem paste_piece (i : ι) {w : Sph} (hw : w ∈ closure half) : paste x φ P Q ((P i).F w) = (Q i).F w := by
  obtain ⟨s, hs⟩ := hP.left i
  by_cases h : w ∈ half
  · obtain ⟨_, _, c⟩ := piece_chart hs
    have hU : (P i).F w ∈ (P i).U := c.1.1.2.2.1.mapsTo h
    have hex : ∃ j, (P i).F w ∈ (P j).U := ⟨i, hU⟩
    have hj : hex.choose = i := disjL hP hex.choose_spec hU
    have hinv : InverseOn (P i).F half ((P i).F w) = w := by
      have := Classical.epsilon_spec (p := fun u => u ∈ half ∧ (P i).F u = (P i).F w) ⟨w, h, rfl⟩
      exact c.1.1.2.2.1.injOn this.1 h this.2
    rw [paste, ite_eq_right (piece_off hs hU), dite_eq_left hex, hj, hinv]
  · rw [paste_arcs (piece_bdry hs hw h)]
    rcases Lib.N53_1Fin.closure_half_cases hw with h' | rfl | ⟨r, rfl⟩
    · exact absurd h' h
    · exact bdry_pole hφ hP i
    · exact hP.bdry i r

include hx in
theorem cover : closure half = arcs x ∪ ⋃ i, (P i).F '' closure half := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset (arcs_sub hx) (iUnion_subset fun i => ?_))
  · by_cases h : z ∈ arcs x
    · exact Or.inl h
    have hh : z ∈ half := by
      rcases Lib.N53_1Fin.closure_half_cases hz with h' | rfl | ⟨r, rfl⟩
      · exact h'
      · exact absurd (Or.inr (Or.inl rfl)) h
      · exact absurd (Or.inr (Or.inr ⟨r, rfl⟩)) h
    obtain ⟨i, hi⟩ := in_piece hP hh fun h' => h (Or.inl h')
    obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    exact Or.inr (mem_iUnion.2 ⟨i, chart_closure c ▸ subset_closure hi⟩)
  · obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    rw [chart_closure c]
    exact closure_mono fun z hz => (piece_sub hs hz).1

include hx hy hφ in
/-- **The pasted map is continuous on the closed half-plane.** -/
theorem paste_continuous : ContinuousOn (paste x φ P Q) (closure half) := by
  let _ : MetricSpace Sph := Lib.CurveBorel.sphMetric
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [cover hx hP]
  have cl : ∀ i, (P i).F '' closure half = closure (P i).U := fun i => by
    obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    exact chart_closure c
  refine paste_cont (arcs_closed x) (fun i => cl i ▸ isClosed_closure) (hφ.cont.congr fun z hz => paste_arcs hz)
    (fun i => ?_) (fun i => ?_) (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨t, ht⟩ := hP.right i
    obtain ⟨_, _, c1⟩ := piece_chart hs
    obtain ⟨_, _, c2⟩ := piece_chart ht
    exact cont_image hK c1.1.2 (c2.1.2.congr fun w hw => paste_piece hφ hP i hw)
  · obtain ⟨s, hs⟩ := hP.left i
    exact ⟨_, mem_image_of_mem _ Lib.N1_1.pole_mem_closure_half, piece_bdry hs Lib.N1_1.pole_mem_closure_half pole_not_half⟩
  · refine (pieces_small hx hP.left hP.injL hε).subset fun i hi h => hi ?_
    rw [cl i]; exact h
  · refine (pieces_small hy hP.right hP.injR hε).subset fun i hi h => hi ?_
    obtain ⟨t, ht⟩ := hP.right i
    obtain ⟨_, _, c2⟩ := piece_chart ht
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [paste_piece hφ hP i hu, paste_piece hφ hP i hv]
    exact h _ (closure_chart c2 hu) _ (closure_chart c2 hv)

end MoT.S12E2
