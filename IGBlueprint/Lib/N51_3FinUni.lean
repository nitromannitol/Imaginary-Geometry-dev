import IGBlueprint.Lib.N51_3FinInl
import IGBlueprint.Lib.N36_2FinBlo
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 51.3: the curve visits each component without interruption

`Brs.uni`: the seeds of a component of the half-plane off the curve at the time `s` are visited one after the other, by `order_in` in one cell and by
`order_out` else. The visits of the seeds are dense.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

local notation "I" => unitInterval

/-- The block of a cell is the image of a filling with blocks. -/
def Good (C : Region) (b : Curve) : Prop := ∃ (f : SphereMap) (F : Curve) (φ : ℝ → ℝ), Extended f half C ∧ b = F.map f ∧ F.trace = closure half ∧
  Clocked (F.map f) (f ∘ F.run) φ ∧ StrictMonoOn φ I ∧ F.blocks half

namespace Brs

variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}
  {c : ℕ → Curve} {a : ℕ → ℝ} {z : SeedList} (h : Brs Z t C b X T S B e v c a z)
include h

theorem time {p : ℝ} (hp : p ∈ I) {i : ℕ} (hX : X.run p ∈ C i) : T p = t i :=
  ((h.flt.block i).2.2 p hp).2 ⟨csInf_le ⟨0, fun _ h' => h'.1.1⟩ ⟨hp, hX⟩, le_csSup ⟨1, fun _ h' => h'.1.2⟩ ⟨hp, hX⟩⟩

/-- In the block of a cell the component is in the cell. -/
theorem in_cell {s : ℝ} (hs : s ∈ I) {i : ℕ} (hT : T s = t i) (hn : pt (z i) ∉ Past X s) : Sv (Past X s) (pt (z i)) ⊆ C i := by
  have hcut : Past (c i) (a i) ⊆ Past X s := by
    refine ((h.sit i).past_sub ⟨(h.sit i).pos.le, le_rfl⟩).trans ?_
    rw [← h.pos i, ← hT]; exact h.flt.sup hs
  rw [sv_half (isClosed_past X s) (h.zh i) hn, h.cell i]
  show _ ⊆ connectedComponentIn (half \ ((c i).part 0 (a i)).trace) (pt (z i))
  rw [trace_past _ (h.sit i).mem]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right hcut)

/-- Before the block of a cell the cell is in the component. -/
theorem cell_in {s : ℝ} (hs : s ∈ I) {i : ℕ} (hT : T s < t i) (hn : pt (z i) ∉ Past X s) : C i ⊆ Sv (Past X s) (pt (z i)) := by
  rw [sv_half (isClosed_past X s) (h.zh i) hn]
  refine IsPreconnected.subset_connectedComponentIn ?_ (h.cmem i) fun x hx => ⟨h.csub i hx, ?_⟩
  · rw [h.cell i]; exact isPreconnected_connectedComponentIn
  · rintro ⟨p, hp, rfl⟩
    have hpI : p ∈ I := ⟨hp.1, hp.2.trans hs.2⟩
    have := h.flt.clock.2.1 hpI hs hp.2
    rw [h.time hpI hx] at this
    exact absurd hT (not_lt.2 this)

/-- **The seeds of a component are visited one after the other.** -/
theorem order (hsame : ∀ i j, t i = t j ↔ C i = C j) (hg : ∀ i, Good (C i) (b i)) (hlt : ∀ i, X.firstIn (C i) < X.lastIn (C i)) {s : ℝ} (hs : s ∈ I)
    {i j k : ℕ} (hni : pt (z i) ∉ Past X s) (hnk : pt (z k) ∉ Past X s) (hnj : pt (z j) ∉ Past X s)
    (hij : pt (z j) ∈ Sv (Past X s) (pt (z i))) {p q r : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I) (hp' : X.run p = pt (z i)) (hq' : X.run q = pt (z k))
    (hr' : X.run r = pt (z j)) (hsp : s ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) : pt (z k) ∈ Sv (Past X s) (pt (z i)) := by
  have Tp : T p = t i := h.time hp (hp' ▸ h.cmem i)
  have Tq : T q = t k := h.time hq (hq' ▸ h.cmem k)
  have Tr : T r = t j := h.time hr (hr' ▸ h.cmem j)
  have m1 : T s ≤ t i := Tp ▸ h.flt.clock.2.1 hs hp hsp
  have m2 : t i ≤ t k := Tp ▸ Tq ▸ h.flt.clock.2.1 hp hq hpq
  have m3 : t k ≤ t j := Tq ▸ Tr ▸ h.flt.clock.2.1 hq hr hqr
  have hP := isClosed_past X s
  have eV : Sv (Past X s) (pt (z i)) = Sv (Past X s) (pt (z j)) := sv_eq hP (h.zh i) hni (h.zh j) hnj hij (sv_self hP (h.zh j) hnj)
  rcases m1.lt_or_eq with h1 | h1
  · rcases m2.lt_or_eq with h2 | h2
    · rcases m3.lt_or_eq with h3 | h3
      · exact h.order_out hs hij h1 h2 h3
      · rw [eV]; exact h.cell_in hs (h1.trans (h2.trans_eq h3)) hnj ((hsame k j).1 h3 ▸ h.cmem k)
    · exact h.cell_in hs h1 hni ((hsame k i).1 h2.symm ▸ h.cmem k)
  · have h4 : t j = t i := h.same j i (h.in_cell hs h1 hni hij)
    have h5 : t k = t i := le_antisymm (m3.trans h4.le) m2
    obtain ⟨f, F, φ, g1, g2, g3, g4, g5, g6⟩ := hg i
    exact h.order_in hs h1 hni hnk hij ((hsame k i).1 h5 ▸ h.cmem k) g1 g2 g3 g4 g5 g6 (hlt i) hp hq hr hp' hq' hr' (Or.inl ⟨hpq, hqr⟩)

/-- **Each component is visited without interruption.** -/
theorem uni (hsame : ∀ i j, t i = t j ↔ C i = C j) (hg : ∀ i, Good (C i) (b i)) (hlt : ∀ i, X.firstIn (C i) < X.lastIn (C i)) (hX : X.denseVisits z) :
    N36_2Fin.Uni X := by
  rintro s hs - V ⟨x, hx, rfl⟩
  have hP := isClosed_past X s
  rw [show X.remaining half s = half \ Past X s by show half \ (X.part 0 s).trace = _; rw [trace_past X hs]] at hx ⊢
  rw [← sv_half hP hx.1 hx.2]
  set V := Sv (Past X s) x with hV
  have hVo : IsOpen V := sv_open hP hx.1 hx.2
  have hrun := N17_2Window.continuous_run X
  refine ⟨fun α hα γ hγ β hβ => ?_⟩
  by_contra hn
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := {t : I | X.run t ∈ V})).isOpen_compl β hn
  have dαβ : (α : ℝ) ≤ β - δ := by
    by_contra! h1
    refine hb (?_ : α ∈ _) hα
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [show (α : ℝ) ≤ β from hβ.1]⟩
  have dβγ : (β : ℝ) + δ ≤ γ := by
    by_contra! h1
    refine hb (?_ : γ ∈ _) hγ
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [show (β : ℝ) ≤ γ from hβ.2], by linarith⟩
  -- a visited seed in `V` near a time
  have seed : ∀ (O : Set ℝ) (α : I), IsOpen O → (α : ℝ) ∈ O → α ∈ closure {t : I | X.run t ∈ V} → ∃ i, X.firstTime {pt (z i)} ∈ O ∧ pt (z i) ∈ V := by
    intro O α hO hαO hα
    obtain ⟨α', h1, h2⟩ := mem_closure_iff.1 hα _ (hO.preimage continuous_subtype_val) hαO
    obtain ⟨_, ⟨h3, h4⟩, i, rfl⟩ := mem_closure_iff.1 (hX.2 α'.2) _ (hO.inter (hVo.preimage hrun)) ⟨h1, h2⟩
    refine ⟨i, h3, ?_⟩
    have := N44_1Fin.Cod.visit_run hX i
    rw [← this]; exact h4
  obtain ⟨i, hi, hiV⟩ := seed (Iio (β - δ/2)) α isOpen_Iio (by show (α : ℝ) < _; linarith) hα
  obtain ⟨j, hj, hjV⟩ := seed (Ioi (β + δ/2)) γ isOpen_Ioi (by show _ < (γ : ℝ); linarith) hγ
  obtain ⟨_, ⟨hk1, hk2⟩, k, rfl⟩ := mem_closure_iff.1 (hX.2 β.2) (Ioo (β - δ/2) (β + δ/2)) isOpen_Ioo ⟨by linarith, by linarith⟩
  have mi := N44_1Fin.Cod.visit_mem X (z i)
  have mj := N44_1Fin.Cod.visit_mem X (z j)
  have mk := N44_1Fin.Cod.visit_mem X (z k)
  have ri := N44_1Fin.Cod.visit_run hX i
  have rj := N44_1Fin.Cod.visit_run hX j
  have rk := N44_1Fin.Cod.visit_run hX k
  have hkV : pt (z k) ∉ V := fun h' => by
    refine hb (?_ : (⟨_, mk⟩ : I) ∈ _) (subset_closure (show X.run _ ∈ V by rw [rk]; exact h'))
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have ni : pt (z i) ∉ Past X s := (sv_sub hP hx.1 hx.2 hiV).2
  have nj : pt (z j) ∉ Past X s := (sv_sub hP hx.1 hx.2 hjV).2
  have hsi : s ≤ X.firstTime {pt (z i)} := by
    by_contra! h1; exact ni ⟨_, ⟨mi.1, h1.le⟩, ri⟩
  have hi' : X.firstTime {pt (z i)} < β - δ/2 := hi
  have hj' : β + δ/2 < X.firstTime {pt (z j)} := hj
  have nk : pt (z k) ∉ Past X s := by
    rintro ⟨q, hq, e'⟩
    have := (hX.1 k).unique (y₁ := q) (y₂ := X.firstTime {pt (z k)}) ⟨⟨hq.1, hq.2.trans hs.2⟩, e'⟩ ⟨mk, rk⟩
    linarith [hq.2]
  have eV : V = Sv (Past X s) (pt (z i)) := sv_eq hP hx.1 hx.2 (h.zh i) ni hiV (sv_self hP (h.zh i) ni)
  refine hkV ?_
  rw [eV] at hjV ⊢
  exact h.order hsame hg hlt hs ni nk nj hjV mi mk mj ri rk rj hsi (by linarith) (by linarith)

end Brs

end IGBlueprint.Lib.N51_3Fin
