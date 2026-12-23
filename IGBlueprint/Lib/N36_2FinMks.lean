import IGBlueprint.Lib.N36_2FinLnk

/-!
# Node 36.2, step `BlockStep`: the visits of the marks

`single_of_cvx`: a region with a convex set of visits is a single block. `Lnk.region`: the visits of a region are read from the future
path. `marks`: the clauses of `BlockStep` about the marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- **A region with a convex set of visits is a single block.** -/
theorem single_of_cvx {A : Curve} {W : Set Sph} (hW : W ⊆ A.trace) (hn : W.Nonempty) (h : Cvx {s : I | A.run s ∈ W}) :
    A.singleBlock W := by
  have hS : A.inRegion W ⊆ I := fun t ht => ht.1
  have hne : (A.inRegion W).Nonempty := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨t, ht, rfl⟩ := hW hx
    exact ⟨t, ht, hx⟩
  have he : (Subtype.val ⁻¹' A.inRegion W : Set I) = {s : I | A.run s ∈ W} := by
    ext s; exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩
  have hc : closure (A.inRegion W) = Icc (A.firstIn W) (A.lastIn W) := Cvx.closure_eq hS hne (by rw [he]; exact h)
  have hb : BddBelow (A.inRegion W) := bddBelow_Icc.mono hS
  have hb' : BddAbove (A.inRegion W) := bddAbove_Icc.mono hS
  refine ⟨hne, hc, ?_⟩
  have h0 : 0 ≤ A.firstIn W := le_csInf hne fun t ht => ht.1.1
  have h1 : A.lastIn W ≤ 1 := csSup_le hne fun t ht => ht.1.2
  have h2 : A.firstIn W ≤ A.lastIn W := (csInf_le hb hne.some_mem).trans (le_csSup hb' hne.some_mem)
  have h3 : (A.inBlock W).trace = A.run '' Icc (A.firstIn W) (A.lastIn W) := N15_1.trace_part A h0 h2 h1
  rw [h3]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [← hc] at ht
    exact map_mem_closure (cont A) ht fun s hs => hs.2
  · refine closure_minimal (fun x hx => ?_) (isCompact_Icc.image (cont A)).isClosed
    obtain ⟨t, ht, rfl⟩ := hW hx
    exact ⟨t, ⟨csInf_le hb ⟨ht, hx⟩, le_csSup hb' ⟨ht, hx⟩⟩, rfl⟩

namespace Lnk

variable {A : Curve} {f : SphereMap} {E : ℝ → Sph} {V : Set Sph} {g : I → I}

theorem run_mem (h : Lnk A f E V g) (s : I) : A.run s ∈ closure half := h.trace ▸ ⟨s, s.2, rfl⟩

theorem run_iff (h : Lnk A f E V g) {x : Sph} (hx : x ∈ half) (s : I) : A.run s = x ↔ E (g s) = f x := by
  rw [← h.eq]
  refine ⟨congrArg f, fun e => ?_⟩
  exact h.bij.injOn (h.bd _ (h.run_mem s) (e ▸ h.bij.mapsTo hx)) hx e

theorem mem_iff (h : Lnk A f E V g) {W : Set Sph} (hW : W ⊆ half) (s : I) : A.run s ∈ W ↔ E (g s) ∈ f '' W := by
  constructor
  · exact fun hs => ⟨_, hs, h.eq s⟩
  · rintro ⟨x, hx, e⟩
    rwa [(h.run_iff (hW hx) s).2 e.symm]

theorem hit (h : Lnk A f E V g) {x : Sph} (hx : x ∈ half) {u : I} (hu : E u = f x) : ∃ s, g s = u ∧ A.run s = x := by
  obtain ⟨s, rfl⟩ := h.ran u (hu ▸ h.bij.mapsTo hx)
  exact ⟨s, rfl, (h.run_iff hx s).2 hu⟩

/-- **The visits of a region.** -/
theorem region (h : Lnk A f E V g) {W : Set Sph} (hW : W ⊆ half) (hc : Cvx {u : I | E u ∈ f '' W}) : Cvx {s : I | A.run s ∈ W} := by
  refine Cvx.preimage h.cont h.mono ?_
  have : g '' {s : I | A.run s ∈ W} = {u : I | E u ∈ f '' W} := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (h.mem_iff hW s).1 hs
    · rintro ⟨x, hx, e⟩
      obtain ⟨s, rfl, hs⟩ := h.hit (hW hx) e.symm
      exact ⟨s, by show A.run s ∈ W; rw [hs]; exact hx, rfl⟩
  rwa [this]

/-- The visits of the open half-plane are dense in time. -/
theorem dns (h : Lnk A f E V g) {s₁ s₂ : I} (hs : s₁ < s₂) : ∃ s, s₁ < s ∧ s < s₂ ∧ A.run s ∈ half := by
  obtain ⟨s, h1, h2⟩ := exists_between hs
  obtain ⟨u, ⟨h3, h4⟩, hu⟩ := mem_closure_iff.1 (h.ends s) (Ioo (g s₁) (g s₂)) isOpen_Ioo ⟨h.mono h1, h.mono h2⟩
  obtain ⟨t, rfl⟩ := h.ran u hu
  exact ⟨t, h.mono.lt_iff_lt.1 h3, h.mono.lt_iff_lt.1 h4, h.bd _ (h.run_mem t) (by rw [h.eq]; exact hu)⟩

end Lnk

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens}

theorem eta_iff (G : Geo k q L R c) (m : ℕ) (t : ℝ) : c.η t = q m ↔ t = c.through (q m) := by
  obtain ⟨_, _, _, F, _, _⟩ := G.world
  exact ⟨fun h => F.once _ (mem_range_self m) t h, fun h => h ▸ F.thru.val _ (mem_range_self m)⟩

theorem time_dense (G : Geo k q L R c) {s t : ℝ} (h : s < t) : ∃ m, c.through (q m) ∈ Ioo s t := by
  obtain ⟨_, _, _, F, _, _⟩ := G.world
  obtain ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, h1⟩ := F.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨m, h1⟩

theorem site (hS : Sites q u) (m : ℕ) : Sites q (q m) := ⟨hS.dense, hS.dy, mem_range_self m⟩

/-- A mark in a disk of the future is visited later. -/
theorem later (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right) (h : q m ∈ points (l.window (q i))) :
    c.through (q i) < c.through (q m) := by
  obtain ⟨x, -, hx⟩ := G.prj_comp i hl
  exact (G.prj_act (site hS m) i).2 (connectedComponentIn_subset _ _ (hx ▸ h))

/-- The clock value of a mark. -/
def um (c : Contour) (z w : ℂ) : ℝ := usr (c.through w - c.through z)

theorem usr_lt {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : usr s < usr t := by
  rw [← inv_lt_iff (usr_mem hs).2 (usr_mem (hs.trans h.le)).2, usr_inv hs, usr_inv (hs.trans h.le)]
  exact h

theorem usr_lt_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : usr s < usr t ↔ s < t := by
  rw [← inv_lt_iff (usr_mem hs).2 (usr_mem ht).2, usr_inv hs, usr_inv ht]

/-- The future path is at a mark at its time only. -/
theorem fw_iff (G : Geo k q L R c) (h : c.through (q i) < c.through (q m)) (v : I) :
    fw c (q i) v = pt (q m) ↔ (v : ℝ) = um c (q i) (q m) := by
  constructor
  · intro e
    have hv : (v : ℝ) < 1 := by
      refine lt_of_le_of_ne v.2.2 fun h1 => ?_
      rw [h1, fw_one] at e
      exact OnePoint.coe_ne_infty _ e.symm
    rw [fw_lt hv] at e
    have h1 := (eta_iff G m _).1 (OnePoint.coe_injective e)
    unfold um
    rw [← h1, add_sub_cancel_left, inv_usr hv]
  · intro e
    rw [e]
    unfold um
    rw [fw_usr h.le, (eta_iff G m _).2 rfl]

end IGBlueprint.Lib.N36_2Fin
