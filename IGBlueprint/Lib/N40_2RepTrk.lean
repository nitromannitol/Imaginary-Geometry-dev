import IGBlueprint.Lib.N40_2RepInv

/-!
# Node 40.2, repaired form: the pairs along a whole run

`Trk B L S j θ x`: the pair `x` and all pairs which come from it by the changes in the list `L` avoid the sets `B S j`.
`nul_trk`: if every `B S j` is null, then the pairs without this property form a null set. So the induction over the changes
takes place on the null sets, and the statements about the run of one field are pointwise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ θ' K : ℝ}
  {c : HeldRay} {x : St × DiskField}

/-- The function and the set which read a plane stop. -/
def rdH (T : PlaneStop) (hT : T.valid) : Instructions × Crd → ℝ := (stop_read hT.1).choose
def rdE (T : PlaneStop) (hT : T.valid) : Set (Instructions × Crd) := (stop_read hT.1).choose_spec.choose

theorem reads (T : PlaneStop) (hT : T.valid) : Reads T (rdH T hT) (rdE T hT) :=
  ⟨(stop_read hT.1).choose_spec.choose_spec.1, (stop_read hT.1).choose_spec.choose_spec.2.1,
    (stop_read hT.1).choose_spec.choose_spec.2.2⟩

/-- A change with a valid stop and a strict angle. -/
abbrev Chg := {i : PlaneStop × ℝ // PlaneStop.valid i.1 ∧ i.2 ∈ strictAngles}

/-- The pair after the change `i`, cut off at `n`. -/
def nxP (F : CircleWord → DiskField → Radial) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (i : Chg) (n : ℕ)
    (x : St × DiskField) : St × DiskField :=
  (nxS F (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) S j n p θ i.1.2 x, nxB F (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j n p θ i.1.2 x)

/-- The pairs along the changes `L` avoid the sets `B`. -/
def Trk (F : CircleWord → DiskField → Radial) (p : Seed) (B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)) :
    List Chg → List (ℝ × ℤ) → ℕ → ℝ → St × DiskField → Prop
  | [], S, j, _, x => x ∉ B S j
  | i :: L, S, j, θ, x => x ∉ B S j ∧ ∀ n, Trk F p B L (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (nxP F p S j θ i n x)

theorem Trk.here {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} {L : List Chg} (h : Trk F p B L S j θ x) : x ∉ B S j := by
  cases L with
  | nil => exact h
  | cons i L => exact h.1

theorem Nul.union {N M : Set (St × DiskField)} (h : Nul p S j N) (h' : Nul p S j M) : Nul p S j (N ∪ M) :=
  ⟨h.1.union h'.1, fun y hy => by filter_upwards [h.2 y hy, h'.2 y hy] with b h1 h2 h3 using h3.elim h1 h2⟩

theorem Nul.iUnion {ι : Type} [Countable ι] {N : ι → Set (St × DiskField)} (h : ∀ i, Nul p S j (N i)) :
    Nul p S j (⋃ i, N i) :=
  ⟨MeasurableSet.iUnion fun i => (h i).1, fun y hy => by
    filter_upwards [ae_all_iff.2 fun i => (h i).2 y hy] with b h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exact h1 i hi⟩

/-- **The pairs with a bad continuation form a null set.** -/
theorem nul_trk (hF : Choice p F) (hp : p.sector K) {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}
    (hB : ∀ S j θ, Stage p S j θ → Nul p S j (B S j)) (L : List Chg) :
    ∀ S j θ, Stage p S j θ → ∃ N, Nul p S j N ∧ ∀ x ∉ N, Trk F p B L S j θ x := by
  induction L with
  | nil => exact fun S j θ hs => ⟨_, hB S j θ hs, fun x hx => hx⟩
  | cons i L ih =>
    intro S j θ hs
    obtain ⟨N, hN, h1⟩ := ih _ _ _ (hs.next i.2.2)
    refine ⟨B S j ∪ ⋃ n : ℕ, nxP F p S j θ i n ⁻¹' N, (hB S j θ hs).union (Nul.iUnion fun n =>
      step_null i.2.1 (reads _ i.2.1) hF hp hs i.1.2 n hN), fun x hx => ?_⟩
    rw [mem_union, not_or, mem_iUnion, not_exists] at hx
    exact ⟨hx.1, fun n => h1 _ (hx.2 n)⟩

/-- The sets which are needed for the run of one field: irregular paths and centres which are not filled. -/
def fillN (p : Seed) : Set (St × DiskField) := (exists_fillset p).choose

theorem Ok.of_not {B : Set (St × DiskField)} (h1 : badF F S j ∪ fillN p ⊆ B) (hx : x ∉ B) (hS : shape x.1.2.2.2.2 = S) :
    Ok F S j x := by
  have h2 : x ∉ badF F S j ∪ fillN p := fun h => hx (h1 h)
  rw [mem_union, not_or] at h2
  obtain ⟨g1, g2, g3⟩ := not_not.1 h2.1
  exact ⟨from_of hS g1 g2 g3, (exists_fillset p).choose_spec.2 x.1 x.2 h2.2⟩

/-- **The change of the held ray is the change of the pair.** -/
theorem Inv.change (h : Inv F p g S j θ c x) (hs : Stage p S j θ) (i : Chg) {t : ℝ} (ht : i.1.1 c.stages c.e = some t)
    (hlt : x.1.2.2.1 < t) {n : ℕ} (hn : t ≤ x.1.2.2.1 + n) {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}
    (hB : ∀ S j, badF F S j ∪ fillN p ⊆ B S j)
    (hx : nxP F p S j θ i n x ∉ B (turnS S (dlt p θ i.1.2)) (j + 1)) :
    ∃ v : ℝ≥0, x.1.2.2.1 + v = t ∧
      (nxP F p S j θ i n x).1 = nxt S j (dlt p θ i.1.2) θ x.1 (rd F x) v ∧
      (nxP F p S j θ i n x).2 = shift ((rd F x).rechart p.a p.σ p.b v x.2) ((i.1.2 - θ) * p.σ) ∧
      Inv F p g (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (changeF F c p g t i.1.2) (nxP F p S j θ i n x) := by
  have hr := reads _ i.2.1
  have hp : pth F x = rd F x := radC_of_mem h.ok.frm.reg.cont
  have ht' : i.1.1 x.1.2.2.2.1 (glued j c.e x.1.2.2.1 (rd F x)) = some t := by rw [h.ext, ← h.stages]; exact ht
  have h1 := stopT_eq hr h.held hs.shp.lt h.ok.frm ht' hlt hn
  have e1 : (nxP F p S j θ i n x).1 = nxt S j (dlt p θ i.1.2) θ x.1 (rd F x)
      (stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j n x.1 (rd F x)) := by
    show nxS _ _ _ _ _ _ _ _ _ _ = _
    unfold nxS tim; rw [hp]
  have e2 : (nxP F p S j θ i n x).2 = shift ((rd F x).rechart p.a p.σ p.b
      (stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j n x.1 (rd F x)) x.2) ((i.1.2 - θ) * p.σ) := by
    show nxB _ _ _ _ _ _ _ _ _ = _
    unfold nxB tim; rw [hp]
  have hn' := h.held_next hs e1
  have h3 := h.step hs e1 e2 (Ok.of_not (hB _ _) hx hn'.shp)
  rw [h1] at h3
  exact ⟨_, h1, e1, e2, h3⟩

/-! ### The run of one field -/

/-- The steps of the run along a list of valid changes. -/
def runL (F : CircleWord → DiskField → Radial) (p : Seed) (g : PlaneField) (L : List Chg) (c : HeldRay) : HeldRay :=
  (L.map Subtype.val).foldl (stepF F p g) c

theorem runL_cons (i : Chg) (L : List Chg) : runL F p g (i :: L) c = runL F p g L (stepF F p g c i.1) := rfl

theorem runL_done (L : List Chg) (h : c.done = true) : runL F p g L c = c := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [runL_cons, show stepF F p g c i.1 = c from ite_eq_left h]; exact ih

theorem step_none (i : Chg) (hd : c.done = false) (h : i.1.1 c.stages c.e = none) :
    stepF F p g c i.1 = {c with done := true} := by
  unfold stepF; rw [hd]; simp [h]

theorem step_some (i : Chg) (hd : c.done = false) {t : ℝ} (h : i.1.1 c.stages c.e = some t) :
    stepF F p g c i.1 = changeF F c p g t i.1.2 := by
  unfold stepF; rw [hd]; simp [h]

theorem Inv.done (h : Inv F p g S j θ c x) : Inv F p g S j θ {c with done := true} x :=
  ⟨h.held, h.ok, h.ext, h.fld, h.stages, h.len, h.angle, h.marks⟩

/-- Every word of the held ray is legal with the total weight of the seed. -/
def MarksOk (p : Seed) (c : HeldRay) : Prop := ∀ t, (c.marks t).legal ∧ (c.marks t).total = p.ρ

/-- The words after the time of the pair. -/
theorem Inv.marks_ok (h : Inv F p g S j θ c x) (hs : Stage p S j θ) (hp : p.sector K) {t : ℝ} (ht : x.1.2.2.1 ≤ t) :
    (c.marks t).legal ∧ (c.marks t).total = p.ρ := by
  have h1 := h.marks (t - x.1.2.2.1).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ht), add_sub_cancel, atCut_eq_wd h.held.shp] at h1
  rw [h1]
  exact ⟨(hs.strict hp (shape_wd _ _) (h.ok.frm.reg.ord _)).legal, hs.shp.total (shape_wd _ _)⟩

/-- **The held ray at the end is described by a pair.** The first change occurs after the time of the given pair. -/
theorem run_inv (hp : p.sector K) {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} (hB : ∀ S j, badF F S j ∪ fillN p ⊆ B S j) (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (c : HeldRay) (x : St × DiskField), Stage p S j θ → Inv F p g S j θ c x →
      MarksOk p c → c.done = false → Trk F p B L S j θ x → (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → x.1.2.2.1 < t) →
      ∃ S' j' θ' x', Stage p S' j' θ' ∧ Inv F p g S' j' θ' (runL F p g L c) x' ∧ MarksOk p (runL F p g L c) := by
  induction L with
  | nil => exact fun S j θ c x hs h hm _ _ _ => ⟨S, j, θ, x, hs, h, hm⟩
  | cons i L ih =>
    intro S j θ c x hs h hm hd ht hlt
    rw [runL_cons]
    rcases e : i.1.1 c.stages c.e with _ | t
    · rw [step_none i hd e, runL_done L rfl]
      exact ⟨S, j, θ, x, hs, h.done, hm⟩
    · rw [step_some i hd e]
      have h1 := hlt i rfl t e
      obtain ⟨n, hn⟩ := exists_nat_ge (t - x.1.2.2.1)
      obtain ⟨v, hv, e1, -, h2⟩ := h.change hs i e h1 (n := n) (by linarith) hB (ht.2 n).here
      have hsv : (nxP F p S j θ i n x).1.2.2.1 = t := by rw [e1]; exact hv
      have hm' : MarksOk p (changeF F c p g t i.1.2) := fun r => by
        rcases lt_or_ge r t with hr | hr
        · rw [show (changeF F c p g t i.1.2).marks r = c.marks r from ite_eq_left hr]; exact hm r
        · exact h2.marks_ok (hs.next i.2.2) hp (hsv.trans_le hr)
      refine ih _ _ _ _ _ (hs.next i.2.2) h2 hm' rfl (ht.2 n) fun k _ s hks => ?_
      refine k.2.1.2.1 _ _ _ hks (θ, (nxP F p S j θ i n x).1.2.2.1) ?_
      rw [h2.stages, e1]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

end IGBlueprint.Lib.N40_2Rep
