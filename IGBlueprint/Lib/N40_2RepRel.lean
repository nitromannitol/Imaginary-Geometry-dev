import IGBlueprint.Lib.N40_2RepDefs
import IGBlueprint.Lib.N40_2RepTurnA
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Node 40.2, repaired form: two held rays which agree up to a turn

`Agr m T c c'`: up to the time `T` the ray and the words of `c'` are those of `c`, turned by the integer `m`.
`atExit_eq`: then both show the same data at the exit from a window, if the exit is not after `T`. `Settled`: in addition no
later change can alter the data up to `T`; `Settled.step`: this is preserved by every valid change.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g g' : PlaneField} {m : ℤ} {T : ℝ} {c c' : HeldRay} {V : Window}

structure Agr (m : ℤ) (T : ℝ) (c c' : HeldRay) : Prop where
  ray : SamePast c'.e (c.e.addIndex (-m)) T
  marks : ∀ r ≤ T, c'.marks r = tw (2 * π * m) (c.marks r)

theorem Agr.exit (h : Agr m T c c') (hl : Leaves V c.e) (hT : c.e.exitTime V ≤ T) : c'.e.exitTime V = c.e.exitTime V :=
  exitTime_congr (a := c.e.addIndex (-m)) h.ray.symm hl hT

theorem index_congr {a b : PlaneRay} {t : ℝ} (h : a.U t = b.U t) : a.index t = b.index t := by
  unfold PlaneRay.index; rw [h]

theorem noLift_congr {a b : PlaneRay} {t : ℝ} (h : SamePast a b t) : a.noLift t = b.noLift t := by
  have h1 : ∀ s, min t s ∈ Iic t := fun s => mem_Iic.2 (min_le_left _ _)
  have h2 : ∀ s, min s t ∈ Iic t := fun s => mem_Iic.2 (min_le_right _ _)
  unfold PlaneRay.noLift
  rw [h.U (mem_Iic.2 le_rfl)]
  simp only [PlaneRay.mk.injEq]
  exact ⟨funext fun s => by rw [h.U (h2 s)], funext fun s => h.X (h1 s), funext fun s => h.η (h1 s)⟩

theorem noLift_addIndex (a : PlaneRay) (n : ℤ) (t : ℝ) : (a.addIndex n).noLift t = a.noLift t := by
  have h1 : fracTurn (a.U t + n * fullTurn) = fracTurn (a.U t) := by
    unfold fracTurn cis fullTurn
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast; ring
  unfold PlaneRay.noLift PlaneRay.addIndex
  simp only [PlaneRay.mk.injEq, and_true]
  exact funext fun s => by rw [h1]; ring

/-- **The data at the exit do not see the turn.** -/
theorem atExit_eq (h : Agr m T c c') (hl : Leaves V c.e) (hT : c.e.exitTime V ≤ T)
    (hs : c'.stages.filter (fun i => decide (i.2 ≤ c.e.exitTime V)) =
      c.stages.filter (fun i => decide (i.2 ≤ c.e.exitTime V))) : c'.atExit V = c.atExit V := by
  set t := c.e.exitTime V with ht
  have h1 := h.ray.mono hT
  have hi : c'.e.index t = c.e.index t + -m := (index_congr (h1.U (mem_Iic.2 le_rfl))).trans (N26_1Fin.index_addIndex ..)
  have hm (r : ℝ) : c'.marks (min r t) = tw (2 * π * m) (c.marks (min r t)) := h.marks _ ((min_le_right _ _).trans hT)
  have e1 (x : ℝ) : x + 2 * π * m + ((c.e.index t + -m : ℤ) : ℝ) * fullTurn = x + (c.e.index t : ℝ) * fullTurn := by
    unfold fullTurn; push_cast; ring
  unfold HeldRay.atExit HeldRay.observedTo
  simp only [h.exit hl hT, ← ht]
  refine Prod.ext rfl (Prod.ext ((noLift_congr h1).trans (noLift_addIndex _ _ _)) (Prod.ext hs (funext fun r => ?_)))
  simp only [hm, hi]
  refine Prod.ext (e1 _) ?_
  simp only [tw, List.map_map]
  congr 1
  funext x
  exact Prod.ext (e1 _) rfl

/-! ### No later change matters -/

/-- The held ray is finished up to the time `T`. -/
def Past (T : ℝ) (c : HeldRay) : Prop := c.done = true ∨ ∃ i ∈ c.stages, T < i.2

/-- The next step does not alter the data up to `T`. -/
def Late (T : ℝ) (i : PlaneStop × ℝ) (c : HeldRay) : Prop :=
  c.done = true ∨ ∀ t, i.1 c.stages c.e = some t → T < t

theorem Past.late {i : PlaneStop × ℝ} (hi : i.1.valid) (h : Past T c) : Late T i c := by
  rcases h with h | ⟨k, hk, hTk⟩
  · exact Or.inl h
  · exact Or.inr fun t e => hTk.trans (hi.2.1 _ _ _ e k hk)

theorem Late.step {i : PlaneStop × ℝ} (h : Late T i c) :
    Past T (stepF F p g c i) ∧ SamePast (stepF F p g c i).e c.e T ∧ (∀ r ≤ T, (stepF F p g c i).marks r = c.marks r) ∧
      (stepF F p g c i).stages.filter (fun k => decide (k.2 ≤ T)) = c.stages.filter (fun k => decide (k.2 ≤ T)) := by
  have hrefl : SamePast c.e c.e T := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases hd : c.done with _ | _
  swap
  · have e : stepF F p g c i = c := ite_eq_left hd
    rw [e]; exact ⟨Or.inl hd, hrefl, fun _ _ => rfl, rfl⟩
  rcases e : i.1 c.stages c.e with _ | t
  · have e1 : stepF F p g c i = {c with done := true} := by unfold stepF; rw [hd]; simp [e]
    rw [e1]; exact ⟨Or.inl rfl, hrefl, fun _ _ => rfl, rfl⟩
  · have e1 : stepF F p g c i = changeF F c p g t i.2 := by unfold stepF; rw [hd]; simp [e]
    rw [e1]
    have hT : T < t := h.resolve_left (by rw [hd]; simp) t e
    have hlt {r : ℝ} (hr : r ≤ T) : r < t := hr.trans_lt hT
    refine ⟨Or.inr ⟨(c.angle, t), List.mem_append_right _ (List.mem_singleton.2 rfl), hT⟩,
      ⟨fun _ hr => ite_eq_left (hlt hr), fun _ hr => ite_eq_left (hlt hr), fun _ hr => ite_eq_left (hlt hr)⟩,
      fun _ hr => ite_eq_left (hlt hr), ?_⟩
    show (c.stages ++ [(c.angle, t)]).filter _ = _
    rw [List.filter_append]
    simp [hT]

/-- The two held rays agree up to `T`, and they are finished up to `T`. -/
structure Settled (m : ℤ) (T : ℝ) (c c' : HeldRay) : Prop where
  agr : Agr m T c c'
  stages : c'.stages.filter (fun k => decide (k.2 ≤ T)) = c.stages.filter (fun k => decide (k.2 ≤ T))
  left : Past T c
  right : Past T c'

theorem addIndex_congr {a b : PlaneRay} (h : SamePast a b T) (n : ℤ) : SamePast (a.addIndex n) (b.addIndex n) T :=
  ⟨fun r hr => congrArg (· + (n : ℝ) * fullTurn) (h.U hr), h.X, h.η⟩

/-- Two held rays which agree up to `T` and whose next change is later are settled after the step. -/
theorem Agr.settle {i : PlaneStop × ℝ} (h : Agr m T c c')
    (hs : c'.stages.filter (fun k => decide (k.2 ≤ T)) = c.stages.filter (fun k => decide (k.2 ≤ T)))
    (hl : Late T i c) (hl' : Late T i c') :
    Settled m T (stepF F p g c i) (stepF F p g' c' i) ∧ SamePast (stepF F p g c i).e c.e T := by
  obtain ⟨a1, a2, a3, a4⟩ := hl.step (F := F) (p := p) (g := g)
  obtain ⟨b1, b2, b3, b4⟩ := hl'.step (F := F) (p := p) (g := g')
  have hr := addIndex_congr a2.symm (-m)
  refine ⟨⟨⟨⟨fun _ h1 => ?_, fun _ h1 => ?_, fun _ h1 => ?_⟩, fun r h1 => ?_⟩, ?_, a1, b1⟩, a2⟩
  · rw [b2.U h1, h.ray.U h1, hr.U h1]
  · rw [b2.X h1, h.ray.X h1, hr.X h1]
  · rw [b2.η h1, h.ray.η h1, hr.η h1]
  · rw [b3 r h1, h.marks r h1, a3 r h1]
  · rw [b4, hs, a4]

theorem Settled.step {i : PlaneStop × ℝ} (hi : i.1.valid) (h : Settled m T c c') :
    Settled m T (stepF F p g c i) (stepF F p g' c' i) ∧ SamePast (stepF F p g c i).e c.e T :=
  h.agr.settle h.stages (h.left.late hi) (h.right.late hi)

theorem Settled.run {L : List (PlaneStop × ℝ)} (hL : ∀ i ∈ L, i.1.valid) :
    ∀ {c c' : HeldRay}, Settled m T c c' → Settled m T (L.foldl (stepF F p g) c) (L.foldl (stepF F p g') c') ∧
      SamePast (L.foldl (stepF F p g) c).e c.e T := by
  induction L with
  | nil => exact fun h => ⟨h, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons i L ih =>
    intro c c' h
    obtain ⟨h1, h2⟩ := h.step (F := F) (p := p) (g := g) (g' := g') (hL i List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h1
    exact ⟨h3, ⟨h4.U.trans h2.U, h4.X.trans h2.X, h4.η.trans h2.η⟩⟩

/-- **A stop occurs at the same time on both rays, if it occurs before `T` on one of them.** -/
theorem stop_sync {S : PlaneStop} (hS : S.valid) {l : Instructions} {a b : PlaneRay} (h : SamePast b (a.addIndex (-m)) T)
    {t : ℝ} (ht : t ≤ T) : S l a = some t ↔ S l b = some t := by
  have hp : ∀ s ≤ T, a.past s = b.past s := fun s hs => by
    funext r
    have h1 : min r s ∈ Iic T := (min_le_right _ _).trans hs
    have h2 : cis (a.U (min r s) + ((-m : ℤ) : ℝ) * fullTurn) = cis (a.U (min r s)) := by
      unfold cis fullTurn
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
      push_cast; ring
    show (cis (a.U _), a.X _, a.η _) = (cis (b.U _), b.X _, b.η _)
    rw [h.U h1, h.X h1, h.η h1]
    show _ = (cis (a.U _ + _), _, _)
    rw [h2]; rfl
  have key : ∀ {x y : PlaneRay}, (∀ s ≤ T, x.past s = y.past s) → S l x = some t → S l y = some t := fun {x y} hxy hx => by
    obtain ⟨t', h1, h2⟩ := (hS.2.2 l x y t (hxy t ht)).1 ⟨t, le_rfl, hx⟩
    obtain ⟨t'', h3, h4⟩ := (hS.2.2 l x y t' (hxy t' (h1.trans ht))).2 ⟨t', le_rfl, h2⟩
    have h5 : t'' = t := Option.some.inj (h4.symm.trans hx)
    have h6 : t' = t := le_antisymm h1 (h5 ▸ h3)
    rw [← h6]; exact h2
  exact ⟨key hp, key fun s hs => (hp s hs).symm⟩

end IGBlueprint.Lib.N40_2Rep
