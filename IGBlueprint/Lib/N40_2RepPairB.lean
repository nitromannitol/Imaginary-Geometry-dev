import IGBlueprint.Lib.N40_2RepPair

/-!
# Node 40.2, repaired form: the runs of a field and of its slide agree until the exit

`Same.step`: a change before the exit from `V` occurs on both held rays at the same time, and the new pairs are twins again.
`pair_run`: at the end of the runs both show the same data at the exit from `V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c c' : HeldRay} {x : St × DiskField} {f : ℂ → ℝ} {Θ : St → DiskField} {m : ℤ}
  {V : Window} {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}

/-- What the null sets contain. -/
structure Covers (F : CircleWord → DiskField → Radial) (p : Seed) (f : ℂ → ℝ) (Θ : St → DiskField) (m : ℤ)
    (B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)) : Prop where
  ok : ∀ S j, badF F S j ∪ fillN p ⊆ B S j
  loose : ∀ S j, loose F p S j (tsupport f) m Θ ⊆ B S j

/-- `Θ` reads the function in the chart. -/
def Lifts (f : ℂ → ℝ) (Θ : St → DiskField) : Prop :=
  ∀ (S : List (ℝ × ℤ)) (j : ℕ) (y : St) (e : PlaneRay), Held S j y e → Θ y = regular dWin (lft e y.2.2.1 f)

theorem sld_shift (p : Seed) (m : ℤ) (f : ℂ → ℝ) (g : PlaneField) (a : ℝ) :
    shift (sld p m f g) a = shift (shift g a + regular ⊤ f) (-(m * p.r)) := by
  unfold sld shift; abel

/-- The words of the new held ray up to the change. -/
theorem changeF_marks_lt {t θ' r : ℝ} (h : r < t) : (changeF F c p g t θ').marks r = c.marks r := ite_eq_left h

/-- The exit is not before the change. -/
theorem exit_change (hl : Leaves V c.e) {t θ' : ℝ} (ht : t ≤ c.e.exitTime V)
    (hl' : Leaves V (changeF F c p g t θ').e) : t ≤ (changeF F c p g t θ').e.exitTime V := by
  by_contra hn
  have h1 := not_le.1 hn
  refine hl'.1 ?_
  rw [show (changeF F c p g t θ').e.η _ = c.e.η _ from ite_eq_left h1]
  exact hl.2 _ (h1.trans_le ht)

/-- **One change before the exit, on both held rays.** -/
theorem Same.step (hA : Apart f V) (hB : Covers F p f Θ m B) (hΘ : Lifts f Θ)
    (h : Same F p g f Θ V m S j θ c c' x) (hs : Stage p S j θ)
    (hx : x ∉ B S j) (i : Chg) {t : ℝ} (ht : i.1.1 c.stages c.e = some t) (hlt : x.1.2.2.1 < t)
    (htT : t ≤ c.e.exitTime V) {n : ℕ} (hn : t ≤ x.1.2.2.1 + n)
    (hx' : nxP F p S j θ i n x ∉ B (turnS S (dlt p θ i.1.2)) (j + 1)) :
    Same F p g f Θ V m (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (changeF F c p g t i.1.2)
      (changeF F c' p (sld p m f g) t i.1.2) (nxP F p S j θ i n x) := by
  obtain ⟨v, hv, e1, e2, h2⟩ := h.inv.change hs i ht hlt hn hB.ok hx'
  set x' := nxP F p S j θ i n x
  have hxl : x ∉ N40_2Rep.loose F p S j (tsupport f) m Θ := fun h3 => hx (hB.loose _ _ h3)
  have hxl' : (x'.1, x'.2) ∉ N40_2Rep.loose F p (turnS S (dlt p θ i.1.2)) (j + 1) (tsupport f) m Θ :=
    fun h3 => hx' (hB.loose _ _ h3)
  have hag := h.agree hA hs hxl
  have hfo := h.follow hA hxl (t := v) (by rw [hv]; exact htT)
  have hy := h.inv.held_next hs e1
  have hsv : x'.1.2.2.1 = t := by rw [e1]; exact hv
  have hd : Disjoint (tsupport f) (c.e.trace x'.1.2.2.1) := by rw [hsv]; exact h.clear hA htT
  have hlift := hΘ _ _ _ _ hy
  have g1 : (tau p m Θ x').1 = nxt S j (dlt p θ i.1.2) θ (tau p m Θ x).1 (rd F (tau p m Θ x)) v := by
    show twS m x'.1 = _
    rw [e1]; exact twS_nxt hs.shp.lt _ _ hfo
  have g2 : cutExteriorField p c'.e (tau p m Θ x').1.2.2.1 (shift (sld p m f g) (i.1.2 * p.σ)) =
      restrictField punctured (tau p m Θ x').2 := by
    rw [sld_shift]
    exact twin_cut hy hlift (h.inv.cut_next e1 e2) hA.smooth.continuous hA.cpt (hag.ray.mono (hsv.trans_le htT))
  have g3 : Ok F (turnS S (dlt p θ i.1.2)) (j + 1) (tau p m Θ x') :=
    ⟨(IGBlueprint.Lib.N40_2Rep.follow hy h2.ok.frm hA.cpt hxl' hd).1,
      fills_twin hy hlift h2.ok.fil hA.smooth hA.cpt hd⟩
  have h3 := h.inv'.step' hs g1 g2 g3
  rw [show (tau p m Θ x).1.2.2.1 + (v : ℝ) = t from hv] at h3
  refine ⟨h2, h3, ?_, fun r hr => ?_⟩
  · rw [hsv]
    exact exit_change (h.inv.leaves hA.zero hA.cV) htT (h2.leaves hA.zero hA.cV)
  · rw [hsv] at hr
    rcases hr.lt_or_eq with hr' | rfl
    · rw [changeF_marks_lt hr', changeF_marks_lt hr']; exact hag.marks r (hr'.le.trans htT)
    · have k1 := h2.marks 0
      have k2 : (changeF F c' p (sld p m f g) r i.1.2).marks (x'.1.2.2.1 + ((0 : ℝ≥0) : ℝ)) = _ := h3.marks 0
      rw [hsv, NNReal.coe_zero, add_zero] at k1 k2
      rw [k1, k2, h2.ok.frm.cut, g3.frm.cut]; rfl

/-- **The two runs show the same data at the exit from `V`.** -/
theorem pair_run (hA : Apart f V) (hB : Covers F p f Θ m B) (hΘ : Lifts f Θ) (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (c c' : HeldRay) (x : St × DiskField), Stage p S j θ →
      Same F p g f Θ V m S j θ c c' x → c.done = false → c'.done = false → Trk F p B L S j θ x →
      (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → x.1.2.2.1 < t) →
      Agr m ((runL F p g L c).e.exitTime V) (runL F p g L c) (runL F p (sld p m f g) L c') ∧
      Leaves V (runL F p g L c).e ∧
      (runL F p (sld p m f g) L c').atExit V = (runL F p g L c).atExit V := by
  induction L with
  | nil =>
    intro S j θ c c' x hs h _ _ ht _
    have hag := h.agree hA hs fun h3 => ht (hB.loose _ _ h3)
    have hl := h.inv.leaves hA.zero hA.cV
    have hst : c'.stages = c.stages := h.inv'.stages.trans h.inv.stages.symm
    exact ⟨hag, hl, atExit_eq hag hl le_rfl (congrArg (List.filter _) hst)⟩
  | cons i L ih =>
    intro S j θ c c' x hs h hd hd' ht hlt
    have hag := h.agree hA hs fun h3 => ht.1 (hB.loose _ _ h3)
    have hl := h.inv.leaves hA.zero hA.cV
    have hst : c'.stages = c.stages := h.inv'.stages.trans h.inv.stages.symm
    set T := c.e.exitTime V with hT
    by_cases hc : ∃ t ≤ T, i.1.1 c.stages c.e = some t
    · obtain ⟨t, htT, e⟩ := hc
      have e' : i.1.1 c'.stages c'.e = some t := by rw [hst]; exact (stop_sync i.2.1 hag.ray htT).1 e
      rw [runL_cons, runL_cons, step_some i hd e, step_some i hd' e']
      have h1 := hlt i rfl t e
      obtain ⟨n, hn⟩ := exists_nat_ge (t - x.1.2.2.1)
      have h2 := h.step hA hB hΘ hs ht.1 i e h1 htT (n := n) (by linarith) (ht.2 n).here
      refine ih _ _ _ _ _ _ (hs.next i.2.2) h2 rfl rfl (ht.2 n) fun k _ s hks => ?_
      refine k.2.1.2.1 _ _ _ hks (θ, (nxP F p S j θ i n x).1.2.2.1) ?_
      rw [h2.inv.stages]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · have l1 : Late T i.1 c := Or.inr fun t e => not_le.1 fun h3 => hc ⟨t, h3, e⟩
      have l2 : Late T i.1 c' := Or.inr fun t e => not_le.1 fun h3 =>
        hc ⟨t, h3, (stop_sync i.2.1 hag.ray h3).2 (by rw [hst] at e; exact e)⟩
      obtain ⟨h1, h2⟩ := hag.settle (F := F) (p := p) (g := g) (g' := sld p m f g) (by rw [hst]) l1 l2
      obtain ⟨h3, h4⟩ := h1.run (F := F) (p := p) (g := g) (g' := sld p m f g) (L := L.map Subtype.val) fun k hk => by
        obtain ⟨k', -, rfl⟩ := List.mem_map.1 hk; exact k'.2.1
      have h5 : SamePast (runL F p g (i :: L) c).e c.e T := ⟨h4.U.trans h2.U, h4.X.trans h2.X, h4.η.trans h2.η⟩
      have h6 : (runL F p g (i :: L) c).e.exitTime V = T := N22_1Fin.exitTime_congr h5.symm hl le_rfl
      have h7 := N22_1Fin.leaves_congr h5.symm hl le_rfl
      refine ⟨h6 ▸ h3.agr, h7, atExit_eq h3.agr h7 h6.le ?_⟩
      have h8 := h3.stages
      rw [← h6] at h8
      exact h8

end IGBlueprint.Lib.N40_2Rep
