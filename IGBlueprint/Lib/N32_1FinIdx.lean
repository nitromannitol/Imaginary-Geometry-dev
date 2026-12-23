import IGBlueprint.Lib.N32_1FinDefs

/-!
# Node 32.1: the strips about a seed

* `World.sw`, `World.hub`, `World.arm`, `World.arm'`, `World.noRun`: the rays of a world are arms of each other.
* `idx_path`: the lift of a ray in a strip, and the time at which it follows the wall.
* `region`: the wall which is followed is read from the place of the seed.
* `shiftStep`, `rightStep`: the steps `ShiftStep` and `RightStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v w : ℂ} {c d : ℤ} {i : Fin 2}

theorem alt_symm {E E' : PlaneRay} (h : Alt E E' d) : Alt E' E (1 - d) := fun m => by
  have h1 := (h (m - d)).2
  have h2 := (h (m + 1 - d)).1
  rw [show m - d + d = m by ring] at h1
  rw [show m + 1 - d + d = m + 1 by ring] at h2
  rw [show m + (1 - d) = m - d + 1 by ring]
  refine ⟨h1, ?_⟩
  rwa [show m - d + 1 = m + 1 - d by ring]

/-- The two families may be exchanged. -/
theorem World.sw (W : World k e e' S) : World k e' e S where
  flow := W.flow
  nL := W.nR
  nR := W.nL
  alt := fun u hu => (W.alt u hu).imp' (fun d => 1 - d) fun _ hd => alt_symm hd
  cL := W.cR
  cR := W.cL
  oL := W.oR
  oR := W.oL
  neL := W.neR
  neR := W.neL
  mL := W.mR
  mR := W.mL

theorem World.hub (W : World k e e' S) (hv : v ∈ S) : Hub (e v) v := by
  obtain ⟨d, h⟩ := W.alt v hv
  refine ⟨W.nL v hv, fun m => ?_, W.cL v hv v hv⟩
  have h1 := (h (m - d)).2
  have h2 := (h (m - d + 1)).1
  rw [show m - d + d = m by ring] at h1
  rw [show m - d + 1 + d = m + 1 by ring] at h2
  exact h1.trans h2

theorem World.ridge (W : World k e e' S) (hu : u ∈ S) : Ridge (pth e u) u := (W.nL u hu).ridge u

theorem World.arm (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : Arm (e v) v (pth e u) u :=
  arm_of_cr (W.nL v hv) (W.ridge hu) (W.neL u hu v hv huv) huv (W.neL v hv u hu huv.symm) (W.cL v hv u hu)

theorem World.arm' (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : Arm (e v) v (pth e' u) u :=
  arm_of_nr W.flow (W.nL v hv) (W.sw.ridge hu) (W.neR u hu v hv huv) huv (W.neL v hv u hu huv.symm) (W.oL v hv u hu)

theorem World.noRun (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) : NoRun (e v) v (pth e' u) :=
  noRun_of_nr (W.nL v hv) (W.sw.ridge hu) (W.oL v hv u hu)

/-- The time at which a lift follows its wall. -/
theorem tail_at {E : PlaneRay} {x : ℝ → ℂ} {l : ℝ → ℂ} (H : Hub E v) (hx : Ridge x u) (hl : Lft (crv x u) v l)
    {s t : ℝ} (hm : Mat x (pos E v) s t) {m : ℤ} (hT : Tailed l E m) :
    ∃ F : Ici s ≃o Ici t, ∀ r : Ici s, l (ck hx r) = line E m (F r) := by
  obtain ⟨F, hF⟩ := hm
  let G := (ckI hx s).symm.trans F
  have : PreconnectedSpace (Ico (ck hx s) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have hc1 : Continuous fun r : Ico (ck hx s) 1 => l r :=
    hl.cont.comp_continuous continuous_subtype_val fun r => ck_sub hx r
  have hc2 : Continuous fun r : Ico (ck hx s) 1 => line E 0 (G r) :=
    (properLine H.nice 0).cont.comp (continuous_subtype_val.comp G.continuous)
  obtain ⟨n, hn⟩ := lifts_differ hc1 hc2 (fun r => by
    refine add_right_cancel (b := v) (OnePoint.coe_injective ((hl.val r (ck_sub hx r)).trans ?_))
    rw [exp_line H.nice, run_ckI]
    exact congrArg pt (hF _).symm) ⟨ck hx s, le_rfl, (ck_mem hx s).2⟩
  have hn' : ∀ r : Ico (ck hx s) 1, l r = line E n (G r) := fun r => by
    rw [hn r, ← line_turn, zero_add]
  have hz : ck hx s ∈ Ico (0 : ℝ) 1 := ⟨(ck_mem hx s).1.le, (ck_mem hx s).2⟩
  have h1 := tailIndex E v H l l m n 0 _ _ hz hz hT (tailed_of_iso (ck_mem hx s) G hn')
    ⟨OrderIso.refl _, fun r => by rw [turn_zero, add_zero]; rfl⟩
  rw [add_zero] at h1
  subst h1
  refine ⟨F, fun r => ?_⟩
  have h2 := hn' (ckI hx s r)
  simp only [G, OrderIso.trans_apply, OrderIso.symm_apply_apply] at h2
  exact h2

/-- **The lift of a ray in a strip.** -/
theorem idx_path (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (h : Idx e c u v i) :
    ∃ (a : ℂ) (b : ℝ → ℂ), Continuous b ∧ prj v b = pth e u ∧ (∀ r, b r ∈ Strip (e v) c) ∧ a ∈ Gap (e v) c ∧
      Complex.exp a + v = u ∧ a ∈ closure (range b) ∧ ∀ s t, Mat (pth e u) (pth e v) s t →
        ∃ F : Ici s ≃o Ici t, ∀ r : Ici s, b r = line (e v) (c + (i.val : ℤ)) (F r) := by
  obtain ⟨l, hl, hT⟩ := h
  have hx := W.ridge hu
  obtain ⟨hb, hp⟩ := lift_path hx hl.lift
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h0 := hl.lift.val 0 hz
  rw [run_zero hx] at h0
  refine ⟨l 0, l ∘ ck hx, hb, hp, fun r => hl.strip _ ⟨(ck_mem hx r).1.le, (ck_mem hx r).2⟩, hl.gap,
    OnePoint.coe_injective h0, ?_, fun s t hm => tail_at (W.hub hv) hx hl.lift hm hT⟩
  have h3 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  refine ((hl.lift.cont 0 hz).mono Ioo_subset_Ico_self).mem_closure h3 fun r hr => ?_
  obtain ⟨q, rfl⟩ := exists_ck hx hr
  exact ⟨q, rfl⟩

theorem idx_shift (W : World k e e' S) (hv : v ∈ S) (n : ℤ) (h : Idx e c u v i) : Idx e (c + n) u v i := by
  obtain ⟨l, hl, s, hs, t, τ, h1, h2, h3⟩ := h
  have he := W.nL v hv
  refine ⟨fun r => l r + turn n, ⟨⟨hl.lift.cont.add continuousOn_const, fun s hs => ?_⟩, ⟨?_, ?_⟩, fun s hs => ?_⟩,
    s, hs, t, τ, h1, h2, fun r hr => ?_⟩
  · rw [exp_turn]; exact hl.lift.val s hs
  · exact (shift_sides he c n _).1.2 hl.gap.1
  · rw [show c + n + 1 = c + 1 + n by ring]; exact (shift_sides he (c + 1) n _).2.2 hl.gap.2
  · exact strip_shift he (hl.strip s hs)
  · rw [show c + n + (i.val : ℤ) = c + (i.val : ℤ) + n by ring, line_turn, ← h3 r hr]

theorem idx_shift_iff (W : World k e e' S) (hv : v ∈ S) (c c' : ℤ) : Idx e c u v i ↔ Idx e c' u v i := by
  constructor <;> intro h
  · have := idx_shift W hv (c' - c) h; rwa [show c + (c' - c) = c' by ring] at this
  · have := idx_shift W hv (c - c') h; rwa [show c' + (c - c') = c by ring] at this

theorem idx_unique (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (c : ℤ) : ∃! i, Idx e c u v i :=
  attach_unique gapOnce stripLift follow tailIndex (W.hub hv) (W.arm hu hv huv) (W.mL u hu v hv)

/-- **Step `ShiftStep`.** -/
theorem shiftStep : ShiftStep := fun _ _ _ _ W _ hu _ hv huv =>
  ⟨fun c _ => idx_shift_iff W hv c 0, idx_unique W hu hv huv 0⟩

/-- Exactly one of two walls. -/
theorem idx_one (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (c : ℤ) :
    Idx e c u v 1 ↔ ¬ Idx e c u v 0 := by
  obtain ⟨i, hi, hj⟩ := idx_unique W hu hv huv c
  refine ⟨fun h h' => absurd ((hj 1 h).trans (hj 0 h').symm) (by decide), fun h => ?_⟩
  fin_cases i
  · exact absurd hi h
  · exact hi

/-- The line of the opposite angle in the strip. -/
theorem sand (hd : Alt (e v) (e' v) d) (c : ℤ) :
    downSet (line (e v) c) ⊆ downSet (line (e' v) (c + 1 - d)) ∧
      downSet (line (e' v) (c + 1 - d)) ⊆ downSet (line (e v) (c + 1)) := by
  have h1 := (hd (c - d)).2
  have h2 := (hd (c + 1 - d)).1
  rw [show c - d + d = c by ring, show c - d + 1 = c + 1 - d by ring] at h1
  rw [show c + 1 - d + d = c + 1 by ring] at h2
  exact ⟨h1, h2⟩

/-- The lift of a ray in a strip and its place next to the line of the opposite angle. -/
theorem idx_side (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d)
    (h : Idx e c u v i) : ∃ (a : ℂ) (b : ℝ → ℂ), Continuous b ∧ prj v b = pth e u ∧ (∀ r, b r ∈ Strip (e v) c) ∧
      a ∈ Gap (e v) c ∧ Complex.exp a + v = u ∧
      (i = 0 → a ∈ downSet (line (e' v) (c + 1 - d)) ∧ range b ⊆ closure (downSet (line (e' v) (c + 1 - d)))) ∧
      (i = 1 → a ∈ upSet (line (e' v) (c + 1 - d)) ∧ range b ⊆ closure (upSet (line (e' v) (c + 1 - d)))) := by
  obtain ⟨a, b, hb, hp, hst, ha, hau, hab, hF⟩ := idx_path W hu hv h
  obtain ⟨s, t, hm⟩ := W.mL u hu v hv
  obtain ⟨F, hF⟩ := hF s t hm
  have nR := W.nR v hv
  have nL := W.nL v hv
  obtain ⟨lo, up⟩ := sand hd c
  set m := c + 1 - d with hmd
  have hoff : a ∉ range (line (e' v) m) := by
    rintro ⟨r, hr⟩
    refine W.neR v hv u hu huv.symm r ?_
    rw [← hau, ← hr]; exact (exp_line nR m r).symm
  have hside : a ∈ upSet (line (e' v) m) ∪ downSet (line (e' v) m) := by
    rw [(properLine nR m).sides.2.2.2.1]; exact hoff
  have hno := W.sw.noRun hv hv _ (properLine nL (c + (i.val : ℤ))).cont (prj_line nL _ v) m t (t + 1) (by linarith)
  -- the wall would run in the opposite line
  have key : ∀ T : Set ℂ, range b ⊆ T → ∀ r ∈ Icc t (t + 1), line (e v) (c + (i.val : ℤ)) r ∈ T := fun T hT r hr => by
    have := hF (F.symm ⟨r, hr.1⟩)
    rw [F.apply_symm_apply] at this
    rw [← this]; exact hT (mem_range_self _)
  have hwall : ∀ m', range (line (e v) m') ⊆ closure (upSet (line (e v) m')) ∩ closure (downSet (line (e v) m')) :=
    fun m' => (properLine nL m').subset_closure_sides
  rcases (W.sw.arm' hu hv huv).side b hb hp m with hr | hr
  · have h1 : a ∈ upSet (line (e' v) m) := hside.resolve_right fun h2 =>
      not_down_up nR h2 (closure_minimal hr isClosed_closure hab)
    refine ⟨a, b, hb, hp, hst, ha, hau, fun hi => absurd ?_ hno, fun _ => ⟨h1, hr⟩⟩
    rintro _ ⟨r, hrI, rfl⟩
    refine mem_range_of_closures nR (key _ hr r hrI) (closure_mono lo ?_)
    have := (hwall (c + (i.val : ℤ)) (mem_range_self r)).2
    subst hi
    simpa using this
  · have h1 : a ∈ downSet (line (e' v) m) := hside.resolve_left fun h2 =>
      not_up_down nR h2 (closure_minimal hr isClosed_closure hab)
    refine ⟨a, b, hb, hp, hst, ha, hau, fun _ => ⟨h1, hr⟩, fun hi => absurd ?_ hno⟩
    rintro _ ⟨r, hrI, rfl⟩
    refine mem_range_of_closures nR (closure_mono (up_sub (properLine nR m) (properLine nL (c + 1)) up) ?_)
      (key _ hr r hrI)
    have := (hwall (c + (i.val : ℤ)) (mem_range_self r)).1
    subst hi
    simpa using this

/-- **The wall is read from the place of the seed.** -/
theorem region (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d) (c : ℤ) :
    (Idx e c u v 0 ↔ ∃ a ∈ upSet (line (e v) c) ∩ downSet (line (e' v) (c + 1 - d)), Complex.exp a + v = u) ∧
      (Idx e c u v 1 ↔ ∃ a ∈ upSet (line (e' v) (c + 1 - d)) ∩ downSet (line (e v) (c + 1)),
        Complex.exp a + v = u) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  obtain ⟨lo, up⟩ := sand hd c
  set m := c + 1 - d with hmd
  -- the place in the gap is unique
  have once : ∀ a a', a ∈ Gap (e v) c → a' ∈ Gap (e v) c → Complex.exp a + v = u → Complex.exp a' + v = u →
      a' = a := fun a a' h1 h2 h3 h4 => by
    obtain ⟨n, hn⟩ := exists_turn (add_right_cancel (h4.trans h3.symm))
    have h5 := gapOnce _ _ (W.hub hv) c a n h1 (hn ▸ ⟨subset_closure h2.1, subset_closure h2.2⟩)
    rw [hn, h5, turn_zero, add_zero]
  have hdis := (properLine nR m).sides.2.2.1
  have one := idx_one W hu hv huv c
  refine ⟨⟨fun h => ?_, fun ⟨a, ha, hau⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨a, ha, hau⟩ => ?_⟩⟩
  · obtain ⟨a, _, _, _, _, ha, hau, h1, -⟩ := idx_side W hu hv huv hd h
    exact ⟨a, ⟨ha.1, (h1 rfl).1⟩, hau⟩
  · by_contra h
    obtain ⟨a', _, _, _, _, ha', hau', -, h1⟩ := idx_side W hu hv huv hd (one.2 h)
    have := once a a' ⟨ha.1, up ha.2⟩ ha' hau hau'
    subst this
    exact Set.disjoint_left.1 hdis (h1 rfl).1 ha.2
  · obtain ⟨a, _, _, _, _, ha, hau, -, h1⟩ := idx_side W hu hv huv hd h
    exact ⟨a, ⟨(h1 rfl).1, ha.2⟩, hau⟩
  · refine one.2 fun h => ?_
    obtain ⟨a', _, _, _, _, ha', hau', h1, -⟩ := idx_side W hu hv huv hd h
    have := once a a' ⟨up_sub (properLine nL c) (properLine nR m) lo ha.1, ha.2⟩ ha' hau hau'
    subst this
    exact Set.disjoint_left.1 hdis ha.1 (h1 rfl).1

/-- **Step `RightStep`.** -/
theorem rightStep : RightStep := by
  intro k e e' S W u hu v hv huv
  obtain ⟨d, hd⟩ := W.alt v hv
  have h1 := (region W hu hv huv hd 0).1
  have h2 := (region W.sw hu hv huv (alt_symm hd) (-d)).2
  rw [idx_shift_iff W.sw hv 0 (-d), h2, show -d + 1 - (1 - d) = 0 by ring, show -d + 1 = 0 + 1 - d by ring, ← h1]
  exact ⟨fun h => ⟨huv, h⟩, fun h => h.2⟩

end IGBlueprint.Lib.N32_1Fin
