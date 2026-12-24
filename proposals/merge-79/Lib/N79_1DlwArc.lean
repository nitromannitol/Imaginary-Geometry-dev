import IGBlueprint.Lib.N79_1HitContactBoth
import IGBlueprint.Lib.N79_1GwgCrv

/-!
# 79.1, `EdgeHeights` and `EdgeSides`: line 1 does not run along the inner edge

`leaves`: on every interval of times the grown piece of line 1 leaves the inner edge, since the stub of the grown cut is a prefix of a generated ray and such a
ray adds new points on every interval (`no_retrace`). `gap`: so no interval of the inner edge lies on a translate of the grown piece. `arm_low`, `arm_high`: the points of
the two arms.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlw

open IGBlueprint AnnularCut IGBlueprint.QGrow Set Filter Topology IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

variable {I J : AnnularCut} {A : Curve} {T : ℝ}

/-- **The grown piece leaves the inner edge on every interval of times.** -/
theorem leaves (hI : I.marked) (hJ : J.marked) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T))
    {u1 u2 : ℝ} (h0 : 0 ≤ u1) (hu : u1 < u2) (h1 : u2 ≤ 1) : ∃ u ∈ Icc u1 u2, (value ((A.part 0 T).run u)).re ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have sI := strip_facts I hI
  obtain ⟨-, -, hpt, -, hre, -, hBstart, -, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  obtain ⟨j, hjs, hmove⟩ := joined_moves I B hfc hjoin
  obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
  have hjr : Curve.ofRaw j = e.prefixTo J.time := by rw [hjs, ← he.1, hs]
  have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
  have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (value (B.run u)) = I.logPoint (value (B.run u1)) := by
    intro u huu
    obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
    obtain ⟨σ, v, i⟩ := hmove ⟨u, hsub huu⟩
    have heq : j '' Iic σ = j '' Iic σ1 := by
      rw [i, i1]
      apply Subset.antisymm
      · refine union_subset subset_union_left ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t u1 with h3 | h3
        · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
        · exact Or.inl (sI.edge _ (hcon t ⟨h3.le, le_trans ht.2 huu.2⟩))
      · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
    have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
    rw [v1, v] at this
    exact this.symm
  obtain ⟨e', heg', he'⟩ := hI.2.2.2.2.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBt : B.trace ⊆ I.strip ∪ I.base := by
    rintro _ ⟨u, hu', rfl⟩
    have h2 : (B.run u) = pt (value (B.run u)) := hpt u hu'
    have h3 := hre u hu'
    show B.run u ∈ _
    rcases h3.1.eq_or_lt with h4 | h4
    · exact Or.inr ⟨_, h4.symm, h2.symm⟩
    · exact Or.inl ⟨_, ⟨h4, h3.2⟩, h2.symm⟩
  obtain ⟨c, hc, h2⟩ := N79_1Gwg.no_rest hI heg' he'.1 hBs hBt h0 hu h1
  exact h2 (hconst c hc)

/-- **No interval of the inner edge lies on a translate of the grown piece.** -/
theorem gap (hI : I.marked) (hJ : J.marked) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T))
    {a b : ℝ} (hab : a < b) (n : ℤ) : ∃ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, (s : ℂ) * Complex.I ≠ value ((A.part 0 T).run u) + n * τ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨αc, αi, -⟩ := line_facts I J A T hI hA hT hs
  let F : ℝ → ℂ := fun s => (s : ℂ) * Complex.I - n * τ
  have hF : Continuous F := by fun_prop
  have hFre : ∀ s, (F s).re = 0 := fun s => by simp [F, τ]
  obtain ⟨u1, u2, hu, hsub, e⟩ := arc_interval αc αi (Γ := F '' Icc a b)
    (by
      rintro _ ⟨s, h, rfl⟩
      obtain ⟨u, hu, e⟩ := hcon s h
      exact ⟨u, hu, by show _ = (s : ℂ) * Complex.I - n * τ; rw [e]; ring⟩)
    (isCompact_Icc.image hF) (isPreconnected_Icc.image _ hF.continuousOn)
    ⟨F a, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, F b, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, fun h => hab.ne (by
      have := congrArg Complex.im h
      simpa [F] using this)⟩
  obtain ⟨u, h, h1⟩ := leaves hI hJ hA hT hs (hsub ⟨le_rfl, hu.le⟩).1 hu (hsub ⟨hu.le, le_rfl⟩).2
  have h2 : value ((A.part 0 T).run u) ∈ F '' Icc a b := e ▸ ⟨u, h, rfl⟩
  obtain ⟨s, -, h3⟩ := h2
  exact h1 (h3 ▸ hFre s)

theorem on_piece {B : Curve} {z : ℂ} (h : pt z ∈ B.trace) : ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu, by rw [show B.run u = pt z from e]; rfl⟩

/-- The points of the first arm. -/
theorem arm_low (hI : I.marked) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) {z : ℂ}
    (hz : pt z ∈ (I.pieces (A.part 0 T) true).1.trace) :
    (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value ((A.part 0 T).run u) := by
  obtain ⟨-, -, -, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI hA hT hs
  have hdf : I.driver ≤ I.force := by linarith [hI.2.2.2.2.2.2.1.1]
  obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
  have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = (A.part 0 T).start := by
    rw [hfl, hBstart]
  have e : (I.pieces (A.part 0 T) true).1.trace
      = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ (A.part 0 T).trace :=
    IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
  rw [e] at hz
  rcases hz with hz | hz
  · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
    rw [uIcc_of_ge hdf] at hs'
    exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
  · exact Or.inr (on_piece hz)

/-- The points of the second arm. -/
theorem arm_high (hI : I.marked) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) {z : ℂ}
    (hz : pt z ∈ (I.pieces (A.part 0 T) true).2.trace) :
    (∃ s ∈ Icc I.force (I.driver + fullTurn), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value ((A.part 0 T).run u) + τ := by
  obtain ⟨-, -, hpt, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  have hfd : I.force ≤ I.driver + fullTurn := by linarith [hI.2.2.2.2.2.2.1.2]
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
  have hdc : ContinuousOn (atInfinity (deck 1)) B.trace := contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
  have hdk : ∀ w : ℂ, deck 1 w = w + τ := fun w => by simp [deck, fullTurn, τ]
  have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
      = (AnnularCut.liftShift B 1).start := by
    rw [hfl]
    show _ = (B.map (atInfinity (deck 1))).start
    rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
    show _ = pt (deck 1 (I.driver * Complex.I))
    rw [hdk]
    congr 1
    simp [fullTurn, τ]
    ring
  have e : (I.pieces B true).2.trace = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
        ∪ (AnnularCut.liftShift B 1).trace := IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
  rw [e] at hz
  rcases hz with hz | hz
  · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
    rw [uIcc_of_le hfd] at hs'
    exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
  · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
    rw [e2] at hz
    obtain ⟨p, hp, e'⟩ := hz
    obtain ⟨w, rfl⟩ := hBS p hp
    obtain ⟨u, hu, e3⟩ := on_piece hp
    have : deck 1 w = z := OnePoint.coe_injective e'
    exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩

end IGBlueprint.Lib.N79_1Dlw
