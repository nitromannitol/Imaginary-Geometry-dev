import IGBlueprint.Lib.N65_4FinT6

/-!
# Node 65.4: two banks at a common real point, second part

`turns_eq`: two banks in fields which agree near a common real point have the same number of turns there, on the same side. `real_go`: they go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N67_1Fin (RealTurn LandBoth)

variable {C : Set Sample} {K : ℝ} {b : Steps} {s σ σ' : Side} {g h : HField} {A B S S' X Y : Curve} {t v y r r' : ℝ} {m m' : ℕ} {O : Set ℂ}

/-- Two walks which arrive together along the line are on the same side of their roots. -/
theorem line_side (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (hm : Meet A B t v) (hl : LineAt A r t y) (hl' : LineAt B r' v y)
    (hσ : 0 < σ.sign * (y - r)) (hσ' : 0 < σ'.sign * (y - r')) : σ = σ' := by
  obtain ⟨a, ha, b, hb, h⟩ := hm
  obtain ⟨a₁, ha₁, h₁⟩ := hl
  obtain ⟨b₁, hb₁, h₂⟩ := hl'
  obtain ⟨c, hc, -, h3, -⟩ := arc_cut hA hB ha.1 ha.2 ht hb.1 hb.2 hv h (c := max b b₁) ⟨le_max_left _ _, max_lt hb.2 hb₁.2⟩
  have hc0 : 0 ≤ c := ha.1.trans hc.1
  have hm0 : 0 ≤ max b b₁ := hb.1.trans (le_max_left _ _)
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hc.2 ha₁.2)
  have hcu : c < u := (le_max_left _ _).trans_lt hu1
  obtain ⟨e, he, h4, -, h6⟩ := arc_cut hB hA hm0 (max_lt hb.2 hb₁.2) hv hc0 hc.2 ht h3.symm (c := u) ⟨hcu.le, hu2⟩
  obtain ⟨x, hx, hx1⟩ := h₁ u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
  obtain ⟨x', hx', hx2⟩ := h₂ e ⟨(le_max_right _ _).trans_lt (h6 hcu).1, he.2⟩
  obtain rfl : x' = x := N7_3Fin.realPt_inj (hx'.symm.trans (h4.trans hx))
  exact N42_1Fin.side_unique (x := y - x') (hx1 σ hσ) (hx2 σ' hσ')

/-- The same turns at the real points just before a time. -/
def Before (C : Set Sample) (K : ℝ) (b : Steps) (s : Side) (g : HField) (X : Curve) (t : ℝ) (m : ℕ) (σ : Side) : Prop :=
  ∃ a < t, ∀ u ∈ Ioo a t, 0 < u → ∀ x : ℝ, X.run u = realPt x → RealTurn C K b s g X u x m σ

/-- **The turns agree.** -/
theorem turns_eq (hK : flowing (dual K)) (hO : IsOpen O) (hs : Same O (centeredOut (dual K) g) (centeredOut (dual K) h)) (hyO : (y : ℂ) ∈ O)
    (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y) (ht : t ≤ 1) (hv : v ≤ 1) (hm : Meet X Y t v) (RX : RealTurn C K b s g X t y m σ) (PX : Before C K b s g X t m σ)
    (RY : RealTurn C K b s h Y v y m' σ') (PY : Before C K b s h Y v m' σ') : σ = σ' ∧ m = m' := by
  obtain ⟨r, S, A, tA, m1, -, SA, nA, LA⟩ := RX
  obtain ⟨r', S', B, tB, m2, -, SB, nB, LB⟩ := RY
  have hAB : Meet A B tA tB := N67_1Fin.meet_trans hX ht m1.symm (N67_1Fin.meet_trans hY hv hm m2)
  have hA := SA.simple
  have hB := SB.simple
  have h1 := SA.time.2.le
  have h2 := SB.time.2.le
  rcases SA.arr with hl | hl | hl
  · exact turn_walk hK hO hs hyO SA (LA hl) SB (LB (lands_of_meet hA hB h1 h2 hAB hl)) hAB hl
  · have hm0 : m = 0 := by by_contra hn; exact nA hn hl
    rcases SB.arr with hl' | hl' | hl'
    · exact absurd (lands_of_meet hB hA h2 h1 hAB.symm hl') (line_not_lands hA h1 hl)
    · have hm0' : m' = 0 := by by_contra hn; exact nB hn hl'
      exact ⟨line_side hA hB h1 h2 hAB hl hl' SA.side SB.side, hm0.trans hm0'.symm⟩
    · exact absurd (acc_symm hB hA h2 h1 hAB.symm hl') (line_not_acc hA h1 hl)
  · obtain ⟨a, ha, PX⟩ := PX
    obtain ⟨c, hc, PY⟩ := PY
    obtain ⟨a₀, ha₀, TA⟩ := time_before hX hA ht h1 m1 ha
    obtain ⟨c₀, hc₀, TB⟩ := time_before hY hB hv h2 m2 hc
    have h3 : ∀ᶠ u in 𝓝 tA, A.run u ∈ (fun z => pt z) '' O := by
      refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
      rw [SA.real]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).mem_nhds (mem_image_of_mem _ hyO)
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    obtain ⟨u, hu, e, he, -, -, -, hue, hlu, hle, x, hx⟩ := acc_of_meet hA hB h1 h2 hAB hl (max a₀ (tA - δ)) (max_lt ha₀ (by linarith)) c₀ hc₀
    have hxO : (x : ℂ) ∈ O := by
      obtain ⟨z, hz, h5⟩ := h4 u (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        have := (le_max_right a₀ (tA - δ)).trans_lt hu.1
        constructor <;> linarith [hu.2])
      rw [show (x : ℂ) = z from (OnePoint.coe_injective (h5.trans hx)).symm]; exact hz
    obtain ⟨-, u', hu', hu0, mu⟩ := TA u ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
    obtain ⟨-, e', he', he0, me⟩ := TB e he
    obtain ⟨r₁, S₁, A₁, t₁, n1, -, SA₁, -, LA₁⟩ := PX u' hu' hu0 x (mu.run.trans hx)
    obtain ⟨r₂, S₂, B₁, t₂, n2, -, SB₁, -, LB₁⟩ := PY e' he' he0 x (me.run.trans (hue.run.symm.trans hx))
    have j1 : Meet A A₁ u t₁ := N67_1Fin.meet_trans hX (hu'.2.le.trans ht) mu.symm n1
    have j2 : Meet B B₁ e t₂ := N67_1Fin.meet_trans hY (he'.2.le.trans hv) me.symm n2
    have l1 := lands_of_meet hA SA₁.simple (hu.2.le.trans h1) SA₁.time.2.le j1 hlu
    have l2 := lands_of_meet hB SB₁.simple (he.2.le.trans h2) SB₁.time.2.le j2 hle
    exact turn_walk hK hO hs hxO SA₁ (LA₁ l1) SB₁ (LB₁ l2) (N67_1Fin.meet_trans (N67_1Fin.len_simple hA) (hu.2.le.trans h1) j1.symm
      (N67_1Fin.meet_trans (N67_1Fin.len_simple hB) (he.2.le.trans h2) hue j2)) l1

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **Two banks go on together after a common real point.** -/
theorem real_go (hK : flowing (dual K)) (hL : Loaded (dual K) C G Q E) (hO : IsOpen O) (hs : Same O (centeredOut (dual K) g) (centeredOut (dual K) h))
    (hyO : (y : ℂ) ∈ O) (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y) (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hm : Meet X Y t v)
    (RX : RealAt' C K b s g X t y) (RY : RealAt' C K b s h Y v y) : Ahead X Y t v := by
  obtain ⟨m, σ, RX, PX⟩ := RX
  obtain ⟨m', σ', RY, PY⟩ := RY
  obtain ⟨rfl, rfl⟩ := turns_eq hK hO hs hyO hX hY ht.2 hv.2 hm RX PX RY PY
  obtain ⟨r, S, A, tA, m1, a1, SA, -, -⟩ := RX
  obtain ⟨r', S', B, tB, m2, a2, SB, -, -⟩ := RY
  have hAB : Meet A B tA tB := N67_1Fin.meet_trans hX ht.2 m1.symm (N67_1Fin.meet_trans hY hv.2 hm m2)
  have hA := SA.simple
  have hB := SB.simple
  have h1 := SA.time.2.le
  have h2 := SB.time.2.le
  suffices hgo : Ahead A B tA tB from N67_1Fin.ahead_trans (N67_1Fin.len_simple hA) SA.time.1.le a1
    (N67_1Fin.ahead_trans (N67_1Fin.len_simple hB) SB.time.1.le hgo (N67_1Fin.Ahead.symm a2))
  have hnear : ∀ v : ℝ, v ≤ -2 → ¬ -2 < v := fun v h1 h2 => absurd h1 (not_le.2 h2)
  rcases SA.go with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2, l3⟩ <;> rcases SB.go with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2, m3⟩
  · -- both go on along the line
    have key : ∃ x : ℝ, 0 < σ.sign * (x - y) ∧ 0 ≤ σ.sign * (y₁ - x) ∧ 0 ≤ σ.sign * (y₂ - x) := by
      rcases le_total (σ.sign * (y₁ - y)) (σ.sign * (y₂ - y)) with h1 | h1
      · exact ⟨y₁, hy₁, by simp, by nlinarith⟩
      · exact ⟨y₂, hy₂, by nlinarith, by simp⟩
    obtain ⟨x, h1, h2, h3⟩ := key
    obtain ⟨q, hq, e1⟩ := l2 x h1 h2
    obtain ⟨p, hp, e2⟩ := m2 x h1 h3
    exact ⟨q, hq, p, hp, e1.trans e2.symm⟩
  · exact (near_absurd hnear l1 m1).elim
  · exact (near_absurd hnear m1 l1).elim
  -- both go on as flow lines
  refine twin_flow (b := b) hK.1 hL hO (hs.shift hO (turnAngle s σ m * chi (dual K))) hyO hA hB SA.time SB.time (by rw [SA.real]; exact SA.off) (by rw [SB.real]; exact SB.off) hAB SA.real SA.side SB.side
    hq hp fun a ha => ?_
  have same : (LandsAt A tA ∨ LineAt A r tA y) → (LandsAt B tB ∨ LineAt B r' tB y) →
      ∃ u ∈ Ioc a tA, ∃ e ∈ Ioc (0 : ℝ) tB, ∃ x : ℝ, A.part u tA = B.part e tB ∧ (u = tA ∧ e = tB ∨ y ∉ b.changes) ∧
          Restart C (dual K) b (turned K s σ m g) r S A σ u x q ∧ Restart C (dual K) b (turned K s σ m h) r' S' B σ e x p := fun h1 h2 =>
    ⟨tA, ⟨ha, le_rfl⟩, tB, ⟨SB.time.1, le_rfl⟩, y, arc_point hAB.run, Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  rcases SA.arr with hl | hl | hl
  · exact same (Or.inl hl) (Or.inl (lands_of_meet hA hB h1 h2 hAB hl))
  · refine same (Or.inr hl) ?_
    rcases SB.arr with hl' | hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exact absurd (acc_symm hB hA h2 h1 hAB.symm hl') (line_not_acc hA h1 hl)
  · obtain ⟨n1, a₁, ha₁, n2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, n4⟩ := m3 (acc_symm hA hB h1 h2 hAB hl)
    obtain ⟨u, hu, e, he, hu0, he0, n5, hmm, hlu, hle, x, hx⟩ := acc_of_meet hA hB h1 h2 hAB hl (max a a₁) (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, n5, Or.inr n1,
      n2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, n4 e he hle x (hmm.run ▸ hx)⟩

end IGBlueprint.Lib.N65_4Fin
