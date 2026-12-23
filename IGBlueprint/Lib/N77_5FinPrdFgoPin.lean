import IGBlueprint.Lib.N77_5FinPrdFgoClk
import IGBlueprint.Lib.N34_4SideLocal

/-!
# 77.5, geometry given the first path: the ends of the exterior part are contacts of the first path with its translate

`pinch`: if the second path comes to a point of the first path from one side of a separation and leaves it on the other side, then this point
is on both neighbouring lifts of the first path. `Stb.outer_mid`: the first path between its tips.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len
open IGBlueprint.Lib.N77_5Second (gap Triple)

local notation "𝕀" => unitInterval

variable {a b : Passage} {x : DirectedPair}

theorem gap_bij (ho : orderedLifts a b x) : BijOn Complex.exp (gap a (a.translate 1)) a.slitRegion := by
  obtain ⟨-, -, hlp⟩ := N77_5Second.triple_of ho
  exact hlp.2.2.2.1

/-- A point of the first path is not over the open gap. -/
theorem gap_off (ho : orderedLifts a b x) {w : ℂ} (hw : w ∈ gap a (a.translate 1)) : pt (Complex.exp w) ∉ x.1.trace := by
  intro h
  obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift (N77_5Tips.properLine_of_line ho.1.1) ho.1.2 (Complex.exp_ne_zero _) h
  exact (gap_bij ho).mapsTo hw (.inr ⟨_, ⟨s, rfl⟩, hs⟩)

/-- **The pinch.** -/
theorem pinch (ho : orderedLifts a b x) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hz : ex b σ ∈ x.1.trace) {P Q : Set Sph} {σ₀ σ₃ : ℝ}
    (h0 : σ₀ < σ) (h3 : σ < σ₃) (hP : ∀ τ ∈ Ioo σ₀ σ, τ ∈ Ioo (0 : ℝ) 1 → ex b τ ∈ P) (hQ : ∀ τ ∈ Ioo σ σ₃, τ ∈ Ioo (0 : ℝ) 1 → ex b τ ∈ Q)
    (hsep : ∀ K : Set Sph, IsPreconnected K → Disjoint K x.1.trace → (K ∩ P).Nonempty → (K ∩ Q).Nonempty → False) :
    b.pos (N29_5Fin.lt σ) ∈ range a.pos ∧ b.pos (N29_5Fin.lt σ) ∈ range (a.translate 1).pos := by
  obtain ⟨Tr, -, -⟩ := N77_5Second.triple_of ho
  have pa := N77_5Second.pl Tr.ha
  have pb := N77_5Second.pl Tr.hb
  have pc := N77_5Second.pl Tr.hc
  have pa3 := N77_5Tips.properLine_of_line ho.1.1
  set w := b.pos (N29_5Fin.lt σ) with hw
  have hab : w ∈ range a.pos ∪ range (a.translate 1).pos := by
    rw [ex_mid hσ] at hz
    obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift pa3 ho.1.2 (Complex.exp_ne_zero _) hz
    obtain ⟨n, hn⟩ := deck_of_exp hs.symm
    exact near_level pa3 (N77_5Tips.ordered_of ho) (n := n) ⟨s, hn.symm⟩ ⟨_, rfl⟩
  -- one side near the point
  have key : ∀ M ∈ 𝓝 w, ∀ T : Set ℂ, IsPreconnected T → gap a (a.translate 1) ∩ M ⊆ T → T ⊆ gap a (a.translate 1) → False := by
    intro M hM T hT h1 h2
    have hc : ContinuousAt (fun τ => b.pos (N29_5Fin.lt τ)) σ :=
      pb.cont.continuousAt.comp (N29_5Fin.continuousOn_lt.continuousAt (Ioo_mem_nhds hσ.1 hσ.2))
    have h4 : ∀ᶠ τ in 𝓝 σ, b.pos (N29_5Fin.lt τ) ∈ M ∧ τ ∈ Ioo σ₀ σ₃ ∧ τ ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [hc.eventually_mem hM, Ioo_mem_nhds h0 h3, Ioo_mem_nhds hσ.1 hσ.2] with τ m1 m2 m3 using ⟨m1, m2, m3⟩
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
    rw [Real.ball_eq_Ioo] at h5
    have pick : ∀ p q : ℝ, p < q → σ - ε < p → q < σ + ε → ∃ τ ∈ Icc p q, b.pos (N29_5Fin.lt τ) ∈ T := by
      intro p q hpq h6 h7
      have p1 := (h5 p ⟨h6, by linarith⟩).2.2
      have q1 := (h5 q ⟨by linarith, h7⟩).2.2
      obtain ⟨τ, hτ, hg⟩ := N77_5Second.exists_param Tr p1.1 hpq q1.2
      exact ⟨τ, hτ, h1 ⟨hg, (h5 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1⟩⟩
    obtain ⟨τ₁, a1, a2⟩ := pick (σ - ε / 2) (σ - ε / 4) (by linarith) (by linarith) (by linarith)
    obtain ⟨τ₂, b1, b2⟩ := pick (σ + ε / 4) (σ + ε / 2) (by linarith) (by linarith) (by linarith)
    have m1 := h5 τ₁ ⟨by linarith [a1.1], by linarith [a1.2]⟩
    have m2 := h5 τ₂ ⟨by linarith [b1.1], by linarith [b1.2]⟩
    refine hsep ((fun z => pt (Complex.exp z)) '' T) (hT.image _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn) ?_ ?_ ?_
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact gap_off ho (h2 hz)
    · exact ⟨_, ⟨_, a2, rfl⟩, by simp only; rw [← ex_mid m1.2.2]; exact hP τ₁ ⟨m1.2.1.1, by linarith [a1.2]⟩ m1.2.2⟩
    · exact ⟨_, ⟨_, b2, rfl⟩, by simp only; rw [← ex_mid m2.2.2]; exact hQ τ₂ ⟨by linarith [b1.1], m2.2.1.2⟩ m2.2.2⟩
  by_contra hn
  rcases hab with h | ⟨s, hs⟩
  · have h' : w ∉ range (a.translate 1).pos := fun h' => hn ⟨h, h'⟩
    obtain ⟨s, hs⟩ := h
    have hO : w ∈ downSet (a.translate 1).pos := N77_5Second.mem_downSet pc h' (Tr.bc ⟨_, rfl⟩)
    obtain ⟨M, hM, T, hT, h1, h2⟩ := N34_4.side_locally pa (S := upSet a.pos) (S' := downSet a.pos) (Or.inl ⟨rfl, rfl⟩) s
      (B := downSet (a.translate 1).pos) (by rw [hs]; exact (N77_5Second.isOpen_downSet pc).mem_nhds hO)
    rw [hs] at hM
    exact key M hM T hT (fun z hz => h1 ⟨hz.1.1, hz.2⟩) h2
  · have h' : w ∉ range a.pos := fun h' => hn ⟨h', s, hs⟩
    have hO : w ∈ upSet a.pos := N77_5Second.mem_upSet pa h' (Tr.ab ⟨_, rfl⟩)
    obtain ⟨M, hM, T, hT, h1, h2⟩ := N34_4.side_locally pc (S := downSet (a.translate 1).pos) (S' := upSet (a.translate 1).pos)
      (Or.inr ⟨rfl, rfl⟩) s (B := upSet a.pos) (by rw [hs]; exact (N77_5Second.isOpen_upSet pa).mem_nhds hO)
    rw [hs] at hM
    exact key M hM T hT (fun z hz => h1 ⟨hz.1.2, hz.2⟩) fun z hz => ⟨(h2 hz).2, (h2 hz).1⟩

/-! ### The path between its tips -/

variable {A D : Curve} {T U : ℝ}

/-- The first path between its tips, if its middle runs in `O`. -/
theorem outer_mid {X : Curve} (hl : a.lifts X) (S : Stb A D a T U) {O : Set Sph} (hO : (mid A D X).openTrace ⊆ O) :
    ∀ u ∈ Ioo T U, ex a u ∈ O := by
  intro u hu
  obtain ⟨φ, ψ, hc⟩ := exists_clk hl
  have hT := Ioo_subset_Icc_self S.mT
  have hU := Ioo_subset_Icc_self S.mU
  have huI : u ∈ 𝕀 := ⟨hT.1.trans hu.1.le, hu.2.le.trans hU.2⟩
  have ft : ∀ {r : ℝ} {p : Sph}, r ∈ 𝕀 → ex a r = p → (∀ r' ∈ 𝕀, ex a r' = p → r' = r) → X.firstTime {p} = φ r := by
    intro r p hr e un
    have h1 := N17_2Step.firstTime_spec (c := X) (z := p) ⟨φ r, hc.mφ hr, by rw [hc.run r hr, e]⟩
    have h2 := un (ψ (X.firstTime {p})) (hc.mψ h1.1) (by rw [← hc.run _ (hc.mψ h1.1), hc.φψ _ h1.1]; exact h1.2)
    rw [← h2, hc.φψ _ h1.1]
  have e1 := ft hT S.tT S.uT
  have e2 := ft hU S.tU S.uU
  have m1 := hc.mono hT huI hu.1
  have m2 := hc.mono huI hU hu.2
  have h1 : ex a u ∈ (mid A D X).trace := by
    show _ ∈ (X.part (X.firstTime {A.finish}) (X.firstTime {D.start})).trace
    rw [e1, e2, N15_1.trace_part _ (hc.mφ hT).1 (m1.trans m2).le (hc.mφ hU).2]
    exact ⟨φ u, ⟨m1.le, m2.le⟩, hc.run u huI⟩
  obtain ⟨r, hr, e⟩ := h1
  have s0 : (mid A D X).start = A.finish := by
    show (X.part _ _).start = _
    rw [N1_1J.part_start, e1, hc.run T hT, S.tT]
  have s1 : (mid A D X).finish = D.start := by
    show (X.part _ _).finish = _
    rw [N1_1J.part_finish, e2, hc.run U hU, S.tU]
  rcases hr.1.eq_or_lt with h | h
  · rw [← h] at e; exact absurd (S.uT u huI (e.symm.trans s0)) hu.1.ne'
  rcases hr.2.eq_or_lt with h' | h'
  · rw [h'] at e; exact absurd (S.uU u huI (e.symm.trans s1)) hu.2.ne
  · exact hO ⟨r, ⟨h, h'⟩, e⟩

/-- The model of the first path between its tips. -/
theorem model_mid {M : Curve} (h1 : A.finish = M.start) (h2 : M.finish = D.start) (hM : M.Simple) (hl : a.lifts ((A.join M).join D))
    (S : Stb A D a T U) {O : Set Sph} (hO : M.openTrace ⊆ O) : ∀ u ∈ Ioo T U, ex a u ∈ O := by
  obtain ⟨σ₁, σ₂, t, H⟩ := join_times h1 h2 hM hl
  have e1 := S.uT σ₁ H.h1 (H.e₁.trans h1.symm)
  have e2 := S.uU σ₂ H.h2 (H.e₂.trans h2)
  subst e1 e2
  intro u hu
  obtain ⟨h3, h4⟩ := H.tm u hu
  rw [h4]; exact hO ⟨_, h3, rfl⟩

/-- The whole path in terms of the stubs and the middle. -/
theorem Stb.cases (S : Stb A D a T U) {O : Set Sph} (hO : ∀ u ∈ Ioo T U, ex a u ∈ O) {u : ℝ} (hu : u ∈ 𝕀) :
    (u ≤ T ∧ ex a u ∈ A.trace) ∨ (u ∈ Ioo T U ∧ ex a u ∈ O) ∨ (U ≤ u ∧ ex a u ∈ D.trace) := by
  rcases le_or_gt u T with h | h
  · exact .inl ⟨h, by rw [← S.trA]; exact ⟨u, ⟨hu.1, h⟩, rfl⟩⟩
  rcases le_or_gt U u with h' | h'
  · exact .inr (.inr ⟨h', by rw [← S.trD]; exact ⟨u, ⟨h', hu.2⟩, rfl⟩⟩)
  · exact .inr (.inl ⟨⟨h, h'⟩, hO u ⟨h, h'⟩⟩)

theorem trace_ex {X : Curve} (hl : a.lifts X) : X.trace = ex a '' 𝕀 := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk hl
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ψ t, hc.mψ ht, by rw [← hc.run _ (hc.mψ ht), hc.φψ t ht]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨φ u, hc.mφ hu, hc.run u hu⟩

end IGBlueprint.Lib.N77_5FinPrd.Fgo
