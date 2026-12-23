import IGBlueprint.Lib.N63_9FinVis

/-!
# Node 63.9: the completed curves

`onceStep`, `twiceStep`, `apartStep`: the three deterministic steps on the completed curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Good place_facts width_pos turn_entry entry_real nearLen target_pole target_zero dropped geomStep)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival}

theorem entry_ends (a : Arrival) (s : Side) : a.entry s (pt 0) = realPt (a.port s) ∧ a.entry s (realPt (-a.width)) = realPt (a.port s.opp) := by
  constructor
  · have := entry_real a s 0
    rw [mul_zero, add_zero] at this
    rw [← this]; unfold realPt; rw [Complex.ofReal_zero]
  · rw [entry_real]; congr 1
    cases s
    · show a.corners.1 + -1 * -(a.corners.2 - a.corners.1) = a.corners.2; ring
    · show a.corners.2 + 1 * -(a.corners.2 - a.corners.1) = a.corners.1; ring

/-- **Only the two corners go to the landing point.** -/
theorem corner_only (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) {q : Sph} (hq : q ∈ closure half) (h : a.place s q = realPt a.x) :
    q = pt 0 ∨ q = realPt (-a.width) := by
  have hT := turn_entry a s
  obtain ⟨e0, ew⟩ := entry_ends a s
  have h' : a.stem.hydroChart (a.entry s q) = realPt a.x := h
  rcases N7_3Fin.closed_cases (hT.maps' hq) with h1 | h1 | ⟨y, h1⟩
  · exfalso
    obtain ⟨v, hv, hv'⟩ := h1
    rw [← hv', S.f_pt (le_of_lt hv)] at h'
    have h2 : hf a.stem v = (a.x : ℂ) := OnePoint.coe_injective h'
    have h3 : 0 < (hf a.stem v).im := (S.ext_sub_H (S.bij.mapsTo hv)).1
    rw [h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  · exfalso
    rw [h1, S.f_pole] at h'
    exact OnePoint.coe_ne_infty _ h'.symm
  · rw [h1] at h'
    have h2 : y = a.port s ∨ y = a.port s.opp := by
      rcases (S.corner y).1 h' with h3 | h3 <;> cases s
      · exact .inl h3
      · exact .inr h3
      · exact .inr h3
      · exact .inl h3
    rcases h2 with h3 | h3
    · exact .inl (hT.inj (h1.trans (h3 ▸ e0.symm)))
    · exact .inr (hT.inj (h1.trans (h3 ▸ ew.symm)))

/-- **A good chord which misses the far corner comes to the landing point at its start only.** -/
theorem only_zero (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) {r : ℝ} {c : Curve} (hc : Good r c) (hf : realPt (-a.width) ∉ c.trace) :
    ∀ t ∈ Icc (0:ℝ) 1, a.place s (c.run t) = realPt a.x → t = 0 := fun t ht h => by
  rcases corner_only S s (hc.sub ⟨t, ht, rfl⟩) h with h1 | h1
  · exact hc.simple ht ⟨le_rfl, zero_le_one⟩ (h1.trans hc.start.symm)
  · exact absurd ⟨t, ht, h1⟩ hf

/-- The joint of the stem and the copy of a chord. -/
theorem tail_of (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) {r : ℝ} {c : Curve} (hc : Good r c) (hf : realPt (-a.width) ∉ c.trace) :
    ∃ T, Tail (a.stem.join (c.map (a.place s))) (realPt a.x) T fun t => a.place s (c.run t) := by
  obtain ⟨p1, p2, -, -⟩ := place_facts S s
  exact tail_clock hc.simple (p1.mono hc.sub) S.finish (by rw [show c.run 0 = pt 0 from hc.start]; exact p2) (fun t ht h => (S.run_real ht h).1)
    (only_zero S s hc hf)

theorem onceStep : OnceStep := fun a S h0 hc hf => by
  obtain ⟨T, hT⟩ := tail_of S a.chosen hc hf
  have e : completed a = a.stem.join ((chord a 0).map (a.place a.chosen)) := by
    show ((List.range (a.turns+1)).map (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a)).foldl Curve.join a.stem = _
    rw [h0]
    show a.stem.join (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 0) = _
    unfold N62_7Fin.copy N62_7Fin.inSlit
    rw [ite_eq_right (by rw [h0]; exact lt_irrefl _)]
  rw [e]; exact hT.one

theorem twiceStep : TwiceStep := fun a S h1 hc => by
  have hw := width_pos S
  have g0 := hc 0 zero_le_one
  have g1 := hc 1 le_rfl
  have hT : N47_2Fin.Turn (targetMap (-a.width)) := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
  have hlt : 0 < a.turns := by rw [h1]; exact one_pos
  have e0 : inSlit a 0 = (chord a 0).map (targetMap (-a.width)) := ite_eq_left hlt
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts g0.sub hT.cont.continuousOn
  have hsub : (inSlit a 0).trace ⊆ closure half := by
    rw [e0, m3]; rintro _ ⟨q, hq, rfl⟩; exact hT.maps' (g0.sub hq)
  refine ⟨by rw [e0, m1, g0.start, target_zero hw], by rw [e0, m2, g0.finish, target_pole], ?_⟩
  obtain ⟨p1, -, -, -⟩ := place_facts S a.chosen
  obtain ⟨-, -, n3⟩ := N7_3Fin.map_facts hsub p1
  have c0 := N62_5Fin.copy_ends S (j := 0) (c := chord a 0) ⟨g0.start, g0.finish, g0.sub⟩
  have c1 := N62_5Fin.copy_ends S (j := 1) (c := chord a 1) ⟨g1.start, g1.finish, g1.sub⟩
  rw [← N62_5Fin.copy_eq] at c0 c1
  rw [ite_eq_left hlt] at c0
  -- the first chord leaves the landing point
  have hhalf : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq : targetMap (-a.width) ((chord a 0).run (1/2)) ∈ (inSlit a 0).trace := by rw [e0, m3]; exact ⟨_, ⟨_, hhalf, rfl⟩, rfl⟩
  have hne : a.place a.chosen (targetMap (-a.width) ((chord a 0).run (1/2))) ≠ realPt a.x := fun h => by
    rcases corner_only S a.chosen (hsub hq) h with h2 | h2
    · rw [← target_zero hw] at h2
      have := g0.simple hhalf ⟨le_rfl, zero_le_one⟩ ((hT.inj h2).trans g0.start.symm)
      norm_num at this
    · rw [← target_pole] at h2
      have := g0.simple hhalf ⟨zero_le_one, le_rfl⟩ ((hT.inj h2).trans g0.finish.symm)
      norm_num at this
  have hmem : a.place a.chosen (targetMap (-a.width) ((chord a 0).run (1/2))) ∈
      (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 0).trace := by
    unfold N62_7Fin.copy; rw [n3]; exact ⟨_, hq, rfl⟩
  obtain ⟨r, hr, hr'⟩ := hmem
  have h2 := two_loop S.finish c0.1 c0.2 hr (by rw [hr']; exact hne)
  have hfin : (a.stem.join (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 0)).finish = realPt a.x := by
    rw [N8_4Fin.finish_join' (S.finish.trans c0.1.symm)]; exact c0.2
  have h3 := h2.join (b := N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 1) (hfin.trans c1.1.symm)
  have e : completed a = (a.stem.join (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 0)).join
      (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 1) := by
    show ((List.range (a.turns+1)).map (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a)).foldl Curve.join a.stem = _
    rw [h1]; rfl
  rw [e]; exact h3.visits

/-- The start of a chord stays near its corner. -/
theorem near_start (s : Side) {c : Curve} (hc : c.start = pt 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioo 0 s₀, ∃ v ∈ ball (a.port s : ℂ) δ, a.entry s (c.run t) = pt v := by
  have h1 : Continuous fun t => a.entry s (c.run t) := (turn_entry a s).cont.comp (N17_2Window.continuous_run c)
  have hO : IsOpen (pt '' ball (a.port s : ℂ) δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h2 : (0:ℝ) ∈ (fun t => a.entry s (c.run t)) ⁻¹' (pt '' ball (a.port s : ℂ) δ) := by
    show a.entry s (c.run 0) ∈ pt '' ball (a.port s : ℂ) δ
    rw [show c.run 0 = pt 0 from hc, (entry_ends a s).1]
    exact ⟨_, mem_ball_self hδ, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage h1) 0 h2
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun t ht => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hb (show t ∈ ball (0:ℝ) ε by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))
  exact ⟨v, hv, hv'.symm⟩

/-- **Chords from the two corners do not give the same curve.** Right after the landing point the two curves would run through the same points
near the two different corners, but the slit chart is injective off the eastern bank. -/
theorem apartStep : ApartStep := fun a c d r S hc hd fc fd he => by
  obtain ⟨T, hT⟩ := tail_of S .left hc fc
  obtain ⟨T', hT'⟩ := tail_of S .right hd fd
  rw [← he] at hT'
  have hTT : T' = T := (hT.only _ hT'.mem).1 ((hT'.only _ hT'.mem).2 rfl)
  subst hTT
  have hm := S.mid
  set δ := min (a.seam - a.port .left) (a.port .right - a.seam) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [hm.1]) (by linarith [hm.2])
  have d1 : δ ≤ a.seam - a.port .left := min_le_left _ _
  have d2 : δ ≤ a.port .right - a.seam := min_le_right _ _
  obtain ⟨s₁, hs₁, n1⟩ := near_start (a := a) .left hc.start hδ0
  obtain ⟨s₂, hs₂, n2⟩ := near_start (a := a) .right hd.start hδ0
  obtain ⟨t₁, ht₁, r1⟩ := hT.near s₁ hs₁
  obtain ⟨t₂, ht₂, r2⟩ := hT'.near s₂ hs₂
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min ht₁.1 ht₂.1)
  obtain ⟨u, hu, u1⟩ := r1 t ⟨ht, ht'.trans_le (min_le_left _ _)⟩
  obtain ⟨v, hv, v1⟩ := r2 t ⟨ht, ht'.trans_le (min_le_right _ _)⟩
  obtain ⟨p, hp, p1⟩ := n1 u hu
  obtain ⟨q, hq, q1⟩ := n2 v hv
  have iu : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le.trans hs₁.2⟩
  have iv : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2.le.trans hs₂.2⟩
  have re : ∀ {w : ℂ} {x : ℝ}, w ∈ ball (x:ℂ) δ → |w.re - x| < δ := fun {w x} hw => by
    rw [mem_ball, Complex.dist_eq] at hw
    have := Complex.abs_re_le_norm (w - x)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hp' := abs_lt.1 (re hp)
  have hq' := abs_lt.1 (re hq)
  have ma : a.entry .left (c.run u) ∈ closure half \ realPt '' dropped a.seam (a.port .right) (a.port .right) := by
    refine ⟨(turn_entry a .left).maps' (hc.sub ⟨u, iu, rfl⟩), ?_⟩
    rintro ⟨y, hy, hy'⟩
    rw [p1] at hy'
    have h1 : (y:ℂ) = p := OnePoint.coe_injective hy'
    have h2 : a.seam ≤ y := by
      rcases hy with hy | hy
      · rw [uIcc_of_le hm.2.le] at hy; exact hy.1.1
      · rw [mem_singleton_iff.1 hy]; exact hm.2.le
    rw [← h1, Complex.ofReal_re] at hp'
    linarith [hp'.2]
  have mb : a.entry .right (d.run v) ∈ closure half \ realPt '' dropped a.seam (a.port .right) (a.port .right) := by
    refine ⟨(turn_entry a .right).maps' (hd.sub ⟨v, iv, rfl⟩), ?_⟩
    rintro ⟨y, hy, hy'⟩
    have h2 : y ∈ Icc a.seam (a.port .right) := by
      rcases hy with hy | hy
      · rw [uIcc_of_le hm.2.le] at hy; exact hy.1
      · rw [mem_singleton_iff.1 hy]; exact ⟨hm.2.le, le_rfl⟩
    have h3 : realPt (y - a.port .right) = d.run v := (turn_entry a .right).inj (by
      rw [entry_real, ← hy']; congr 1; show _ + 1 * _ = _; ring)
    rcases h2.2.eq_or_lt with h4 | h4
    · rw [h4, sub_self] at h3
      have h5 : d.run v = d.run 0 := by
        rw [← h3, show d.run 0 = pt 0 from hd.start]; unfold realPt; rw [Complex.ofReal_zero]
      exact hv.1.ne' (hd.simple iv ⟨le_rfl, zero_le_one⟩ h5)
    · exact hd.clear _ ⟨by linarith [h2.1], by linarith⟩ ⟨v, iv, h3.symm⟩
  have h1 := (geomStep _ _ _ _ _ S).2.2 .right .right ma mb (u1.symm.trans v1)
  rw [p1, q1] at h1
  have h2 : p = q := OnePoint.coe_injective h1
  rw [h2] at hp'
  linarith [hp'.2, hq'.1]

end IGBlueprint.Lib.N63_9Fin
