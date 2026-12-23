import IGBlueprint.Lib.N26_1FinCut

/-!
# Node 50.2, step `LastStep`: the flow of old angles

`Old U s t x y`: the angle `x` at time `s` is moved to `y` at time `t` by the flow with the driver `U`, without collision. The relation is
strictly increasing (`Old.lt`), its domain is open and an interval (`Old.near`, `Old.conv`), it contracts, and it can be cut and joined.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.GapPath (gDrift antitone_gDrift gDrift_of_mem)
open IGBlueprint.Lib.N22_1Fin (flowAt flowAt_self hasDerivWithinAt_flowAt oldPoint_flowAt)

/-- The ray with the driver `U`; only the driver is used. -/
abbrev drv (U : ℝ → ℝ) : PlaneRay := ⟨U, fun _ => 0, fun _ => 0⟩

/-- The flow of old angles. -/
def Old (U : ℝ → ℝ) (s t x y : ℝ) : Prop := (drv U).oldPoint s t x y

variable {U : ℝ → ℝ} {s t m x y x' y' x₁ y₁ x₂ y₂ : ℝ}

/-- A function whose derivative is not negative where it is negative stays nonnegative. -/
theorem stay_nonneg {D D' : ℝ → ℝ} (h : ∀ u ∈ Icc s t, HasDerivWithinAt D (D' u) (Icc s t) u)
    (h1 : ∀ u ∈ Icc s t, D u < 0 → 0 ≤ D' u) (h0 : 0 ≤ D s) {v : ℝ} (hv : v ∈ Icc s t) : 0 ≤ D v := by
  by_contra hn
  push Not at hn
  have hc : ContinuousOn D (Icc s t) := fun u hu => (h u hu).continuousWithinAt
  have hc' : ContinuousOn D (Icc s v) := hc.mono (Icc_subset_Icc le_rfl hv.2)
  have hK : IsCompact (Icc s v ∩ D ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨w, ⟨hw, hw0⟩, hmax⟩ := hK.exists_isGreatest ⟨s, ⟨le_rfl, hv.1⟩, h0⟩
  have hw0 : 0 ≤ D w := hw0
  have hsub : Icc w v ⊆ Icc s t := Icc_subset_Icc hw.1 hv.2
  have hm : MonotoneOn D (Icc w v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc.mono hsub) (f' := D')
      (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Icc] at hu ⊢
      exact (h u (hsub (Ioo_subset_Icc_self hu))).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc] at hu
      refine h1 u (hsub (Ioo_subset_Icc_self hu)) ?_
      by_contra hc
      exact absurd (hmax ⟨⟨hw.1.trans hu.1.le, hu.2.le⟩, not_lt.1 hc⟩) (not_le.2 hu.1)
  linarith [hm ⟨le_rfl, hw.2⟩ ⟨hw.2, le_rfl⟩ hw.2]

/-- The path of an old angle, with a margin. -/
theorem Old.path (hU : Continuous U) (hst : s ≤ t) (h : Old U s t x y) : ∃ γ : ℝ → ℝ, γ s = x ∧ γ t = y ∧
    ContinuousOn γ (Icc s t) ∧ ∃ ε > 0, 3 * ε < π ∧ ∀ u ∈ Icc s t, γ u ∈ Icc (2 * ε) (2 * π - 2 * ε) ∧
      HasDerivWithinAt (fun v => γ v - U v) (Real.cot (γ u / 2)) (Icc s t) u := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have hc : ContinuousOn (fun u => g u + U u) (Icc s t) :=
    ContinuousOn.add (fun u hu => (h3 u hu).2.continuousWithinAt) hU.continuousOn
  obtain ⟨a, ha, hma⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hc
  obtain ⟨b, hb, hmb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hst) hc
  have ha0 := (h3 a ha).1.1
  have hb0 := (h3 b hb).1.2
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at hb0
  have hp := Real.pi_pos
  have ha0 : 0 < g a + U a := ha0
  have hb0 : 0 < 2 * π - (g b + U b) := by have : g b + U b < 2 * π := hb0; linarith
  refine ⟨fun u => g u + U u, h1, h2, hc, min (min (g a + U a) (2 * π - (g b + U b)) / 2) (π / 4), ?_, ?_, fun u hu => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact lt_min (half_pos (lt_min ha0 hb0)) (by linarith)
  · linarith [min_le_right (min (g a + U a) (2 * π - (g b + U b)) / 2) (π / 4)]
  · have := isMinOn_iff.1 hma u hu
    have e1 := min_le_left (min (g a + U a) (2 * π - (g b + U b)) / 2) (π / 4)
    have e2 := min_le_left (g a + U a) (2 * π - (g b + U b))
    show _ ≤ g u + U u
    linarith
  · have := isMaxOn_iff.1 hmb u hu
    have e1 := min_le_left (min (g a + U a) (2 * π - (g b + U b)) / 2) (π / 4)
    have e2 := min_le_right (g a + U a) (2 * π - (g b + U b))
    show g u + U u ≤ _
    linarith
  · refine (h3 u hu).2.congr (fun v _ => ?_) ?_ <;> · show g _ + U _ - U _ = g _; ring

theorem Old.mono (hU : Continuous U) (hst : s ≤ t) (h : Old U s t x y) (h' : Old U s t x' y') (hx : x ≤ x') : y ≤ y' := by
  have h1 := N26_1Fin.old_contract (e := drv U) hU hst h' h
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))] at h1
  linarith [nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)]

theorem Old.contr (hU : Continuous U) (hst : s ≤ t) (h : Old U s t x y) (h' : Old U s t x' y') : |y - y'| ≤ |x - x'| := by
  have key : ∀ {x y x' y' : ℝ}, Old U s t x y → Old U s t x' y' → x' ≤ x → y - y' ≤ x - x' := fun {x y x' y'} h h' hx => by
    have h1 := N26_1Fin.old_contract (e := drv U) hU hst h' h
    rw [max_eq_right (mul_nonneg (Real.exp_pos _).le (by linarith))] at h1
    have h2 : Real.exp (s / 2) * (x - x') ≤ Real.exp (t / 2) * (x - x') :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by linarith)
    exact le_of_mul_le_mul_left (h1.trans h2) (Real.exp_pos _)
  rcases le_total x' x with hx | hx
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - x'), abs_of_nonneg (by linarith [h'.mono hU hst h hx])]
    exact key h h' hx
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (by linarith : 0 ≤ x' - x), abs_of_nonneg (by linarith [h.mono hU hst h' hx])]
    exact key h' h hx

theorem Old.cut (h : Old U s t x y) (h1 : s ≤ m) (h2 : m ≤ t) : ∃ z, Old U s m x z ∧ Old U m t z y := by
  obtain ⟨g, g1, g2, g3⟩ := h
  refine ⟨g m + U m, ⟨g, g1, rfl, fun u hu => ?_⟩, g, rfl, g2, fun u hu => ?_⟩
  · exact ⟨(g3 u ⟨hu.1, hu.2.trans h2⟩).1, (g3 u ⟨hu.1, hu.2.trans h2⟩).2.mono (Icc_subset_Icc le_rfl h2)⟩
  · exact ⟨(g3 u ⟨h1.trans hu.1, hu.2⟩).1, (g3 u ⟨h1.trans hu.1, hu.2⟩).2.mono (Icc_subset_Icc h1 le_rfl)⟩

theorem Old.join {z : ℝ} (h : Old U s m x z) (h' : Old U m t z y) (h1 : s ≤ m) (h2 : m ≤ t) : Old U s t x y := by
  obtain ⟨g, g1, g2, g3⟩ := h
  obtain ⟨f, f1, f2, f3⟩ := h'
  have e : g m = f m := by linarith
  let G : ℝ → ℝ := fun u => if u ≤ m then g u else f u
  have eg : ∀ u ≤ m, G u = g u := fun u hu => ite_eq_left hu
  have ef : ∀ u, m ≤ u → G u = f u := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [eg _ le_rfl, e]
    · exact ite_eq_right (not_le.2 hu)
  refine ⟨G, by rw [eg _ h1]; exact g1, by rw [ef _ h2]; exact f2, fun u hu => ⟨?_, ?_⟩⟩
  · rcases le_total u m with h | h
    · rw [eg _ h]; exact (g3 u ⟨hu.1, h⟩).1
    · rw [ef _ h]; exact (f3 u ⟨h, hu.2⟩).1
  · rw [← Icc_union_Icc_eq_Icc h1 h2]
    refine HasDerivWithinAt.union ?_ ?_
    · rcases le_or_gt u m with h | h
      · have := (g3 u ⟨hu.1, h⟩).2.congr (f₁ := G) (fun v hv => eg v hv.2) (eg u h)
        rwa [← eg u h] at this
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun h' => absurd h'.2 (not_le.2 h)))
    · rcases le_or_gt m u with h | h
      · have := (f3 u ⟨h, hu.2⟩).2.congr (f₁ := G) (fun v hv => ef v hv.1) (ef u h)
        rwa [← ef u h] at this
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun h' => absurd h'.1 (not_le.2 h)))

/-- **The old angles form an interval.** -/
theorem Old.conv (hU : Continuous U) (hst : s ≤ t) (h₁ : Old U s t x₁ y₁) (h₂ : Old U s t x₂ y₂) (hx : x ∈ Icc x₁ x₂) :
    ∃ y, Old U s t x y := by
  obtain ⟨γ₁, a1, -, -, ε₁, b1, b2, b3⟩ := h₁.path hU hst
  obtain ⟨γ₂, c1, -, -, ε₂, d1, d2, d3⟩ := h₂.path hU hst
  have hp := Real.pi_pos
  set ε := min ε₁ ε₂ with hε
  have e1 : ε ≤ ε₁ := min_le_left _ _
  have e2 : ε ≤ ε₂ := min_le_right _ _
  have e0 : 0 < ε := lt_min b1 d1
  have e3 : ε < π := by linarith
  have hb := antitone_gDrift (m := 0) zero_le_one e0 e3.le
  have hD := fun u hu => hasDerivWithinAt_flowAt (U := U) hU e0 e3 s x hst (u := u) hu
  have cot : ∀ {z : ℝ}, z ∈ Icc ε (2 * π - ε) → Real.cot (z / 2) = gDrift 1 0 ε z := fun hz => by rw [gDrift_of_mem hz]; ring
  refine ⟨_, oldPoint_flowAt (e := drv U) hU e0 e3 hst fun u hu => ⟨?_, ?_⟩⟩
  · have := stay_nonneg (D := fun v => (flowAt U ε s x v - U v) - (γ₁ v - U v)) (fun v hv => (hD v hv).sub (b3 v hv).2) (fun v hv hlt => by
      rw [cot ⟨by linarith [(b3 v hv).1.1], by linarith [(b3 v hv).1.2]⟩]
      exact sub_nonneg.2 (hb (by have : (flowAt U ε s x v - U v) - (γ₁ v - U v) < 0 := hlt; linarith))) (by
      show 0 ≤ (flowAt U ε s x s - U s) - (γ₁ s - U s)
      rw [flowAt_self hU e0 e3, a1]; linarith [hx.1]) hu
    have h3 : 0 ≤ (flowAt U ε s x u - U u) - (γ₁ u - U u) := this
    show ε ≤ flowAt U ε s x u
    linarith [(b3 u hu).1.1]
  · have := stay_nonneg (D := fun v => (γ₂ v - U v) - (flowAt U ε s x v - U v)) (fun v hv => (d3 v hv).2.sub (hD v hv)) (fun v hv hlt => by
      rw [cot ⟨by linarith [(d3 v hv).1.1], by linarith [(d3 v hv).1.2]⟩]
      exact sub_nonneg.2 (hb (by have : (γ₂ v - U v) - (flowAt U ε s x v - U v) < 0 := hlt; linarith))) (by
      show 0 ≤ (γ₂ s - U s) - (flowAt U ε s x s - U s)
      rw [flowAt_self hU e0 e3, c1]; linarith [hx.2]) hu
    have h3 : 0 ≤ (γ₂ u - U u) - (flowAt U ε s x u - U u) := this
    show flowAt U ε s x u ≤ 2 * π - ε
    linarith [(d3 u hu).1.2]

/-- **The set of old angles is open.** -/
theorem Old.near (hU : Continuous U) (hst : s ≤ t) (h : Old U s t x y) : ∃ ε > 0, ∀ x', |x' - x| ≤ ε → ∃ y', Old U s t x' y' := by
  obtain ⟨γ, a1, -, -, ε, e0, e3, b3⟩ := h.path hU hst
  have hp := Real.pi_pos
  have e3 : ε < π := by linarith
  have hb := antitone_gDrift (m := 0) zero_le_one e0 e3.le
  refine ⟨ε, e0, fun x' hx' => ⟨_, oldPoint_flowAt (e := drv U) hU e0 e3 hst fun u hu => ?_⟩⟩
  have hD := fun u hu => hasDerivWithinAt_flowAt (U := U) hU e0 e3 s x' hst (u := u) hu
  have cot : ∀ v ∈ Icc s t, Real.cot (γ v / 2) = gDrift 1 0 ε (γ v) := fun v hv => by
    rw [gDrift_of_mem ⟨by linarith [(b3 v hv).1.1], by linarith [(b3 v hv).1.2]⟩]; ring
  have h1 := stay_nonneg (D := fun v => |x' - x| - ((flowAt U ε s x' v - U v) - (γ v - U v)))
    (fun v hv => ((hD v hv).sub (b3 v hv).2).const_sub _) (fun v hv hlt => by
      have hlt : |x' - x| - ((flowAt U ε s x' v - U v) - (γ v - U v)) < 0 := hlt
      rw [cot v hv]
      have := hb (show γ v ≤ flowAt U ε s x' v by linarith [abs_nonneg (x' - x)])
      linarith) (by
      show 0 ≤ |x' - x| - ((flowAt U ε s x' s - U s) - (γ s - U s))
      rw [flowAt_self hU e0 e3, a1]; linarith [le_abs_self (x' - x)]) hu
  have h2 := stay_nonneg (D := fun v => |x' - x| - ((γ v - U v) - (flowAt U ε s x' v - U v)))
    (fun v hv => ((b3 v hv).2.sub (hD v hv)).const_sub _) (fun v hv hlt => by
      have hlt : |x' - x| - ((γ v - U v) - (flowAt U ε s x' v - U v)) < 0 := hlt
      rw [cot v hv]
      have := hb (show flowAt U ε s x' v ≤ γ v by linarith [abs_nonneg (x' - x)])
      linarith) (by
      show 0 ≤ |x' - x| - ((γ s - U s) - (flowAt U ε s x' s - U s))
      rw [flowAt_self hU e0 e3, a1]; linarith [neg_abs_le (x' - x)]) hu
  have h1 : 0 ≤ |x' - x| - ((flowAt U ε s x' u - U u) - (γ u - U u)) := h1
  have h2 : 0 ≤ |x' - x| - ((γ u - U u) - (flowAt U ε s x' u - U u)) := h2
  exact ⟨show ε ≤ flowAt U ε s x' u by linarith [(b3 u hu).1.1], show flowAt U ε s x' u ≤ 2 * π - ε by linarith [(b3 u hu).1.2]⟩

/-- **Different old angles have different images.** -/
theorem Old.lt (hU : Continuous U) (hst : s ≤ t) (h : Old U s t x y) (h' : Old U s t x' y') (hx : x < x') : y < y' := by
  obtain ⟨γ, a1, a2, a3, ε, e0, e3, b3⟩ := h.path hU hst
  obtain ⟨δ, c1, c2, c3, ε', e0', e3', d3⟩ := h'.path hU hst
  have hp := Real.pi_pos
  set r := min ε ε' with hr
  have r0 : 0 < r := lt_min e0 e0'
  have r1 : r ≤ ε := min_le_left _ _
  have r2 : r ≤ ε' := min_le_right _ _
  have hs0 : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi r0 (by linarith)
  have hsin : ∀ z ∈ Icc (2 * r) (2 * π - 2 * r), Real.sin r ≤ Real.sin (z / 2) := fun z hz => by
    rcases le_total (z / 2) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith [hz.1])
    · rw [← Real.sin_pi_sub (z / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hz.2])
  set C := 1 / (2 * (Real.sin r * Real.sin r)) with hC
  have hC0 : 0 < C := by positivity
  have mg : ∀ v ∈ Icc s t, γ v ∈ Icc (2 * r) (2 * π - 2 * r) := fun v hv => ⟨by linarith [(b3 v hv).1.1], by linarith [(b3 v hv).1.2]⟩
  have md : ∀ v ∈ Icc s t, δ v ∈ Icc (2 * r) (2 * π - 2 * r) := fun v hv => ⟨by linarith [(d3 v hv).1.1], by linarith [(d3 v hv).1.2]⟩
  have hle : ∀ v ∈ Icc s t, γ v ≤ δ v := fun v hv => by
    have k1 : Old U s v x (γ v) := ⟨fun u => γ u - U u, by rw [← a1]; ring, by ring, fun u hu => by
      have hu' : u ∈ Icc s t := ⟨hu.1, hu.2.trans hv.2⟩
      refine ⟨?_, ?_⟩
      · show γ u - U u + U u ∈ Ioo 0 (2 * π)
        rw [sub_add_cancel]; exact ⟨by linarith [(b3 u hu').1.1], by linarith [(b3 u hu').1.2]⟩
      · show HasDerivWithinAt _ (Real.cot ((γ u - U u + U u) / 2)) _ _
        rw [sub_add_cancel]; exact (b3 u hu').2.mono (Icc_subset_Icc le_rfl hv.2)⟩
    have k2 : Old U s v x' (δ v) := ⟨fun u => δ u - U u, by rw [← c1]; ring, by ring, fun u hu => by
      have hu' : u ∈ Icc s t := ⟨hu.1, hu.2.trans hv.2⟩
      refine ⟨?_, ?_⟩
      · show δ u - U u + U u ∈ Ioo 0 (2 * π)
        rw [sub_add_cancel]; exact ⟨by linarith [(d3 u hu').1.1], by linarith [(d3 u hu').1.2]⟩
      · show HasDerivWithinAt _ (Real.cot ((δ u - U u + U u) / 2)) _ _
        rw [sub_add_cancel]; exact (d3 u hu').2.mono (Icc_subset_Icc le_rfl hv.2)⟩
    exact k1.mono hU hv.1 k2 hx.le
  have hcot : ∀ v ∈ Icc s t, -(C * (δ v - γ v)) ≤ Real.cot (δ v / 2) - Real.cot (γ v / 2) := fun v hv => by
    have s1 := hsin _ (mg v hv)
    have s2 := hsin _ (md v hv)
    have p1 : 0 < Real.sin (γ v / 2) := hs0.trans_le s1
    have p2 : 0 < Real.sin (δ v / 2) := hs0.trans_le s2
    have e : Real.cot (δ v / 2) - Real.cot (γ v / 2) = -(Real.sin ((δ v - γ v) / 2) / (Real.sin (δ v / 2) * Real.sin (γ v / 2))) := by
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_sub_div _ _ p2.ne' p1.ne', ← neg_div]
      congr 1
      rw [sub_div, Real.sin_sub]; ring
    rw [e, neg_le_neg_iff]
    have q1 : Real.sin ((δ v - γ v) / 2) ≤ (δ v - γ v) / 2 := Real.sin_le (by linarith [hle v hv])
    have q2 : Real.sin r * Real.sin r ≤ Real.sin (δ v / 2) * Real.sin (γ v / 2) := mul_le_mul s2 s1 hs0.le p2.le
    calc _ ≤ ((δ v - γ v) / 2) / (Real.sin (δ v / 2) * Real.sin (γ v / 2)) := div_le_div_of_nonneg_right q1 (by positivity)
      _ ≤ ((δ v - γ v) / 2) / (Real.sin r * Real.sin r) := div_le_div_of_nonneg_left (by linarith [hle v hv]) (by positivity) q2
      _ = _ := by rw [hC]; field_simp
  have hexp : ∀ u : ℝ, HasDerivAt (fun v => Real.exp (C * v)) (Real.exp (C * u) * C) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul C).exp
  have hm : MonotoneOn (fun v => Real.exp (C * v) * ((δ v - U v) - (γ v - U v))) (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ?_ (f' := fun u =>
      Real.exp (C * u) * C * ((δ u - U u) - (γ u - U u)) + Real.exp (C * u) * (Real.cot (δ u / 2) - Real.cot (γ u / 2))) (fun u hu => ?_) fun u hu => ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((c3.sub hU.continuousOn).sub (a3.sub hU.continuousOn))
    · rw [interior_Icc] at hu ⊢
      have hu' := Ioo_subset_Icc_self hu
      exact ((hexp u).hasDerivWithinAt.mul ((d3 u hu').2.sub (b3 u hu').2)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at hu
      have := hcot u (Ioo_subset_Icc_self hu)
      have e : Real.exp (C * u) * C * ((δ u - U u) - (γ u - U u)) + Real.exp (C * u) * (Real.cot (δ u / 2) - Real.cot (γ u / 2)) =
        Real.exp (C * u) * (C * (δ u - γ u) + (Real.cot (δ u / 2) - Real.cot (γ u / 2))) := by ring
      rw [e]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h1 := hm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [a1, a2, c1, c2] at h1
  have h2 : 0 < Real.exp (C * s) * ((x' - U s) - (x - U s)) := mul_pos (Real.exp_pos _) (by linarith)
  have h3 := pos_of_mul_pos_right (h2.trans_le h1) (Real.exp_pos _).le
  linarith

end IGBlueprint.Lib.N50_2Fin.LastZ
