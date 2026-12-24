import IGBlueprint.Lib.N11_4LrwWal
import IGBlueprint.Lib.N10_7FinGlu
import IGBlueprint.Lib.N13_3FinGeo

/-!
# Node 11.4, the short curve at a label: the order of the chords

`Tie s c p`: the point `p` is joined to the wall `s` in the closed half plane, off the chord `c`.  No point is tied to both walls off the same chord
(`Tie.not_both`).  The points of a shield on the side `s` of a middle are tied to the wall `s` off the middle (`tie_shield`), and the points of the middle to the
other wall off the shield, if the shield misses a point of that wall (`tie_middle`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases Shield)
open IGBlueprint.Lib.N7_3Fin (Side1)
open IGBlueprint.Lib.N11_4Lrs (pt_half)

/-- The point `p` is joined to the wall `s` in the closed half plane, off `c`. -/
def Tie (s : Side) (c : Curve) (p : Sph) : Prop :=
  ∃ S : Set Sph, IsCompact S ∧ IsPreconnected S ∧ S ⊆ closure half ∧ pole ∉ S ∧ Disjoint S c.trace ∧ p ∈ S ∧ (S ∩ s.physicalRay).Nonempty

theorem Tie.move {s : Side} {c : Curve} {p q : Sph} (h : Tie s c p) {K : Set Sph} (cK : IsCompact K) (kK : IsPreconnected K) (hK : K ⊆ closure half)
    (hp : pole ∉ K) (hd : Disjoint K c.trace) (pK : p ∈ K) (qK : q ∈ K) : Tie s c q := by
  obtain ⟨S, s1, s2, s3, s4, s5, s6, x, s7, s8⟩ := h
  exact ⟨S ∪ K, s1.union cK, s2.union p s6 pK kK, union_subset s3 hK, fun h => h.elim s4 hp, s5.union_left hd, Or.inr qK, x, Or.inl s7, s8⟩

theorem Tie.of_wall {s : Side} {c : Curve} {K : Set Sph} (cK : IsCompact K) (kK : IsPreconnected K) (hK : K ⊆ closure half) (hp : pole ∉ K)
    (hd : Disjoint K c.trace) (hw : (K ∩ s.physicalRay).Nonempty) {q : Sph} (qK : q ∈ K) : Tie s c q := ⟨K, cK, kK, hK, hp, hd, qK, hw⟩

/-- **A chord separates the two walls.** -/
theorem Tie.not_both {s : Side} {c : Curve} (hc : halfChord c) {p : Sph} (h : Tie s c p) (h' : Tie s.opp c p) : False := by
  -- one compact set which meets both walls
  obtain ⟨S, cS, kS, hS, pS, dS, ⟨xL, hL0, hL⟩, xR, hR0, hR⟩ : ∃ S : Set Sph, IsCompact S ∧ IsPreconnected S ∧ S ⊆ closure half ∧ pole ∉ S ∧
      Disjoint S c.trace ∧ (∃ x : ℝ, x < 0 ∧ realPt x ∈ S) ∧ ∃ x : ℝ, 0 < x ∧ realPt x ∈ S := by
    obtain ⟨S, s1, s2, s3, s4, s5, s6, _, s7, x, s8, rfl⟩ := h
    obtain ⟨T, t1, t2, t3, t4, t5, t6, _, t7, y, t8, rfl⟩ := h'
    refine ⟨S ∪ T, s1.union t1, s2.union p s6 t6 t2, union_subset s3 t3, fun h => h.elim s4 t4, s5.union_left t5, ?_⟩
    cases s
    · have hx : 0 < (-1 : ℝ) * x := s8
      have hy : 0 < (1 : ℝ) * y := t8
      exact ⟨⟨x, by linarith, Or.inl s7⟩, y, by linarith, Or.inr t7⟩
    · have hx : 0 < (1 : ℝ) * x := s8
      have hy : 0 < (-1 : ℝ) * y := t8
      exact ⟨⟨y, by linarith, Or.inr t7⟩, x, by linarith, Or.inl s7⟩
  set J : Set ℂ := pt ⁻¹' S with hJ
  have cJ : IsCompact J := ((OnePoint.isClosed_iff_of_notMem pS).1 cS.isClosed).2
  have rng : pt '' J = S := by
    rw [hJ, image_preimage_eq_iff]
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq pS
    | coe z => exact ⟨z, rfl⟩
  have kJ : IsPreconnected J := (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 (rng.symm ▸ kS)
  obtain ⟨M, hM⟩ := cJ.isBounded.exists_norm_le
  have M0 : 0 < max M 0 + 1 := by have := le_max_right M 0; linarith
  obtain ⟨t, ht, np, far⟩ := N10_8Fin.leave (N11_3Fin.run_cont c) hc.1 hc.2.1 M0
  have sub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have ev : ∀ v ∈ Icc 0 t, pt (value (c.run v)) = c.run v := fun v hv => N17_2Chart.pt_value (np v hv)
  have cv : ContinuousOn (fun v => value (c.run v)) (Icc 0 t) :=
    (N10_8Fin.Wc.value_cont (K := c.run '' Icc 0 t) (by rintro ⟨v, hv, e⟩; exact np v hv e)).comp
      ((N11_3Fin.run_cont c).mono sub) (mapsTo_image _ _)
  obtain ⟨z, ⟨v, hv, e⟩, hz⟩ := N10_8Fin.cross_far cJ kJ (fun z hz => im_nn (hS hz)) hL0 hR0 hL hR (isPreconnected_Icc.image _ cv)
    (by rintro _ ⟨v, hv, rfl⟩; exact im_nn (by rw [ev v hv]; exact hc.2.2 ⟨v, sub hv, rfl⟩))
    ⟨0, ⟨le_rfl, ht.1⟩, by change value (c.run 0) = 0; rw [show c.run 0 = pt 0 from hc.1]; rfl⟩ (b := value (c.run t)) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    (fun z hz => by have := hM z hz; have := le_max_left M 0; linarith)
  have e' : value (c.run v) = z := e
  refine disjoint_left.1 dS hz ⟨v, sub hv, ?_⟩
  rw [← e', ev v hv]

/-! ### The pocket of a middle -/

section
variable {u : Curve} {s : Side} {r : Pocket}

/-- The straight way in the chart, from a point of the half plane or of the wall `s` to a point of the wall `s`. -/
theorem chart_way (S : Side1 s.opp u r) {q : ℂ} (hq : 0 < q.im ∨ 0 < s.sign * q.re ∧ q.im = 0) {x : ℝ} (hx : 0 < s.sign * x) :
    ∃ W : Set Sph, IsCompact W ∧ IsPreconnected W ∧ W ⊆ closure half ∧ pole ∉ W ∧ Disjoint W u.trace ∧ r.chart (pt q) ∈ W ∧ r.chart (realPt x) ∈ W := by
  set g : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * q + (t : ℂ) * (x : ℂ) with hg
  have cg : Continuous g := by fun_prop
  have re : ∀ t, (g t).re = (1 - t) * q.re + t * x := fun t => by simp [hg]
  have im : ∀ t, (g t).im = (1 - t) * q.im := fun t => by simp [hg]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t).im ∨ 0 < s.sign * (g t).re ∧ (g t).im = 0 := fun t ht => by
    rw [re, im]
    have e1 : s.sign * ((1 - t) * q.re + t * x) = (1 - t) * (s.sign * q.re) + t * (s.sign * x) := by ring
    rcases hq with h | ⟨h, h'⟩
    · rcases ht.2.eq_or_lt with rfl | h1
      · right; constructor
        · rw [e1]; simpa using hx
        · ring
      · left; exact mul_pos (by linarith) h
    · right
      refine ⟨?_, by rw [h', mul_zero]⟩
      rw [e1]
      rcases ht.2.eq_or_lt with rfl | h1
      · simpa using hx
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg ht.1 hx.le)
  have cl : ∀ t ∈ Icc (0 : ℝ) 1, pt (g t) ∈ closure half := fun t ht => N10_8Fin.mem_closed.2 (by
    rcases key t ht with h | h
    exacts [h.le, h.2.ge])
  have cW : ContinuousOn (fun t => r.chart (pt (g t))) (Icc 0 1) :=
    S.emb.cont.comp (OnePoint.continuous_coe.comp cg).continuousOn cl
  have off : ∀ t ∈ Icc (0 : ℝ) 1, r.chart (pt (g t)) ∉ u.trace := fun t ht h => by
    rw [← N10_7Fin.side_image S] at h
    obtain ⟨p, hp, e⟩ := h
    have e' := S.emb.inj (N9_3Fin.rim_sub _ hp) (cl t ht) e
    rcases rim_cases hp with rfl | ⟨y, hy, rfl⟩
    · exact OnePoint.coe_ne_infty _ e'.symm
    · have e2 : ((y : ℝ) : ℂ) = g t := OnePoint.coe_injective e'
      rcases key t ht with h | ⟨h, -⟩
      · rw [← e2, Complex.ofReal_im] at h; exact lt_irrefl _ h
      · rw [← e2, Complex.ofReal_re] at h
        have : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
        rw [this] at hy; linarith
  refine ⟨_, isCompact_Icc.image_of_continuousOn cW, isPreconnected_Icc.image _ cW, ?_, ?_, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases N7_3Fin.closed_cases (cl t ht) with h | h | ⟨y, h⟩
    · exact subset_closure (S.emb.up h)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · rcases key t ht with h1 | ⟨h1, -⟩
      · exact subset_closure (S.emb.up (pt_half.2 h1))
      · have e2 : g t = ((y : ℝ) : ℂ) := OnePoint.coe_injective h
        have h2 : pt (g t) ∈ Rim s.opp.opp := by
          rw [N9_3Fin.opp_opp]
          exact Or.inr (Or.inr ⟨y, by rw [e2, Complex.ofReal_re] at h1; exact h1, h.symm⟩)
        have h3 : r.chart (pt (g t)) ∈ Rim s.opp.opp := by rw [← N10_7Fin.rim_free S]; exact ⟨_, h2, rfl⟩
        exact N9_3Fin.rim_sub _ h3
  · rintro ⟨t, ht, e⟩
    refine off t ht ?_
    change r.chart (pt (g t)) = pole at e
    rw [e, ← S.fin]; exact N7_3Fin.finish_mem u
  · rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact off t ht
  · simp [hg]
  · simp [hg]; rfl

theorem chart_ray (S : Side1 s.opp u r) {x : ℝ} (hx : 0 < s.sign * x) : r.chart (realPt x) ∈ s.physicalRay := by
  have h2 : realPt x ∈ Rim s.opp.opp := by rw [N9_3Fin.opp_opp]; exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  have h3 : r.chart (realPt x) ∈ Rim s.opp.opp := by rw [← N10_7Fin.rim_free S]; exact ⟨_, h2, rfl⟩
  rw [N9_3Fin.opp_opp] at h3
  have x0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  rcases h3 with h | h | h
  · rw [← S.ends.1] at h
    have := S.emb.inj (N7_3Fin.realPt_mem x) (by rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_mem 0) h
    exact absurd (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective this)) x0
  · rw [← S.ends.2] at h
    have := S.emb.inj (N7_3Fin.realPt_mem x) N17_2Chart.pole_mem h
    exact absurd this (OnePoint.coe_ne_infty _)
  · exact h

theorem sign_pos (s : Side) : 0 < s.sign * s.sign := by cases s <;> simp [Side.sign]

/-- A point of the closed pocket off the middle is tied to the wall of the pocket. -/
theorem tie_pocket (S : Side1 s.opp u r) {p : Sph} (hp : p ∈ closure (onSphere r.dom)) (hu : p ∉ u.trace) : Tie s u p := by
  rw [N9_3Fin.S1.closure_dom S] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have key : ∃ z : ℂ, q = pt z ∧ (0 < z.im ∨ 0 < s.sign * z.re ∧ z.im = 0) := by
    rcases N7_3Fin.closed_cases hq with ⟨z, hz, rfl⟩ | rfl | ⟨y, rfl⟩
    · exact ⟨z, rfl, Or.inl hz⟩
    · exact absurd (by rw [S.ends.2, ← S.fin]; exact N7_3Fin.finish_mem u) hu
    · refine ⟨y, rfl, Or.inr ⟨?_, Complex.ofReal_im y⟩⟩
      rw [Complex.ofReal_re]
      by_contra hn
      refine hu (S.right (x := y) ?_)
      have : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
      rw [this]; linarith
  obtain ⟨z, rfl, hz⟩ := key
  obtain ⟨W, w1, w2, w3, w4, w5, w6, w7⟩ := chart_way S hz (sign_pos s)
  exact ⟨W, w1, w2, w3, w4, w5, w6, _, w7, chart_ray S (sign_pos s)⟩

end

theorem pocket_of {u : Curve} (hu : Middle u) (s : Side) : Side1 s.opp u (incident u s.sign) := by
  have h1 := N9_3Fin.middle_side1 hu s.opp
  rwa [N9_3Fin.opp_opp] at h1

/-- **The points of a shield are tied to its wall, off the middle.** -/
theorem tie_shield {u c : Curve} {s : Side} (hu : Middle u) (hc : Shield s u c) {p : Sph} (hp : p ∈ c.trace) (hn : p ∉ u.trace) : Tie s u p :=
  tie_pocket (pocket_of hu s) (hc.sub hp) hn

/-- **The points of the middle are tied to the other wall, off the shield.** -/
theorem tie_middle {u c : Curve} {s : Side} (hu : Middle u) (hc : Shield s u c) (hm : ∀ q ∈ u.trace, q ∈ c.trace → q = pt 0 ∨ q = pole)
    {x : Sph} (hx : x ∈ s.opp.physicalRay) (hxc : x ∉ c.trace) {p : Sph} (hp : p ∈ u.trace) (h0 : p ≠ pt 0) (h1 : p ≠ pole) : Tie s.opp c p := by
  have S := pocket_of hu s.opp
  set r := incident u s.opp.sign with hr
  -- the pocket on the other side misses the shield
  have miss : ∀ z : ℂ, 0 < z.im → r.chart (pt z) ∉ c.trace := fun z hz h => by
    have hin : r.chart (pt z) ∈ closure (onSphere r.dom) := by
      rw [N9_3Fin.S1.closure_dom S]; exact ⟨_, subset_closure (pt_half.2 hz), rfl⟩
    have hnu : r.chart (pt z) ∉ u.trace := fun h' => by
      obtain ⟨W, -, -, -, -, w5, w6, -⟩ := chart_way S (Or.inl hz) (sign_pos s.opp)
      exact disjoint_left.1 w5 w6 h'
    exact Tie.not_both hu.1 (tie_shield hu hc h hnu) (tie_pocket S hin hnu)
  -- the two points in the chart
  have hp' := hp
  rw [← N10_7Fin.side_image S] at hp'
  obtain ⟨q, hq, eq⟩ := hp'
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < s.opp.opp.sign * y ∧ q = realPt y := by
    rcases hq with rfl | rfl | ⟨y, hy, rfl⟩
    · exact absurd (eq.symm.trans S.ends.1) h0
    · exact absurd (eq.symm.trans S.ends.2) h1
    · exact ⟨y, hy, rfl⟩
  have hx' : x ∈ Rim s.opp.opp.opp := by rw [N9_3Fin.opp_opp]; exact Or.inr (Or.inr hx)
  rw [← N10_7Fin.rim_free S] at hx'
  obtain ⟨q', hq', eq'⟩ := hx'
  obtain ⟨y', hy', rfl⟩ : ∃ y' : ℝ, 0 < s.opp.sign * y' ∧ q' = realPt y' := by
    obtain ⟨w, hw, ew⟩ := hx
    have w0 : w ≠ 0 := fun h => by
      have h2 : 0 < s.opp.sign * w := hw
      rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    rcases hq' with rfl | rfl | ⟨y, hy, rfl⟩
    · have h2 : realPt w = pt 0 := ew.trans (eq'.symm.trans S.ends.1)
      exact absurd (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h2)) w0
    · have h2 : realPt w = pole := ew.trans (eq'.symm.trans S.ends.2)
      exact absurd h2 (OnePoint.coe_ne_infty _)
    · rw [N9_3Fin.opp_opp] at hy; exact ⟨y, hy, rfl⟩
  -- an arch between them
  set g : ℝ → ℂ := fun t => (((1 - t) * y + t * y' : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I with hg
  have cg : Continuous g := by fun_prop
  have im : ∀ t, (g t).im = t * (1 - t) := fun t => by simp [hg]
  have cl : ∀ t ∈ Icc (0 : ℝ) 1, pt (g t) ∈ closure half := fun t ht => N10_8Fin.mem_closed.2 (by
    rw [im]; exact mul_nonneg ht.1 (by linarith [ht.2]))
  have cW : ContinuousOn (fun t => r.chart (pt (g t))) (Icc 0 1) := S.emb.cont.comp (OnePoint.continuous_coe.comp cg).continuousOn cl
  have g0 : r.chart (pt (g 0)) = p := by rw [← eq]; simp [hg]; rfl
  have g1 : r.chart (pt (g 1)) = x := by rw [← eq']; simp [hg]; rfl
  have cases3 : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ 0 < (g t).im := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by rw [im]; exact mul_pos h (by linarith)))
  refine ⟨_, isCompact_Icc.image_of_continuousOn cW, isPreconnected_Icc.image _ cW, ?_, ?_, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, g0⟩, x,
    ⟨1, ⟨zero_le_one, le_rfl⟩, g1⟩, hx⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases cases3 t ht with rfl | rfl | h
    · change r.chart (pt (g 0)) ∈ _; rw [g0]; exact hu.1.2.2 hp
    · change r.chart (pt (g 1)) ∈ _; rw [g1]
      obtain ⟨w, -, rfl⟩ := hx
      exact N7_3Fin.realPt_mem w
    · exact subset_closure (S.emb.up (pt_half.2 h))
  · rintro ⟨t, ht, e⟩
    rcases cases3 t ht with rfl | rfl | h
    · exact h1 (g0.symm.trans e)
    · obtain ⟨w, -, rfl⟩ := hx
      exact OnePoint.coe_ne_infty _ (g1.symm.trans e)
    · obtain ⟨w, -, hw⟩ := S.emb.up (pt_half.2 h)
      exact OnePoint.coe_ne_infty _ (hw.trans e)
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ h
    rcases cases3 t ht with rfl | rfl | h2
    · change r.chart (pt (g 0)) ∈ _ at h
      rw [g0] at h
      rcases hm p hp h with h | h
      exacts [h0 h, h1 h]
    · change r.chart (pt (g 1)) ∈ _ at h
      rw [g1] at h; exact hxc h
    · exact miss _ h2 h

end IGBlueprint.Lib.N11_4Lrw
