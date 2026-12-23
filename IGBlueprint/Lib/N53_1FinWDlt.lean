import IGBlueprint.Lib.N53_1FinWFar
import IGBlueprint.Lib.N53_1FinHTai

/-!
# Node 53.1, landing of the arms: two walls through one point

`Bdp f g e`: the line `g` is on the side `e` of the line `f`, and `f` on the opposite side of `g`. For a common point of the two lines the
arguments `Λ`, `Λ'` of the secants to it on these two sides agree between the two lines up to the point, and differ by one turn after it (`dlt`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair logSecants_spec connected_turn_constant)
open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_arg argOf_mul)

variable {f g : ℝ → ℂ} {s s' : ℝ} {e : Side} {Λ Λ' : ℂ → ℝ}

theorem opp_opp (e : Side) : e.opp.opp = e := by cases e <;> rfl

theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

/-- Two ordered lines, seen from the space between them. -/
structure Bdp (f g : ℝ → ℂ) (e : Side) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  sub : sd1 f e.opp ⊆ sd1 g e.opp
  sub' : sd1 g e ⊆ sd1 f e

theorem Bdp.symm (h : Bdp f g e) : Bdp g f e.opp := ⟨h.lg, h.lf, by rw [opp_opp]; exact h.sub', h.sub⟩

theorem Bdp.mem (h : Bdp f g e) (u : ℝ) : f u ∈ closure (sd1 g e.opp) := by
  have := range_sub h.lf (pair_sd f e.opp) ⟨u, rfl⟩
  exact closure_mono h.sub this

/-- An extreme point on a vertical line. -/
theorem exists_ext (hf : ProperLine f) (e : Side) (c : ℝ) :
    ∃ u, (f u).re = c ∧ ∀ τ : ℝ, 0 < τ → f u - ((e.sign * τ : ℝ) : ℂ) * Complex.I ∉ range f := by
  let T : Set ℝ := {u | (f u).re = c}
  have hre : Continuous fun u => (f u).re := Complex.continuous_re.comp hf.cont
  obtain ⟨a, ha⟩ := (hf.lo.eventually_le_atBot (c - 1)).exists_forall_of_atBot
  obtain ⟨b, hb⟩ := (hf.hi.eventually_ge_atTop (c + 1)).exists_forall_of_atTop
  have ha : ∀ u ≤ a, (f u).re ≤ c - 1 := ha
  have hb : ∀ u ≥ b, c + 1 ≤ (f u).re := hb
  have hab : a ≤ b := by
    by_contra h
    have h1 := ha a le_rfl
    have h2 := hb a (not_le.1 h).le
    linarith
  have hTn : T.Nonempty := by
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc hab hre.continuousOn (show c ∈ Icc _ _ from
      ⟨by linarith [ha a le_rfl], by linarith [hb b le_rfl]⟩)
    exact ⟨u, hu⟩
  have hTc : IsCompact T := by
    refine isCompact_Icc.of_isClosed_subset (s := Icc a b) (isClosed_eq hre continuous_const) fun u hu => ?_
    have hu : (f u).re = c := hu
    exact ⟨not_lt.1 fun h => by linarith [ha u h.le], not_lt.1 fun h => by linarith [hb u h.le]⟩
  obtain ⟨u, hu, hmin⟩ := hTc.exists_isMinOn hTn
    (continuous_const.mul (Complex.continuous_im.comp hf.cont) : Continuous fun u => e.sign * (f u).im).continuousOn
  refine ⟨u, hu, fun τ hτ => ?_⟩
  rintro ⟨u', hu'⟩
  have h1 : (f u').re = c := by rw [hu']; have hu : (f u).re = c := hu; simpa using hu
  have h2 : e.sign * (f u).im ≤ e.sign * (f u').im := hmin (show u' ∈ T from h1)
  have h3 : (f u').im = (f u).im - e.sign * τ := by rw [hu']; simp
  have h4 : e.sign * e.sign = 1 := by rcases sign_cases e with h | h <;> rw [h] <;> norm_num
  rw [h3] at h2
  have : e.sign * ((f u).im - e.sign * τ) = e.sign * (f u).im - τ := by linear_combination (-τ) * h4
  linarith

theorem gd_of_ext (hf : ProperLine f) {G : Set ℂ} {u : ℝ} (h : ∀ τ : ℝ, 0 < τ → f u - ((e.sign * τ : ℝ) : ℂ) * Complex.I ∉ range f)
    (h0 : f u ∈ closure G) (hG : sd1 f e ⊆ G) (τ : ℝ) (hτ : 0 ≤ τ) : f u - ((e.sign * τ : ℝ) : ℂ) * Complex.I ∈ closure G := by
  rcases hτ.eq_or_lt with h1 | h1
  · rw [← h1]; simpa using h0
  · refine subset_closure (hG (mem_of_ray hf e fun τ' hτ' => ?_))
    have := h (τ + τ') (by linarith)
    convert this using 2
    push_cast; ring

/-- Far to the left only early times. -/
theorem early_of_left (hf : ProperLine f) (T : ℝ) : ∃ c, ∀ u, (f u).re ≤ c → u < T := by
  obtain ⟨b, hb⟩ := (hf.hi.eventually_ge_atTop 0).exists_forall_of_atTop
  have hb : ∀ u ≥ b, 0 ≤ (f u).re := hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T) (b := b)).exists_bound_of_continuousOn (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min (-1) (-|M| - 1), fun u hu => not_le.1 fun h => ?_⟩
  rcases le_total u b with h1 | h1
  · have := (hM u ⟨h, h1⟩)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_le] at this
    linarith [min_le_right (-1) (-|M| - 1), le_abs_self M]
  · linarith [hb u h1, min_le_left (-1) (-|M| - 1)]

theorem late_of_right (hf : ProperLine f) (T : ℝ) : ∃ c, ∀ u, c ≤ (f u).re → T < u := by
  obtain ⟨b, hb⟩ := (hf.lo.eventually_le_atBot 0).exists_forall_of_atBot
  have hb : ∀ u ≤ b, (f u).re ≤ 0 := hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := b) (b := T)).exists_bound_of_continuousOn (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨max 1 (|M| + 1), fun u hu => not_le.1 fun h => ?_⟩
  rcases le_total b u with h1 | h1
  · have := (hM u ⟨h1, h⟩)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_le] at this
    linarith [le_max_right 1 (|M| + 1), le_abs_self M]
  · linarith [hb u h1, le_max_left 1 (|M| + 1)]

/-- Early points of a line are to the left of a given point. -/
theorem early_left (hf : ProperLine f) (r : ℝ) : ∃ T, ∀ u ≤ T, (f u).re < r :=
  (hf.lo.eventually_lt_atBot r).exists_forall_of_atBot

/-- **The value at a good point.** -/
theorem gd_val (hf : ProperLine f) (h : Sl f s e Λ) {y : ℂ} (hy : Gd f e y) (hn : y.re ≠ (f s).re) : Λ y = Qe e (f s - y) := by
  obtain ⟨T, hT⟩ := early_left hf (f s).re
  obtain ⟨c, hc⟩ := early_of_left hf (min T s)
  obtain ⟨u, hu, hu'⟩ := exists_ext hf e c
  have h1 := hc u hu.le
  have h2 : (f u).re < (f s).re := hT u (h1.le.trans (min_le_left _ _))
  have h3 := kap hf h.cont h.arg hy (gd_of_ext hf hu' (range_sub hf (pair_sd f e) ⟨u, rfl⟩) Subset.rfl) hn h2.ne
  rw [h.left u (h1.trans_le (min_le_right _ _)), secant_principal hf fun r hr => hT r (hr.trans (h1.le.trans (min_le_left _ _))),
    qe_right e (v := f s - f u) (by rw [Complex.sub_re]; linarith), sub_self] at h3
  linarith

/-- The argument along the own line, far to the right. -/
theorem own_right (hf : ProperLine f) (h : Sl f s e Λ) : ∃ T > s, ∀ u ≥ T, Λ (f u) = (f u - f s).arg + e.sign * π := by
  obtain ⟨T₀, hT₀⟩ := (hf.hi.eventually_gt_atTop (f s).re).exists_forall_of_atTop
  set T := max T₀ (s + 1)
  have hTs : s < T := by linarith [le_max_right T₀ (s + 1)]
  have hT : ∀ u ≥ T, (f s).re < (f u).re := fun u hu => hT₀ u ((le_max_left _ _).trans hu)
  obtain ⟨c, hc⟩ := late_of_right hf T
  obtain ⟨u₀, hu, hu'⟩ := exists_ext hf e c
  have hu₀ : T < u₀ := hc u₀ hu.ge
  have h3 := gd_val hf h (gd_of_ext hf hu' (range_sub hf (pair_sd f e) ⟨u₀, rfl⟩) Subset.rfl) (hT u₀ hu₀.le).ne'
  rw [qe_left e (by rw [Complex.sub_re]; linarith [hT u₀ hu₀.le]), neg_sub] at h3
  refine ⟨T, hTs, fun u hu => ?_⟩
  have hne : ∀ u ∈ Ici T, f u ∈ Csd f s e := fun u hu => line_mem hf e (hTs.trans_le hu).ne'
  have h4 := connected_turn_constant (d := fun u => Λ (f u) - ((f u - f s).arg + e.sign * π)) (isPreconnected_Ici (a := T))
    ((h.cont.comp hf.cont.continuousOn hne).sub (ContinuousOn.add (fun u hu => ?_) continuousOn_const)) (fun u hu => ?_)
    hu (show u₀ ∈ Ici T from hu₀.le)
  · simp only [h3, sub_self] at h4; linarith
  · refine (ContinuousAt.comp (g := Complex.arg) (f := fun u => f u - f s) (Complex.continuousAt_arg (Or.inl ?_))
      (hf.cont.sub continuous_const).continuousAt).continuousWithinAt
    rw [Complex.sub_re]; linarith [hT u hu]
  · have h5 : 0 < (f u - f s).re := by rw [Complex.sub_re]; linarith [hT u hu]
    have h6 := qe_left e (v := f s - f u) (by rw [Complex.sub_re]; linarith [hT u hu])
    rw [neg_sub] at h6
    rw [← h6]
    exact argOf_diff (h.arg _ (hne u hu)) (qe_arg e fun h0 => by
      rw [← neg_sub, neg_eq_zero] at h0; rw [h0] at h5; simp at h5)

/-- The point of the other line is on the side, and is not the common point. -/
theorem Bdp.csd (h : Bdp f g e) (h0 : f s = g s') {u : ℝ} (hu : u ≠ s) : f u ∈ Csd g s' e.opp :=
  ⟨h.mem u, fun h1 => hu (h.lf.inj ((show f u = g s' from h1).trans h0.symm))⟩

/-- **The difference on the line.** -/
theorem dlt_line (h : Bdp f g e) (h0 : f s = g s') (h1 : Sl f s e Λ) (h2 : Sl g s' e.opp Λ') :
    (∀ u < s, Λ (f u) = Λ' (f u)) ∧ ∀ u > s, Λ (f u) = Λ' (f u) + fullTurn * e.sign := by
  have hf := h.lf
  have hc : ∀ J : Set ℝ, (∀ u ∈ J, u ≠ s) → ContinuousOn (fun u => Λ (f u) - Λ' (f u)) J := fun J hJ =>
    (h1.cont.comp hf.cont.continuousOn fun u hu => line_mem hf e (hJ u hu)).sub
      (h2.cont.comp hf.cont.continuousOn fun u hu => h.csd h0 (hJ u hu))
  have hi : ∀ u, u ≠ s → ∃ j : ℤ, Λ (f u) - Λ' (f u) = j * fullTurn := fun u hu =>
    argOf_diff (h1.arg _ (line_mem hf e hu)) (by rw [h0]; exact h2.arg _ (h.csd h0 hu))
  have hgd : ∀ u, (∀ τ : ℝ, 0 < τ → f u - ((e.opp.sign * τ : ℝ) : ℂ) * Complex.I ∉ range f) → Gd g e.opp (f u) := fun u hu =>
    gd_of_ext hf hu (h.mem u) h.sub
  constructor
  · intro u hu
    obtain ⟨T, hT⟩ := early_left hf (f s).re
    obtain ⟨c, hc'⟩ := early_of_left hf (min T s)
    obtain ⟨u₀, k1, k2⟩ := exists_ext hf e.opp c
    have k3 := hc' u₀ k1.le
    have k4 : (f u₀).re < (f s).re := hT u₀ (k3.le.trans (min_le_left _ _))
    have k5 := gd_val h.lg h2 (hgd u₀ k2) (by rw [← h0]; exact k4.ne)
    rw [← h0, qe_right _ (by rw [Complex.sub_re]; linarith)] at k5
    have k6 := h1.left u₀ (k3.trans_le (min_le_right _ _))
    rw [secant_principal hf fun r hr => hT r (hr.trans (k3.le.trans (min_le_left _ _)))] at k6
    have := connected_turn_constant (isPreconnected_Iio (a := s)) (hc _ fun u hu => ne_of_lt hu) (fun u hu => hi u (ne_of_lt hu)) hu
      (show u₀ ∈ Iio s from k3.trans_le (min_le_right _ _))
    simp only [k5, k6, sub_self] at this
    linarith
  · intro u hu
    obtain ⟨T, hTs, hT⟩ := own_right hf h1
    obtain ⟨T₀, hT₀⟩ := (hf.hi.eventually_gt_atTop (f s).re).exists_forall_of_atTop
    obtain ⟨c, hc'⟩ := late_of_right hf (max T T₀)
    obtain ⟨u₀, k1, k2⟩ := exists_ext hf e.opp c
    have k3 := hc' u₀ k1.ge
    have k4 : (f s).re < (f u₀).re := hT₀ u₀ ((le_max_right _ _).trans k3.le)
    have k5 := gd_val h.lg h2 (hgd u₀ k2) (by rw [← h0]; exact k4.ne')
    rw [← h0, qe_left _ (by rw [Complex.sub_re]; linarith), neg_sub, opp_sign] at k5
    have k6 := hT u₀ ((le_max_left _ _).trans k3.le)
    have := connected_turn_constant (isPreconnected_Ioi (a := s)) (hc _ fun u hu => ne_of_gt hu) (fun u hu => hi u (ne_of_gt hu)) hu
      (show u₀ ∈ Ioi s from hTs.trans ((le_max_left _ _).trans_lt k3))
    simp only [k5, k6] at this
    unfold fullTurn; linarith

/-- **The difference between the lines.** -/
theorem dlt (h : Bdp f g e) (h0 : f s = g s') (h1 : Sl f s e Λ) (h2 : Sl g s' e.opp Λ') {w : ℂ}
    (hw : w ∈ closure (sd1 f e)) (hw' : w ∈ closure (sd1 g e.opp)) (hx : w ≠ f s) :
    Λ w = Λ' w ∨ Λ w = Λ' w + fullTurn * e.sign := by
  have onf : ∀ u, f u ≠ f s → Λ (f u) = Λ' (f u) ∨ Λ (f u) = Λ' (f u) + fullTurn * e.sign := fun u hu => by
    obtain ⟨a1, a2⟩ := dlt_line h h0 h1 h2
    rcases lt_trichotomy u s with h3 | h3 | h3
    · exact Or.inl (a1 u h3)
    · exact absurd (by rw [h3]) hu
    · exact Or.inr (a2 u h3)
  have ong : ∀ u, g u ≠ f s → Λ (g u) = Λ' (g u) ∨ Λ (g u) = Λ' (g u) + fullTurn * e.sign := fun u hu => by
    obtain ⟨a1, a2⟩ := dlt_line h.symm h0.symm h2 (by rw [opp_opp]; exact h1)
    rcases lt_trichotomy u s' with h3 | h3 | h3
    · exact Or.inl (a1 u h3).symm
    · exact absurd (by rw [h3, h0]) hu
    · have := a2 u h3
      rw [opp_sign] at this
      exact Or.inr (by linarith)
  obtain ⟨fo, fo', fd, fr⟩ := (pair_sd f e).props h.lf
  obtain ⟨go, go', gd, gr⟩ := (pair_sd g e.opp).props h.lg
  have key : ∀ x, x ∈ closure (sd1 f e) → x ∈ closure (sd1 g e.opp) → x ∉ sd1 f e ∩ sd1 g e.opp → x ∈ range f ∨ x ∈ range g := by
    intro x hx1 hx2 hx3
    by_contra hcon
    push Not at hcon
    have k1 : x ∈ sd1 f e ∪ sd1 f e.opp := by rw [fr]; exact hcon.1
    have k2 : x ∈ sd1 g e.opp ∪ sd1 g e.opp.opp := by rw [gr]; exact hcon.2
    exact hx3 ⟨k1.resolve_right (not_opp h.lf hx1), k2.resolve_right (not_opp h.lg hx2)⟩
  have on2 : ∀ x, x ∈ range f ∨ x ∈ range g → x ≠ f s → Λ x = Λ' x ∨ Λ x = Λ' x + fullTurn * e.sign := by
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩) hx
    · exact onf u hx
    · exact ong u hx
  by_cases hwo : w ∈ sd1 f e ∩ sd1 g e.opp
  swap
  · exact on2 w (key w hw hw' hwo) hx
  set W := sd1 f e ∩ sd1 g e.opp with hW
  have hWo : IsOpen W := fo.inter go
  set P := connectedComponentIn W w with hPd
  have hPo : IsOpen P := hWo.connectedComponentIn
  have hPc : IsPreconnected P := isPreconnected_connectedComponentIn
  have hPW : P ⊆ W := connectedComponentIn_subset _ _
  have hwP : w ∈ P := mem_connectedComponentIn hwo
  have hxW : f s ∉ W := fun h3 => (show f s ∈ (range f)ᶜ from fr ▸ Or.inl h3.1) ⟨s, rfl⟩
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q ∈ closure P, q ∉ P ∧ q ≠ f s := by
    by_contra hcon
    push Not at hcon
    have k1 : ({f s}ᶜ : Set ℂ) ⊆ P := by
      have hpc : IsPreconnected ({f s}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (f s)).isPreconnected
      refine hpc.subset_of_closure_inter_subset hPo ⟨w, hx, hwP⟩ fun x hx => ?_
      exact by_contra fun h3 => hx.2 (hcon x hx.1 h3)
    have k2 : f (s + 1) ∈ P := k1 fun h3 => by
      have := h.lf.inj (show f (s + 1) = f s from h3); linarith
    exact (show f (s + 1) ∈ (range f)ᶜ from fr ▸ Or.inl (hPW k2).1) ⟨_, rfl⟩
  have hqW : q ∉ W := fun h3 => by
    refine hq2 ?_
    have k1 : IsPreconnected (insert q P) := hPc.subset_closure (subset_insert _ _) (insert_subset hq1 subset_closure)
    exact k1.subset_connectedComponentIn (mem_insert_of_mem _ hwP) (insert_subset h3 hPW) (mem_insert _ _)
  have hcl1 : ∀ x ∈ insert q P, x ∈ closure (sd1 f e) ∧ x ∈ closure (sd1 g e.opp) ∧ x ≠ f s := by
    rintro x (rfl | hxP)
    · exact ⟨closure_mono (hPW.trans inter_subset_left) hq1, closure_mono (hPW.trans inter_subset_right) hq1, hq3⟩
    · exact ⟨subset_closure (hPW hxP).1, subset_closure (hPW hxP).2, fun h3 => hxW (h3 ▸ hPW hxP)⟩
  have h3 := connected_turn_constant (d := fun x => Λ x - Λ' x)
    (hPc.subset_closure (subset_insert _ _) (insert_subset hq1 subset_closure))
    ((h1.cont.mono fun x hx => ⟨(hcl1 x hx).1, (hcl1 x hx).2.2⟩).sub
      (h2.cont.mono fun x hx => ⟨(hcl1 x hx).2.1, by rw [← h0]; exact (hcl1 x hx).2.2⟩))
    (fun x hx => argOf_diff (h1.arg x ⟨(hcl1 x hx).1, (hcl1 x hx).2.2⟩) (by
      rw [h0]; exact h2.arg x ⟨(hcl1 x hx).2.1, by rw [← h0]; exact (hcl1 x hx).2.2⟩))
    (mem_insert_of_mem q hwP) (mem_insert q P)
  have h3 : Λ w - Λ' w = Λ q - Λ' q := h3
  rcases on2 q (key q (hcl1 q (mem_insert _ _)).1 (hcl1 q (mem_insert _ _)).2.1 hqW) hq3 with h4 | h4
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end IGBlueprint.Lib.N53_1Fin
