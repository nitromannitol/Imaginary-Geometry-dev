import IGBlueprint.Lib.N76_4Index
import IGBlueprint.Lib.N76_4Transition
import IGBlueprint.Lib.N76_4Sides
import IGBlueprint.Lib.N76_4SewTwo
import IGBlueprint.Lib.N76_4Glued
import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_4Reverse

/-! Node 76.4: two welded wedges, one from each end, glued at a bead whose two shore intervals
overlap. The bead and its seam give the comparison map (`transition`), the loop through it has the
two sides (`loop_sides`), the two start sides are sewn (`sew_two`), and the sewn sphere is the welded
sphere (`glued_weld`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Poisson IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.N76_4Tr

/-! ## The half circle under `q ↦ -q⁻¹` -/

/-- The equation of the circle through `a` and `b` with centre on the real line. -/
def circ (a b : ℝ) (q : ℂ) : ℝ := Complex.normSq q - (a+b) * q.re + a*b

theorem circ_eq (a b : ℝ) (q : ℂ) :
    circ a b q = ‖q - (((a+b)/2 : ℝ) : ℂ)‖^2 - ((b-a)/2)^2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.conj_ofReal,
    Complex.re_mul_ofReal]
  unfold circ
  ring

theorem glue_mem_semi {a b : ℝ} (hab : a ≤ b) {q : ℂ} : q ∈ semi a b ↔ 0 < q.im ∧ circ a b q = 0 := by
  have h : 0 ≤ (b-a)/2 := by linarith
  refine and_congr_right fun _ => ?_
  rw [circ_eq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) h]

theorem glue_mem_inner {a b : ℝ} (hab : a ≤ b) {q : ℂ} :
    q ∈ innerHalf a b ↔ 0 < q.im ∧ circ a b q < 0 := by
  have h : 0 ≤ (b-a)/2 := by linarith
  refine and_congr_right fun _ => ?_
  rw [circ_eq, sub_neg, sq_lt_sq₀ (norm_nonneg _) h]

theorem mem_outer {a b : ℝ} (hab : a ≤ b) {q : ℂ} :
    q ∈ outerHalf a b ↔ 0 < q.im ∧ 0 < circ a b q := by
  have h : 0 ≤ (b-a)/2 := by linarith
  refine and_congr_right fun _ => ?_
  rw [circ_eq, sub_pos, sq_lt_sq₀ h (norm_nonneg _)]

theorem circ_flip {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {q : ℂ} (hq : q ≠ 0) :
    circ (-b⁻¹) (-a⁻¹) (-q⁻¹) = circ a b q / (a*b*Complex.normSq q) := by
  have hn : Complex.normSq q ≠ 0 := (Complex.normSq_pos.2 hq).ne'
  unfold circ
  rw [Complex.normSq_neg, Complex.normSq_inv, Complex.neg_re, Complex.inv_re]
  field_simp
  ring

theorem flip_im {q : ℂ} (hq : 0 < q.im) : 0 < (-q⁻¹).im := by
  have h0 : q ≠ 0 := fun h => by simp [h] at hq
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hq (Complex.normSq_pos.2 h0)

theorem glue_wedge_charts (γ T ℓ : ℝ) (hT : 0 < T) (hℓ : 0 < ℓ)
    (D : BeadSequence) (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    {t1 t2 : ℝ} (ht1 : t1 ∈ Ioo 0 T) (ht2 : t2 ∈ Ioo 0 T)
    (D1 : BeadSequence) (hd1 : WedgeData γ D1) (hm1 : Matched γ (Ioo 0 t1) D D1)
    (α1 : unitInterval → Sph) (c1 : ℝ → ℝ) (G1 : ℕ → Sph → Sph) (h1 : WedgeChart γ D1 α1 c1 G1)
    (hl1 : LocRem (pt ⁻¹' range α1))
    (D2 : BeadSequence) (hd2 : WedgeData γ D2) (hm2 : Matched γ (Ioo 0 t2) (revBeads T D) D2)
    (α2 : unitInterval → Sph) (c2 : ℝ → ℝ) (G2 : ℕ → Sph → Sph) (h2 : WedgeChart γ D2 α2 c2 G2)
    (hl2 : LocRem (pt ⁻¹' range α2))
    (n : ℕ) (hn : (D n).1 ∈ Ioo (T - t2) t1)
    (hov : max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
      min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
        ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal)) :
    ∃ (α : unitInterval → Sph) (G : ℕ → Sph → Sph),
      LWeld γ D T ℓ α G ∧ LocRem (pt ⁻¹' range α) := by
  have hτ : (D n).1 ∈ Ioo 0 t1 := ⟨lt_trans (sub_pos.2 ht2.2) hn.1, hn.2⟩
  have hτ' : (D n).1 ∈ Ioo (T - t2) T := ⟨hn.1, hn.2.trans ht1.2⟩
  obtain ⟨I1, he1s⟩ := index_start γ T D htimes hmarks ht1 D1 hd1 hm1
  obtain ⟨I2, he2s⟩ := index_end γ T ℓ D htimes hside hmarks ht2 D2 hd2 hm2
  have J1 : ∀ k, ∃ m, (D k).1 ∈ Ioo 0 t1 → (D1 m).1 = (D k).1 ∧ span γ D1 m = span γ D k ∧
      ∀ s x, massOn γ D1 (Ioi 0) m s x = massOn γ D (Ioo 0 T) k s x := fun k => by
    by_cases h : (D k).1 ∈ Ioo 0 t1
    · obtain ⟨m, hm⟩ := I1 k h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have J2 : ∀ k, ∃ m, (D k).1 ∈ Ioo (T - t2) T → (D2 m).1 = T - (D k).1 ∧
      span γ D2 m = (fun u => ℓ - u) ⁻¹' span γ D k ∧
      ∀ s x, massOn γ D2 (Ioi 0) m s.opp (-x) =
        ENNReal.ofReal ℓ - massOn γ D (Ioo 0 T) k s x := fun k => by
    by_cases h : (D k).1 ∈ Ioo (T - t2) T
    · obtain ⟨m, hm⟩ := I2 k h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e1 he1 using J1
  choose e2 he2 using J2
  obtain ⟨_, hs1, hm1'⟩ := he1 n hτ
  obtain ⟨_, hs2, hm2'⟩ := he2 n hτ'
  -- the clock value of the loop
  obtain ⟨u0, hu⟩ : ∃ u0, u0 ∈ span γ D n := by
    rw [totals_part γ D measurableSet_Ioo] at hov
    refine ⟨(max (beadTotals γ D (Ioo 0 (D n).1)).1 (beadTotals γ D (Ioo 0 (D n).1)).2 +
      min ((beadTotals γ D (Ioo 0 (D n).1)).1 + (fieldLength γ .left (D n).2.field).toReal)
        ((beadTotals γ D (Ioo 0 (D n).1)).2 + (fieldLength γ .right (D n).2.field).toReal)) / 2,
      fun s => ?_⟩
    have h1 := left_lt_add_div_two.2 hov
    have h2 := add_div_two_lt_right.2 hov
    cases s
    · exact ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _)⟩
    · exact ⟨(le_max_right _ _).trans_lt h1, h2.trans_le (min_le_right _ _)⟩
  have hu0 : 0 < u0 := lt_of_le_of_lt ENNReal.toReal_nonneg (hu .left).1
  have hu1 : u0 ∈ span γ D1 (e1 n) := by rw [hs1]; exact hu
  have hu2 : ℓ - u0 ∈ span γ D2 (e2 n) := by
    rw [hs2, mem_preimage, sub_sub_cancel]
    exact hu
  have hu20 : 0 < ℓ - u0 := lt_of_le_of_lt ENNReal.toReal_nonneg (hu2 .left).1
  -- its places on the two shores, and on the seams
  choose x hx1 using fun s => massOn_surj γ D1 hd1 (e1 n) hu1 s
  have hx : ∀ s, massOn γ D (Ioo 0 T) n s (x s) = ENNReal.ofReal u0 := fun s => by
    rw [← hm1']; exact hx1 s
  have hx2 : ∀ s, massOn γ D2 (Ioi 0) (e2 n) s (-(x s.opp)) = ENNReal.ofReal (ℓ - u0) := by
    intro s
    have h := hm2' s.opp (x s.opp)
    have hss : s.opp.opp = s := by cases s <;> rfl
    rw [hss, hx] at h
    rw [h, ENNReal.ofReal_sub _ hu0.le]
  obtain ⟨v0, hv0, hc10⟩ := clock_reach h1.clock_cont h1.clock_zero h1.clock_top hu0.le
  obtain ⟨w0, hw0, hc20⟩ := clock_reach h2.clock_cont h2.clock_zero h2.clock_top hu20.le
  -- the two loops and the comparison map
  obtain ⟨_, S1⟩ := loop_sides γ D1 hd1 α1 c1 G1 h1 (e1 n) u0 hu1 x hx1 v0 hv0 hc10
  obtain ⟨_, S2⟩ := loop_sides γ D2 hd2 α2 c2 G2 h2 (e2 n) (ℓ - u0) hu2 (fun s => -(x s.opp))
    hx2 w0 hw0 hc20
  change LoopSides (loopSet α2 G2 (e2 n) w0 (edge .left (-x .right)) (edge .right (-x .left)))
    (startSide D2 α2 G2 (e2 n) w0 (edge .left (-x .right)) (edge .right (-x .left)))
    (endSide D2 α2 G2 (e2 n) w0 (edge .left (-x .right)) (edge .right (-x .left))) at S2
  obtain ⟨Tr, hTr⟩ := transition γ ℓ D1 hd1 α1 c1 G1 h1 hl1 D2 hd2 α2 c2 G2 h2 (e1 n) (e2 n)
    (fun s y => by rw [hm1']; exact hm2' s y) (by rw [hs2, hs1])
  rw [hs1, hs2] at hTr
  set a := edge .left (x .left) with ha
  set b := edge .right (x .right) with hb
  have ha' : edge .left (-x .right) = -b⁻¹ := by simp [hb, edge, sgn, Real.exp_neg]
  have hb' : edge .right (-x .left) = -a⁻¹ := by simp [ha, edge, sgn, Real.exp_neg]
  have ha0 : a < 0 := by simp [ha, edge, sgn, Real.exp_pos]
  have hb0 : 0 < b := by simp [hb, edge, sgn, Real.exp_pos]
  have hab : a ≤ b := (ha0.trans hb0).le
  have hab' : -b⁻¹ ≤ -a⁻¹ := by
    have h1 := inv_pos.2 hb0
    have h2 := inv_lt_zero.2 ha0
    linarith
  rw [ha', hb'] at S2
  set J := span γ D n with hJ
  set J' := (fun u => ℓ - u) ⁻¹' J with hJ'
  have hJ0 : ∀ u ∈ J, 0 < u := fun u h => lt_of_le_of_lt ENNReal.toReal_nonneg (h .left).1
  have hJ0' : ∀ u ∈ J', 0 < u := fun u h => by
    have h' : u ∈ span γ D2 (e2 n) := by rw [hs2]; exact h
    exact lt_of_le_of_lt ENNReal.toReal_nonneg (h' .left).1
  -- the half circle of the one bead goes to that of the other
  have hex : ∀ q : ℂ, 0 < q.im → exchange (pt q) = pt (-q⁻¹) := fun q hq =>
    exchange_pt_ne fun h => by simp [h] at hq
  have hne : ∀ q : ℂ, 0 < q.im → q ≠ 0 := fun q hq h => by simp [h] at hq
  have hden : ∀ q : ℂ, 0 < q.im → a*b*Complex.normSq q < 0 := fun q hq =>
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha0 hb0) (Complex.normSq_pos.2 (hne q hq))
  have hflip : ∀ q : ℂ, 0 < q.im → circ (-b⁻¹) (-a⁻¹) (-q⁻¹) = circ a b q / (a*b*Complex.normSq q) :=
    fun q hq => circ_flip ha0.ne hb0.ne' (hne q hq)
  have hsemi : (fun q : ℂ => -q⁻¹) '' semi a b = semi (-b⁻¹) (-a⁻¹) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rw [glue_mem_semi hab] at hq
      rw [glue_mem_semi hab']
      exact ⟨flip_im hq.1, by rw [hflip q hq.1, hq.2, zero_div]⟩
    · intro w hw
      rw [glue_mem_semi hab'] at hw
      refine ⟨-w⁻¹, ?_, by simp⟩
      have hq := flip_im hw.1
      have h := hflip _ hq
      rw [show -(-w⁻¹)⁻¹ = w by simp, hw.2] at h
      rw [glue_mem_semi hab]
      exact ⟨hq, (div_eq_zero_iff.1 h.symm).resolve_right (hden _ hq).ne⟩
  -- the sewing
  have hO0 := ends_not_mem hd1 h1 (e1 n) hJ0
  have hO0' := ends_not_mem hd2 h2 (e2 n) hJ0'
  have himg := hTr.bij.image_eq
  have hTv0 : Tr (α1 v0) = α2 w0 := hTr.seam v0 w0 hv0 hw0 (by rw [hc10]; exact hu) (by rw [hc20, hc10])
  have hLO : loopSet α1 G1 (e1 n) v0 a b ⊆ overlapNbhd J c1 α1 G1 (e1 n) := by
    rintro z (rfl | ⟨q, ⟨w, hw, rfl⟩, rfl⟩)
    · exact Or.inr ⟨v0, ⟨hv0, by rw [hc10]; exact hu⟩, rfl⟩
    · exact Or.inl ⟨pt w, pt_half.2 hw.1, rfl⟩
  have hTL : Tr '' loopSet α1 G1 (e1 n) v0 a b =
      loopSet α2 G2 (e2 n) w0 (-b⁻¹) (-a⁻¹) := by
    unfold loopSet
    rw [image_insert_eq, hTv0, ← hsemi, image_image, image_image, image_image, image_image]
    refine congrArg _ (image_congr fun q hq => ?_)
    rw [hTr.bead _ (pt_half.2 hq.1), hex q hq.1]
  have hT0 : Tr '' (overlapNbhd J c1 α1 G1 (e1 n) ∩ startSide D1 α1 G1 (e1 n) v0 a b) ⊆
      endSide D2 α2 G2 (e2 n) w0 (-b⁻¹) (-a⁻¹) := by
    rintro _ ⟨z, ⟨hzO, hz⟩, rfl⟩
    have hzL : z ∉ loopSet α1 G1 (e1 n) v0 a b :=
      show z ∈ (loopSet α1 G1 (e1 n) v0 a b)ᶜ from S1.union ▸ Or.inl hz
    rcases hzO with ⟨p, ⟨q, hq, rfl⟩, rfl⟩ | ⟨v, ⟨hv1, hvJ⟩, rfl⟩
    · have hq' : 0 < q.im := hq
      have hin : q ∈ innerHalf a b := by
        rcases lt_trichotomy (circ a b q) 0 with h | h | h
        · exact (glue_mem_inner hab).2 ⟨hq', h⟩
        · exact absurd (Or.inr ⟨pt q, ⟨q, (glue_mem_semi hab).2 ⟨hq', h⟩, rfl⟩, rfl⟩) hzL
        · refine absurd ?_ (S1.disj.notMem_of_mem_left hz)
          exact Or.inr ⟨pt q, ⟨q, (mem_outer hab).2 ⟨hq', h⟩, rfl⟩, rfl⟩
      rw [glue_mem_inner hab] at hin
      rw [hTr.bead _ (pt_half.2 hq'), hex q hq']
      refine Or.inr ⟨_, ⟨_, (mem_outer hab').2 ⟨flip_im hq', ?_⟩, rfl⟩, rfl⟩
      rw [hflip q hq']
      exact div_pos_of_neg_of_neg hin.2 (hden q hq')
    · have hlt : v < v0 := by
        rcases lt_trichotomy v v0 with h | h | h
        · exact h
        · exact absurd (h ▸ mem_insert _ _) hzL
        · refine absurd ?_ (S1.disj.notMem_of_mem_left hz)
          exact Or.inl (Or.inr ⟨v, h, rfl⟩)
      have hcl : c1 v < u0 := hc10 ▸ h1.clock_mono ⟨v.2.1, hv1⟩ ⟨v0.2.1, hv0⟩ hlt
      have hu' : 0 ≤ ℓ - c1 v := by linarith
      obtain ⟨w, hw1, hw⟩ := clock_reach h2.clock_cont h2.clock_zero h2.clock_top hu'
      rw [hTr.seam v w hv1 hw1 hvJ hw]
      refine Or.inl (Or.inr ⟨w, ?_, rfl⟩)
      refine (lt_of_not_ge fun hle => ?_ : w0 < w)
      have := h2.clock_mono.monotoneOn ⟨w.2.1, hw1⟩ ⟨w0.2.1, hw0⟩ (show (w:ℝ) ≤ w0 from hle)
      rw [hw, hc20] at this
      linarith
  have hT1 : Tr '' (overlapNbhd J c1 α1 G1 (e1 n) ∩ endSide D1 α1 G1 (e1 n) v0 a b) ⊆
      startSide D2 α2 G2 (e2 n) w0 (-b⁻¹) (-a⁻¹) := by
    rintro _ ⟨z, ⟨hzO, hz⟩, rfl⟩
    have hzL : z ∉ loopSet α1 G1 (e1 n) v0 a b :=
      show z ∈ (loopSet α1 G1 (e1 n) v0 a b)ᶜ from S1.union ▸ Or.inr hz
    rcases hzO with ⟨p, ⟨q, hq, rfl⟩, rfl⟩ | ⟨v, ⟨hv1, hvJ⟩, rfl⟩
    · have hq' : 0 < q.im := hq
      have hout : q ∈ outerHalf a b := by
        rcases lt_trichotomy (circ a b q) 0 with h | h | h
        · refine absurd hz (S1.disj.notMem_of_mem_left ?_)
          exact Or.inr ⟨pt q, ⟨q, (glue_mem_inner hab).2 ⟨hq', h⟩, rfl⟩, rfl⟩
        · exact absurd (Or.inr ⟨pt q, ⟨q, (glue_mem_semi hab).2 ⟨hq', h⟩, rfl⟩, rfl⟩) hzL
        · exact (mem_outer hab).2 ⟨hq', h⟩
      rw [mem_outer hab] at hout
      rw [hTr.bead _ (pt_half.2 hq'), hex q hq']
      refine Or.inr ⟨_, ⟨_, (glue_mem_inner hab').2 ⟨flip_im hq', ?_⟩, rfl⟩, rfl⟩
      rw [hflip q hq']
      exact div_neg_of_pos_of_neg hout.2 (hden q hq')
    · have hlt : v0 < v := by
        rcases lt_trichotomy v v0 with h | h | h
        · refine absurd hz (S1.disj.notMem_of_mem_left ?_)
          exact Or.inl (Or.inr ⟨v, h, rfl⟩)
        · exact absurd (h ▸ mem_insert _ _) hzL
        · exact h
      have hcl : u0 < c1 v := hc10 ▸ h1.clock_mono ⟨v0.2.1, hv0⟩ ⟨v.2.1, hv1⟩ hlt
      have hu' : 0 ≤ ℓ - c1 v := (hJ0' (ℓ - c1 v) (by
        rw [hJ', mem_preimage, sub_sub_cancel]; exact hvJ)).le
      obtain ⟨w, hw1, hw⟩ := clock_reach h2.clock_cont h2.clock_zero h2.clock_top hu'
      rw [hTr.seam v w hv1 hw1 hvJ hw]
      refine Or.inl (Or.inr ⟨w, ?_, rfl⟩)
      refine (lt_of_not_ge fun hle => ?_ : w < w0)
      have := h2.clock_mono.monotoneOn ⟨w0.2.1, hw0⟩ ⟨w.2.1, hw1⟩ (show (w0:ℝ) ≤ w from hle)
      rw [hw, hc20] at this
      linarith
  obtain ⟨W, Φ, Φ', hS⟩ := sew_two _ _ _ _ _ _ _ Tr S1 S2 hTr.open1 hLO hO0.1 hO0.2
    (himg.symm ▸ hTr.open2) (himg.symm ▸ hO0'.1) (himg.symm ▸ hO0'.2) hTr.cont hTr.bij.injOn
    (fun z hz => (hTr.holo z hz).2) hTL hT0 hT1
  rw [← ha', ← hb'] at hS
  exact glued_weld γ T ℓ hT hℓ D htimes hside hmarks ht1 ht2 D1 hd1 α1 c1 G1 h1 hl1 D2 hd2 α2
    c2 G2 h2 hl2 n hn u0 hu e1 e2 (fun k hk => ⟨(he1 k hk).1, (he1 k hk).2.2⟩) he1s
    (fun k hk => ⟨(he2 k hk).1, (he2 k hk).2.2⟩) he2s x hx v0 w0 hv0 hw0 hc10 hc20 J J' hJ hJ'
    Tr hTr W Φ Φ' hS

end IGBlueprint.Lib.N76_4
