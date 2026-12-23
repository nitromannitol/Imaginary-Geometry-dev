import IGBlueprint.Lib.N72_7FinAbkTwo
import IGBlueprint.Lib.N72_7FinAbkRed
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N64_8FinRad

/-!
# Node 72.7, `AbsBankN`: the two sides of the collision together

`abkPic_of : AbkOld → AbkNew → AbkPic`; `absBankN_of_two : AbkOld → AbkNew → AbsBankN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Lap (dn dn_cont)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N47_2Fin (Whole clk clk_mem clk_mono continuous_clk)

namespace Abk

local notation "I" => unitInterval

/-- **The clock of the path at an earlier time.** -/
theorem arc_cut {r : Radial} (h : Whole r) {u s : ℝ≥0} (hu : 0 < u) (hus : u ≤ s) : ∃ b ∈ I, (r.arc s).part 0 b = r.arc u ∧
    ∀ q ∈ Icc b 1, ∃ w ∈ Icc u s, (r.arc s).run q = pt (r.tip w) := by
  have hs : 0 < s := hu.trans_le hus
  have hs' : (0 : ℝ) < s := hs
  refine ⟨_, clk_mem s _, (h.arc_part hs hus).symm, fun q hq => ?_⟩
  have h1 : (u / s : ℝ) ≤ 1 := (div_le_one hs').2 hus
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc h1 (continuous_clk (r := r) s).continuousOn (show q ∈ Icc (clk r s (u / s)) (clk r s 1) by rw [h.clk_one hs]; exact hq)
  have ha0 : 0 ≤ a := (div_nonneg u.2 s.2).trans ha.1
  have h2 : ((a * s).toNNReal : ℝ) = a * s := Real.coe_toNNReal _ (mul_nonneg ha0 s.2)
  refine ⟨(a * s).toNNReal, ⟨?_, ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe, h2]; exact (div_le_iff₀ hs').1 ha.1
  · rw [← NNReal.coe_le_coe, h2]; exact mul_le_of_le_one_left s.2 ha.2
  · rw [← h.arc_run hs (v := (a * s).toNNReal) (by rw [← NNReal.coe_le_coe, h2]; exact mul_le_of_le_one_left s.2 ha.2), h2, mul_div_cancel_right₀ _ hs'.ne', e]

theorem ex_inj {α ε : ℝ} (hε : ε ≤ 1) : InjOn ex (hb α ε) := by
  rintro _ ⟨ζ, ⟨-, h1⟩, rfl⟩ _ ⟨ξ, ⟨-, h2⟩, rfl⟩ h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
  have hn' : ζ - ξ = ((n * (2 * π) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    have h3 : Complex.I * ζ = Complex.I * ξ + n * (2 * π * Complex.I) := hn
    push_cast; linear_combination h3
  have h4 : ‖ζ - ξ‖ < 2 * π := by
    rw [show ζ - ξ = (ζ - α) - (ξ - α) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith [Real.pi_gt_three])
  rw [hn', Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h4
  have h5 : |(n : ℝ)| < 1 := by by_contra h6; nlinarith [Real.two_pi_pos, not_lt.1 h6]
  have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [h6] at hn'
  have h7 : ζ = ξ := sub_eq_zero.1 (hn'.trans (by simp))
  rw [h7]

theorem pkt_of {p : ConeProfile} {x : DiskPair} {P : Sph} {t : ℝ} {v : ℝ≥0} {α ε₀ z₀ ε y : ℝ} {s : ℝ≥0} {l r : ℝ} {C₁ C₂ : Curve} {O : Set Sph}
    (hW : Whole (x.1.rest v)) (hA : N23_1Fin.AllGen x.1.W) 
    (hDm : ∀ u : Sph, u ∈ disc \ ((x.1.rest v).arc (T p x.1 - v)).trace → u ∈ closure (dT p x v) → u ∈ dT p x v)
    (hA' : Ang p x P v α) (hε : ε ≤ 1) (hy : α < y) (h2 : OldP p x t v α ε r C₂) (h1 : NewP p x t v α ε₀ z₀ ε y s l C₁ O) :
    Pkt p x t v α ε₀ z₀ ε y s l r (C₁.join C₂) O := by
  set R := x.1.rest v with hR
  set Q := R.arc s with hQ
  set Q₀ := R.arc (T p x.1 - v) with hQ₀
  have hT0 : 0 < T p x.1 - v := tsub_pos_of_lt hA'.lt
  obtain ⟨b, hbI, e0, hlate⟩ := arc_cut hW hT0 h1.time
  have hPt : Q₀.trace = Q.run '' Icc 0 b := by rw [hQ₀, ← e0]; exact N15_1.trace_part Q le_rfl hbI.1 hbI.2
  have hQt : Q.trace ⊆ Q₀.trace ∪ closure (dT p x v) := by
    rintro _ ⟨q, hq, rfl⟩
    rcases le_total q b with h | h
    · left; rw [hPt]; exact ⟨q, ⟨hq.1, h⟩, rfl⟩
    · right
      obtain ⟨w, hw, e⟩ := hlate q ⟨h, hq.2⟩
      rw [e]; exact h1.stay w hw
  -- the two arcs in the disc
  have hC : C₁.finish = C₂.start := h1.finish.trans h2.start.symm
  have hexc : ∀ {C : Curve}, C.trace ⊆ hb α ε → ContinuousOn ex C.trace := fun {C} hs z hz => by
    obtain ⟨ζ, -, rfl⟩ := hs hz
    exact ((OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.comp
      (N64_7Fin.cont_value (OnePoint.coe_ne_infty ζ))).continuousWithinAt
  have hei := ex_inj (α := α) hε
  obtain ⟨θ₁, s1⟩ := N47_2Fin.exists_seen (hexc h1.sub) (hei.mono h1.sub)
  obtain ⟨θ₂, s2⟩ := N47_2Fin.exists_seen (hexc h2.sub) (hei.mono h2.sub)
  have exα : ex (realPt α) = cpt α := by show pt (Complex.exp (Complex.I * α)) = pt (cis α); unfold cis; rw [mul_comm]
  have hB2 : (C₂.map ex).start = cpt α := by rw [s2.start, h2.start, exα]
  have hAB : (C₁.map ex).finish = (C₂.map ex).start := by rw [s1.finish, s2.start, hC]
  have hBQ : BackwardsOn (Q.part 0 b) (C₂.map ex) := by rw [e0]; exact h2.back
  obtain ⟨-, j2, j3⟩ := back_join (s1.simple.2 h1.simple) (s2.simple.2 h2.simple) hAB h1.back hbI hBQ fun a ha h => by
    rw [hB2]; rw [e0] at h; exact h1.fresh a ha h
  have hsim : (C₁.join C₂).Simple := N7_3Fin.simple_join hC h1.simple h2.simple fun q q1 q2 => by
    refine hei (h2.sub q2) (h2.sub (N15_8Fin.start_mem C₂)) ?_
    rw [h2.start, exα]
    exact h1.fresh _ (by rw [s1.trace]; exact ⟨q, q1, rfl⟩) (h2.back.1 (by rw [s2.trace]; exact ⟨q, q2, rfl⟩))
  have hCt := N7_3Fin.trace_join hC
  have hsub : (C₁.join C₂).trace ⊆ hb α ε := by rw [hCt]; exact union_subset h1.sub h2.sub
  have hK : IsCompact (C₁.trace ∪ C₂.trace) := (cl_trace C₁).isCompact.union (cl_trace C₂).isCompact
  have hKs : C₁.trace ∪ C₂.trace ⊆ hb α ε := union_subset h1.sub h2.sub
  have hexK : ContinuousOn ex (C₁.trace ∪ C₂.trace) := by rw [← hCt]; exact hexc hsub
  have hjoin : (C₁.join C₂).map ex = (C₁.map ex).join (C₂.map ex) := N63_6Fin.map_joinK hK hC subset_union_left subset_union_right hexK
  have hfin : ((C₁.map ex).join (C₂.map ex)).finish = (C₂.map ex).finish := by
    rw [← hjoin, (N47_2Fin.exists_seen (hexc hsub) (hei.mono hsub)).choose_spec.finish, s2.finish]
    obtain ⟨θ, hθ, -, e⟩ := N60_4Fin.join_split hC
    exact congrArg ex ((N31_6.finish_part (C₁.join C₂) θ 1).symm.trans (congrArg Curve.finish e))
  refine ⟨h1.before_cut, h1.free, h1.before, h2.after, hsim, hsub, ?_, ?_⟩
  · -- the bank
    have hgc : ContinuousOn (fun z => dn (radialCoverInv x.1.W v (value z))) (C₁.trace ∪ C₂.trace) := by
      obtain ⟨c1, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
      refine dn_cont.comp_continuousOn (c1.comp (fun z hz => ?_) fun z hz => ?_)
      · obtain ⟨ζ, -, rfl⟩ := hKs hz
        exact (N64_7Fin.cont_value (OnePoint.coe_ne_infty ζ)).continuousWithinAt
      · obtain ⟨ζ, h, rfl⟩ := hKs hz
        exact h.1
    rw [N63_6Fin.map_joinK hK hC subset_union_left subset_union_right hgc, h1.bank, h2.bank]
    exact N60_4Fin.join_adj _ h1.before.2.le h2.after.1.le
  · rw [hjoin]
    refine ⟨h1.off, h1.full, j3, ?_, ?_, h1.pocket, ?_⟩
    · rintro a ⟨ha, had⟩
      rw [j2] at ha
      rcases ha with ha | ha
      · exact h1.left a ⟨ha, had⟩
      · obtain ⟨U, u1, u2, u3, u4, θ, hθ, w1, w2, w3⟩ := h2.left a ⟨ha, had⟩
        refine ⟨U, u1, fun u hu => ⟨(u2 hu).1, fun h => ?_⟩, u3.mono_right h1.inside, u4, θ, ⟨hθ.1, hθ.2.trans hy⟩, w1, fun h => (hQt h).elim w2 w3,
          fun h => w3 (closure_mono h1.inside h)⟩
        rcases hQt h with h | h
        · exact (u2 hu).2 h
        · exact disjoint_left.1 u3 hu (hDm u (u2 hu) h)
    · rw [j2, union_inter_distrib_right, closure_union]
      exact union_subset_union h1.dense h2.dense
    · rw [hfin]
      rintro _ ⟨q, hq, rfl⟩
      rcases le_total b q with h | h
      · obtain ⟨w, hw, e⟩ := hlate q ⟨h, hq.2⟩
        rw [e]; exact h1.late w hw
      · -- before the collision
        have hz : (C₂.map ex).finish ∈ Q₀.trace := h2.back.1 (N15_8Fin.finish_mem _)
        have hq0 : 0 ≤ q := (N4_1.firstTime_mem Q _).1.trans hq.1
        rcases hbI.1.eq_or_lt with hb0 | hb0
        · have hqb : q = b := le_antisymm h (hb0 ▸ hq0)
          obtain ⟨w, hw, e⟩ := hlate q ⟨hqb.ge, hq.2⟩
          rw [e]; exact h1.late w hw
        · have h3 : Q.firstTime {(C₂.map ex).finish} = b * Q₀.firstTime {(C₂.map ex).finish} := by
            have := ft_part (X := Q) hb0 hbI.2 (z := (C₂.map ex).finish) (by rw [e0]; exact hz)
            rwa [e0] at this
          have hqb : q / b ∈ I := ⟨div_nonneg hq0 hb0.le, (div_le_one hb0).2 h⟩
          have h4 : Q₀.run (q / b) = Q.run q := by
            rw [hQ₀, ← e0, N17_1Fin.part_run Q hbI hqb, mul_div_cancel₀ _ hb0.ne']
          rw [← h4]
          refine h2.late ⟨_, ⟨?_, hqb.2⟩, rfl⟩
          rw [le_div_iff₀ hb0, mul_comm, ← h3]; exact hq.1

/-- A point off the past which is a limit of points of the domain is in the domain. -/
theorem dom_adh {r : Radial} (h : Whole r) (t : ℝ≥0) {u : Sph} (hu : u ∈ disc \ (r.arc t).trace) (hc : u ∈ closure (pt '' r.dom t)) : u ∈ pt '' r.dom t := by
  obtain ⟨⟨w, hw, rfl⟩, hn⟩ := hu
  have hcl : IsClosed (r.trace t) := (isCompact_Icc.image h.tip_cont).isClosed
  have hwt : w ∈ D \ r.trace t := ⟨hw, fun h1 => hn (by rw [h.arc_trace]; exact ⟨w, h1, rfl⟩)⟩
  have hop : IsOpen (connectedComponentIn (D \ r.trace t) w) := (Metric.isOpen_ball.sdiff hcl).connectedComponentIn
  obtain ⟨_, ⟨q, q1, rfl⟩, ⟨q', q2, e⟩⟩ := mem_closure_iff.1 hc _ (OnePoint.isOpenMap_coe _ hop) ⟨w, mem_connectedComponentIn hwt, rfl⟩
  rw [OnePoint.coe_injective e] at q2
  have hd : r.dom t = connectedComponentIn (D \ r.trace t) 0 := N64_8Fin.dom_comp h t
  rw [hd] at q2 ⊢
  exact ⟨w, by rw [connectedComponentIn_eq q2, ← connectedComponentIn_eq q1]; exact mem_connectedComponentIn hwt, rfl⟩

end Abk

/-- **The picture from its two sides.** -/
theorem abkPic_of (h1 : AbkOld) (h2 : AbkNew) : AbkPic := by
  intro p hp hc S hS
  filter_upwards [h1 p hp hc S hS, h2 p hp hc S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_pth hp)] with x a1 a2 a3 hf hsh d hd t ht e
  obtain ⟨v₁, hv₁, b1⟩ := a1 hf hsh d hd t ht e
  obtain ⟨v₂, hv₂, b2⟩ := a2 hf hsh d hd t ht e
  refine ⟨max v₁ v₂, max_lt hv₁ hv₂, fun v α hv hA => ?_⟩
  have hW := N61_2Fin.whole_rest a3.whole a3.gen v
  obtain ⟨ε₀, hε₀, z₀, hz₀, c2⟩ := b2 v α ((le_max_right _ _).trans_lt hv) hA
  refine ⟨ε₀, hε₀, z₀, hz₀, fun ε hε => ?_⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨r, C₂, d1⟩ := b1 v α ((le_max_left _ _).trans_lt hv) hA _ hm
  obtain ⟨y₁, hy₁, d2⟩ := c2 _ hm
  refine ⟨y₁, hy₁, fun y hy hy' => ?_⟩
  obtain ⟨s, l, C₁, O, d3⟩ := d2 y hy hy'
  have hP := Abk.pkt_of hW a3.gen (fun u hu h => Abk.dom_adh hW _ hu h) hA (min_le_right _ _) hy d1 d3
  have hsub : Abk.hb α (min ε 1) ⊆ Abk.hb α ε := image_mono fun ζ h => ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
  exact ⟨s, l, r, _, O, hP.before_cut, hP.free, hP.before, hP.after, hP.simple, hP.sub.trans hsub, hP.bank,
    hP.pic.off, hP.pic.full, hP.pic.back, hP.pic.left, hP.pic.dense, hP.pic.pocket.trans (image_mono hsub), hP.pic.late.trans (image_mono hsub)⟩

/-- **`AbsBankN` from the two open parts.** -/
theorem absBankN_of_two (h1 : AbkOld) (h2 : AbkNew) : AbsBankN := absBankN_of_pic (abkPic_of h1 h2)

end IGBlueprint.Lib.N72_7Fin
