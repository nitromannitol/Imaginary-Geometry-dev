import IGBlueprint.Lib.N68_1FinInn
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N63_6FinCut

/-!
# Node 68.1: the last step

`stop_later`: the stop of the bank of `u` is not before the time `tv`. `lastStep`: the stopped arm is the image of the inner stopped arm, continued along the
walk; the stop is the farthest visited point of the shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (wp)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {a : ℝ} {P : SphereMap} {s : Side}

namespace Sit

variable (S : Sit d u C D₀)
include S

/-- **The bank has no designated visit before the time `tv`.** -/
theorem stop_later (h : Lf d u C D₀ a P) {v tv : ℝ} {pos : ℝ → ℝ} (T : Tail d u D₀ a s v tv pos) {t y : ℝ} (ht : t ∈ I) (hy : y ∈ s.opp.ray)
    (e : (geometricBanks d.K d.w u d.g s).run t = wp (ps u y)) : tv ≤ t := by
  by_contra hn
  have hn' := not_le.1 hn
  have hq := S.cht.hq
  obtain ⟨p1, -, -, -, p5⟩ := S.inner_banks h
  replace p5 := p5 s
  obtain ⟨b1, b2, b3, b4⟩ := ban_shape hq p1 s
  have hsm := (S.banks_is.ord.1 s).1
  have hβI : bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s ∈ I := N4_1.firstTime_mem _ _
  have hW : Win d.e y ∧ realPt y ∈ (Fusion.past (Fus d u)).trace := (S.des_iff hy).1 ⟨t, ht, e⟩
  -- the visit is seen in the cell
  obtain ⟨z, hz, ez⟩ : ∃ z ∈ (geometricBanks d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) s).trace,
      P z = (geometricBanks d.K d.w u d.g s).run t := by
    have h1 : (geometricBanks d.K d.w u d.g s).run t ∈ ((geometricBanks d.K d.w u d.g s).part 0 (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s)).trace := by
      rw [N15_1.trace_part _ le_rfl hβI.1 hβI.2]; exact ⟨t, ⟨ht.1, hn'.le.trans T.le⟩, rfl⟩
    rwa [← p5, N54_1Fin.trace_map_on (h.up.cont.mono b3)] at h1
  have hcv := h.up.cover z (b3 hz)
  rw [ez, e, ps_cover S.hu] at hcv
  set x := coverIn (d.relative D₀ u) z with hx
  have hxh : x ∈ closure half := cin_mem hq (b3 hz)
  have hxt : x ∈ (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace := by
    rw [proj_gen hq p1.1]; exact ⟨z, b4 hz, rfl⟩
  have hxf : x ∈ frontier half := by
    rw [N1_1.isOpen_half.frontier_eq]
    refine ⟨hxh, fun h1 => N59_1Fin.real_not_half y ?_⟩
    rw [hcv]
    have h2 := S.frm.cell_strip.1.1.1.2.2.1.mapsTo h1
    rw [← N64_2Fin.par_open S.he S.he0]; exact image_mono S.frm.sub_disc h2
  have hxp : x ≠ pole := fun h1 => by
    refine S.cel.exit ?_
    rw [← h1, ← hcv, ← ps_cover S.hu y, proj_gen S.hu S.lifted, ← e]
    exact ⟨_, ((pre_of_ordered S.banks_is.ord).back s).1 ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := front_real hxf hxp
  rw [hx₀] at hcv hxt
  by_cases hs : x₀ ∈ s.ray
  · -- the other shore
    refine S.arc_free hs ?_
    rw [← hcv]
    refine S.amb_wall ?_ hy hW.1
    rw [hcv]
    exact S.shore_sub s.opp (mem_image_of_mem _ (subset_closure ⟨x₀, by rw [opp_opp]; exact hs, rfl⟩))
  · -- the shore of the tail
    have h1 : |x₀| ≤ |v| ∧ s.opp.sign * |x₀| = x₀ := by
      by_cases h2 : x₀ ∈ s.opp.ray
      · exact ⟨T.far x₀ h2 hxt, (ray_abs h2).2⟩
      · have h3 : x₀ = 0 := by
          unfold Side.ray at hs h2
          rw [mem_ofPred_eq, not_lt] at hs h2
          cases s <;> simp only [Side.opp, Side.sign] at hs h2 <;> linarith
        rw [h3]; simp
    have hm := (S.shore_anti s).antitoneOn (mem_Ici.2 (abs_nonneg x₀)) (mem_Ici.2 (abs_nonneg v)) h1.1
    simp only [h1.2, (ray_abs T.ray).2] at hm
    rw [← T.pos', ← hcv] at hm
    have hmt : realPt y ∈ (d.ambient s).trace := by
      rw [hcv, ← h1.2]
      refine S.shore_sub s (mem_image_of_mem _ ?_)
      rcases eq_or_lt_of_le (abs_nonneg x₀) with h2 | h2
      · rw [← h2, mul_zero, N7_3Fin.realPt_zero, ← N7_3Fin.realPt_zero]; exact N14_1.zero_mem_closure_ray _
      · exact subset_closure ⟨_, ray_sgn _ h2, rfl⟩
    obtain ⟨r, hr, er⟩ := intermediate_value_Icc T.mem.2.le T.cont (show plc d s (realPt y) ∈ Icc (pos tv) (pos 1) from ⟨hm, by rw [T.one]; exact (plc_mem s _).2⟩)
    have h4 : coverIn u ((geometricBanks d.K d.w u d.g s).run r) = realPt y := by rw [← (T.maps r hr).2, er]; exact run_plc hmt
    have h5 := T.prin r hr y h4 hW.1
    have h6 := hsm ⟨T.mem.1.le.trans hr.1, hr.2⟩ ht (h5.trans e.symm)
    exact absurd (h6 ▸ hr.1) hn

end Sit

/-- The condition of the statement, after the exchange. -/
theorem cond_iff (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) (s : Side) (x : ℝ) :
    (if s = .right then max 0 (if d.e = pole then (0 : ℝ) else -d.p⁻¹) < x else x < min 0 (if d.e = pole then (0 : ℝ) else -d.p⁻¹)) ↔
      x ≠ 0 ∧ -x⁻¹ ∈ s.opp.ray ∧ Win d.e (-x⁻¹) := by
  have hr : -x⁻¹ ∈ s.opp.ray ↔ if s = .right then 0 < x else x < 0 := by
    show 0 < s.opp.sign * _ ↔ _
    cases s
    · rw [ite_eq_right (by simp)]; simp only [Side.opp, Side.sign, one_mul]; rw [neg_pos, inv_lt_zero]
    · rw [ite_eq_left rfl]; simp only [Side.opp, Side.sign]; rw [show (-1:ℝ) * -x⁻¹ = x⁻¹ by ring, inv_pos]
  rw [hr]
  by_cases hp : d.e = pole
  · have hW : Win d.e (-x⁻¹) := Or.inl hp
    rw [ite_eq_left hp, max_self, min_self]
    cases s
    · rw [ite_eq_right (by simp)]; exact ⟨fun h => ⟨h.ne, h, hW⟩, fun h => h.2.1⟩
    · rw [ite_eq_left rfl]; exact ⟨fun h => ⟨h.ne', h, hW⟩, fun h => h.2.1⟩
  · obtain ⟨p, h1⟩ := front_real he hp
    have ep : d.p = p := by unfold TargetFrame.p; rw [h1]; rfl
    have hp0 : p ≠ 0 := fun h => h0 (by rw [h1, h]; exact N7_3Fin.realPt_zero)
    have hW : Win d.e (-x⁻¹) ↔ 0 < p * (p + x⁻¹) := by
      constructor
      · rintro (h2 | ⟨p', h2, h3⟩)
        · exact absurd h2 hp
        · rw [h1] at h2
          rw [Complex.ofReal_injective (OnePoint.coe_injective h2)]; simpa using h3
      · intro h2; exact Or.inr ⟨p, h1, by simpa using h2⟩
    rw [ite_eq_right hp, ep, hW]
    have h2 : 0 < p * p := mul_self_pos.2 hp0
    have key : p * (p + x⁻¹) = p * p * (x + p⁻¹) * x⁻¹ ∨ x = 0 := by
      by_cases hx : x = 0
      · exact Or.inr hx
      · left; field_simp
    cases s
    · rw [ite_eq_right (by simp), ite_eq_right (by simp), lt_min_iff]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨h3.ne, h3, ?_⟩
        rw [key.resolve_right h3.ne]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h2 (by linarith)) (inv_lt_zero.2 h3)
      · rintro ⟨h3, h4, h5⟩
        rw [key.resolve_right h3] at h5
        refine ⟨h4, ?_⟩
        have h6 := neg_of_mul_pos_left h5 (inv_lt_zero.2 h4).le
        have h7 := neg_of_mul_neg_right h6 h2.le
        linarith
    · rw [ite_eq_left rfl, ite_eq_left rfl, max_lt_iff]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨h3.ne', h3, ?_⟩
        rw [key.resolve_right h3.ne']
        exact mul_pos (mul_pos h2 (by linarith)) (inv_pos.2 h3)
      · rintro ⟨h3, h4, h5⟩
        rw [key.resolve_right h3] at h5
        refine ⟨h4, ?_⟩
        have h6 := pos_of_mul_pos_left h5 (inv_pos.2 h4).le
        have h7 := pos_of_mul_pos_right h6 h2.le
        linarith

/-- **The stops.** -/
theorem lastStep : LastStep := by
  intro d u C D₀ S
  show ∀ s : Side, _
  intro s
  obtain ⟨a, P, h⟩ := S.exists_lft
  obtain ⟨v, tv, pos, T⟩ := S.tail h s
  obtain ⟨T₁, hT₁, y, hy, eT, hB, hfar⟩ := S.outer_stop s
  have hT₁I : T₁ ∈ I := ⟨hT₁.1.le, hT₁.2.le⟩
  have hle := S.stop_later h T hT₁I hy eT
  have hA := S.inner_stop h T
  obtain ⟨hW, hyP⟩ := (S.des_iff hy).1 ⟨T₁, hT₁I, eT⟩
  have hbc := (S.ban (s := s)).cont
  set c := geometricBanks d.K d.w u d.g s with hc
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hy; unfold Side.ray at hy; rw [mem_ofPred_eq, mul_zero] at hy; exact lt_irrefl _ hy
  have hp0 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hpp : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, inv_inv, neg_neg]
  have ht1 : ∀ {t r : ℝ}, 0 ≤ t → t ≤ r → r ≤ 1 → (c.part t r).trace ⊆ c.trace := fun {t r} h1 h2 h3 => by
    rw [N15_1.trace_part _ h1 h2 h3]; exact image_mono (Icc_subset_Icc h1 h3)
  have hS : ∀ x : ℝ, (realPt x ∈ exchange '' (Fusion.past (fusedAt d.K d.w d.g u)).trace ∧
      if s = .right then max 0 (if d.e = pole then (0 : ℝ) else -d.p⁻¹) < x else x < min 0 (if d.e = pole then (0 : ℝ) else -d.p⁻¹)) ↔
      x ≠ 0 ∧ -x⁻¹ ∈ s.opp.ray ∧ wp (ps u (-x⁻¹)) ∈ c.trace := fun x => by
    rw [cond_iff S.he S.he0]
    constructor
    · rintro ⟨⟨z, hz, e⟩, h1, h2, h3⟩
      refine ⟨h1, h2, (S.des_iff h2).2 ⟨h3, ?_⟩⟩
      rw [← exch_real h1, ← e, N3_2.exchange_exchange]; exact hz
    · rintro ⟨h1, h2, h3⟩
      have h4 := (S.des_iff h2).1 h3
      refine ⟨⟨_, h4.2, ?_⟩, h1, h2, h4.1⟩
      rw [exch_real (neg_ne_zero.2 (inv_ne_zero h1)), inv_neg, inv_inv, neg_neg]
  have hext : ∀ x : ℝ, x ≠ 0 → -x⁻¹ ∈ s.opp.ray → wp (ps u (-x⁻¹)) ∈ c.trace → if s = .right then -y⁻¹ ≤ x else x ≤ -y⁻¹ := fun x h1 h2 h3 => by
    have h4 := hfar _ h2 h3
    have hy' : 0 < s.opp.sign * y := hy
    have hx' : 0 < s.opp.sign * -x⁻¹ := h2
    cases s <;> simp only [Side.opp, Side.sign, one_mul] at hy' hx'
    · rw [ite_eq_right (by simp)]
      rw [abs_of_pos hx', abs_of_pos hy'] at h4
      have h5 : x < 0 := inv_lt_zero.1 (by linarith)
      have h6 := (inv_le_inv₀ hy' hx').2 h4
      rw [inv_neg, inv_inv] at h6; linarith
    · rw [ite_eq_left rfl]
      have h7 : y < 0 := by linarith
      have h8 : -x⁻¹ < 0 := by linarith
      rw [abs_of_neg h8, abs_of_neg h7, neg_neg] at h4
      have h6 := (inv_le_inv₀ (show (0:ℝ) < -y by linarith) (show 0 < x⁻¹ by linarith)).2 h4
      rw [inv_neg, inv_inv] at h6; exact h6
  refine ⟨-y⁻¹, (hS _).2 ⟨hp0, by rw [hpp]; exact hy, by rw [hpp]; exact ⟨T₁, hT₁I, eT⟩⟩, ?_, ?_, ?_⟩
  · have h1 : ∀ x : ℝ, _ → if s = .right then -y⁻¹ ≤ x else x ≤ -y⁻¹ := fun x hx => by
      have h2 := (hS x).1 hx; exact hext x h2.1 h2.2.1 h2.2.2
    have h2 := (hS _).2 ⟨hp0, by rw [hpp]; exact hy, by rw [hpp]; exact ⟨T₁, hT₁I, eT⟩⟩
    by_cases hs : s = .right
    · rw [ite_eq_left hs]; exact ⟨h2, fun x hx => by have := h1 x hx; rwa [ite_eq_left hs] at this⟩
    · rw [ite_eq_right hs]; exact ⟨h2, fun x hx => by have := h1 x hx; rwa [ite_eq_right hs] at this⟩
  · show (stoppedArm d.K d.w u d.g s).finish = _
    rw [hB, (N59_2.map_endpoints (hbc.mono (ht1 le_rfl hT₁.1.le hT₁.2.le))).2, N31_6.finish_part, eT, ps_cover S.hu, exch_real hp0, hpp]
  · refine ⟨(c.part tv T₁).map (coverIn u), ⟨pos tv, (T.maps tv ⟨le_rfl, T.mem.2.le⟩).1, pos T₁,
      ⟨T.mono.monotoneOn ⟨le_rfl, T.mem.2.le⟩ ⟨hle, hT₁.2.le⟩ hle, (T.maps T₁ ⟨hle, hT₁.2.le⟩).1.2⟩, ?_⟩, ?_⟩
    · have hsub : Icc tv T₁ ⊆ Icc tv 1 := Icc_subset_Icc le_rfl hT₁.2.le
      rw [part_of hle (T.cont.mono hsub) (T.mono.monotoneOn.mono hsub) fun t ht => (T.maps t (hsub ht)).2]
      have hrun : Continuous fun q : ℝ => c.run (tv + (T₁ - tv) * q) := (N59_2Fin.continuous_run c).comp (by fun_prop)
      refine (N62_7Fin.map_ofFun hrun.continuousOn (hbc.comp hrun.continuousOn fun q hq => ⟨_, ?_, rfl⟩)).symm
      exact ⟨by nlinarith [T.mem.1, hq.1], by nlinarith [hq.2, hT₁.2]⟩
    · show stoppedArm d.K d.w u d.g s = _
      rw [hB]
      show _ = ((stoppedArm d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) s).map (d.toCell D₀)).join _
      rw [hA, ← N63_6Fin.map_joinK (N4_1.isCompact_trace c) ((N31_6.finish_part _ _ _).trans (N31_6.start_part _ _ _).symm) (ht1 le_rfl T.mem.1.le T.mem.2.le)
        (ht1 T.mem.1.le hle hT₁.2.le) hbc, N60_4Fin.join_adj c T.mem.1.le hle]

end IGBlueprint.Lib.N68_1Fin
