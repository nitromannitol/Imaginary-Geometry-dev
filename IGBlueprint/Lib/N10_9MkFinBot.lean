import IGBlueprint.Lib.N10_7FinTop
import IGBlueprint.Lib.N10_7FinInw
import IGBlueprint.Lib.N10_9MkFinDil

/-!
# Node 10.9, step S1: the state of a side run at the bottom end, marks beyond `c₀`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9MkFin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N7_3Fin hiding pth
open IGBlueprint.Lib.N8_1Fin (mvU mvM top_eq)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange opp_opp)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {b : ℝ} {js : List ℝ}

/-- A bound for all large levels gives a bound for all levels. -/
theorem all_levels {c₀ : ℝ} (hc₀ : 0 < c₀) {F : SideRun → Prop} {S : SideRun → ℝ → Set HField} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) (H : ∀ {s : Side} {r : SideRun}, Drn k s b js r → F r → ∀ {L : ℝ}, 1 ≤ L →
      Real.exp (-(L / 2)) ≤ c₀ → r.law (S r L) ≤ ENNReal.ofReal (C * Real.exp (-c * L))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {s : Side} {r : SideRun}, Drn k s b js r → F r → ∀ {L : ℝ}, 1 ≤ L →
      r.law (S r L) ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  refine ⟨Real.exp (c * (2 * -Real.log c₀)) + C, c, by positivity, hc, fun {s r} hr hF {L} hL => ?_⟩
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  rcases le_total L (2 * -Real.log c₀) with h | h
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((const_exp hc h).trans ?_)
    rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · refine (H hr hF hL ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [← Real.le_log_iff_exp_le hc₀]; linarith
    · rw [add_mul]
      exact le_add_of_nonneg_left (by positivity)

theorem lev_one {c₀ L : ℝ} (hL : 1 ≤ L) (h : Real.exp (-(L / 2)) ≤ c₀) : lev (1 / 2) L 1 < c₀ := by
  unfold lev
  have h1 : Real.exp (-(1 * L)) ≤ Real.exp (-(L / 2)) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_pos (-(1 * L))]

/-- **The bottom end.** -/
theorem state_bot_at (hk : ordinary k) (b : ℝ) (js : List ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {s : Side} {r : SideRun}, Drn k s b js r → (∀ m ∈ r.u.steps, c₀ ≤ m.1) → ∀ {L : ℝ}, 1 ≤ L →
      r.law {h | ¬ StG r .bottom h (Mv js) L} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨B, G, hB, hG, hFam⟩ := exists_bounds hk b js
  obtain ⟨C₁, c₁, hC₁, hc₁, H1⟩ := op_le hk hB (Mv js)
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := in_states hk hB hG (Mv js)
  obtain ⟨BB, hBB, hBv⟩ := abs_bound (finite_A0 b js)
  obtain ⟨C₃, c₃, hC₃, hc₃, H3⟩ : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (0 < b → ∀ {w : Word} {s : Side} {D : SphereMap}
      {T : ℝ ≃o ℝ} {a L : ℝ}, w.ready →
      Dsk s D T → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ 2 + BB) →
      (∀ z ∈ Ico 0 (T c₀), -2 + b ≤ w.cum s z) → (∀ m ∈ w.sites s, 0 < s.sign * m → T c₀ ≤ s.sign * m) →
      0 < a → a ≤ c₀ → 0 ≤ L →
      chordal k w {c | ¬ N10_7Fin.SplitAt D c a (Real.exp (-(3 * L)) * a)} ≤ ENNReal.ofReal (C * Real.exp (-c * L))) := by
    by_cases hb : 0 < b
    · obtain ⟨C, c, h1, h2, h3⟩ := split_le_at hk hb (BB := 2 + BB) (by positivity) hc₀
      exact ⟨C, c, h1, h2, fun _ => h3⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hb⟩
  obtain ⟨C, c, hC, hc, H⟩ := exp_three hC₁ (half_pos hc₁) hC₂ hc₂ hC₃ hc₃ (4 * Mv js + 6)
  refine all_levels hc₀ hC hc fun {s r} hr hfree {L} hL hLc => ?_
  obtain rfl := hr.hs
  have hL0 : 0 < L := one_pos.trans_le hL
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  obtain ⟨T, hD, hT⟩ := exists_disk hr.mid r.s
  change Dsk r.s r.disk.chart T at hD
  obtain ⟨w1, w2, w3⟩ := hr.wall
  have F0 := fam_alt (hFam hr .bottom false)
  have F1 := fam_alt (hFam hr .bottom true)
  have hm : ∀ i ∈ (r.u.inSide r.disk).steps, T c₀ ≤ i.1 := fun i hi => by
    obtain ⟨m, hm, e⟩ := steps_side hr hT hi
    rw [e]; exact T.monotone (hfree m hm)
  have hfar : ∀ h, FarHigh (psg r h false) r.disk.chart (c₀ / 2) := fun h =>
    bot_far_at (p := psg r h false) hc₀ hD hm (half_lt_self hc₀)
  -- the three bad events
  have e1 := H1 (L := L / 2) (r := c₀ / 2) F0.fresh F0.hk F0.hs F0.he F0.hφ (half_pos hc₀) (half_pos hL0).le
    (F0.good.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩)
  have e2 := H2 (ρ := rho L) F1 (lev_pos (by norm_num) L 9) hL0.le
  simp only [ph_eq] at e1 e2
  rw [show -c₁ * (L / 2) = -(c₁ / 2) * L by ring] at e1
  have e3 : ∀ j ∈ Finset.range (4 * Mv js + 6), r.law {h | ((psg r h false).cursor 0).w.ready ∧
      ¬ N10_7Fin.SplitAt r.disk.chart (N10_7Fin.pth (psg r h false) 0) (lev (lev (1 / 2) L 1) L (8 * j + 1))
        (lev (lev (1 / 2) L 1) L (8 * j + 4))} ≤ ENNReal.ofReal (C₃ * Real.exp (-c₃ * L)) := by
    intro j _
    set w := passWord r.k r.s (r.u.inSide r.disk) with hw
    by_cases hrd : w.ready
    · have hb : 0 < b := by rw [← w2]; exact (N8_4Fin.pw_ready hk' r.s w1).1 hrd
      have hdat := dat_up w1 w2 w3
      have hcum := fun z hz => N8_4Fin.pw_cum (k := r.k) r.s w1 (r := z) hz
      set a := lev (lev (1 / 2) L 1) L (8 * j + 1) with ha
      have hle : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → lev y L x ≤ y := fun x hx y hy =>
        mul_le_of_le_one_left hy (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx hL0.le)))
      have hp0 : 0 < lev (1 / 2) L 1 := lev_pos (by norm_num) L 1
      have h4 := H3 hb (w := w) (s := r.s) (D := r.disk.chart) (T := T) (a := a) (L := L) hrd hD
        (fun z hz => by rw [(hcum z hz).2, hr.hk]) (fun σ z hz => ?_) (fun z hz => ?_) (fun m hm' hm0 => ?_)
        (lev_pos hp0 L _) ((hle _ (by positivity) _ hp0.le).trans (lev_one hL hLc).le) hL0.le
      · have e4 : lev (lev (1 / 2) L 1) L (8 * j + 4) = Real.exp (-(3 * L)) * a := by
          rw [ha, lev_add]; congr 1; ring
        rw [e4]
        refine (measure_mono fun h hh => hh.2).trans ?_
        rw [← hr.hk] at h4
        exact (first_law hk' hrd {c | ¬ N10_7Fin.SplitAt r.disk.chart c a (Real.exp (-(3 * L)) * a)}).trans h4
      · have hav : |avoid r.k| ≤ 2 := by
          unfold avoid; rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
        rcases side_cases σ r.s with rfl | rfl
        · rw [(hcum z hz).1]
          exact (abs_add_le _ _).trans (add_le_add (by norm_num) (hBv _ (hdat.val z hz)))
        · rw [(hcum z hz).2]; linarith
      · rw [(hcum z hz.1).1, val_before fun i hi => hz.2.trans_le (hm i hi), w2]
      · obtain ⟨i, hi, e5⟩ := first_marks (p := psg r 0 false) w1 (x := m) hm' hm0
        have e5 : m = r.s.sign * i.1 := e5
        rw [e5, sgn]; exact hm i hi
    · refine le_of_eq_of_le ?_ zero_le
      rw [show {h | ((psg r h false).cursor 0).w.ready ∧ _} = (∅ : Set HField) from
        eq_empty_of_forall_notMem fun h hh => hrd hh.1]
      exact measure_empty
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hl1 : lev (1 / 2) L 1 ≤ Real.exp (-(L / 2)) * (c₀ / 2) := by
    have e : Real.exp (-(1 * L)) = Real.exp (-(L / 2)) * Real.exp (-(L / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold lev
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hl2 : lev (1 / 2) L 1 ≤ c₀ / 2 := hl1.trans (mul_le_of_le_one_left (half_pos hc₀).le
    (Real.exp_le_one_iff.2 (by linarith)))
  refine (union_three (measure_mono_null (fun h hh => hh) (ae_iff.1 ((hr.ok hk .bottom).and (hr.ae hk)))) e1 e2 e3
    fun h hh => ?_).trans (H L hL0.le)
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hcon
  refine hh ?_
  obtain ⟨H, hA⟩ := not_not.1 n1
  have q0 : EqOn (Oc r .bottom h false) r.disk.chart (closure half) := outF_out H false
  have q1 : EqOn (Oc r .bottom h true) (r.disk.chart ∘ (r.up h).retained.chart ∘ exchange) (closure half) :=
    outF_out H true
  have hf0 := (hfar h).congr q0.symm
  have hpc := not_not.1 (not_and.1 n2 hf0)
  have hlen : ∀ c n, ((psg r h c).cursor n).done = false → n ≤ Mv js := fun c n h0 =>
    dat_len (H.ord c) (H.reg c) (hA.dat c) h0
  obtain ⟨m, a0, a1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  obtain ⟨y, y1, y2⟩ := bot_lad_at (p := psg r h false) hc₀ (N := 4 * Mv js + 4) (H.ord false) (H.val false) (H.reg false)
    hD a0 a1 hm (lev_pos (by norm_num) L 1) (ρ := lev (1 / 2) L 1)
    (lev_one hL hLc)
    hL0 (fun hrd j hj => not_not.1 fun hs => n4 j (Finset.mem_range.2 (by omega)) ⟨hrd, hs⟩)
    fun n hn hn0 => ((hpc n (hlen false n (nd_le a0 hn)) hn0 (nd_le a0 hn)).mono hl1).congr (H.ord false) (H.val false)
      (H.reg false) (nd_le a0 hn) q0
  have hins := not_not.1 (not_and.1 n3 ⟨y, by
    have e : lev (lev (1 / 2) L 1) L 8 = rho L := by
      unfold rho; rw [show (9 : ℝ) = 1 + 8 by norm_num]; exact lev_add _ _ _ _
    rw [e] at y1
    exact y1.congr q1.symm, y2⟩)
  have hN : (0 : ℝ) ≤ Mv js := Nat.cast_nonneg _
  refine StG.mk' hL0.le H hlen (hf0.mono ((lev_anti hhalf hL0.le (by linarith)).trans hl2))
    (fun n hn h0 => (hpc n (hlen false n h0) hn h0).mono ((lev_anti hhalf hL0.le (by linarith)).trans hl1))
    (fun _ => ((bot_mono hD _).congr q0.symm)) hins

end IGBlueprint.Lib.N10_9MkFin
