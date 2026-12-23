import IGBlueprint.Lib.N7_4FinU

/-!
# Node 7.4: the value depends on the word through its partial sums

`VV_inw`: the measurable value is the value of the pass, under the weak invariant `Inw`.
`VV_rel`: related words give the same value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Fit)
open IGBlueprint.Lib.N8_1Fin (outS rdr val Reg sit ch)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side}

theorem VV_inw (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Z)
    {x : Cst} (hx : Inw k s x) : VV k s F n (z, x) = val k s (fun c => F (z, c)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show _ = if x.2.1.ready then _ else _
    by_cases hr : x.2.1.ready
    · rw [ite_eq_left hr, (VV_ready hk hF n hr).2]
      refine lintegral_congr_ae ?_
      have h0 : ∀ᵐ c ∂chordal k x.2.1, rdr k x.2.1 c ∈ Reg := by
        have h1 := N8_1Fin.ae_reg hk hr
        rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h1
        exact ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h1
      filter_upwards [inw_fit hk hx hr, h0] with c hc hR
      have hf : Fit s x.2.1 (rdr k x.2.1 c) := hc.2.2
      show pay k s F (VV k s F n) ((z, x), rdr k x.2.1 c) = _
      rw [pay_out hr hR hf.walk.sub]
      unfold outS
      split_ifs with hl
      · rfl
      · exact ih (inw_act hk hx hf hl)
    · rw [ite_eq_right hr, VV_stop hk F n z hx.ord hr rfl]
      split_ifs with hE
      · rfl
      · exact ih (inw_con hk hx hr hE).2

/-- **Related words give the same value.** -/
theorem VV_rel (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Z) {x x' : Cst}
    (hx : Inw k s x) (hx' : Inw k s x') (h1 : x.1 = x'.1) (h2 : EqOn (ch x) (ch x') (closure half))
    (hR : N8_2Fin.Rel k s x.2.1 x'.2.1) : VV k s F n (z, x) = VV k s F n (z, x') := by
  rw [VV_inw hk hF n z hx, VV_inw hk hF n z hx']
  refine (N8_2Fin.val_congr hk (N8_1Fin.aeFit hk s) _ n h1 ?_ hR).1
  refine ContinuousMap.ext fun p => ?_
  have h3 := h2 p.2
  unfold ch at h3
  rwa [N3_2.fill_at _ p.2, N3_2.fill_at _ p.2] at h3

/-! ### Genuine sites -/

/-- The marks of the side `s` on the open ray are distinct and not zero. -/
def Gen (s : Side) (w : Word) : Prop :=
  (∀ p ∈ w.atSide s, 0 < s.sign * p.1 → p.2 ≠ 0) ∧
    (w.atSide s).Pairwise fun p q => 0 < s.sign * p.1 → p.1 ≠ q.1

/-- The marks met by a pass stay genuine. -/
theorem gen_pushed {w : Word} (h : Gen s w) (ho : w.ordered) {W : ℝ → ℝ} {t x : ℝ}
    (hd : N7_3Fin.Drv W t) (hl : N7_3Fin.Lnd s W t x) : Gen s (N7_3Fin.pushed w W t) := by
  have key : ∀ m, 0 ≤ s.sign * m → 0 < s.sign * N7_3Fin.loc s W t m → s.sign * x < s.sign * m := by
    intro m _ h1
    by_contra h2
    rw [(hl.iff m).2 (not_lt.1 h2), mul_zero] at h1
    exact lt_irrefl _ h1
  unfold Gen
  rw [N7_3Fin.atSide_pushed]
  refine ⟨fun p hp h1 => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq (hl.pos.trans (key _ (N8_2Fin.mark_side ho hq) h1))
  · refine List.pairwise_map.2 ?_
    refine (List.Pairwise.and_mem.1 h.2).imp ?_
    rintro p q ⟨hp, hq, h2⟩ h3 h4
    have hp0 := N8_2Fin.mark_side ho hp
    have hq0 := N8_2Fin.mark_side ho hq
    have hp1 := key _ hp0 h3
    change N7_3Fin.loc s W t p.1 = N7_3Fin.loc s W t q.1 at h4
    have hq1 := key _ hq0 (by rw [← h4]; exact h3)
    have hpp := hl.pos.trans hp1
    have hqq := hl.pos.trans hq1
    have hne := h2 hpp
    have ha := hl.beyond hd hp1
    have hb := hl.beyond hd hq1
    rw [hd.loc_self hpp ha, hd.loc_self hqq hb] at h4
    have hss : s.sign ≠ 0 := N7_3Fin.sign_ne s
    rcases lt_trichotomy (s.sign * p.1) (s.sign * q.1) with h5 | h5 | h5
    · exact absurd (congrArg (s.sign * ·) h4) (hd.mono hpp h5 ha hb).ne
    · exact hne (mul_left_cancel₀ hss h5)
    · exact absurd (congrArg (s.sign * ·) h4) (hd.mono hqq h5 hb ha).ne'

theorem sum_one {l : Marks} {x b : ℝ} (hx : 0 < s.sign * x)
    (hp : l.Pairwise fun p q => 0 < s.sign * p.1 → p.1 ≠ q.1) (hm : (x, b) ∈ l) :
    (l.map fun p => if p.1 = x then p.2 else 0).sum = b := by
  induction l with
  | nil => exact absurd hm List.not_mem_nil
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hm with h3 | h3
    · subst h3
      have h4 : (l.map fun p => if p.1 = x then p.2 else 0) = l.map fun _ => 0 :=
        List.map_congr_left fun q hq => ite_eq_right fun h5 => h1 q hq hx h5.symm
      rw [h4, ite_eq_left rfl]
      simp
    · have h4 : p.1 ≠ x := fun h5 => h1 _ h3 (by rw [h5]; exact hx) h5
      rw [ite_eq_right h4, zero_add, ih h2 h3]

/-- The jump of the partial sums at a point of the ray. -/
theorem cum_jump {a : Word} (ho : a.ordered) (x : ℝ) :
    ∀ᶠ r in 𝓝[<] (s.sign * x), a.cum s (s.sign * x) =
      a.cum s r + ((a.atSide s).map fun p => if p.1 = x then p.2 else 0).sum := by
  have h1 : ∀ᶠ r in 𝓝[<] (s.sign * x), ∀ y ∈ (a.breaks : Set ℝ), s.sign * y < s.sign * x → s.sign * y ≤ r := by
    refine (a.breaks.finite_toSet.eventually_all).2 fun y _ => ?_
    by_cases h2 : s.sign * y < s.sign * x
    · filter_upwards [Ioo_mem_nhdsLT h2] with r hr _ using hr.1.le
    · exact Eventually.of_forall fun r h3 => absurd h3 h2
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hrx
  rw [N14_1.cum_list', N14_1.cum_list', ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have h3 := N8_2Fin.mark_side ho hp
  have h4 : |p.1| = s.sign * p.1 := N8_2Fin.abs_of_side h3
  rw [h4]
  rcases lt_trichotomy (s.sign * p.1) (s.sign * x) with h5 | h5 | h5
  · have h6 : p.1 ≠ x := fun h7 => absurd h5 (by rw [h7]; exact lt_irrefl _)
    rw [ite_eq_left h5.le, ite_eq_left (hr _ (mark_breaks hp) h5), ite_eq_right h6, add_zero]
  · have h6 : p.1 = x := mul_left_cancel₀ (N7_3Fin.sign_ne s) h5
    rw [ite_eq_left h5.le, ite_eq_right (by rw [h5]; exact not_le.2 hrx), ite_eq_left h6, zero_add]
  · have h6 : p.1 ≠ x := fun h7 => absurd h5 (by rw [h7]; exact lt_irrefl _)
    rw [ite_eq_right (not_le.2 h5), ite_eq_right (not_le.2 (lt_trans (show r < _ from hrx) h5)), ite_eq_right h6,
      add_zero]

/-- **Genuine words with the same heights are related.** -/
theorem rel_of_heights (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered) (gw : Gen s w) (gv : Gen s v)
    (h : Aeq (w.heights k) (v.heights k)) (ho : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) :
    N8_2Fin.Rel k s w v := by
  obtain ⟨-, -, hc, -⟩ := same_of_heights hk hw hv h
  refine ⟨hw, hv, hc, ho, fun x hx => Or.inl ?_⟩
  have key : ∀ {a : Word}, a.ordered → Gen s a → ((∃ b, (x, b) ∈ a.atSide s) ↔
      ¬ ∀ᶠ r in 𝓝[<] (s.sign * x), a.cum s r = a.cum s (s.sign * x)) := by
    intro a ha ga
    have h1 := cum_jump (s := s) ha x
    constructor
    · rintro ⟨b, hb⟩ h2
      obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
      rw [sum_one hx ga.2 hb, h4] at h3
      exact ga.1 _ hb hx (by linarith)
    · intro h2
      by_contra h3
      refine h2 ?_
      have h4 : ((a.atSide s).map fun p => if p.1 = x then p.2 else 0) = (a.atSide s).map fun _ => 0 :=
        List.map_congr_left fun p hp => ite_eq_right fun h5 => h3 ⟨p.2, by rw [← h5]; exact hp⟩
      filter_upwards [h1] with r hr
      rw [hr, h4]
      simp
  show (∃ b, (x, b) ∈ w.atSide s) ↔ ∃ b, (x, b) ∈ v.atSide s
  rw [key hw gw, key hv gv]
  have h0 : ∀ᶠ r in 𝓝[<] (s.sign * x), 0 ≤ r := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < s.sign * x from hx)] with r hr using hr.1.le
  refine not_congr (eventually_congr ?_)
  filter_upwards [h0] with r hr
  rw [hc s r hr, hc s _ (show (0 : ℝ) < s.sign * x from hx).le]

open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim) in
/-- **Words read from step functions are genuine.** -/
theorem gen_word (hk : 0 < k) (b : Steps) (x : ℝ) (s : Side) : Gen s (b.word k x 0) := by
  have hlam : InteractingSLE.sleLambda k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have key : ∀ l : List ℝ, l.Nodup → (∀ y ∈ l, y ∈ jumpSet b.value b.changes) → ∀ c : ℝ,
      (∀ p ∈ ((0 : ℝ), c) :: l.map (N8_1Fin.jmark k b.value x), 0 < s.sign * p.1 → p.2 ≠ 0) ∧
      (((0 : ℝ), c) :: l.map (N8_1Fin.jmark k b.value x)).Pairwise
        fun p q => 0 < s.sign * p.1 → p.1 ≠ q.1 := by
    intro l hl hm c
    refine ⟨fun p hp h1 => ?_, List.pairwise_cons.2 ⟨fun q _ h1 => ?_, List.pairwise_map.2 ?_⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · rw [mul_zero] at h1; exact absurd h1 (lt_irrefl _)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
        have h2 := (Finset.mem_filter.1 (hm y hy)).2
        exact div_ne_zero (sub_ne_zero.2 fun h3 => h2 h3.symm) hlam
    · rw [mul_zero] at h1; exact absurd h1 (lt_irrefl _)
    · refine hl.imp fun {y y'} hne _ h3 => hne ?_
      have h4 : y - x = y' - x := h3
      linarith
  unfold Gen
  cases s
  · show (∀ p ∈ (b.word k x 0).left, _) ∧ (b.word k x 0).left.Pairwise _
    rw [N8_1Fin.word_left, ← List.map_reverse]
    refine key _ (List.nodup_reverse.2 (Finset.sort_nodup _ _)) (fun y hy => ?_) _
    exact Finset.mem_of_mem_filter _ ((Finset.mem_sort _).1 (List.mem_reverse.1 hy))
  · show (∀ p ∈ (b.word k x 0).right, _) ∧ (b.word k x 0).right.Pairwise _
    rw [N8_1Fin.word_right]
    exact key _ (Finset.sort_nodup _ _)
      (fun y hy => Finset.mem_of_mem_filter _ ((Finset.mem_sort _).1 hy)) _

theorem gen_wdOf (hk : 0 < k) (b : ℝ → ℝ) (x : ℝ) : Gen s (wdOf k b x) := gen_word hk _ _ _

/-- Dilated words are genuine. -/
theorem gen_dil {w : Word} (h : Gen s w) {d : NNReal} (hd : 0 < d) : Gen s (N8_1Fin.mvW (mT d hd) w) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have key : ∀ m : ℝ, 0 < s.sign * (d * m) → 0 < s.sign * m := fun m hm => by
    rw [mul_left_comm] at hm
    exact (mul_pos_iff_of_pos_left hd').1 hm
  unfold Gen
  rw [N8_1Fin.mvW_atSide]
  refine ⟨fun p hp h1 => ?_, List.pairwise_map.2 (h.2.imp fun {p q} h1 h2 h3 => ?_)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq (key _ h1)
  · exact h1 (key _ h2) (mul_left_cancel₀ hd'.ne' h3)

end IGBlueprint.Lib.N7_4Fin
