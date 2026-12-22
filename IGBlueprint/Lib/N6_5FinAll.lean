import IGBlueprint.Lib.N6_5FinCases

/-!
# Node 6.5: the comparison step applied, and the reduction by symmetry
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

variable {k b : ℝ} {w : Word}

/-- The word of the auxiliary curve. -/
def aux (w : Word) (b : ℝ) : Word := YuWays.tildeWord w (-b - 4)

theorem aux_cum (w : Word) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (aux w b).cum .left r = w.cum .left r - (b + 2) ∧
      (aux w b).cum .right r = w.cum .right r + (b + 2) := by
  constructor
  · rw [aux, N3_2.cum_add_root _ _ _ hr]; simp [Side.select]; ring
  · rw [aux, N3_2.cum_add_root _ _ _ hr]; simp [Side.select]; ring

theorem aux_sites (w : Word) (b : ℝ) : (aux w b).sites .left \ {0} = w.sites .left \ {0} := by
  ext x
  constructor
  · rintro ⟨⟨r, hr⟩, h0⟩
    rcases List.mem_cons.1 (show (x, r) ∈ (0, _) :: w.left from hr) with h | h
    · exact absurd (congrArg Prod.fst h) h0
    · exact ⟨⟨r, h⟩, h0⟩
  · rintro ⟨⟨r, hr⟩, h0⟩
    exact ⟨⟨r, List.mem_cons_of_mem _ hr⟩, h0⟩

theorem aux_factor (k : ℝ) (w : Word) (b : ℝ) (c : Curve) :
    Tv k ((aux w b).atSide .left) c = Tv k w.left c := by
  have e : ∀ l : Marks, Tv k l c = (l.map fun m => if m.1 = 0 then 1 else
      Dv (-(m.1)⁻¹) c ^ reversalExponent k (-m.2)).prod := fun l =>
    Fin.prod_univ_fun_getElem l fun m : ℝ × ℝ => if m.1 = 0 then 1 else
      Dv (-(m.1)⁻¹) c ^ reversalExponent k (-m.2)
  show Tv k ((0, -b - 4 + 2) :: w.left) c = _
  rw [e, e, List.map_cons, List.prod_cons, ite_eq_left rfl, one_mul]

theorem sites_swap (w : Word) (s : Side) {x : ℝ} (h : x ∈ w.swap.sites s \ {0}) :
    -x ∈ w.sites s.opp \ {0} := by
  obtain ⟨⟨r, hr⟩, h0⟩ := h
  have e : w.swap.atSide s = (w.atSide s.opp).map fun p => (-p.1, p.2) := by cases s <;> rfl
  rw [e] at hr
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hr
  have h1 : -p.1 = x := congrArg Prod.fst he
  refine ⟨⟨p.2, ?_⟩, fun h => h0 (neg_eq_zero.1 h)⟩
  rw [← h1, neg_neg]
  exact hp

theorem one_swap (h : w.atMostOne) : w.swap.atMostOne := fun s _ hx _ hy =>
  neg_injective (h s.opp (sites_swap w s hx) (sites_swap w s hy))

theorem sites_check (w : Word) (s : Side) {x : ℝ} (h : x ∈ w.check.sites s \ {0}) :
    -x⁻¹ ∈ w.sites s.opp \ {0} := by
  obtain ⟨⟨r, hr⟩, h0⟩ := h
  have e : w.check.atSide s = w.checkSide s.opp := by cases s <;> rfl
  rw [e] at hr
  rcases List.mem_cons.1 hr with h | h
  · exact absurd (congrArg Prod.fst h) h0
  · obtain ⟨p, hp, he⟩ := List.mem_map.1 h
    have h1 : -(p.1)⁻¹ = x := congrArg Prod.fst he
    refine ⟨⟨p.2, ?_⟩, fun h => h0 (inv_eq_zero.1 (neg_eq_zero.1 h))⟩
    rw [← h1, inv_neg, inv_inv, neg_neg]
    exact List.mem_of_mem_filter (List.mem_reverse.1 hp)

theorem one_check (h : w.atMostOne) : w.check.atMostOne := fun s _ hx _ hy =>
  inv_injective (neg_injective (h s.opp (sites_check w s hx) (sites_check w s hy)))

/-- **Reversal of one word from the comparison step.** -/
theorem rev_of_case (h63 : H63) (h64 : H64) (h32 : H32) (hY : PairStatement) (hB : OneSided)
    (hk : flowing k) (hw : w.legal) (hone : w.atMostOne)
    (hcase : w.cum .right 0 < avoid k ∨ (avoid k ≤ w.cum .left 0 ∧ avoid k ≤ w.total .left)) :
    Rev k w := by
  have ho := flow_ordinary hk
  have hwc := N7_1K.legal_check hw
  -- the minimal left cumulative
  obtain ⟨a, ha, hs⟩ := exists_site hw.1 (hone .left)
  have ha0 : a ≠ 0 := abs_pos.1 (ray_eq _ ha).2
  obtain ⟨hl1, hl2⟩ := low_high hw ha0 hs
  obtain ⟨d, hd0, hd2, hdl, hdt, hdr⟩ : ∃ d : ℝ, 0 < d ∧ d < 2 ∧ d < low (w.atSide .left) + 2 ∧
      d < low (w.atSide .left) + high (w.atSide .left) + 2 ∧
      (w.cum .right 0 < avoid k → w.cum .right 0 + d < avoid k) := by
    by_cases h : w.cum .right 0 < avoid k
    · obtain ⟨d, h0, h1⟩ := exists_between (show 0 < min (min 2 (low (w.atSide .left) + 2))
        (min (low (w.atSide .left) + high (w.atSide .left) + 2) (avoid k - w.cum .right 0)) from
          lt_min (lt_min two_pos (by linarith)) (lt_min (by linarith) (by linarith)))
      rw [lt_min_iff, lt_min_iff, lt_min_iff] at h1
      exact ⟨d, h0, h1.1.1, h1.1.2, h1.2.1, fun _ => by linarith [h1.2.2]⟩
    · obtain ⟨d, h0, h1⟩ := exists_between (show 0 < min (min 2 (low (w.atSide .left) + 2))
        (low (w.atSide .left) + high (w.atSide .left) + 2) from
          lt_min (lt_min two_pos (by linarith)) (by linarith))
      rw [lt_min_iff, lt_min_iff] at h1
      exact ⟨d, h0, h1.1.1, h1.1.2, h1.2, fun h' => absurd h' h⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 2 := ⟨d - 2, by ring⟩
  have hb : -2 < b := by linarith
  have hb0 : b < 0 := by linarith
  set v := aux w b with hvd
  have hv : v.legal := by
    refine ⟨N3_2.ordered_add_root hw.1 _, fun s r hr => ?_⟩
    cases s
    · rw [(aux_cum w b hr).1, cum_site ha0 hs hr]
      split_ifs <;> linarith
    · rw [(aux_cum w b hr).2]
      linarith [hw.2 .right r hr]
  have hvc := N7_1K.legal_check hv
  have i1 := prob_chordal hk.1 hv
  have i2 := prob_chordal hk.1 hw
  -- the two pairs
  obtain ⟨J, hJ⟩ := exists_pair hY hk hb hv hw
    (fun r hr => by rw [(aux_cum w b hr).1]; ring) (fun r hr => by rw [(aux_cum w b hr).2]; ring)
  obtain ⟨P, hP⟩ := exists_pair hY hk hb hwc hvc
    (fun r hr => check_shift (s := .right) (fun r hr => (aux_cum w b hr).2) hr)
    (fun r hr => by
      have : w.check.cum .right r = v.check.cum .right r + (b + 2) :=
        check_shift (s := .left) (fun r hr => by rw [(aux_cum w b hr).1]; ring) hr
      rw [this]; ring)
  have FL := flips (σ := .left) h32 hk hb hv hw (by rw [aux_sites]; exact hone .left)
    fun m ρ hm hρ => pin_rev h32 hY hB hk hb hb0 .left hm hρ
  have FR := flips (σ := .right) h32 hk hb hw hv (hone .right)
    fun m ρ hm hρ => pin_rev h32 hY hB hk hb hb0 .right hm hρ
  obtain ⟨C, C0, C1, hC⟩ := core_of h63 h64 hk hb hw hv hP hJ (measurable_Tv _ _)
    (measurable_Tv _ _) (Tv_pos _ _) (Tv_pos _ _) FL FR (by
      rcases hcase with h | ⟨h1, h2⟩
      · left
        have h3 : v.cum .right 0 < avoid k := by
          rw [(aux_cum w b le_rfl).2]; exact hdr h
        constructor
        · have h4 : v.check.total .left < avoid k := by
            have := total_check_opp v .right
            rw [show v.check.total .left = v.cum .right 0 from this]; exact h3
          filter_upwards [far_of h63 hk hvc h4, legal_good ho hvc] with y h5 h6 using h5 h6
        · refine AeFactor.ae_map_of_ae N17_2Rev.measurable_changeEnds ?_
          filter_upwards [ae_early hk hv h3, legal_good ho hv] with y h5 h6
          exact far_of_early (good_changeEnds h6) (by rw [changeEnds_invol]; exact h5)
      · right
        constructor
        · have e1 : w.check.cum .right 0 = w.total .left := cum_check_opp w .left
          have e2 : w.check.total .right = w.cum .left 0 := total_check_opp w .left
          have h3 : (w.check.sites .right \ {0}).Subsingleton := one_check hone .right
          filter_upwards [no_ray ho hwc h3 (by rw [e1]; exact h2) (by rw [e2]; exact h1),
            legal_good ho hwc] with x h5 h6 using no_shore h6 h5
        · refine AeFactor.ae_map_of_ae N17_2Rev.measurable_changeEnds ?_
          filter_upwards [no_ray ho hw (hone .left) h1 h2, legal_good ho hw] with y h5 h6
          exact no_shore (good_changeEnds h6) (no_ray_changeEnds (σ := .right) h5))
  refine ⟨C, C0, C1, hC.trans ?_⟩
  congr 2
  funext x
  show ENNReal.ofReal (Tv k w.right x * Tv k (v.atSide .left) x) = _
  rw [hvd, aux_factor]
  rfl

/-- **All words with at most one separated mark on each side.** -/
theorem rev_all (h63 : H63) (h64 : H64) (h32 : H32) (hY : PairStatement) (hB : OneSided)
    (hk : flowing k) (hw : w.legal) (hone : w.atMostOne) : Rev k w := by
  have hwc := N7_1K.legal_check hw
  by_cases h1 : w.cum .right 0 < avoid k
  · exact rev_of_case h63 h64 h32 hY hB hk hw hone (Or.inl h1)
  by_cases h2 : w.cum .left 0 < avoid k
  · refine rev_swap hk hw (rev_of_case h63 h64 h32 hY hB hk (legal_swap hw) (one_swap hone)
      (Or.inl ?_))
    rw [N5_4.cum_swap]; exact h2
  by_cases h3 : w.total .left < avoid k
  · refine rev_check hk hw (rev_of_case h63 h64 h32 hY hB hk hwc (one_check hone) (Or.inl ?_))
    rw [show w.check.cum .right 0 = w.total .left from cum_check_opp w .left]; exact h3
  · exact rev_of_case h63 h64 h32 hY hB hk hw hone (Or.inr ⟨not_lt.1 h2, not_lt.1 h3⟩)

end IGBlueprint.Lib.N6_5Fin
