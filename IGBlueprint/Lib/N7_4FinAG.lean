import IGBlueprint.Lib.N7_4FinAF
import IGBlueprint.Lib.N8_4FinIni
import IGBlueprint.Lib.N8_4FinTail

/-!
# Node 7.4: the start of a pass in the pocket of the first line

`uini k s u M`: the starting state of the pass along the wall `u` in the pocket of `M`. `xin_uini`: it has the
value of the starting state used in the recursion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Side1 Cls near realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr ch mvU reO reO_apply mvM ini)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side} {u : Wall}

/-- **The wall seen from a pocket** is the wall moved by a homeomorphism. -/
theorem inSide_mv {c : Curve} (h1 : Side1 s.opp c (incident c s.sign)) : ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
    (∀ y, 0 ≤ s.sign * y → T |(incident c s.sign).atReal y| = |y|) ∧
    ∀ u : Wall, u.valid → u.inSide (incident c s.sign) = mvU T u := by
  have e : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨Θ, h0, hΘ⟩ := N8_1Fin.exists_theta h1
  rw [e] at hΘ
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  refine ⟨reO s Θ.symm, by rw [reO_apply, mul_zero, h0', mul_zero], fun y hy => ?_, fun u hu => ?_⟩
  · have h2 : (incident c s.sign).atReal y = Θ y := by
      unfold Pocket.atReal; rw [hΘ y hy]; rfl
    have h3 : 0 ≤ s.sign * Θ y := (N8_1Fin.sign_mv0 h0 s _).2 hy
    rw [h2, N8_1Fin.abs_side h3, N8_1Fin.abs_side hy, reO_apply, ← mul_assoc, N7_3Fin.sign_sq, one_mul,
      Θ.symm_apply_apply]
  unfold Wall.inSide mvU mvM
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 : 0 < m.1 := ((N7_3Fin.valid_iff u).1 hu).2 m hm
  have h2 : 0 ≤ s.sign * (s.sign * m.1) := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hm0.le
  have h3 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (N8_1Fin.sign_mv0 h0' s _).2 h2
  refine Prod.ext ?_ rfl
  show |(incident c s.sign).realInv ((incident c s.sign).side.sign * m.1)| = reO s Θ.symm m.1
  rw [h1.side, e, reO_apply, ← N8_1Fin.abs_side h3]
  congr 1
  unfold Pocket.realInv
  have h4 : (incident c s.sign).chart (realPt (Θ.symm (s.sign * m.1))) = realPt (s.sign * m.1) := by
    rw [hΘ _ h3, Θ.apply_symm_apply]
  rw [← h4, N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
  rfl

/-- The wall in the pocket: valid, with nonzero steps if the wall has nonzero steps, and with known values. -/
theorem inSide_facts {c : Curve} (h1 : Side1 s.opp c (incident c s.sign)) (hu : u.valid) :
    (u.inSide (incident c s.sign)).valid ∧
      ((∀ i, u.diff i ≠ 0) → ∀ i, (u.inSide (incident c s.sign)).diff i ≠ 0) ∧
      ∀ y, 0 ≤ s.sign * y → (u.inSide (incident c s.sign)).val |y| = u.val |(incident c s.sign).atReal y| := by
  obtain ⟨T, h0, h2, hT⟩ := inSide_mv h1
  rw [hT u hu]
  exact ⟨N8_1Fin.mvU_valid h0 hu, fun h => N8_1Fin.mvU_diff h, fun y hy => by rw [← h2 y hy, N8_1Fin.mvU_val]⟩

/-- The word of a pass has genuine marks when the wall has nonzero steps. -/
theorem gen_pass (hu : u.valid) (hz : ∀ i, u.diff i ≠ 0) : Gen s (passWord k s u) := by
  have h1 := (N7_3Fin.valid_iff u).1 hu
  have h2 := (N7_3Fin.diff_iff u).1 hz
  unfold Gen
  rw [N8_4Fin.pass_side hu]
  refine ⟨fun p hp h => ?_, ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · simp at h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      exact h2 m hm
  · refine List.pairwise_cons.2 ⟨fun p hp h => by simp at h, List.pairwise_map.2 (h1.1.imp fun {a b} hab _ he => ?_)⟩
    exact hab.ne (mul_left_cancel₀ (sign_ne s) he)

theorem inw_ini (hk : ordinary k) (hu : u.valid) : Inw k s (st0 (passWord k s u)) :=
  Inw.of_inv hk (N8_1Fin.inv_ini (k := k) (s := s) hu)

/-- The starting state of the pass along the wall `u` in the pocket of `M`. -/
def uini (k : ℝ) (s : Side) (u : Wall) (M : Curve) : Cst :=
  pre (Curve.const (pt 0)) (incident M s.sign).chart (st0 (passWord k s (u.inSide (incident M s.sign))))

theorem side_pk {M : Curve} (hM : Line M) (hg : M ∈ Gd s) : Side1 s.opp M (incident M s.sign) := side1_pk hM hg

theorem root_zero {M : Curve} (hM : Line M) (hg : M ∈ Gd s) : (pk s M).chart (realPt 0) = realPt 0 := by
  rw [realPt_zero]; exact (side1_pk hM hg).ends.1

/-- **The two words of the second line launched at the origin.** -/
theorem iw_pass (hk : ordinary k) {q : Profile} (hq : q.valid) (hs : q.required s) {M : Curve} (hM : Line M)
    (hg : M ∈ Gd s) : Aeq ((iw k s (N7_4Fin.can k (q.actual k)) 0 M).heights k)
      ((passWord k s ((q.wall s).inSide (incident M s.sign))).heights k) := by
  have hq1 := side1_pk hM hg
  have ho : (q.actual k).ordered := N9_1Fin.ordered_wordFor hq k id
  have hc := (can_facts hk.1 ho).2.2.1
  rw [iw_eq hk.1 hM hg (root_zero hM hg)]
  obtain ⟨hv, -, hval⟩ := inSide_facts hq1 (hq.1 s)
  set v := (q.wall s).inSide (incident M s.sign) with hvd
  obtain ⟨T, hT, hA⟩ := act_heights (k := k) hq s
  refine (wdOf_heights hk.1 ((stp_pocket hq1.chord _ k).add _) 0).trans ?_
  have hf : {y : ℝ | ∃ m ∈ v.steps, m.1 = |y|}.Finite := by
    have h1 : ((v.steps.map Prod.fst).toFinset : Set ℝ).Finite := Finset.finite_toSet _
    refine ((h1.preimage (f := fun y : ℝ => y) (fun x _ y _ e => e)).union
      (h1.preimage (f := fun y : ℝ => -y) (fun x _ y _ e => neg_injective e))).subset ?_
    rintro y ⟨m, hm, e⟩
    have h2 : |y| ∈ ((v.steps.map Prod.fst).toFinset : Set ℝ) :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, e⟩)
    rcases abs_choice y with h | h
    · rw [h] at h2; exact Or.inl h2
    · rw [h] at h2; exact Or.inr h2
  refine ⟨({0} ∪ {y : ℝ | ∃ z ∈ T, (pk s M).chart (realPt y) = realPt z}) ∪ {y : ℝ | ∃ m ∈ v.steps, m.1 = |y|},
    ((finite_singleton 0).union (fin_pre hq1.emb hT)).union hf, fun y hy => ?_⟩
  simp only [mem_union, mem_singleton_iff, not_or, mem_ofPred_eq, not_exists, not_and] at hy
  obtain ⟨⟨y0, y1⟩, y2⟩ := hy
  obtain ⟨a1, a2⟩ := N7_3Fin.passWord_heights (k := k) (s := s) hv y0 y2
  have hso : (pk s M).side = s := by rw [hq1.side, opp_opp]
  show (pk s M).pocketHeights (N7_4Fin.can k (q.actual k)) k (y + 0) + hh k s = _
  rw [add_zero]
  unfold Pocket.pocketHeights
  rw [hso, hc]
  have hlp := lp_eq hk.1
  rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne s) y0) with h | h
  · rw [ite_eq_right (show ¬ y ∈ s.ray from not_lt.2 h.le), a2 h]
    unfold hh avoid
    rw [hlp]; ring
  · rw [ite_eq_left (show y ∈ s.ray from h), a1 h]
    obtain ⟨e1, e2⟩ := pk_ray hM hg h
    rw [hA _ (fun hz => y1 _ hz e1) e2, hval y h.le]
    unfold hh lvl avoid
    rw [ite_eq_left hs, hlp]
    show s.sign * lam k * (1 + (k / 2 - 2 + (q.wall s).val |(incident M s.sign).atReal y|)) + _ = _
    ring

/-- **The start in the recursion is the start of the pass.** -/
theorem xin_uini (hk : ordinary k) {q : Profile} (hq : q.valid) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {M : Curve} (hM : Line M) (hg : M ∈ Gd s) {F : Z × Curve → ℝ≥0∞}
    (hF : Measurable F) (n : ℕ) (z : Z) :
    VV k s F n (z, xin k s (Curve.const (pt 0)) id 0 (N7_4Fin.can k (q.actual k)) M) =
      VV k s F n (z, uini k s (q.wall s) M) := by
  have hq1 := side1_pk hM hg
  obtain ⟨hv, hvz, -⟩ := inSide_facts hq1 (hq.1 s)
  have h0 := root_zero hM hg
  have hlow : Low k s (N7_4Fin.can k (q.actual k)) 0 :=
    ⟨∅, finite_empty, fun y _ h1 h2 => absurd (h1.trans h2) (by rw [mul_zero]; exact lt_irrefl _)⟩
  have hC := (inner_gen hk hlow hM hg h0 (by rw [mul_zero])).1
  have hiw := iw_eq (w := N7_4Fin.can k (q.actual k)) hk.1 hM hg h0
  have hκ : EqOn (id ∘ pkc s 0 M) (incident M s.sign).chart (closure half) := fun p hp => by
    show pkc s 0 M p = _
    rw [pkc_eq hM hg h0 hp]
    show (pk s M).chart (aff 1 0 p) = _
    rw [← N17_2Chart.dilation_eq, N8_1Fin.dilation_one]
  have hcκ : ContinuousOn (id ∘ pkc s 0 M) (closure half) := hq1.emb.cont.congr hκ
  have hz1 : (id ∘ pkc s 0 M) (pt 0) = pt 0 := by
    rw [hκ (by rw [← realPt_zero]; exact realPt_mem 0)]; exact hq1.ends.1
  have i1 : Inw k s (st0 (iw k s (N7_4Fin.can k (q.actual k)) 0 M)) := inw_st0 (hiw ▸ hC)
  have i2 : Inw k s (st0 (passWord k s ((q.wall s).inSide (incident M s.sign)))) := inw_ini hk hv
  unfold xin uini
  rw [VV_pre hk hF hcκ (by rw [hz1]; exact (N8_4Fin.const_ends _).2) n z i1,
    VV_pre hk hF hq1.emb.cont (by rw [hq1.ends.1]; exact (N8_4Fin.const_ends _).2) n z i2,
    VV_rel hk (measurable_pull hF) n z i1 i2 rfl (fun p hp => rfl)
      (rel_of_heights hk.1 i1.ord i2.ord (by show Gen s (iw _ _ _ _ _); rw [hiw]; exact gen_wdOf hk.1 _ _)
        (gen_pass hv (hvz hz)) (iw_pass hk hq hs hM hg) i1.rel.opp)]
  congr 1
  funext p
  unfold pull
  rw [bk_congr hκ]

end IGBlueprint.Lib.N7_4Fin
