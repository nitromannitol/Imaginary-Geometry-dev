import IGBlueprint.Lib.ExtYuPairLaw
import IGBlueprint.Lib.N6_5FinBranch

/-!
# Yu's Proposition 2.1

The rectangle identity gives the joint law of the two curves. The powers of the derivatives are moved
from one curve to the other by the chain rule at each mark.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.YuWays
open N5_3Fin (Good)

variable {k ρ : ℝ} {w : Word} {c y : Curve} {σ : Side}

/-- The curve avoids the marks off the origin. -/
def Av (l : Marks) (c : Curve) : Prop := ∀ m ∈ l, m.1 ≠ 0 → realPt m.1 ∉ c.trace

theorem ae_av (hk : ordinary k) (hw : w.legal) (l : Marks) : ∀ᵐ c ∂chordal k w, Av l c := by
  have h : ∀ i : Fin l.length, ∀ᵐ c ∂chordal k w, (l.get i).1 ≠ 0 → realPt (l.get i).1 ∉ c.trace := fun i => by
    by_cases h0 : (l.get i).1 = 0
    · exact Eventually.of_forall fun c hc => absurd h0 hc
    · exact (N14_2.ordinary_polar hk hw h0).mono fun c hc _ => hc
  filter_upwards [ae_all_iff.2 h] with c hc m hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
  exact hc i

/-- **The chain rule at a mark.** -/
theorem chain_at (hc : Good c) (hy : Pasted c y σ) {x : ℝ} (hx : 0 < σ.sign * x) (h1 : realPt x ∉ c.trace)
    (h2 : realPt x ∉ y.trace) : sideD y x = sideD c x * withinHolderD c y x := by
  obtain ⟨p, hp⟩ := N6_5Fin.exists_pocket hc h1
  have hs : p.side = σ := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
  rw [N6_6.withinHolderD_eq hp, N6_6.realInv_at hp]
  exact (N6_5Fin.branch_chain hc hp hy hs h2).2

theorem yuFactor_mul {l : Marks} {α D E F : ℝ → ℝ}
    (h : ∀ m ∈ l, m.1 ≠ 0 → 0 ≤ D m.1 ∧ 0 ≤ E m.1 ∧ F m.1 = D m.1 * E m.1) :
    yuFactor l α F = yuFactor l α D * yuFactor l α E := by
  unfold yuFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h0 : (l.get i).1 = 0
  · simp only [h0, ite_true, mul_one]
  · obtain ⟨h1, h2, h3⟩ := h _ (List.get_mem l i) h0
    simp only [h0, ite_false]
    rw [h3, Real.mul_rpow h1 h2]

theorem yuFactor_nonneg {l : Marks} {α D : ℝ → ℝ} (h : ∀ x, 0 ≤ D x) : 0 ≤ yuFactor l α D :=
  Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (h _) _

theorem yuFactor_zero (l : Marks) (a : ℝ) (α D : ℝ → ℝ) : yuFactor ((0, a) :: l) α D = yuFactor l α D := by
  unfold yuFactor
  rw [show (∏ i : Fin ((0, a) :: l).length, if (((0, a) :: l).get i).1 = 0 then (1 : ℝ) else
      D (((0, a) :: l).get i).1 ^ α (((0, a) :: l).get i).1) = _ from Fin.prod_univ_succ _]
  simp

/-- The measurable version of the factor. -/
def Yv (l : Marks) (α : ℝ → ℝ) (c : Curve) : ℝ := yuFactor l α fun x => N6_5Fin.Dv x c

theorem measurable_Yv (l : Marks) (α : ℝ → ℝ) : Measurable (Yv l α) := by
  unfold Yv yuFactor
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  by_cases h : (l.get i).1 = 0
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact (N6_5Fin.measurable_Dv _).pow_const _

theorem Yv_eq {l : Marks} {α : ℝ → ℝ} (hc : Good c) (h : Av l c) : Yv l α c = yuFactor l α (sideD c) := by
  unfold Yv yuFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h0 : (l.get i).1 = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    rw [N6_5Fin.Dv_eq hc h0 (h _ (List.get_mem l i) h0)]

section Swap
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {κ : Kernel X Y} {η : Kernel Y X} [IsMarkovKernel κ] [IsMarkovKernel η]

theorem ae_second (h : (P ⊗ₘ κ).map Prod.swap = Q ⊗ₘ η) {p : Y → Prop} (hp : ∀ᵐ y ∂Q, p y) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂κ x, p y := by
  have h0 : (Q ⊗ₘ η).map Prod.fst = Q := Measure.fst_compProd Q η
  have h1 : ∀ᵐ z ∂(Q ⊗ₘ η), p z.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [h0]; exact hp)
  rw [← h] at h1
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable h1)

theorem swap_integral (h : (P ⊗ₘ κ).map Prod.swap = Q ⊗ₘ η) {F : X × Y → ℝ≥0∞} (hF : Measurable F)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, ∫⁻ y in B, F (x, y) ∂κ x ∂P = ∫⁻ y in B, ∫⁻ x in A, F (x, y) ∂η y ∂Q := by
  have h1 := Measure.setLIntegral_compProd (μ := Q) (κ := η) (hF.comp measurable_swap) hB hA
  have h2 := Measure.setLIntegral_compProd (μ := P) (κ := κ) hF hA hB
  rw [← h, setLIntegral_map (hB.prod hA) (hF.comp measurable_swap) measurable_swap, preimage_swap_prod] at h1
  exact h2.symm.trans h1

end Swap

/-- **Yu's Proposition 2.1.** -/
theorem prop_2_1 (k ρ : ℝ) (hk : flowing k) (w : Word) (hw : w.ordered)
    (hsL : w.left.Pairwise (fun a b => b.1 < a.1)) (hsR : w.right.Pairwise (fun a b => a.1 < b.1))
    (αL αR : ℝ → ℝ) (hρ : -2 < ρ)
    (h1 : ∀ s r, 0 ≤ r → -2 < w.cum s r) (h2 : ∀ s r, 0 ≤ r → -2 < (tildeWord w ρ).cum s r)
    (A B : Set Curve) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    firstWay k ρ w αL αR A B = thirdWay k ρ w αL αR A B ∧
      secondWay k ρ w αL αR A B = thirdWay k ρ w αL αR A B := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have lw : w.legal := ⟨hw, h1⟩
  have lt : (tildeWord w ρ).legal := ⟨ordered_tilde hw ρ, h2⟩
  have pP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw
  have pQ : IsProbabilityMeasure (chordal k (tildeWord w ρ)) := StageLaw.isProbabilityMeasure_chordal hk.1 lt.1
  have posL : ∀ m ∈ w.left, m.1 ≠ 0 → 0 < Side.left.sign * m.1 := fun m hm h0 => by
    have h := lt_of_le_of_ne (((N7_1K.ordered_iff w).1 hw).1.2 m hm) h0
    show 0 < (-1 : ℝ) * m.1; linarith
  have posR : ∀ m ∈ w.right, m.1 ≠ 0 → 0 < Side.right.sign * m.1 := fun m hm h0 => by
    have h := lt_of_le_of_ne (((N7_1K.ordered_iff w).1 hw).2.2 m hm) (Ne.symm h0)
    show 0 < (1 : ℝ) * m.1; linarith
  have l1 := N5_3Fin.exists_holder ho lw lt hρ .right
  have l2 := N5_3Fin.exists_holder ho lt lw hρ .left
  obtain ⟨J, κ, η, hκ, hη, j1, j2, j3, j4⟩ := N5_3Fin.exists_joint (P := chordal k w) (Q := chordal k (tildeWord w ρ))
    (L := fun c => holderDraw k (tildeWord w ρ) .right ρ c) (M := fun y => holderDraw k w .left ρ y)
    (l1.mono fun _ h => h.1) (l2.mono fun _ h => h.1) fun A B hA hB => rectangle hk lw hρ lt hA hB
  subst j1
  have j2' : ((chordal k (tildeWord w ρ)) ⊗ₘ η).map Prod.swap = chordal k w ⊗ₘ κ := by
    rw [← j2, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  -- typical curves
  have g1 : ∀ᵐ c ∂chordal k w, Good c ∧ Av w.left c ∧ Av w.right c :=
    (N5_3Fin.legal_good ho lw).and ((ae_av ho lw _).and (ae_av ho lw _))
  have g2 : ∀ᵐ y ∂chordal k (tildeWord w ρ), Good y ∧ Av w.left y ∧ Av w.right y :=
    (N5_3Fin.legal_good ho lt).and ((ae_av ho lt _).and (ae_av ho lt _))
  have g3 : ∀ᵐ c ∂chordal k w, ∀ᵐ y ∂holderDraw k (tildeWord w ρ) .right ρ c, Good y ∧ Av w.left y ∧ Av w.right y := by
    filter_upwards [ae_second j2 g2, j3] with c h h'
    rwa [h'] at h
  have g4 : ∀ᵐ y ∂chordal k (tildeWord w ρ), ∀ᵐ c ∂holderDraw k w .left ρ y, Good c ∧ Av w.left c ∧ Av w.right c := by
    filter_upwards [ae_second j2' g1, j4] with c h h'
    rwa [h'] at h
  refine ⟨?_, ?_⟩
  · unfold firstWay thirdWay
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [g1, g3, l1] with c hc hy hH
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hy, hH.2.1] with y hy hP
    rw [← ENNReal.ofReal_mul (mul_nonneg (yuFactor_nonneg (N6_6.sideD_nonneg c)) (yuFactor_nonneg (N6_6.sideD_nonneg c))),
      mul_assoc, yuFactor_mul (F := sideD y) (D := sideD c) (E := withinHolderD c y) fun m hm h0 =>
        ⟨N6_6.sideD_nonneg _ _, N6_6.withinHolderD_nonneg _ _ _,
          chain_at hc.1 hP (posR m hm h0) (hc.2.2 m hm h0) (hy.2.2 m hm h0)⟩]
  · let F : Curve × Curve → ℝ≥0∞ := fun z => ENNReal.ofReal (Yv w.left αL z.1 * Yv w.right αR z.2)
    have hF : Measurable F := (((measurable_Yv _ _).comp measurable_fst).mul
      ((measurable_Yv _ _).comp measurable_snd)).ennreal_ofReal
    have key := swap_integral j2 hF hA hB
    have e1 : secondWay k ρ w αL αR A B = ∫⁻ y in B, ∫⁻ c in A, F (c, y) ∂η y ∂chordal k (tildeWord w ρ) := by
      unfold secondWay
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [g2, g4, l2, j4] with y hy hc hH he
      rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hc, hH.2.1] with c hc hP
      show _ = ENNReal.ofReal (Yv w.left αL c * Yv w.right αR y)
      rw [Yv_eq hc.1 hc.2.1, Yv_eq hy.1 hy.2.2,
        ← ENNReal.ofReal_mul (mul_nonneg (yuFactor_nonneg (N6_6.sideD_nonneg y)) (yuFactor_nonneg (N6_6.sideD_nonneg y))),
        yuFactor_mul (F := sideD c) (D := sideD y) (E := withinHolderD y c) fun m hm h0 =>
          ⟨N6_6.sideD_nonneg _ _, N6_6.withinHolderD_nonneg _ _ _,
            chain_at hy.1 hP (posL m hm h0) (hy.2.1 m hm h0) (hc.2.1 m hm h0)⟩]
      congr 1
      show yuFactor ((0, ρ + 2) :: w.left) αL _ * yuFactor ((0, -ρ - 2) :: w.right) αR _ * _ = _
      rw [yuFactor_zero, yuFactor_zero]
      ring
    have e2 : thirdWay k ρ w αL αR A B = ∫⁻ c in A, ∫⁻ y in B, F (c, y) ∂κ c ∂chordal k w := by
      unfold thirdWay
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [g1, g3, j3] with c hc hy he
      rw [he]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hy] with y hy
      show _ = ENNReal.ofReal (Yv w.left αL c * Yv w.right αR y)
      rw [Yv_eq hc.1 hc.2.1, Yv_eq hy.1 hy.2.2]
    rw [e1, e2, key]

end IGBlueprint.Lib.ExtYu
