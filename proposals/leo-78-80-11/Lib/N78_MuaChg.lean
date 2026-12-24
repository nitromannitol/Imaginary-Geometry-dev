import IGBlueprint.Lib.N78_2Measure

/-!
# Node 78.1, `heldValue_unique`: two records of the last chamber

`edge_change`: ADAPTED COPY of `N78_Mto.edge_law` (N78_MtoLaw, itself from `Root782.word_law`). The conclusion is the change of chart, a Moebius map which
fixes 0, and the change of the heights, in place of the equality of the laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root782
open IGBlueprint.Lib.N78_LastChamber (Held lifted lifted_zero legs_first legs_second chambers_agree)
attribute [-instance] IGBlueprint.curveTopology

open IGBlueprint.Lib IGBlueprint.QAbs IGBlueprint.QWrap in
/-- **Two records of the last chamber: the change of the chart and of the heights.** -/
theorem edge_change (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (A : Curve) (s : Bool)
    (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s) (w w' : Word)
    (hw : terminalWord p s I A D w) (hw' : terminalWord p s I A D' w')
    (hU : D.U = D'.U) (hen : D.enter = D'.enter) (f : ChamberFacts I A s D) (f' : ChamberFacts I A s D') :
    ∃ α β : ℝ, 0 < α ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 → D'.chart (pt ζ) = D.chart (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)))) ∧
      (∀ x : ℝ, β * x + 1 ≤ 0 → D'.chart (realPt x) ∈ I.oneEdge) ∧
      ∃ B : Set ℝ, B.Countable ∧ ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights p.q x
        = w.heights p.q (α * x / (β * x + 1)) + chi p.q * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) := by
  obtain ⟨F0, F1, F2, F3⟩ := f
  obtain ⟨F0', -, F2', -⟩ := f'
  have hsub : D.U ⊆ I.strip := by
    obtain ⟨⟨z, -, hz⟩, -⟩ := hD
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans Set.sdiff_subset
  have hmk : D.marked := hD.2.1
  have hmk' : D'.marked := hD'.2.1
  have hc : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hmk
  have hc' : StripChart D'.chart D.U D.enter D'.leave := by
    rw [hU, hen]; exact Classical.epsilon_spec hmk'
  set V : Set ℂ := pt ⁻¹' D.U with hV
  have hUV : D.U = pt '' V :=
    (image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))).symm
  obtain ⟨α, β, hα, hG, hGp⟩ := chart_mobius (V := V) (hUV ▸ hc) (hUV ▸ hc') (hUV ▸ F3)
  obtain ⟨⟨⟨⟨-, -, hfb, -, -⟩, hfc⟩, -, hfp⟩, hinj⟩ := hc
  obtain ⟨⟨⟨⟨-, -, hgb, -, -⟩, hgc⟩, -, hgp⟩, hinj'⟩ := hc'
  have hψp : ∀ u ∈ closure half, D.chart u ≠ pole := fun u hu he =>
    F3 (he ▸ hfb.mapsTo.closure_of_continuousOn hfc hu)
  have hψp' : ∀ u ∈ closure half, D'.chart u ≠ pole := fun u hu he =>
    F3 (he ▸ hgb.mapsTo.closure_of_continuousOn hgc hu)
  have hpole : D.chart pole ∈ I.oneEdge := hfp ▸ F0
  have hpole' : D'.chart pole ∈ I.oneEdge := hgp ▸ F0'
  have hreal : ∀ x : ℝ, β * x + 1 ≠ 0 →
      D'.chart (realPt x) = D.chart (realPt (α * x / (β * x + 1))) := by
    intro x hx
    have h1 := hG (x : ℂ) (by simp) (by exact_mod_cast hx)
    show D'.chart (pt (x : ℂ)) = D.chart (pt ((α * x / (β * x + 1) : ℝ) : ℂ))
    rw [h1]
    congr 2
    push_cast; rfl
  have hstrict : ∀ x : ℝ, β * x + 1 < 0 → D'.chart (realPt x) ∈ I.oneEdge := by
    intro x hx
    have hβ : β ≠ 0 := by
      intro h0; rw [h0] at hx; linarith
    have hx1 : β * x + 1 ≠ 0 := hx.ne
    rw [hreal x hx1]
    have e1 : α * x / (β * x + 1) = (β * x / (β * x + 1)) * (α / β) := by field_simp
    rw [e1]
    refine F1 _ _ (by rw [← hGp hβ]; exact hpole') ?_
    rw [le_div_iff_of_neg hx]; linarith
  have hbeyond : ∀ x : ℝ, β * x + 1 ≤ 0 → D'.chart (realPt x) ∈ I.oneEdge := by
    intro x hx
    rcases hx.lt_or_eq with h1 | h1
    · exact hstrict x h1
    have hβ : β ≠ 0 := by
      intro h0; rw [h0] at h1; linarith
    have hcl : IsClosed {y : ℝ | D'.chart (realPt y) ∈ I.oneEdge ∪ {pole}} :=
      (closed_one I).preimage (hgc.comp_continuous
        (continuous_pt.comp Complex.continuous_ofReal) fun y => realPt_mem y)
    have hx0 : x = -1 / β := by field_simp; linarith
    have hmem : x ∈ closure {y : ℝ | β * y + 1 < 0} := by
      rcases lt_or_gt_of_ne hβ with hn | hn
      · have e1 : {y : ℝ | β * y + 1 < 0} = Ioi (-1 / β) := by
          ext y
          rw [mem_setOf_eq, mem_Ioi, div_lt_iff_of_neg hn]
          constructor <;> intro <;> linarith
        rw [e1, closure_Ioi]; exact hx0.ge
      · have e1 : {y : ℝ | β * y + 1 < 0} = Iio (-1 / β) := by
          ext y
          rw [mem_setOf_eq, mem_Iio, lt_div_iff₀ hn]
          constructor <;> intro <;> linarith
        rw [e1, closure_Iio]; exact hx0.le
    have h2 := closure_minimal (t := {y : ℝ | D'.chart (realPt y) ∈ I.oneEdge ∪ {pole}})
      (fun y hy => Or.inl (hstrict y hy)) hcl hmem
    exact h2.resolve_right (hψp' _ (realPt_mem x))
  have hbad : ∀ (σ : Side) (r : ℝ), 0 ≤ r → w.cum σ r ≤ -2 →
      D.chart (realPt (σ.sign * r)) ∈ I.oneEdge := by
    intro σ r hr h1
    by_contra hn
    rw [hw.2.1 σ r hr hn] at h1
    exact absurd h1 (not_le.2 (base_gt p hp s I A D σ hr))
  set Y : Set ℝ := {y : ℝ | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ I.rightBank.changes} with hY
  have hYc : Y.Countable := by
    refine (countable_iUnion fun n : ℤ =>
      ((I.rightBank.changes.finite_toSet).countable.image fun c => c + fullTurn * n)).mono ?_
    intro y hy
    exact mem_iUnion.2 ⟨⌊y / fullTurn⌋, _, hy, by ring⟩
  set Z : Set ℝ := {x : ℝ | D'.chart (realPt x)
    ∈ (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Y} with hZ
  have hZc : Z.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun x => D'.chart (realPt x))
      (t := (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Y) (fun x hx => hx) ?_
      (hYc.image _)
    intro a _ b _ hab
    have h1 := hinj' (realPt_mem a) (realPt_mem b) hab
    exact Complex.ofReal_injective (pt_inj h1)
  set B : Set ℝ := {0} ∪ {x | β * x + 1 = 0} ∪ w'.marks
    ∪ {x | β * x + 1 ≠ 0 ∧ α * x / (β * x + 1) ∈ w.marks} ∪ Z with hB
  have hBc : B.Countable := by
    refine ((((countable_singleton _).union ?_).union
      (N7_1H.finite_marks w').countable).union ?_).union hZc
    · refine Set.Subsingleton.countable fun a ha b hb => ?_
      have hβ : β ≠ 0 := by
        intro h0; rw [mem_setOf_eq, h0] at ha; linarith
      exact mul_left_cancel₀ hβ (by rw [mem_setOf_eq] at ha hb; linarith)
    · refine Set.MapsTo.countable_of_injOn (f := fun x => α * x / (β * x + 1)) (t := w.marks)
        (fun x hx => hx.2) ?_ (N7_1H.finite_marks w).countable
      intro a ha b hb hab
      have h1 := (div_eq_div_iff ha.1 hb.1).1 hab
      exact mul_left_cancel₀ hα.ne' (by linear_combination h1)
  have hbr : ∀ (z : Word) (y : ℝ), y ≠ 0 → y ∉ z.marks → y ∉ z.breaks := by
    intro z y h0 h1 h2
    rw [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map] at h2
    rcases h2 with h2 | ⟨q, hq, rfl⟩
    · exact h0 h2
    rcases List.mem_append.1 hq with hq | hq
    · exact h1 ((N7_1H.mem_marks z _).2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)))
    · exact h1 ((N7_1H.mem_marks z _).2 (Or.inr (Or.inr ⟨q, hq, rfl⟩)))
  have hH : ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights p.q x
      = w.heights p.q (α * x / (β * x + 1))
        + chi p.q * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) := by
    intro x hx
    rw [hB] at hx
    simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or, not_and] at hx
    obtain ⟨⟨⟨⟨hx0, hx1⟩, hxw'⟩, hxw⟩, hxZ⟩ := hx
    have hxw := hxw hx1
    set y := α * x / (β * x + 1) with hy
    have hy0 : y ≠ 0 := div_ne_zero (mul_ne_zero hα.ne' hx0) hx1
    refine ⟨hx1, ?_⟩
    have hchart : D'.chart (realPt x) = D.chart (realPt y) := hreal x hx1
    by_cases hE : D'.chart (realPt x) ∈ I.oneEdge
    · obtain ⟨z, hz, he⟩ := hE
      have hz' : z = (I.modulus : ℂ) + z.im * Complex.I :=
        Complex.ext (by simpa using hz) (by simp)
      have h1 : D'.chart (realPt x) = pt ((I.modulus : ℂ) + z.im * Complex.I) := by
        rw [← he, ← hz']
      have hzY : z.im - fullTurn * (⌊z.im / fullTurn⌋ : ℤ) ∉ I.rightBank.changes :=
        fun hc => hxZ ⟨z.im, hc, h1.symm⟩
      rw [hw'.2.2 x (hbr w' x hx0 hxw') z.im h1 hzY,
        hw.2.2 y (hbr w y hy0 hxw) z.im (hchart ▸ h1) hzY]
      unfold QAbs.τ
      ring
    · have hpos : 0 < β * x + 1 := not_le.1 fun hc => hE (hbeyond x hc)
      have hs1 : 0 < y ↔ 0 < x := by
        rw [hy, div_pos_iff_of_pos_right hpos, mul_pos_iff_of_pos_left hα]
      have hs2 : y < 0 ↔ x < 0 := by
        rw [hy, div_lt_iff₀ hpos, zero_mul]
        exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hα h⟩
      have hτ : QAbs.τ y = QAbs.τ x := by
        unfold QAbs.τ
        simp only [hs1]
      rw [hτ, sub_self, mul_zero, add_zero]
      have hcum : ∀ σ : Side, 0 ≤ σ.sign * x → w'.cum σ |x| = w.cum σ |y| := by
        intro σ hσ
        have hyc : y = α / (β * x + 1) * x := by rw [hy]; ring
        have hσy : 0 ≤ σ.sign * y := by
          rw [hyc, mul_left_comm]
          exact mul_nonneg (div_pos hα hpos).le hσ
        have habs : ∀ z : ℝ, 0 ≤ σ.sign * z → σ.sign * |z| = z := by
          intro z hz
          cases σ <;> simp only [Side.sign] at hz ⊢
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith)]; ring
        rw [hw'.2.1 σ |x| (abs_nonneg _) (by rw [habs x hσ]; exact hE),
          hw.2.1 σ |y| (abs_nonneg _) (by rw [habs y hσy, ← hchart]; exact hE)]
        cases s
        · unfold AnnularCut.word
          dsimp only
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← hen]
          by_cases he : D.enter = I.start false
          · rw [if_pos he, if_pos he]
            obtain ⟨u, hu0, hu⟩ := F2 rfl he σ
            obtain ⟨v, hv0, hv⟩ := F2' rfl (hen ▸ he) σ
            have i1 : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I))
                = realPt u := inv_eq hinj (realPt_mem u) hu
            have i2 : InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I))
                = realPt v := inv_eq hinj' (realPt_mem v) hv
            have hnE : D'.chart (realPt v) ∉ I.oneEdge := by
              rw [hv]
              rintro ⟨z, hz, he'⟩
              rw [pt_inj he'] at hz
              have hm0 : (0 : ℝ) < I.modulus := hI.2.2.2.1
              simp at hz
              exact hm0.ne hz
            have hvpos : 0 < β * v + 1 := not_le.1 fun hc => hnE (hbeyond v hc)
            have huv : u = α * v / (β * v + 1) := by
              have h1 := hinj (realPt_mem u) (realPt_mem _)
                (hu.trans (hv.symm.trans (hreal v hvpos.ne')))
              exact Complex.ofReal_injective (pt_inj h1)
            have hle : |u| ≤ |y| ↔ |v| ≤ |x| := by
              rw [huv, hy]; exact abs_mob_le hα hσ hv0 hpos hvpos
            have hval : ∀ a : ℝ, (value (realPt a)).re = a := fun a => rfl
            rw [cum_start, cum_start]
            cases σ
            · rw [if_pos rfl, if_pos rfl, i1, i2, hval, hval]
              simp only [hle]
            · have hne : ¬ Side.right = Side.left := by decide
              rw [if_neg hne, if_neg hne, i1, i2, hval, hval]
              simp only [hle]
          · rw [if_neg he, if_neg he, PairParameters.word, cum_adjacent _ _ _ (abs_nonneg _),
              cum_adjacent _ _ _ (abs_nonneg _)]
        · unfold AnnularCut.word
          dsimp only
          rw [if_pos rfl, if_pos rfl, PairParameters.word, cum_adjacent _ _ _ (abs_nonneg _),
            cum_adjacent _ _ _ (abs_nonneg _)]
      rw [N14_1.heights_of_unmarked_cum hw'.1.1 p.q hxw',
        N14_1.heights_of_unmarked_cum hw.1.1 p.q hxw]
      simp only [hs2]
      split_ifs with hn
      · rw [hcum .left (by simp only [Side.sign]; linarith)]
      · rw [hcum .right (by simp only [Side.sign]; linarith [not_lt.1 hn])]
  exact ⟨α, β, hα, hG, hbeyond, B, hBc, hH⟩

end IGBlueprint.Lib.N78_Mua
