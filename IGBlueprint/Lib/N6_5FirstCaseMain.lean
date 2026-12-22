import IGBlueprint.Lib.N6_5FirstCase
import IGBlueprint.Lib.N5_3ExteriorWord

/-!
# Node 6.5, part 6b: completion of the first case (direct & beside every simple holder)

* `firstCase_direct_one`: proves `ReversalByPowers k ⟨[(0, a - 2)], [(0, r0), (1, b)]⟩` for
  `0 < a < 2`, `-2 < r0`, `-2 < r0 + b`, from `Input3_2`, `InputRect`, `InputOneSided`.
* `firstCase_direct`: scales to arbitrary `x > 0` via `reversalByPowers_wdil`, with normalizer
  `firstCaseNorm k a r0 b > 0` independent of `x`.
* `firstCase_holder_right`: for ANY `Holder C .right w` with `w.ordered`, `∀ r ≥ 0, -2 < w.cum .right r`,
  `(w.sites .right \ {0}).Subsingleton`, and `0 < a < 2`, proves
  `IsTilt (reverseLaw (holderDraw k w .right (a - 2) C)) (holderDraw k w.check .left (a - 2) (changeEnds C)) (sideTilt k w.right)`
  and exact normalizer `Z_R * sideTilt k w.right (changeEnds C)` with `Z_R > 0` independent of `C`.
* `firstCase_holder_left`: the mirrored `.left` holder counterpart!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-- The canonical first-case word with left cumulative `a - 2` and one right separated mark at `x`. -/
def firstWord (a r0 x b : ℝ) : Word := ⟨[(0, a - 2)], [(0, r0), (x, b)]⟩

/-- The normalizing constant for `firstWord a r0 1 b`, independent of `x > 0`. -/
def firstCaseNorm (k a r0 b : ℝ) : ℝ :=
  ∫ c, sideTilt k [(0, r0), (1, b)] c ∂chordal k (firstWord a r0 1 b).check

theorem firstWord_ordered (a r0 b : ℝ) {x : ℝ} (hx : 0 < x) : (firstWord a r0 x b).ordered := by
  rw [N7_1K.ordered_iff]
  simp [firstWord, hx.le]

theorem firstWord_cum_left (a r0 x b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (firstWord a r0 x b).cum .left r = a - 2 := by
  rw [N14_1.cum_list']; simp [firstWord, Word.atSide, Side.select, hr]

theorem firstWord_cum_right (a r0 b : ℝ) {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : 0 ≤ r) :
    (firstWord a r0 x b).cum .right r = if x ≤ r then r0 + b else r0 := by
  rw [N14_1.cum_list']
  simp [firstWord, Word.atSide, Side.select, hr, abs_of_pos hx]
  split_ifs <;> ring

theorem firstWord_legal {a r0 x b : ℝ} (ha : 0 < a) (hr0 : -2 < r0) (hr1 : -2 < r0 + b)
    (hx : 0 < x) : (firstWord a r0 x b).legal := by
  refine ⟨firstWord_ordered a r0 b hx, fun s r hr => ?_⟩
  cases s with
  | left => rw [firstWord_cum_left a r0 x b hr]; linarith
  | right =>
    rw [firstWord_cum_right a r0 b hx hr]
    split_ifs <;> linarith

/-- **Direct first case at `x = 1`** (`IG.tex` 2516–2546). -/
theorem firstCase_direct_one {k a r0 b : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    (hr0 : -2 < r0) (hr1 : -2 < r0 + b)
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    ReversalByPowers k (firstWord a r0 1 b) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hρ : -2 < a - 2 := by linarith
  let r : Marks := [(0, r0), (1, b)]
  let w1 : Word := ⟨[(0, -a)], [(0, r0 + a), (1, b)]⟩
  let w2 : Word := ⟨[], r⟩
  have hw1_ord : w1.ordered := by rw [N7_1K.ordered_iff]; simp [w1]
  have hw2_ord : w2.ordered := by rw [N7_1K.ordered_iff]; simp [w2, r]
  have hw1_leg : w1.legal := by
    refine ⟨hw1_ord, fun s t ht => ?_⟩
    cases s with
    | left => rw [N14_1.cum_list']; simp [w1, Word.atSide, Side.select, ht]; linarith
    | right =>
      rw [N14_1.cum_list']; simp [w1, Word.atSide, Side.select, ht]
      split_ifs <;> linarith
  have hw2_leg : w2.legal := by
    refine ⟨hw2_ord, fun s t ht => ?_⟩
    cases s with
    | left => rw [N14_1.cum_list']; simp [w2, Word.atSide, Side.select]
    | right =>
      rw [N14_1.cum_list']; simp [w2, r, Word.atSide, Side.select, ht]
      split_ifs <;> linarith
  have hcum12 : ∀ s t, 0 ≤ t → (YuWays.tildeWord w1 (a - 2)).cum s t = w2.cum s t := by
    intro s t ht
    rw [N3_2.cum_add_root _ _ _ ht]
    cases s with
    | left =>
      rw [N14_1.cum_list', N14_1.cum_list']
      simp [w1, w2, Word.atSide, Side.select, ht]
    | right =>
      rw [N14_1.cum_list', N14_1.cum_list']
      simp [w1, w2, r, Word.atSide, Side.select, ht]
      split_ifs <;> ring
  have hw1_pwL : w1.left.Pairwise (fun u v => v.1 < u.1) := by simp [w1]
  have hw1_pwR : w1.right.Pairwise (fun u v => u.1 < v.1) := by simp [w1]
  -- Pair 1: `J` on `(C, Y)` with `C ~ chordal k w1`, `Y ~ chordal k w2`.
  obtain ⟨J, hJprob, hJfst, hJsnd, hJ_YgivenC, hJ_CgivenY⟩ :=
    exists_pair_law hk hrect hw1_leg hw2_leg hw1_pwL hw1_pwR hρ hcum12
  -- One-sided reversal of `w2 = ⟨[], r⟩`:
  have hr_pos : ∀ m ∈ r, 0 ≤ m.1 := by simp [r]
  have hr_pw : r.Pairwise (fun u v => u.1 < v.1) := by simp [r]
  have hOne_r := hOne r hr_pos hr_pw (fun s hs => hw2_leg.2 .right s hs)
  -- Forward pair `P_fwd` on `(Y*, C*)` with `Y* ~ chordal k v1`, `C* ~ chordal k v2`:
  let v1 : Word := ⟨w2.checkSide .right, []⟩
  let v2 : Word := w1.check
  have hv1_ord : v1.ordered := by
    rw [N7_1K.ordered_iff]
    refine ⟨N7_1K.check_left w2 (by simp [w2, r]) (by simp [w2, r]), by simp [v1]⟩
  have hv1_leg : v1.legal := by
    refine ⟨hv1_ord, fun s t ht => ?_⟩
    cases s with
    | right => rw [N14_1.cum_list']; simp [v1, Word.atSide, Side.select]
    | left =>
      have : v1.cum .left t = w2.check.cum .left t := rfl
      rw [this]; exact (N7_1K.legal_check hw2_leg).2 .left t ht
  have hv2_leg : v2.legal := N7_1K.legal_check hw1_leg
  have hv1_pwL : v1.left.Pairwise (fun u v => v.1 < u.1) := by
    simp [v1, Word.checkSide, w2, r, Word.atSide, Side.select]
  have hv1_pwR : v1.right.Pairwise (fun u v => u.1 < v.1) := by simp [v1]
  have hcum_fwd : ∀ s t, 0 ≤ t → (YuWays.tildeWord v1 (a - 2)).cum s t = v2.cum s t := by
    intro s t ht
    rw [N3_2.cum_add_root _ _ _ ht]
    cases s with
    | right =>
      have hv1r : v1.cum .right t = 0 := by rw [N14_1.cum_list']; simp [v1, Word.atSide, Side.select]
      have hv2r : v2.cum .right t = -a := by
        rw [N14_1.cum_list']; simp only [v2, Word.check, Word.checkSide, w1, Word.atSide, Side.select,
          reduceCtorEq, ↓reduceIte, N7_1H.total_eq, List.filter_cons, List.filter_nil, ne_eq,
          not_true_eq_false, decide_false, Bool.false_eq_true, List.reverse_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_zero, ht, if_true]
      rw [hv1r, hv2r]; simp [Side.select]
    | left =>
      have h1 : v1.cum .left t = w2.check.cum .left t := rfl
      rw [h1, N14_1.cum_list', N14_1.cum_list']
      simp only [v2, Word.check, Word.checkSide, w1, w2, r, Word.atSide, Side.select,
        N7_1H.total_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, one_ne_zero, not_false_eq_true, decide_true,
        List.reverse_cons, List.reverse_nil, List.nil_append, abs_zero, abs_one, abs_neg,
        abs_inv, inv_one, ht, if_true, reduceCtorEq]
      split_ifs <;> ring
  obtain ⟨Pfwd, hPfwd_prob, hPfwd_fst, hPfwd_snd, hPfwd_CgivenY, hPfwd_YgivenC⟩ :=
    exists_pair_law hk hrect hv1_leg hv2_leg hv1_pwL hv1_pwR hρ hcum_fwd
  -- Push `J` forward by `T (c, y) = (changeEnds y, changeEnds c)`.
  let T : Curve × Curve → Curve × Curve := fun p => (changeEnds p.2, changeEnds p.1)
  have hTm : Measurable T :=
    (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk
      (N17_2Rev.measurable_changeEnds.comp measurable_fst)
  set Jstar := J.map T with hJstar_def
  -- Show `Jstar = normalize (weight Pfwd (sideTiltMeas k r ∘ Prod.fst))` by comparing on `A ×ˢ B`!
  have hTilt_v1 : IsTilt (reverseLaw (chordal k w2)) (chordal k v1) (sideTiltMeas k r) := by
    have hae : sideTilt k r =ᵐ[chordal k v1] sideTiltMeas k r := by
      have hch_eq : chordal k v1 = chordal k w2.check :=
        N14_1.chordal_eq_of_cum hk.1 hv1_ord (N7_1K.ordered_check hw2_ord) fun s t ht => by
          cases s with
          | left => rfl
          | right =>
            rw [N14_1.cum_list', N14_1.cum_list']
            simp [v1, Word.check, Word.checkSide, w2, Word.atSide, Side.select, Word.total, ht]
            rfl
      rw [hch_eq]
      exact (ae_sideTiltMeas_eq_check hk' hw2_leg .right).symm
    exact isTilt_congr_ae hOne_r hae
  have hPfwd_tilt_eq : Jstar = normalize (weight Pfwd (fun p => sideTiltMeas k r p.1)) := by
    -- Compute both sides on rectangles `A ×ˢ B` via `hJ_CgivenY` and `hPfwd_CgivenY`!
    -- Under `Jstar`, `fst` has law `reverseLaw (chordal k w2) = normalize (weight (chordal k v1) (sideTiltMeas k r))`,
    -- and given `fst = y*`, `snd = C*` has law `reverseLaw (holderDraw k w1 .left (a - 2) (changeEnds y*))`
    -- = `holderDraw k v2 .right (a - 2) y*` (by `reverseLaw_holderDraw_unmarked`, since `w1.left = [(0, -a)]` has no nonzero marks!).
    obtain ⟨κ1, hκ1, hκ1_eq, hκ1_law⟩ := N1_1.map_pair_eq_compProd hJ_CgivenY
    obtain ⟨κ2, hκ2, hκ2_eq, hκ2_law⟩ := N1_1.map_pair_eq_compProd hPfwd_CgivenY
    letI := hκ1
    letI := hκ2
    rw [hJsnd] at hκ1_eq hκ1_law
    rw [hPfwd_fst] at hκ2_eq hκ2_law
    have hPfwd_eq : Pfwd = (chordal k v1) ⊗ₘ κ2 := by
      have : Pfwd.map (fun p : Curve × Curve => (p.1, p.2)) = Pfwd := by
        exact Measure.map_id
      rwa [this] at hκ2_law
    haveI : IsProbabilityMeasure (chordal k w2) := StageLaw.isProbabilityMeasure_chordal hk.1 hw2_ord
    haveI : IsProbabilityMeasure (reverseLaw (chordal k w2)) :=
      (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (chordal k v1) := StageLaw.isProbabilityMeasure_chordal hk.1 hv1_ord
    have hJstar_eq_comp : Jstar = (reverseLaw (chordal k w2)) ⊗ₘ κ2 := by
      have hfst_ac : reverseLaw (chordal k w2) ≪ chordal k v1 := by
        rw [hTilt_v1.2.2.2]; unfold normalize weight
        exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
      have hκ_match : ∀ᵐ y ∂chordal k w2,
          (κ1 y).map changeEnds = κ2 (changeEnds y) := by
        have hholder := ae_holder_of_legal hk' hw2_leg .left
        have hch_ae : ∀ᵐ y ∂chordal k w2, κ2 (changeEnds y) =
            holderDraw k v2 .right (a - 2) (changeEnds y) := by
          have h1 := hfst_ac.ae_le hκ2_eq
          unfold reverseLaw at h1
          exact ae_of_ae_map N17_2Rev.measurable_changeEnds.aemeasurable h1
        filter_upwards [hκ1_eq, hch_ae, hholder] with y h1 h2 hhold
        rw [h1, h2]
        have hhold1 : Holder y .left w1 :=
          ⟨hhold.1, hhold.2.1, hhold.2.2.1, by simp [w1, Word.sites, Word.atSide, Side.select]⟩
        exact reverseLaw_holderDraw_unmarked hk hw1_leg
          (by simp [w1, Word.sites, Word.atSide, Side.select]) hρ hhold1 (fun u v hu hv => h32 k u v hk hu hv)
      apply Measure.ext_prod
      intro A B hA hB
      rw [hJstar_def, Measure.map_apply hTm (hA.prod hB), Measure.compProd_apply_prod hA hB]
      have hpre : T ⁻¹' (A ×ˢ B) = Prod.swap ⁻¹'
          ((changeEnds ⁻¹' A) ×ˢ (changeEnds ⁻¹' B)) := by ext p; simp [T, and_comm]
      have hswap_m : Measurable (Prod.swap : Curve × Curve → Curve × Curve) := measurable_swap
      rw [hpre, ← Measure.map_apply hswap_m ((N17_2Rev.measurable_changeEnds hA).prod
        (N17_2Rev.measurable_changeEnds hB)), show J.map Prod.swap = chordal k w2 ⊗ₘ κ1 from hκ1_law,
        Measure.compProd_apply_prod (N17_2Rev.measurable_changeEnds hA)
          (N17_2Rev.measurable_changeEnds hB)]
      unfold reverseLaw
      rw [setLIntegral_map hA (κ2.measurable_coe hB) N17_2Rev.measurable_changeEnds]
      refine setLIntegral_congr_fun_ae (N17_2Rev.measurable_changeEnds hA) ?_
      filter_upwards [hκ_match] with y hy _
      rw [← hy, Measure.map_apply N17_2Rev.measurable_changeEnds hB]
    -- Now compare `(reverseLaw (chordal k w2)) ⊗ₘ κ2` with `normalize (weight ((chordal k v1) ⊗ₘ κ2) (f ∘ fst))`!
    have hf_m := measurable_sideTiltMeas k r
    have htot_eq : weight Pfwd (fun p => sideTiltMeas k r p.1) univ =
        weight (chordal k v1) (sideTiltMeas k r) univ := by
      unfold weight
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← hPfwd_fst, lintegral_map hf_m.ennreal_ofReal measurable_fst]
    apply Measure.ext_prod
    intro A B hA hB
    rw [hJstar_eq_comp, Measure.compProd_apply_prod hA hB, hTilt_v1.2.2.2]
    unfold normalize weight
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
      show ((Pfwd.withDensity fun x => ENNReal.ofReal ((fun p : Curve × Curve => sideTiltMeas k r p.1) x)) univ) =
        ((chordal k v1).withDensity fun x => ENNReal.ofReal (sideTiltMeas k r x)) univ from htot_eq,
      withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB), hPfwd_eq,
      Measure.lintegral_compProd (f := (A ×ˢ B).indicator fun p : Curve × Curve => ENNReal.ofReal (sideTiltMeas k r p.1))
        (((hf_m.comp measurable_fst).ennreal_ofReal).indicator (hA.prod hB)),
      setLIntegral_withDensity_eq_setLIntegral_mul (chordal k v1)
        hf_m.ennreal_ofReal (κ2.measurable_coe hB) hA,
      ← lintegral_indicator hA]
    congr 1
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have : ∀ c, (A ×ˢ B).indicator (fun p : Curve × Curve => ENNReal.ofReal (sideTiltMeas k r p.1)) (y, c) =
          B.indicator (fun _ => ENNReal.ofReal (sideTiltMeas k r y)) c := fun c => by
        by_cases hc : c ∈ B <;> simp [hy, hc]
      simp_rw [this, lintegral_indicator hB, setLIntegral_const, Pi.mul_apply]
    · rw [indicator_of_notMem hy]
      have : ∀ c, (A ×ˢ B).indicator (fun p : Curve × Curve => ENNReal.ofReal (sideTiltMeas k r p.1)) (y, c) = 0 :=
        fun c => indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  -- Swap coordinates to condition `Jstar` on `C*` (the second coordinate of `Jstar` = first of `Jstar.map Prod.swap`)!
  set Pfwd_sw := Pfwd.map Prod.swap
  haveI : IsProbabilityMeasure Pfwd_sw :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hPfwd_sw_given : Given Pfwd_sw Prod.fst Prod.snd (holderDraw k v1 .left (a - 2)) := by
    obtain ⟨η, hη, hηK, hηlaw⟩ := N1_1.map_pair_eq_compProd hPfwd_YgivenC
    letI := hη
    exact (given_of_eq_compProd hηlaw hηK).2
  have hf_m := measurable_sideTiltMeas k r
  have hfI_sw : Integrable (fun p : Curve × Curve => sideTiltMeas k r p.2) Pfwd_sw := by
    have h1 : Integrable (sideTiltMeas k r) (Pfwd_sw.map Prod.snd) := by
      have : Pfwd_sw.map Prod.snd = chordal k v1 := by
        rw [show Pfwd_sw = Pfwd.map Prod.swap from rfl, Measure.map_map measurable_snd measurable_swap]
        exact hPfwd_fst
      rw [this]; exact hTilt_v1.1
    exact (integrable_map_measure hf_m.aestronglyMeasurable measurable_snd.aemeasurable).1 h1
  have hfpos_sw : 0 < ∫ p, sideTiltMeas k r p.2 ∂Pfwd_sw := by
    have h1 : (∫ p, sideTiltMeas k r p.2 ∂Pfwd_sw) = ∫ y, sideTiltMeas k r y ∂chordal k v1 := by
      have : Pfwd_sw.map Prod.snd = chordal k v1 := by
        rw [show Pfwd_sw = Pfwd.map Prod.swap from rfl, Measure.map_map measurable_snd measurable_swap]
        exact hPfwd_fst
      rw [← this, integral_map measurable_snd.aemeasurable hf_m.aestronglyMeasurable]
    rw [h1]; exact hTilt_v1.2.2.1
  obtain ⟨hP'_prob, -, -, hZ_pos, hGiven_rhs⟩ :=
    given_normalize_weight_pair hPfwd_sw_given hf_m (sideTiltMeas_nonneg k r) hfI_sw hfpos_sw
  -- Note `Jstar.map Prod.swap = normalize (weight Pfwd_sw (sideTiltMeas k r ∘ snd))`!
  have hJsw_eq : Jstar.map Prod.swap = normalize (weight Pfwd_sw (fun p => sideTiltMeas k r p.2)) := by
    rw [hPfwd_tilt_eq]
    unfold normalize weight
    rw [Measure.map_smul _ measurable_swap.aemeasurable]
    have hwd : (Pfwd.withDensity (fun p => ENNReal.ofReal (sideTiltMeas k r p.1))).map Prod.swap =
        Pfwd_sw.withDensity (fun p => ENNReal.ofReal (sideTiltMeas k r p.2)) := by
      ext s hs
      rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
        withDensity_apply _ hs]
      exact (setLIntegral_map hs (hf_m.comp measurable_snd).ennreal_ofReal measurable_swap).symm
    have hmap_univ : (Pfwd.withDensity fun x => ENNReal.ofReal (sideTiltMeas k r x.1)) univ =
        (Pfwd_sw.withDensity fun x => ENNReal.ofReal (sideTiltMeas k r x.2)) univ := by
      rw [← hwd, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    rw [hwd, hmap_univ]
  rw [← hJsw_eq] at hZ_pos hGiven_rhs
  -- Meanwhile from `J`, `Jstar.map Prod.swap = J.map (fun p => (changeEnds p.1, changeEnds p.2))`
  -- has `Given (Jstar.map Prod.swap) Prod.fst Prod.snd (fun c => reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)))`!
  have hGiven_lhs : Given (Jstar.map Prod.swap) Prod.fst Prod.snd
      (fun c => reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c))) := by
    obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hJ_YgivenC
    letI := hκ
    rw [hJfst] at hκK hκlaw
    have hJsw_fst : (Jstar.map Prod.swap).map Prod.fst = reverseLaw (chordal k w1) := by
      rw [hJstar_def, Measure.map_map measurable_swap hTm, Measure.map_map measurable_fst
        (measurable_swap.comp hTm)]
      change J.map (changeEnds ∘ Prod.fst) = reverseLaw (chordal k w1)
      rw [← Measure.map_map N17_2Rev.measurable_changeEnds measurable_fst, hJfst]; rfl
    let κ' : Kernel Curve Curve :=
      Kernel.comap (κ.map changeEnds) changeEnds N17_2Rev.measurable_changeEnds
    haveI : IsProbabilityMeasure (chordal k w1) := StageLaw.isProbabilityMeasure_chordal hk.1 hw1_ord
    haveI : IsProbabilityMeasure (reverseLaw (chordal k w1)) :=
      (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
    have hJsw_comp : Jstar.map Prod.swap = (reverseLaw (chordal k w1)) ⊗ₘ κ' := by
      apply Measure.ext_prod
      intro A B hA hB
      rw [hJstar_def, Measure.map_map measurable_swap hTm,
        Measure.map_apply (measurable_swap.comp hTm) (hA.prod hB), Measure.compProd_apply_prod hA hB]
      have hpre : (Prod.swap ∘ T) ⁻¹' (A ×ˢ B) =
          (changeEnds ⁻¹' A) ×ˢ (changeEnds ⁻¹' B) := by ext p; simp [T]
      have hJ_eq : J = (chordal k w1) ⊗ₘ κ := by
        have : J.map (fun p : Curve × Curve => (p.1, p.2)) = J := Measure.map_id
        rwa [this] at hκlaw
      rw [hpre, hJ_eq, Measure.compProd_apply_prod (N17_2Rev.measurable_changeEnds hA)
        (N17_2Rev.measurable_changeEnds hB)]
      unfold reverseLaw
      rw [setLIntegral_map hA (κ'.measurable_coe hB) N17_2Rev.measurable_changeEnds]
      refine setLIntegral_congr_fun (N17_2Rev.measurable_changeEnds hA) fun c _ => ?_
      simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
        changeEnds_changeEnds, Measure.map_apply N17_2Rev.measurable_changeEnds hB]
    have hκ'_eq : ∀ᵐ c ∂reverseLaw (chordal k w1),
        κ' c = reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)) := by
      unfold reverseLaw
      exact N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds
        (hκK.mono fun c hc => by
          simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
            changeEnds_changeEnds, hc])
    haveI : IsMarkovKernel κ' := by
      refine ⟨fun c => ?_⟩
      simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds]
      exact (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
    exact (given_of_eq_compProd hJsw_comp hκ'_eq).2
  -- By `N5_3.given_kernel_unique`, the two conditionals agree for `reverseLaw (chordal k w1)`-a.e. `c`!
  haveI : IsProbabilityMeasure (Jstar.map Prod.swap) := by
    rw [hJsw_eq]; exact hP'_prob
  have huniq := N5_3.given_kernel_unique hGiven_lhs hGiven_rhs
  have hJsw_fst : (Jstar.map Prod.swap).map Prod.fst = reverseLaw (chordal k w1) := by
    rw [hJstar_def, Measure.map_map measurable_swap hTm, Measure.map_map measurable_fst
      (measurable_swap.comp hTm)]
    change J.map (changeEnds ∘ Prod.fst) = reverseLaw (chordal k w1)
    rw [← Measure.map_map N17_2Rev.measurable_changeEnds measurable_fst, hJfst]; rfl
  rw [hJsw_fst] at huniq hZ_pos
  -- Pick ONE good `c` under `reverseLaw (chordal k w1)`!
  haveI : IsProbabilityMeasure (chordal k w1) := StageLaw.isProbabilityMeasure_chordal hk.1 hw1_ord
  haveI : IsProbabilityMeasure (reverseLaw (chordal k w1)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  have hgood_c : ∀ᵐ c ∂reverseLaw (chordal k w1),
      reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)) =
        normalize (weight (holderDraw k v1 .left (a - 2) c) (sideTiltMeas k r)) ∧
      (0 < ∫ y, sideTiltMeas k r y ∂holderDraw k v1 .left (a - 2) c ∧
        Integrable (sideTiltMeas k r) (holderDraw k v1 .left (a - 2) c)) ∧
      Holder (changeEnds c) .right w2 ∧
      (c.Simple ∧ halfChord c ∧ realPt (-1) ∉ c.trace) := by
    have hhold_ch : ∀ᵐ c ∂reverseLaw (chordal k w1), Holder (changeEnds c) .right w2 := by
      unfold reverseLaw
      refine N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds ?_
      filter_upwards [ae_holder_of_legal hk' hw1_leg .right] with c hc
      rw [changeEnds_changeEnds]
      refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.mono_left ?_⟩
      rintro x ⟨⟨b', hm⟩, hx0⟩
      simp only [w2, r, Word.atSide, Side.select, List.mem_cons, List.not_mem_nil, or_false,
        reduceCtorEq, ↓reduceIte, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hx0 rfl).elim
      · exact ⟨⟨b, by simp [w1, Word.atSide, Side.select]⟩, hx0⟩
    filter_upwards [huniq, hZ_pos, hhold_ch, ae_reverseLaw_simple_miss hk' hw1_leg .right]
      with c h1 h2 h3 h4
    refine ⟨h1, h2, h3, h4.1, h4.2.1, ?_⟩
    have hm1 : (1, b) ∈ w1.atSide .right := by simp [w1, Word.atSide, Side.select]
    simpa using h4.2.2.2 (1, b) hm1 one_ne_zero
  obtain ⟨c, hceq, ⟨hcpos, hcI⟩, hchold, hc_simp, hc_half, hc_miss⟩ := hgood_c.exists
  -- Extract the single marked pocket `p` of `changeEnds c` at `1` and `q` of `c` at `-1`!
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hchold.1 hchold.2.1.1 hchold.2.1.2.1 hchold.2.1.2.2
    (fun hmem => Set.disjoint_left.1 hchold.2.2.2 ⟨⟨b, by simp [w2, r, Word.atSide, Side.select]⟩, one_ne_zero⟩ hmem)
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hc_simp hc_half.1 hc_half.2.1 hc_half.2.2 hc_miss
  have hp_side : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by show 0 < (1 : ℝ) * 1; norm_num)
  have hq_side : q.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by show 0 < (-1 : ℝ) * (-1); norm_num)
  have hq_chart : EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) := by
    have hq' : N9_8.ispec (changeEnds (changeEnds c)) (-(1 : ℝ)⁻¹) q := by
      simpa [changeEnds_changeEnds] using hq
    exact ispec_exchange_chart hp hq'
  have hdom : exchange '' onSphere p.dom = onSphere q.dom := by
    have hq' : N9_8.ispec (changeEnds (changeEnds c)) (-(1 : ℝ)⁻¹) q := by
      simpa [changeEnds_changeEnds] using hq
    exact N6_6Exchange.flip_dom hp hq' (exchange_realPt one_ne_zero)
  -- Push BOTH sides of `hceq` forward by `q.branch` (which is a.e. measurable via `HolderLaw`!).
  have hHL_w2 : HolderLaw k w2 .right (a - 2) (changeEnds c) (holderDraw k w2 .right (a - 2) (changeEnds c)) :=
    N6_4.holderLaw_holderDraw hk hw2_ord (fun t ht => hw2_leg.2 .right t ht) hρ hchold
  have hchold_v1 : Holder c .left v1 := by
    refine ⟨hc_simp, hc_half, ?_, ?_⟩
    · -- `noRealInterval c .left` from `hchold.2.2.1` (`noRealInterval (changeEnds c) .right`)
      -- Wait: actually `hchold` has `noRealInterval (changeEnds c) .right`, which under `changeEnds` gives `noRealInterval c .left`!
      unfold noRealInterval
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
      rw [mem_interior] at hy
      obtain ⟨U, hUsub, hUo, hyU⟩ := hy
      have hy0 : y ≠ 0 := by rintro rfl; have := (hUsub hyU).2; simp [Side.ray] at this
      have hpre : (fun t : ℝ => -t⁻¹) ⁻¹' U ∈ 𝓝 (-y⁻¹) :=
        ((continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hy0))).neg) (hUo.mem_nhds (by simp [hyU]))
      obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1 hpre
      have hVray : V ∩ Side.right.ray ⊆ (changeEnds c).realTrace ∩ Side.right.ray := by
        rintro t ⟨htV, htray⟩
        have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
        refine ⟨?_, htray⟩
        change realPt t ∈ (changeEnds c).trace
        rw [N6_6Pocket.trace_changeEnds]
        exact ⟨realPt (-t⁻¹), (hUsub (hVsub htV)).1, by rw [exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))]; simp⟩
      have hmem_ray : -y⁻¹ ∈ Side.right.ray := by
        have : (0 : ℝ) < (-1 : ℝ) * y := (hUsub hyU).2
        show 0 < (1 : ℝ) * (-y⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; linarith
      have hint := interior_maximal hVray (hVo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
        ⟨hVmem, hmem_ray⟩
      rw [show interior ((changeEnds c).realTrace ∩ Side.right.ray) = ∅ from hchold.2.2.1] at hint
      exact hint
    · rw [Set.disjoint_left]
      rintro y ⟨⟨b', hm⟩, hy0⟩ hmem
      have hm' : (y, b') ∈ (0, w2.total .right) ::
        (((w2.atSide .right).filter fun m => m.1 ≠ 0).reverse.map fun m => (-m.1⁻¹, -m.2)) := hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, _⟩ | hm'
      · exact hy0 rfl
      · rw [List.mem_map] at hm'
        obtain ⟨m, hm1, hm2⟩ := hm'
        rw [List.mem_reverse, List.mem_filter] at hm1
        have hm_ne : m.1 ≠ 0 := of_decide_eq_true hm1.2
        have hm_w2 : m ∈ w2.right := by
          simpa [w2, Word.atSide, Side.select] using hm1.1
        have hy_eq : -(m.1)⁻¹ = y := congrArg Prod.fst hm2
        simp only [w2, r, List.mem_cons, List.not_mem_nil, or_false] at hm_w2
        rcases hm_w2 with h0 | h1'
        · exact (hm_ne (congrArg Prod.fst h0)).elim
        · have hy1 : y = -1 := by rw [← hy_eq, h1']; norm_num
          exact hc_miss (hy1 ▸ hmem)
  have hHL_v1 : HolderLaw k v1 .left (a - 2) c (holderDraw k v1 .left (a - 2) c) :=
    N6_4.holderLaw_holderDraw hk hv1_ord (fun t ht => hv1_leg.2 .left t ht) hρ hchold_v1
  -- Read `p.branch` under `hHL_w2` = `chordal k (firstWord a r0 1 b)` and `q.branch` under `hHL_v1` = `chordal k (firstWord a r0 1 b).check`!
  obtain ⟨vp, hvp_read, hvp_law⟩ := hHL_w2.2.2.1 p hp.1 hp_side
  obtain ⟨vq, hvq_read, hvq_law⟩ := hHL_v1.2.2.1 q hq.1 hq_side
  have hvp_eq : chordal k vp = chordal k (firstWord a r0 1 b) := by
    refine N14_1.chordal_eq_of_cum hk.1 hvp_read.1 (firstWord_ordered a r0 b one_pos)
      (N5_3.readsWord_cum_eq hvp_read ?_)
    refine ⟨firstWord_ordered a r0 b one_pos, fun t ht => ?_, fun u hu => ?_⟩
    · rw [hp_side]; exact firstWord_cum_left a r0 1 b ht
    · rw [hp_side] at hu ⊢
      have hu_pos : 0 < u := by have : (0 : ℝ) < (1 : ℝ) * u := hu; linarith
      rw [abs_of_pos hu_pos, firstWord_cum_right a r0 b one_pos hu_pos.le]
      unfold Pocket.read
      rw [hp_side]
      have hat1 : p.atReal 1 = 1 := by
        unfold Pocket.atReal; rw [show (1 : ℝ) = p.side.sign by rw [hp_side]; rfl, hp.2.2.1, hp_side]
        change (1 : ℂ).re = 1; exact Complex.one_re
      have hat_pos : 0 < p.atReal u := by
        have hbase : p.chart (realPt u) ∈ p.base :=
          ⟨realPt u, ⟨u, by rw [hp_side]; exact hu, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := hp.1.2.2.2.2.2.1 hbase
        rw [hp_side] at hy
        have : p.atReal u = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
        rw [this]; have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
      have hmono := N5_3.pocket_atReal_strictMono hp.1
      have hiff : 1 ≤ u ↔ 1 ≤ |p.atReal u| := by
        rw [abs_of_pos hat_pos]
        have h1m : (1 : ℝ) ∈ p.side.ray := by show 0 < p.side.sign * 1; rw [hp_side, Side.sign]; norm_num
        have hum : u ∈ p.side.ray := by show 0 < p.side.sign * u; rw [hp_side]; exact hu
        have h1 := (hmono.le_iff_le h1m hum).symm
        rwa [hat1] at h1
      rw [N14_1.cum_list']
      simp [w2, r, Word.atSide, Side.select, abs_nonneg, hiff]
      split_ifs <;> ring
  have hvq_eq : chordal k vq = chordal k (firstWord a r0 1 b).check := by
    refine N14_1.chordal_eq_of_cum hk.1 hvq_read.1 (N7_1K.ordered_check (firstWord_ordered a r0 b one_pos))
      (N5_3.readsWord_cum_eq hvq_read ?_)
    refine ⟨N7_1K.ordered_check (firstWord_ordered a r0 b one_pos), fun t ht => ?_, fun u hu => ?_⟩
    · rw [hq_side, show Side.left.opp = Side.right from rfl, N14_1.cum_list']
      simp [firstWord, Word.check, Word.checkSide, Word.atSide, Side.select, N7_1H.total_eq, ht]
    · rw [hq_side] at hu ⊢
      have hu_neg : u < 0 := by have : (0 : ℝ) < (-1 : ℝ) * u := hu; linarith
      have hatm1 : q.atReal (-1) = -1 := by
        unfold Pocket.atReal; rw [show (-1 : ℝ) = q.side.sign by rw [hq_side]; rfl, hq.2.2.1, hq_side]
        change (-1 : ℂ).re = -1; simp
      have hat_neg : q.atReal u < 0 := by
        have hbase : q.chart (realPt u) ∈ q.base :=
          ⟨realPt u, ⟨u, by rw [hq_side]; exact hu, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := hq.1.2.2.2.2.2.1 hbase
        rw [hq_side] at hy
        have : q.atReal u = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
        rw [this]; have : (0 : ℝ) < (-1 : ℝ) * y := hy; linarith
      have hmono := N5_3.pocket_atReal_strictMono hq.1
      have hiff : 1 ≤ |u| ↔ 1 ≤ |q.atReal u| := by
        rw [abs_of_neg hu_neg, abs_of_neg hat_neg]
        have hum : u ∈ q.side.ray := by show 0 < q.side.sign * u; rw [hq_side]; exact hu
        have hm1m : (-1 : ℝ) ∈ q.side.ray := by show 0 < q.side.sign * (-1); rw [hq_side, Side.sign]; norm_num
        have h1 : u ≤ -1 ↔ q.atReal u ≤ q.atReal (-1) := (hmono.le_iff_le hum hm1m).symm
        rw [hatm1] at h1
        constructor <;> intro h
        · have := h1.1 (by linarith); linarith
        · have := h1.2 (by linarith); linarith
      rw [N14_1.cum_list', Pocket.read, hq_side, N14_1.cum_list']
      simp [firstWord, v1, w2, r, Word.check, Word.checkSide, Word.atSide, Side.select, N7_1H.total_eq,
        abs_nonneg, hiff]
  -- Now relate `sideTiltMeas k r y` to `sideTiltMeas k r (q.branch y)` for `holderDraw k v1 .left (a - 2) c`-a.e. `y`
  -- via `n6_6` (`N6_6.componentProduct_eq_of_witnesses` + `N6_6Compose.witnesses`)!
  have hC_tilt_pos : 0 < sideTilt k r c := by
    refine sideTilt_pos_of fun m hm hm0 => ?_
    simp only [r, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (hm0 rfl).elim
    · simpa using sideD_pos_of_ispec hq
  -- Note `q.branch` is a.e. equal to a measurable map `qbrM := hvq_law.1.mk q.branch` under `holderDraw k v1 .left (a - 2) c`,
  -- AND `(holderDraw k v1 .left (a - 2) c).map qbrM = chordal k (firstWord a r0 1 b).check`!
  let qbrM := hvq_law.1.mk q.branch
  have hqbrM_m : Measurable qbrM := hvq_law.1.measurable_mk
  have hqbrM_ae : q.branch =ᵐ[holderDraw k v1 .left (a - 2) c] qbrM := hvq_law.1.ae_eq_mk
  have hqbrM_law : (holderDraw k v1 .left (a - 2) c).map qbrM = chordal k (firstWord a r0 1 b).check := by
    rw [← Measure.map_congr hqbrM_ae, hvq_law.2, hvq_eq]
  have h66_ae : ∀ᵐ y ∂holderDraw k v1 .left (a - 2) c,
      sideTiltMeas k r y = sideTilt k r c * sideTiltMeas k r (qbrM y) := by
    -- Every `y` under `holderDraw k v1 .left (a - 2) c` is `Pasted c y .left`, hence `changeEnds y` is
    -- `Pasted (changeEnds c) (changeEnds y) .right`, AND `q.branch y` misses `-1` a.s. (since its law is legal)!
    have hmiss_qbr : ∀ᵐ y ∂holderDraw k v1 .left (a - 2) c, realPt (-1) ∉ (q.branch y).trace := by
      have h1 := N5_3.ae_ordinary_word_polar hk' (N7_1K.legal_check (firstWord_legal ha0 hr0 hr1 one_pos))
        (side := .left) (x := -1) (by show 0 < (-1 : ℝ) * (-1); norm_num)
      rw [← hvq_eq, ← hvq_law.2] at h1
      exact ae_of_ae_map hvq_law.1 h1
    filter_upwards [hHL_v1.2.1, hqbrM_ae, hmiss_qbr] with y hyP hqeq hmiss_br
    -- `y` misses `realPt (-1)` because `q.branch y` misses `realPt (-1)` and `q.chart (realPt (-1)) = realPt (-1)`!
    have hy_miss : realPt (-1) ∉ y.trace := by
      intro hm
      have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
      -- Since `y` is pasted on `.left` of `c` and `realPt (-1) ∈ q.base`, `y.trace ∩ q.base ⊆ (y.between q.entry q.exit).trace`!
      have hloc := N6_6Region.pasted_local hq.1 hc_simp hyP ⟨hm, Or.inr hq.2.1⟩
      rw [← hbp.2.2.2.2] at hloc
      obtain ⟨u, hu, huq⟩ := hloc
      have hu1 : u = realPt (-1) :=
        hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half (-1))
          (huq.trans (by
            have hsign : q.side.sign = -1 := by rw [hq_side]; rfl
            have hq2 := hq.2.2.1; rw [hsign] at hq2
            exact hq2.symm))
      exact hmiss_br (hu1 ▸ hu)
    -- Apply `N6_6.sideD_chain` directly to `q`, `b_br`, `q_y` (using `N6_6Compose.composite_chart`!)
    have hloc : y.trace ∩ (onSphere q.dom ∪ q.base) ⊆ (y.between q.entry q.exit).trace :=
      N6_6Region.pasted_local hq.1 hc_simp hyP
    have hfq : q.follows y := hyP.2.2.2.1 q hq.1 hq_side
    obtain ⟨qy, hqy⟩ := N6_6Pocket.exists_ispec hyP.2.1 hyP.1.1 hyP.1.2.1 hyP.1.2.2 hy_miss
    obtain ⟨b_br, hb_br⟩ := N6_6Branch.branch_incident hq hyP.2.1 hfq hy_miss
    have hcomp_ch := N6_6Compose.composite_chart hq hyP.2.1 hfq hloc hb_br hqy
    obtain ⟨hDC_pos, hchain⟩ := N6_6.sideD_chain hq hb_br hqy hcomp_ch
    have hST_y : sideTiltMeas k r y = sideTilt k r y :=
      sideTiltMeas_eq_of_simple hyP.2.1 hyP.1 fun m hm hm0 => by
        simp only [r, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hm0 rfl).elim
        · simpa using hy_miss
    have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 hfq
    have hST_br : sideTiltMeas k r (qbrM y) = sideTilt k r (q.branch y) := by
      rw [← hqeq]
      exact sideTiltMeas_eq_of_simple hbp.1 ⟨hbp.2.1, hbp.2.2.1, hbp.2.2.2.1⟩ fun m hm hm0 => by
        simp only [r, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hm0 rfl).elim
        · simpa using hmiss_br
    rw [hST_y, hST_br]
    unfold sideTilt
    simp only [r, List.length_cons, List.length_nil, Fin.prod_univ_two, List.get_eq_getElem,
      Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte,
      one_ne_zero, one_mul, inv_one]
    have h1 := congrArg (fun d => d ^ reversalExponent k (-b)) hchain
    rw [Real.mul_rpow (N6_6.sideD_nonneg _ _) (N6_6.withinHolderD_nonneg _ _ _),
      N6_6.withinHolderD_eq hq, N6_6.realInv_at hq, hq_side] at h1
    simpa [Side.sign] using h1
  -- Now apply `isTilt_map_factor` to `hceq` pushed forward by `qbrM`!
  have hTilt_c : IsTilt (reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)))
      (holderDraw k v1 .left (a - 2) c) (fun y => sideTiltMeas k r (qbrM y)) := by
    have h1 : IsTilt (reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)))
        (holderDraw k v1 .left (a - 2) c) (sideTiltMeas k r) :=
      ⟨hcI, ae_of_all _ (sideTiltMeas_nonneg k r), hcpos, hceq⟩
    have h2 := isTilt_const_mul (inv_pos.2 hC_tilt_pos) h1
    refine isTilt_congr_ae h2 ?_
    filter_upwards [h66_ae] with y hy
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hC_tilt_pos.ne', one_mul]
  obtain ⟨hTilt_push, -⟩ := isTilt_map_factor hqbrM_m (measurable_sideTiltMeas k r)
    (sideTiltMeas_nonneg k r) hTilt_c
  rw [hqbrM_law] at hTilt_push
  -- Identify the pushed-forward LHS `(reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c))).map qbrM`
  -- with `reverseLaw (chordal k (firstWord a r0 1 b))`!
  have hlhs_push : (reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c))).map qbrM =
      reverseLaw (chordal k (firstWord a r0 1 b)) := by
    have hbr_ae : ∀ᵐ y ∂holderDraw k w2 .right (a - 2) (changeEnds c),
        qbrM (changeEnds y) = changeEnds (p.branch y) := by
      have h1 : ∀ᵐ y ∂reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)),
          q.branch y = qbrM y := by
        have hac : reverseLaw (holderDraw k w2 .right (a - 2) (changeEnds c)) ≪
            holderDraw k v1 .left (a - 2) c := by
          rw [hceq]; unfold normalize weight; exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
        exact hac.ae_le hqbrM_ae
      have h2 := ae_of_ae_map N17_2Rev.measurable_changeEnds.aemeasurable h1
      filter_upwards [h2, hHL_w2.2.1] with y hy1 hyP
      rw [← hy1]
      have hq' : N9_8.ispec (changeEnds (changeEnds c)) (-(1 : ℝ)⁻¹) q := by
        simpa [changeEnds_changeEnds] using hq
      have hbr := branch_changeEnds_of_chart hchold.1 hyP.2.1 hp.1 hq'.1 hdom hq_chart
        (hyP.2.2.2.1 p hp.1 hp_side)
      exact hbr
    unfold reverseLaw
    rw [Measure.map_map hqbrM_m N17_2Rev.measurable_changeEnds]
    change Measure.map (fun x => qbrM (changeEnds x)) (holderDraw k w2 .right (a - 2) (changeEnds c)) = _
    rw [Measure.map_congr hbr_ae]
    change Measure.map (changeEnds ∘ p.branch) (holderDraw k w2 .right (a - 2) (changeEnds c)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable N17_2Rev.measurable_changeEnds.aemeasurable hvp_law.1,
      hvp_law.2, hvp_eq]
  rw [hlhs_push] at hTilt_push
  -- Convert `sideTiltMeas k r` back to `powers k (firstWord a r0 1 b) = sideTilt k r * 1`!
  unfold ReversalByPowers
  refine isTilt_congr_ae hTilt_push ?_
  filter_upwards [ae_sideTiltMeas_eq_check hk' (firstWord_legal ha0 hr0 hr1 one_pos) .right] with d hd
  unfold powers
  have hl1 : sideTilt k (firstWord a r0 1 b).left d = 1 := by
    unfold sideTilt; simp [firstWord]
  rw [hl1, mul_one]
  exact hd

/-- **Direct first case at arbitrary `x > 0`** with normalizer independent of `x`. -/
theorem firstCase_direct {k a r0 x b : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    (hr0 : -2 < r0) (hr1 : -2 < r0 + b) (hx : 0 < x)
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    ReversalByPowers k (firstWord a r0 x b) ∧
      0 < firstCaseNorm k a r0 b ∧
      (∫ c, sideTilt k [(0, r0), (x, b)] c ∂chordal k (firstWord a r0 x b).check) =
        firstCaseNorm k a r0 b := by
  have h1 := firstCase_direct_one hk ha0 ha2 hr0 hr1 h32 hrect hOne
  have hwd_eq : N61_1.wdil x (firstWord a r0 1 b) = firstWord a r0 x b := by
    simp [N61_1.wdil, firstWord]
  obtain ⟨hrev, hint⟩ := reversalByPowers_wdil ⟨hk.1, hk.2.le⟩ hx
    (firstWord_legal ha0 hr0 hr1 one_pos) h1
  rw [hwd_eq] at hrev hint
  have hpow1 : powers k (firstWord a r0 1 b) = sideTilt k [(0, r0), (1, b)] := by
    funext c; unfold powers
    have hl1 : sideTilt k (firstWord a r0 1 b).left c = 1 := by unfold sideTilt; simp [firstWord]
    rw [hl1, mul_one]; rfl
  have hpowx : powers k (firstWord a r0 x b) = sideTilt k [(0, r0), (x, b)] := by
    funext c; unfold powers
    have hl1 : sideTilt k (firstWord a r0 x b).left c = 1 := by unfold sideTilt; simp [firstWord]
    rw [hl1, mul_one]; rfl
  rw [hpow1, hpowx] at hint
  refine ⟨hrev, ?_, hint⟩
  have hpos := h1.2.2.1
  rwa [hpow1] at hpos

/-- The holder-independent normalizer for the first case on side `s`. -/
def firstCaseHolderNorm (k a : ℝ) (w : Word) (s : Side) : ℝ :=
  match sepMark w s with
  | none => 1
  | some _ =>
      let b := w.total s - w.cum s 0
      if b = 0 then 1 else firstCaseNorm k a (w.cum s 0) b

/-- **First case beside every simple `.right` holder** (`IG.tex` 2545–2553). -/
theorem firstCase_holder_right {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {w : Word} (hw : w.legal) (hat : w.atMostOne)
    {C : Curve} (hC : Holder C .right w)
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    0 < firstCaseHolderNorm k a w .right ∧
    IsTilt (reverseLaw (holderDraw k w .right (a - 2) C))
      (holderDraw k w.check .left (a - 2) (changeEnds C)) (sideTilt k w.right) ∧
    (∫ y, sideTilt k w.right y ∂holderDraw k w.check .left (a - 2) (changeEnds C)) =
      firstCaseHolderNorm k a w .right * sideTilt k w.right (changeEnds C) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hρ : -2 < a - 2 := by linarith
  have hchk_leg : w.check.legal := N7_1K.legal_check hw
  have hCs' : (changeEnds C).Simple := N6_6Pocket.simple_changeEnds hC.1
  have hCh' : halfChord (changeEnds C) := halfChord_changeEnds hC.2.1
  -- Reduce `w` to `canonWord w` (preserving `holderDraw`, `holderDraw k ·.check`, and `sideTilt` a.e.!).
  set w0 := canonWord w with hw0_def
  have hw0_leg : w0.legal := legal_canonWord hw hat
  have hw0_chk : w0.check.legal := N7_1K.legal_check hw0_leg
  have hhd_w : holderDraw k w .right (a - 2) C = holderDraw k w0 .right (a - 2) C :=
    (N5_3.holderDraw_congr (fun s _ hr => cum_canonWord hat s hr) k .right (a - 2) C).symm
  have hhd_chk : holderDraw k w.check .left (a - 2) (changeEnds C) =
      holderDraw k w0.check .left (a - 2) (changeEnds C) :=
    (N5_3.holderDraw_congr (fun s _ hr => cum_check_canonWord hat s hr) k .left (a - 2) (changeEnds C)).symm
  have hC_w0 : Holder C .right w0 := by
    refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.mono_left ?_⟩
    rintro x ⟨⟨b', hm⟩, hx0⟩
    change (x, b') ∈ canonSide w .right at hm
    unfold canonSide at hm
    cases hsep : sepMark w .right with
    | none =>
      rw [hsep] at hm; simp at hm; exact (hx0 hm.1).elim
    | some x0 =>
      rw [hsep] at hm
      dsimp only at hm
      split_ifs at hm
      · simp at hm; exact (hx0 hm.1).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hx0 rfl).elim
        · exact sepMark_mem hsep
  -- `C*` misses `-(m.1)⁻¹` for every nonzero `m ∈ w.right`.
  have hCstar_miss : ∀ m ∈ w.atSide .right, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ (changeEnds C).trace := by
    intro m hm hm0 hmem
    rw [N6_6Pocket.trace_changeEnds] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have h1 : z = realPt m.1 := by
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
      simpa using this
    exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (by change realPt m.1 ∈ C.trace; exact h1 ▸ hz)
  have hCstar_pos : ∀ m ∈ w.atSide .right, m.1 ≠ 0 → 0 < sideD (changeEnds C) (-(m.1)⁻¹) :=
    fun m hm hm0 => sideD_pos_of_simple hCs' hCh' (hCstar_miss m hm hm0)
  have hCstar_tilt_eq : sideTilt k w.right (changeEnds C) = sideTilt k w0.right (changeEnds C) :=
    sideTilt_canonSide hat .right hCstar_pos
  have hCstar_no : noRealInterval (changeEnds C) .left := by
    unfold noRealInterval
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    rw [mem_interior] at hy
    obtain ⟨U, hUsub, hUo, hyU⟩ := hy
    have hy0 : y ≠ 0 := by rintro rfl; have := (hUsub hyU).2; simp [Side.ray] at this
    have hpre : (fun t : ℝ => -t⁻¹) ⁻¹' U ∈ 𝓝 (-y⁻¹) :=
      ((continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hy0))).neg) (hUo.mem_nhds (by simp [hyU]))
    obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1 hpre
    have hVray : V ∩ Side.right.ray ⊆ C.realTrace ∩ Side.right.ray := by
      rintro t ⟨htV, htray⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
      refine ⟨?_, htray⟩
      change realPt t ∈ C.trace
      have h1 : realPt (-t⁻¹) ∈ (changeEnds C).trace := (hUsub (hVsub htV)).1
      rw [N6_6Pocket.trace_changeEnds] at h1
      obtain ⟨z, hz, hze⟩ := h1
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))] at this
      have h' : z = realPt t := by simpa using this
      exact h' ▸ hz
    have hmem_ray : -y⁻¹ ∈ Side.right.ray := by
      have : (0 : ℝ) < (-1 : ℝ) * y := (hUsub hyU).2
      show 0 < (1 : ℝ) * (-y⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; linarith
    have hint := interior_maximal hVray (hVo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
      ⟨hVmem, hmem_ray⟩
    rw [show interior (C.realTrace ∩ Side.right.ray) = ∅ from hC.2.2.1] at hint
    exact hint
  have hCstar_hold : Holder (changeEnds C) .left w0.check := by
    refine ⟨hCs', hCh', hCstar_no, Set.disjoint_left.2 ?_⟩
    rintro y ⟨⟨b', hm⟩, hy0⟩ hmem
    change (y, b') ∈ w0.checkSide .right at hm
    unfold Word.checkSide at hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, _⟩ | hm
    · exact hy0 rfl
    · rw [List.mem_map] at hm
      obtain ⟨m, hm1, hm2⟩ := hm
      rw [List.mem_reverse, List.mem_filter] at hm1
      have hm_ne : m.1 ≠ 0 := of_decide_eq_true hm1.2
      have hy_eq : -(m.1)⁻¹ = y := congrArg Prod.fst hm2
      -- `m ∈ w0.right` with `m.1 ≠ 0` implies `m.1 ∈ w.sites .right \ {0}`
      have hm_w : m.1 ∈ w.sites .right \ {0} := by
        have hm1' : m ∈ canonSide w .right := by simpa [w0, canonWord, Word.atSide, Side.select] using hm1.1
        unfold canonSide at hm1'
        cases hsep : sepMark w .right with
        | none => rw [hsep] at hm1'; simp at hm1'; exact (hm_ne (congrArg Prod.fst hm1')).elim
        | some x0 =>
          rw [hsep] at hm1'; dsimp only at hm1'
          split_ifs at hm1'
          · simp at hm1'; exact (hm_ne (congrArg Prod.fst hm1')).elim
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1'
            rcases hm1' with h0 | hx
            · exact (hm_ne (congrArg Prod.fst h0)).elim
            · rw [congrArg Prod.fst hx]; exact sepMark_mem hsep
      obtain ⟨⟨bw, hmw⟩, -⟩ := hm_w
      exact hCstar_miss (m.1, bw) hmw hm_ne (hy_eq ▸ hmem)
  -- Split on whether `canonSide w .right` has a nonzero mark!
  unfold firstCaseHolderNorm
  cases hsep : sepMark w .right with
  | none =>
    have hno : w.sites .right \ {0} = ∅ := sepMark_eq_none_iff.1 hsep
    have hST1 : sideTilt k w.right = fun _ => 1 := by
      funext d
      have h1 : ∀ m ∈ w.right, m.1 = 0 := fun m hm => by
        by_contra hm0
        have : m.1 ∈ w.sites .right \ {0} := ⟨⟨m.2, hm⟩, hm0⟩
        rw [hno] at this; exact this
      unfold sideTilt
      refine Finset.prod_eq_one fun i _ => ?_
      have hi0 : (w.right.get i).1 = 0 := h1 _ (List.get_mem w.right i)
      simp only [List.get_eq_getElem] at hi0
      simp [hi0]
    have hrev := reverseLaw_holderDraw_unmarked hk hw hno hρ hC (fun u v hu hv => h32 k u v hk hu hv)
    have hHL_chk := N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun t ht => hchk_leg.2 .left t ht) hρ
      ⟨hCs', hCh', hCstar_no, by
        rw [Set.disjoint_left]; rintro y ⟨⟨b', hm⟩, hy0⟩ _
        have hm' : (y, b') ∈ w.checkSide .right := by simpa [Word.check, Word.atSide, Side.select] using hm
        unfold Word.checkSide at hm'
        simp only [List.mem_cons, Prod.mk.injEq] at hm'
        rcases hm' with ⟨rfl, _⟩ | hm'
        · exact hy0 rfl
        · rw [List.mem_map] at hm'
          obtain ⟨m, hm1, _⟩ := hm'
          rw [List.mem_reverse, List.mem_filter] at hm1
          have : m.1 ∈ w.sites .right \ {0} := ⟨⟨m.2, hm1.1⟩, of_decide_eq_true hm1.2⟩
          rw [hno] at this; exact this⟩
    haveI := hHL_chk.1
    rw [hST1]
    exact ⟨one_pos, isTilt_one_of_eq hrev, by simp⟩
  | some x =>
    dsimp only
    set b := w.total .right - w.cum .right 0 with hbdef
    by_cases hb0 : b = 0
    · rw [if_pos hb0]
      have hw0_r : w0.right = [(0, w.cum .right 0)] := by
        show canonSide w .right = _; unfold canonSide; rw [hsep]
        dsimp only; rw [show w.total .right - w.cum .right 0 = b from rfl, if_pos hb0]
      have hno0 : w0.sites .right \ {0} = ∅ := by
        ext y; simp [Word.sites, Word.atSide, Side.select, hw0_r]
      have hrev0 := reverseLaw_holderDraw_unmarked hk hw0_leg hno0 hρ hC_w0
        (fun u v hu hv => h32 k u v hk hu hv)
      have hHL_chk := N6_4.holderLaw_holderDraw hk hw0_chk.1 (fun t ht => hw0_chk.2 .left t ht) hρ
        hCstar_hold
      haveI := hHL_chk.1
      -- Show `sideTilt k w.right y = 1` for `holderDraw k w0.check .left (a - 2) (changeEnds C)`-a.e. `y`!
      have hx_pos : 0 < x := by
        have := sepMark_sign_pos hw.1 hsep; change 0 < (1 : ℝ) * x at this; linarith
      have hx0 : x ≠ 0 := hx_pos.ne'
      have hae_miss_x : ∀ᵐ y ∂holderDraw k w0.check .left (a - 2) (changeEnds C),
          realPt (-x⁻¹) ∉ y.trace := by
        obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hCs' hCh'.1 hCh'.2.1 hCh'.2.2
          (by
            obtain ⟨⟨bw, hmw⟩, -⟩ := sepMark_mem hsep
            simpa using hCstar_miss (x, bw) hmw hx0)
        have hq_side : q.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hq)
          (by show 0 < (-1 : ℝ) * (-x⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; exact hx_pos)
        obtain ⟨vq, hvq_read, hvq_law⟩ := hHL_chk.2.2.1 q hq.1 hq_side
        have hvq_leg : vq.legal := by
          refine ⟨hvq_read.1, fun s t ht => ?_⟩
          have h1 := N5_3.readsWord_cum_eq hvq_read (N5_3.pocketWord_reads hq.1 w0.check (a - 2)) s t ht
          rw [h1]
          exact (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hw0_chk hρ).1.2 s t ht
        have hmiss_br := N5_3.ae_ordinary_word_polar hk' hvq_leg (side := .left) (x := -1)
          (by show 0 < (-1 : ℝ) * (-1); norm_num)
        rw [← hvq_law.2] at hmiss_br
        filter_upwards [hHL_chk.2.1, ae_of_ae_map hvq_law.1 hmiss_br] with y hyP hmb hmem
        have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
        have hloc := N6_6Region.pasted_local hq.1 hCs' hyP ⟨hmem, Or.inr hq.2.1⟩
        rw [← hbp.2.2.2.2] at hloc
        obtain ⟨u, hu, huq⟩ := hloc
        have hu1 : u = realPt (-1) :=
          hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half (-1))
            (huq.trans (by rw [show (-1 : ℝ) = q.side.sign by rw [hq_side]; rfl]; exact hq.2.2.1.symm))
        exact hmb (hu1 ▸ hu)
      have hae_ST1 : sideTilt k w.right =ᵐ[holderDraw k w0.check .left (a - 2) (changeEnds C)]
          fun _ => 1 := by
        filter_upwards [hHL_chk.2.1, hae_miss_x] with y hyP hmy
        have hpos_y : ∀ m ∈ w.atSide .right, m.1 ≠ 0 → 0 < sideD y (-(m.1)⁻¹) := fun m hm hm0 => by
          have hmx : m.1 = x := eq_of_sepMark hat hsep ⟨⟨m.2, hm⟩, hm0⟩
          exact sideD_pos_of_simple hyP.2.1 hyP.1 (hmx ▸ hmy)
        have hst_c := sideTilt_canonSide (k := k) hat .right hpos_y
        rw [show w.right = w.atSide .right from rfl, hst_c]
        change sideTilt k w0.right y = 1
        unfold sideTilt; simp [hw0_r]
      have hC1 : sideTilt k w.right (changeEnds C) = 1 := by
        rw [hCstar_tilt_eq]; unfold sideTilt; simp [hw0_r]
      rw [hhd_w, hhd_chk, hC1, mul_one]
      exact ⟨one_pos, isTilt_congr_ae (isTilt_one_of_eq hrev0) hae_ST1.symm, by
        rw [integral_congr_ae hae_ST1]; simp⟩
    · -- Main marked case: `b ≠ 0`, `w0.right = [(0, r0), (x, b)]` with `0 < x`!
      rw [if_neg hb0]
      set r0 := w.cum .right 0 with hr0_def
      have hr0_gt : -2 < r0 := hw.2 .right 0 le_rfl
      have hx_pos : 0 < x := by
        have := sepMark_sign_pos hw.1 hsep; change 0 < (1 : ℝ) * x at this; linarith
      have hx0 : x ≠ 0 := hx_pos.ne'
      have hr1_gt : -2 < r0 + b := by
        have h1 : r0 + b = w.total .right := by dsimp [r0, b]; ring
        have hc := cum_atMostOne_cases hat hsep (abs_nonneg x)
        rw [if_pos le_rfl] at hc
        rw [h1, ← hc]
        exact hw.2 .right |x| (abs_nonneg x)
      have hw0_r : w0.right = [(0, r0), (x, b)] := by
        show canonSide w .right = _; unfold canonSide; rw [hsep]; simp [hb0, r0, b]
      obtain ⟨hdir1, hnorm_pos, -⟩ := firstCase_direct hk ha0 ha2 hr0_gt hr1_gt one_pos h32 hrect hOne
      -- Get the unique marked pocket `p` of `C` at `x` and `q` of `C*` at `-x⁻¹`!
      obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hC.1 hC.2.1.1 hC.2.1.2.1 hC.2.1.2.2
        (fun hmem => Set.disjoint_left.1 hC.2.2.2 (sepMark_mem hsep) hmem)
      obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hCs' hCh'.1 hCh'.2.1 hCh'.2.2
        (by obtain ⟨⟨bw, hmw⟩, -⟩ := sepMark_mem hsep; simpa using hCstar_miss (x, bw) hmw hx0)
      have hp_side : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp)
        (by show 0 < (1 : ℝ) * x; linarith)
      have hq_side : q.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hq)
        (by show 0 < (-1 : ℝ) * (-x⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; exact hx_pos)
      have hdom_pq : exchange '' onSphere p.dom = onSphere q.dom :=
        N6_6Exchange.flip_dom hp hq (exchange_realPt hx0)
      have hchart_pq : EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) :=
        ispec_exchange_chart hp hq
      -- Set up the `infinitePi` representation of `holderDraw k w0 .right (a - 2) C` and
      -- `holderDraw k w0.check .left (a - 2) (changeEnds C)` via `N6_4.holder_eq_map`!
      haveI := N5_3.countable_disks (side := .right) (c := C) ⟨hC.1, hC.2.1⟩
      haveI := N5_3.countable_disks (side := .left) (c := changeEnds C) ⟨hCs', hCh'⟩
      have hHL_C := N6_4.holderLaw_holderDraw hk hw0_leg.1 (fun t ht => hw0_leg.2 .right t ht) hρ hC_w0
      have hHL_Cs := N6_4.holderLaw_holderDraw hk hw0_chk.1 (fun t ht => hw0_chk.2 .left t ht) hρ hCstar_hold
      obtain ⟨FC, hFCm, hFCa, hFC_eq⟩ := N6_4.holder_eq_map hk' hw0_leg hρ ⟨hC.1, hC.2.1⟩ hC.2.2.1 hHL_C
      obtain ⟨FCs, hFCsm, hFCsa, hFCs_eq⟩ := N6_4.holder_eq_map hk' hw0_chk hρ ⟨hCs', hCh'⟩ hCstar_no hHL_Cs
      set LC := N5_3.sideDiskLaw (side := .right) (c := C) k w0 (a - 2) with hLCdef
      set LCs := N5_3.sideDiskLaw (side := .left) (c := changeEnds C) k w0.check (a - 2) with hLCsdef
      haveI : ∀ i, IsProbabilityMeasure (LC i) := N5_3.sideDisk_prob hk' hw0_leg hρ
      haveI : ∀ j, IsProbabilityMeasure (LCs j) := N5_3.sideDisk_prob hk' hw0_chk hρ
      -- Bijection `e : SideDisks .right C ≃ SideDisks .left (changeEnds C)` induced by `exchange`!
      have hex_fwd : ∀ i : N5_3.SideDisks .right C,
          ∃ j : N5_3.SideDisks .left (changeEnds C),
            exchange '' onSphere (N5_3.sideRepresentative i).dom = onSphere (N5_3.sideRepresentative j).dom := by
        intro i
        obtain ⟨hpi, hsi, -⟩ := N5_3.side_rep_info i
        obtain ⟨qi, hqi, hqis, hdomi, -⟩ := exists_exchange_pocket hC.1 hC.2.1 hpi
        have hqis' : qi.side = .left := by rw [hqis, hsi]; rfl
        refine ⟨N5_3.sideDiskOf hqi hqis', ?_⟩
        rw [hdomi]
        exact congrArg onSphere (N5_3.side_rep_info (N5_3.sideDiskOf hqi hqis')).2.2.symm
      have hex_bwd : ∀ j : N5_3.SideDisks .left (changeEnds C),
          ∃ i : N5_3.SideDisks .right C,
            exchange '' onSphere (N5_3.sideRepresentative i).dom = onSphere (N5_3.sideRepresentative j).dom := by
        intro j
        obtain ⟨hqj, hsj, -⟩ := N5_3.side_rep_info j
        obtain ⟨pi, hpi, hpis, hdomi, -⟩ := exists_exchange_pocket hCs' hCh' hqj
        rw [changeEnds_changeEnds] at hpi
        have hpis' : pi.side = .right := by rw [hpis, hsj]; rfl
        refine ⟨N5_3.sideDiskOf hpi hpis', ?_⟩
        have hdom_rep : (N5_3.sideRepresentative (N5_3.sideDiskOf hpi hpis')).dom = pi.dom :=
          (N5_3.side_rep_info (N5_3.sideDiskOf hpi hpis')).2.2
        rw [hdom_rep]
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩
          have h1 : u ∈ exchange '' onSphere (N5_3.sideRepresentative j).dom := hdomi ▸ hu
          obtain ⟨v, hv, rfl⟩ := h1
          rwa [N3_2.exchange_exchange]
        · intro hz
          exact ⟨exchange z, hdomi.symm ▸ ⟨z, hz, rfl⟩, N3_2.exchange_exchange z⟩
      choose eFun heFun using hex_fwd
      choose eInv heInv using hex_bwd
      have he_inj : Function.Injective eFun := by
        intro i1 i2 h12
        have hd : onSphere (N5_3.sideRepresentative i1).dom = onSphere (N5_3.sideRepresentative i2).dom := by
          have := (heFun i1).trans ((congrArg (fun j => onSphere (N5_3.sideRepresentative j).dom) h12).trans
            (heFun i2).symm)
          ext z; rw [← N6_6Exchange.flip_mem, this, N6_6Exchange.flip_mem]
        apply Subtype.ext; apply TopologicalSpace.Opens.ext
        show points i1.1 = points i2.1
        rw [← (N5_3.side_rep_info i1).2.2, ← (N5_3.side_rep_info i2).2.2]
        exact set_eq_of_onSphere_eq hd
      have he_left : Function.LeftInverse eInv eFun := fun i => by
        have hd : onSphere (N5_3.sideRepresentative (eInv (eFun i))).dom =
            onSphere (N5_3.sideRepresentative i).dom := by
          have := (heInv (eFun i)).trans (heFun i).symm
          ext z; rw [← N6_6Exchange.flip_mem, this, N6_6Exchange.flip_mem]
        apply Subtype.ext; apply TopologicalSpace.Opens.ext
        show points (eInv (eFun i)).1 = points i.1
        rw [← (N5_3.side_rep_info _).2.2, ← (N5_3.side_rep_info i).2.2]
        exact set_eq_of_onSphere_eq hd
      have he_right : Function.RightInverse eInv eFun := fun j => by
        have hd : onSphere (N5_3.sideRepresentative (eFun (eInv j))).dom =
            onSphere (N5_3.sideRepresentative j).dom :=
          (heFun (eInv j)).symm.trans (heInv j)
        apply Subtype.ext; apply TopologicalSpace.Opens.ext
        show points (eFun (eInv j)).1 = points j.1
        rw [← (N5_3.side_rep_info _).2.2, ← (N5_3.side_rep_info j).2.2]
        exact set_eq_of_onSphere_eq hd
      let e : N5_3.SideDisks .right C ≃ N5_3.SideDisks .left (changeEnds C) :=
        ⟨eFun, eInv, he_left, he_right⟩
      let i0 : N5_3.SideDisks .right C := N5_3.sideDiskOf hp.1 hp_side
      let j0 : N5_3.SideDisks .left (changeEnds C) := N5_3.sideDiskOf hq.1 hq_side
      have he_i0 : e i0 = j0 := by
        have hd : onSphere (N5_3.sideRepresentative (e i0)).dom =
            onSphere (N5_3.sideRepresentative j0).dom := by
          change onSphere (N5_3.sideRepresentative (eFun i0)).dom = _
          rw [← heFun i0, (N5_3.side_rep_info i0).2.2, (N5_3.side_rep_info j0).2.2]
          exact hdom_pq
        apply Subtype.ext; apply TopologicalSpace.Opens.ext
        show points (e i0).1 = points j0.1
        rw [← (N5_3.side_rep_info _).2.2, ← (N5_3.side_rep_info j0).2.2]
        exact set_eq_of_onSphere_eq hd
      -- On every unmarked disk `j ≠ j0`, `reverseLaw (LC (e.symm j)) = LCs j`!
      have hunmarked : ∀ j : N5_3.SideDisks .left (changeEnds C), j ≠ j0 →
          reverseLaw (LC (e.symm j)) = LCs j := by
        intro j hjne
        set i := e.symm j
        obtain ⟨hpi, hsi, hdi⟩ := N5_3.side_rep_info i
        obtain ⟨hqj, hsj, hdj⟩ := N5_3.side_rep_info j
        have hdom_ij : exchange '' onSphere (N5_3.sideRepresentative i).dom =
            onSphere (N5_3.sideRepresentative j).dom := heInv j
        -- Since `j ≠ j0`, `realPt x ∉ (N5_3.sideRepresentative i).base`, so `w0.cum .right` is constant on `base`!
        have hx_not_base : realPt x ∉ (N5_3.sideRepresentative i).base := by
          intro hmem
          have hdom_i : (N5_3.sideRepresentative i).dom = p.dom :=
            TopologicalSpace.Opens.ext (set_eq_of_onSphere_eq (N6_6Region.region_at
              (N6_6Region.dom_region hpi) (N6_6Region.dom_region hp.1)
              (N6_6Region.dom_in hpi) (N6_6Region.dom_in hp.1)
              (N6_6Region.dom_closed hpi) (N6_6Region.dom_closed hp.1)
              (Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 hp.2.1)
              (N6_6Region.base_closure hpi hmem) (N6_6Region.base_closure hp.1 hp.2.1)))
          apply hjne
          rw [← he_i0]
          have hi_eq : i = i0 := by
            apply Subtype.ext; apply TopologicalSpace.Opens.ext
            show points i.1 = points i0.1
            have h1 : (N5_3.sideRepresentative i).dom = i.1 := (N5_3.side_rep_info i).2.2
            have h2 : (N5_3.sideRepresentative i0).dom = i0.1 := (N5_3.side_rep_info i0).2.2
            rw [← h1, ← h2, hdom_i]
            exact congrArg points (N5_3.side_rep_info i0).2.2.symm
          show j = e i0
          rw [← hi_eq]; exact (e.apply_symm_apply j).symm
        -- Connectedness of `base` (image of `(0, ∞)` under continuous `atReal`) implies `atReal` stays
        -- either strictly `< x` or strictly `> x`, so `pocketWord` is adjacent!
        have hbase_const : ∃ c_val : ℝ, -2 < c_val ∧
            ∀ u ∈ (N5_3.sideRepresentative i).side.ray,
              (N5_3.sideRepresentative i).read w0 u = c_val := by
          have hmono := N5_3.pocket_atReal_strictMono hpi
          have hne_x : ∀ u ∈ (N5_3.sideRepresentative i).side.ray,
              (N5_3.sideRepresentative i).atReal u ≠ x := by
            intro u hu heq
            apply hx_not_base
            have hbase_u : (N5_3.sideRepresentative i).chart (realPt u) ∈ (N5_3.sideRepresentative i).base :=
              ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩
            obtain ⟨y, _, hy⟩ := hpi.2.2.2.2.2.1 hbase_u
            have hyeq : y = (N5_3.sideRepresentative i).atReal u := by
              unfold Pocket.atReal; rw [← hy]; exact (Complex.ofReal_re y).symm
            rw [← hy] at hbase_u
            change realPt y ∈ _ at hbase_u
            have hy_eq_x : y = x := by
              rw [← heq]; unfold Pocket.atReal; rw [← hy]; exact (Complex.ofReal_re y).symm
            exact hy_eq_x ▸ hbase_u
          have hcont_at : ContinuousOn (N5_3.sideRepresentative i).atReal
              (N5_3.sideRepresentative i).side.ray := by
            intro u hu
            have hbase_u : (N5_3.sideRepresentative i).chart (realPt u) ∈ (N5_3.sideRepresentative i).base :=
              ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩
            obtain ⟨y, _, hy⟩ := hpi.2.2.2.2.2.1 hbase_u
            have hc1 : ContinuousWithinAt (N5_3.sideRepresentative i).chart (closure half) (realPt u) :=
              hpi.2.2.2.2.1.1.1.2 (realPt u) (N9_8.realPt_mem_closure_half u)
            have hc2 : ContinuousWithinAt (fun t : ℝ => realPt t) (N5_3.sideRepresentative i).side.ray u :=
              (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            have hc3 : ContinuousWithinAt ((N5_3.sideRepresentative i).chart ∘ fun t : ℝ => realPt t)
                (N5_3.sideRepresentative i).side.ray u :=
              hc1.comp hc2 (fun t _ => N9_8.realPt_mem_closure_half t)
            have hne_pole : (N5_3.sideRepresentative i).chart (realPt u) ≠ pole := by
              rw [← hy]; exact OnePoint.coe_ne_infty _
            have hc4 : ContinuousAt (fun z : Sph => (value z).re)
                (((N5_3.sideRepresentative i).chart ∘ fun t : ℝ => realPt t) u) :=
              Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne_pole)
            exact hc4.comp_continuousWithinAt hc3
          have hray_conn : IsPreconnected (N5_3.sideRepresentative i).side.ray := by
            rw [hsi]
            have : Side.right.ray = Ioi (0 : ℝ) := by ext t; simp [Side.ray, Side.sign]
            rw [this]; exact isPreconnected_Ioi
          have h1_mem : (1 : ℝ) ∈ (N5_3.sideRepresentative i).side.ray := by
            rw [hsi]; show 0 < (1 : ℝ) * 1; norm_num
          rcases lt_or_gt_of_ne (hne_x 1 h1_mem) with hlt | hgt
          · refine ⟨r0, hr0_gt, fun u hu => ?_⟩
            have hu_lt : (N5_3.sideRepresentative i).atReal u < x := by
              by_contra hge
              push_neg at hge
              have hgu : x < (N5_3.sideRepresentative i).atReal u := lt_of_le_of_ne hge (hne_x u hu).symm
              have hx_im : x ∈ (N5_3.sideRepresentative i).atReal '' (N5_3.sideRepresentative i).side.ray :=
                hray_conn.intermediate_value h1_mem hu hcont_at ⟨hlt.le, hgu.le⟩
              obtain ⟨v, hv, hvx⟩ := hx_im
              exact hne_x v hv hvx
            have hu_pos : 0 < (N5_3.sideRepresentative i).atReal u := by
              have hbase_u : (N5_3.sideRepresentative i).chart (realPt u) ∈ (N5_3.sideRepresentative i).base :=
                ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩
              obtain ⟨y, hy, hye⟩ := hpi.2.2.2.2.2.1 hbase_u
              rw [hsi] at hy
              have : (N5_3.sideRepresentative i).atReal u = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
              rw [this]; have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
            unfold Pocket.read
            rw [hsi, abs_of_pos hu_pos, N14_1.cum_list']
            simp [hw0_r, Word.atSide, Side.select, hu_pos.le, abs_of_pos hx_pos, not_le.2 hu_lt]
          · refine ⟨r0 + b, hr1_gt, fun u hu => ?_⟩
            have hu_gt : x < (N5_3.sideRepresentative i).atReal u := by
              by_contra hle
              push_neg at hle
              have hlu : (N5_3.sideRepresentative i).atReal u < x := lt_of_le_of_ne hle (hne_x u hu)
              have hx_im : x ∈ (N5_3.sideRepresentative i).atReal '' (N5_3.sideRepresentative i).side.ray :=
                hray_conn.intermediate_value hu h1_mem hcont_at ⟨hlu.le, hgt.le⟩
              obtain ⟨v, hv, hvx⟩ := hx_im
              exact hne_x v hv hvx
            have hu_pos : 0 < (N5_3.sideRepresentative i).atReal u := hx_pos.trans hu_gt
            unfold Pocket.read
            rw [hsi, abs_of_pos hu_pos, N14_1.cum_list']
            simp [hw0_r, Word.atSide, Side.select, hu_pos.le, abs_of_pos hx_pos, hu_gt.le]
        obtain ⟨c_val, hc_gt, hc_read⟩ := hbase_const
        -- Now push `adjLaw k (a - 2) c_val` through `exchange` and `sideRepresentative` charts!
        obtain ⟨qi, hqi, hqis, hdomi, hcharti⟩ := exists_exchange_pocket hC.1 hC.2.1 hpi
        have hdom_eq_j : qi.dom = (N5_3.sideRepresentative j).dom :=
          TopologicalSpace.Opens.ext (set_eq_of_onSphere_eq (hdomi.symm.trans hdom_ij))
        -- Both `sideDiskLaw`s depend only on the domain (`sideDiskLaw_transfer` / `N5_3.pocket_law_eq`),
        -- and `qi` has `EqOn qi.chart (exchange ∘ pi.chart ∘ exchange) (closure half)`!
        have hlaw_i : LC i = inChart (N5_3.sideRepresentative i).chart (adjLaw k (a - 2) c_val) := by
          unfold LC N5_3.sideDiskLaw
          congr 1
          refine N14_1.chordal_eq_of_cum hk.1 (N5_3.representative_word hw0_leg hρ i).1.1
            (N6_3.ordered_adjacent (a - 2) c_val)
            (N5_3.readsWord_cum_eq (N5_3.representative_word hw0_leg hρ i).2 ?_)
          refine ⟨N6_3.ordered_adjacent (a - 2) c_val, fun t ht => ?_, fun u hu => ?_⟩
          · rw [N3_2.cum_adjacent_side _ _ _ ht, hsi]; rfl
          · rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg u), hsi, hc_read u hu]; rfl
        have hlaw_j : LCs j = inChart qi.chart (adjLaw k c_val (a - 2)) := by
          have hqis' : qi.side = .left := by rw [hqis, hsi]; rfl
          have hj_eq : N5_3.sideDiskOf hqi hqis' = j := by
            apply Subtype.ext; apply TopologicalSpace.Opens.ext
            show points qi.dom = points j.1
            rw [hdom_eq_j, hdj]
          have hread_qi : qi.readsWord w0.check (Word.adjacent c_val (a - 2)) (a - 2) := by
            refine ⟨N6_3.ordered_adjacent c_val (a - 2), fun t ht => ?_, fun u hu => ?_⟩
            · rw [N3_2.cum_adjacent_side _ _ _ ht, hqis']; rfl
            · rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg u), hqis']
              unfold Pocket.read
              rw [hqis']
              have hu_neg : u < 0 := by rw [hqis'] at hu; have : (0 : ℝ) < (-1 : ℝ) * u := hu; linarith
              have hu0 : u ≠ 0 := hu_neg.ne
              -- `qi.atReal u = -(pi.atReal (-u⁻¹))⁻¹`!
              have hch_u := hcharti (N9_8.realPt_mem_closure_half u)
              have hbase_u : (N5_3.sideRepresentative i).chart (realPt (-u⁻¹)) ∈ (N5_3.sideRepresentative i).base :=
                ⟨realPt (-u⁻¹), ⟨-u⁻¹, by rw [hsi]; show 0 < (1 : ℝ) * (-u⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hu_neg, rfl⟩, rfl⟩
              obtain ⟨y, hy, hye⟩ := hpi.2.2.2.2.2.1 hbase_u
              rw [hsi] at hy
              have hy_pos : 0 < y := by have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
              have hqi_at : qi.atReal u = -y⁻¹ := by
                unfold Pocket.atReal
                rw [hch_u, Function.comp_apply, Function.comp_apply, exchange_realPt hu0, ← hye,
                  exchange_realPt hy_pos.ne']
                change (-(y⁻¹ : ℝ) : ℂ).re = -y⁻¹; exact Complex.ofReal_re _
              have hpi_at : (N5_3.sideRepresentative i).atReal (-u⁻¹) = y := by
                unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
              have hcu := hc_read (-u⁻¹) (by rw [hsi]; show 0 < (1 : ℝ) * (-u⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hu_neg)
              unfold Pocket.read at hcu
              rw [hsi] at hcu
              change Side.left.select c_val (a - 2) = w0.check.cum .left |qi.atReal u|
              have htot_w0 : w0.total .right = r0 + b := by
                rw [N7_1H.total_eq]; simp [Word.atSide, Side.select, hw0_r]
              have hchk_l : w0.check.atSide .left = [(0, r0 + b), (-x⁻¹, -b)] := by
                change w0.checkSide .right = _
                unfold Word.checkSide
                rw [htot_w0]
                simp [Word.atSide, Side.select, hw0_r, hx0]
              rw [hpi_at, abs_of_pos hy_pos, N14_1.cum_list'] at hcu
              rw [hqi_at, abs_neg, abs_inv, abs_of_pos hy_pos, N14_1.cum_list', hchk_l]
              simp only [Word.atSide, Side.select, hw0_r, reduceCtorEq, ↓reduceIte,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                abs_zero, abs_neg, abs_inv, abs_of_pos hy_pos, abs_of_pos hx_pos,
                hy_pos.le, inv_nonneg.2 hy_pos.le, if_true] at hcu ⊢
              have hiff : x⁻¹ ≤ y⁻¹ ↔ y ≤ x := inv_le_inv₀ hx_pos hy_pos
              simp only [hiff]
              by_cases hxy : x ≤ y
              · have hlt : ¬ y ≤ x := fun h => hx_not_base ((le_antisymm h hxy) ▸ hye ▸ hbase_u)
                simp only [if_pos hxy] at hcu
                simp only [if_neg hlt]; linarith
              · have hlt : y ≤ x := le_of_not_ge hxy
                simp only [if_neg hxy] at hcu
                simp only [if_pos hlt]; linarith
          -- Use `N5_3.sideDiskLaw_eq_of_pocket` (or directly `N5_3.sideDisk_read` pushed forward by `qi.chart`)!
          have hsr := N5_3.sideDisk_read hk' hw0_chk hρ ⟨hCs', hCh'⟩ hqi hqis'
          rw [hj_eq] at hsr
          have hwd_eq : chordal k (N5_3.pocketWord qi w0.check (a - 2)) = adjLaw k c_val (a - 2) :=
            N14_1.chordal_eq_of_cum hk.1
              (N5_3.pocketWord_legal_reads hqi (N5_3.pocket_atReal_strictMono hqi) hw0_chk hρ).1.1
              (N6_3.ordered_adjacent c_val (a - 2))
              (N5_3.readsWord_cum_eq (N5_3.pocketWord_reads hqi w0.check (a - 2)) hread_qi)
          rw [hwd_eq] at hsr
          -- Push `hsr` forward by `qi.chart` (since `pullArc qi y |>.map qi.chart = y` a.e. under `LCs j`!)
          have hpiece := N5_3.sideDisk_piece hk' hw0_chk hρ j
          have hae_back : ∀ᵐ y ∂LCs j, (N3_2.pullArc qi y).map qi.chart = y := by
            filter_upwards [hpiece] with y hy
            -- `y` is a simple arc in `closure (onSphere j.dom) = closure (onSphere qi.dom)` from `qi.entry` to `qi.exit`.
            have hy_tr : y.trace ⊆ closure (onSphere qi.dom) := by
              rw [hdom_eq_j, hdj]; exact hy.2.2.2
            have hch_m : (N3_2.pullArc qi y).map qi.chart = y := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              have hpc := hqi.2.2.2.2.1.1.1.2
              have hKi : IsCompact (qi.chart '' closure half) := hK.image_of_continuousOn hpc
              have hcl_eq : qi.chart '' closure half = closure (onSphere qi.dom) :=
                N6_6Branch.closed_image hqi
              have hi := N14_1.continuousOn_inverseOn hK hpc hqi.2.2.2.2.1.2
              rw [N3_2.pullArc, N17_2Chart.map_map hKi hK (hcl_eq ▸ hy_tr) hi (fun z hz => by
                obtain ⟨w, hw, rfl⟩ := hz
                rw [N6_6Branch.inverse_at hqi hw]; exact hw) hpc,
                N17_2Chart.map_congr (g := id) (hcl_eq ▸ hy_tr) (fun z hz => by
                  obtain ⟨w, hw, rfl⟩ := hz
                  simp only [Function.comp_apply, N6_6Branch.inverse_at hqi hw, id_eq])]
              exact N1_1.map_id y
            exact hch_m
          have hae_map := N14_1.aemeasurable_map_chordal hk.1 (N6_3.ordered_adjacent c_val (a - 2))
            hqi.2.2.2.2.1.1.1.2
          rw [inChart, ← hsr.2, AEMeasurable.map_map_of_aemeasurable (hsr.2 ▸ hae_map) hsr.1]
          change LCs j = Measure.map (fun x => (N3_2.pullArc qi x).map qi.chart) (LCs j)
          rw [Measure.map_congr hae_back]; exact Measure.map_id'.symm
        -- Finally compare `reverseLaw (inChart pi.chart (adjLaw k (a - 2) c_val))` with `inChart qi.chart (adjLaw k c_val (a - 2))`!
        have hrev_adj : reverseLaw (adjLaw k (a - 2) c_val) = adjLaw k c_val (a - 2) :=
          reverseLaw_adjLaw (h32 k (a - 2) c_val hk hρ hc_gt)
        have hae_qi_rev : AEMeasurable (fun c : Curve => c.map qi.chart)
            (Measure.map changeEnds (chordal k (Word.adjacent (a - 2) c_val))) := by
          have hae_qi' := N14_1.aemeasurable_map_chordal hk.1 (N6_3.ordered_adjacent c_val (a - 2))
            hqi.2.2.2.2.1.1.1.2
          change AEMeasurable _ (reverseLaw (adjLaw k (a - 2) c_val))
          rwa [hrev_adj]
        rw [hlaw_i, hlaw_j, ← hrev_adj]
        unfold reverseLaw inChart adjLaw
        have hae_pi := N14_1.aemeasurable_map_chordal hk.1 (N6_3.ordered_adjacent (a - 2) c_val)
          hpi.2.2.2.2.1.1.1.2
        rw [AEMeasurable.map_map_of_aemeasurable N17_2Rev.measurable_changeEnds.aemeasurable hae_pi,
          AEMeasurable.map_map_of_aemeasurable hae_qi_rev N17_2Rev.measurable_changeEnds.aemeasurable]
        refine Measure.map_congr ?_
        filter_upwards [N3_2.ae_trace hk.1 (N6_3.ordered_adjacent (a - 2) c_val)] with d hd
        simp only [Function.comp_apply]
        -- `changeEnds (d.map pi.chart) = (changeEnds d).map qi.chart` because `qi.chart = exchange ∘ pi.chart ∘ exchange` on `closure half`!
        have hch_d_tr : (changeEnds d).trace ⊆ closure half := N17_2Ends.trace_changeEnds_subset hd
        have h1 : (changeEnds d).map qi.chart = (changeEnds d).map (exchange ∘ (N5_3.sideRepresentative i).chart ∘ exchange) :=
          N17_2Chart.map_congr hch_d_tr (fun z hz => hcharti hz)
        rw [h1]
        have h2 : changeEnds (d.map (N5_3.sideRepresentative i).chart) =
            (changeEnds d).map (exchange ∘ (N5_3.sideRepresentative i).chart ∘ exchange) := by
          unfold changeEnds
          rw [N17_2Chart.map_eq isClosed_closure.isCompact hd hpi.2.2.2.2.1.1.1.2,
            N17_2Rev.rev_ofRaw,
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
            N17_2Rev.rev_eq d,
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
            N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun u => exchange_mapsTo_closure_half (hd (N17_2Chart.rep_mem_trace d _)))
              (N17_2Rev.continuous_exchange.comp_continuousOn (hpi.2.2.2.2.1.1.1.2.comp
                N17_2Rev.continuous_exchange.continuousOn exchange_mapsTo_closure_half))]
          congr 1; ext u
          simp [N17_2Chart.comp, N17_2Rev.revRaw, N3_2.exchange_exchange]
        exact h2
      -- On the SINGLE marked disk `j0 = e i0`: `reverseLaw (LC i0) = normalize (weight (LCs j0) g0)`
      -- with normalizer `firstCaseNorm k a r0 b`!
      have hmarked_law :
          let g0 : Curve → ℝ := fun y => sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q y)
          ∃ g0M : Curve → ℝ, Measurable g0M ∧ (∀ y, 0 ≤ g0M y) ∧
            (∀ᵐ y ∂LCs j0, g0M y = sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q y)) ∧
            Integrable g0M (LCs j0) ∧
            (∫ y, g0M y ∂LCs j0) = firstCaseNorm k a r0 b ∧
            reverseLaw (LC i0) = normalize (weight (LCs j0) g0M) := by
        -- `LC i0 = inChart p.chart (chordal k (firstWord a r0 1 b))` and
        -- `LCs j0 = inChart q.chart (chordal k (firstWord a r0 1 b).check)`!
        have hsr_i0 := N5_3.sideDisk_read hk' hw0_leg hρ ⟨hC.1, hC.2.1⟩ hp.1 hp_side
        have hsr_j0 := N5_3.sideDisk_read hk' hw0_chk hρ ⟨hCs', hCh'⟩ hq.1 hq_side
        have hwi0 : chordal k (N5_3.pocketWord p w0 (a - 2)) = chordal k (firstWord a r0 1 b) := by
          refine N14_1.chordal_eq_of_cum hk.1
            (N5_3.pocketWord_legal_reads hp.1 (N5_3.pocket_atReal_strictMono hp.1) hw0_leg hρ).1.1
            (firstWord_ordered a r0 b one_pos)
            (N5_3.readsWord_cum_eq (N5_3.pocketWord_reads hp.1 w0 (a - 2)) ?_)
          refine ⟨firstWord_ordered a r0 b one_pos, fun t ht => ?_, fun u hu => ?_⟩
          · rw [hp_side]; exact firstWord_cum_left a r0 1 b ht
          · rw [hp_side] at hu ⊢
            have hu_pos : 0 < u := by have : (0 : ℝ) < (1 : ℝ) * u := hu; linarith
            rw [abs_of_pos hu_pos, firstWord_cum_right a r0 b one_pos hu_pos.le]
            unfold Pocket.read; rw [hp_side]
            have hat1 : p.atReal 1 = x := by
              unfold Pocket.atReal; rw [show (1 : ℝ) = p.side.sign by rw [hp_side]; rfl, hp.2.2.1]; exact Complex.ofReal_re x
            have hat_pos : 0 < p.atReal u := by
              have hbase : p.chart (realPt u) ∈ p.base := ⟨realPt u, ⟨u, by rw [hp_side]; exact hu, rfl⟩, rfl⟩
              obtain ⟨y, hy, hye⟩ := hp.1.2.2.2.2.2.1 hbase
              rw [hp_side] at hy
              have : p.atReal u = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
              rw [this]; have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
            have hmono := N5_3.pocket_atReal_strictMono hp.1
            have hiff : 1 ≤ u ↔ x ≤ |p.atReal u| := by
              rw [abs_of_pos hat_pos, ← hat1]
              exact (hmono.le_iff_le (by rw [hp_side]; show 0 < (1 : ℝ) * 1; norm_num)
                (by rw [hp_side]; exact hu)).symm
            rw [N14_1.cum_list']
            simp [hw0_r, Word.atSide, Side.select, abs_nonneg, abs_of_pos hx_pos, hiff]
            split_ifs <;> ring
        have hwj0 : chordal k (N5_3.pocketWord q w0.check (a - 2)) = chordal k (firstWord a r0 1 b).check := by
          refine N14_1.chordal_eq_of_cum hk.1
            (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hw0_chk hρ).1.1
            (N7_1K.ordered_check (firstWord_ordered a r0 b one_pos))
            (N5_3.readsWord_cum_eq (N5_3.pocketWord_reads hq.1 w0.check (a - 2)) ?_)
          refine ⟨N7_1K.ordered_check (firstWord_ordered a r0 b one_pos), fun t ht => ?_, fun u hu => ?_⟩
          · rw [hq_side, N14_1.cum_list']
            simp only [firstWord, Word.check, Word.checkSide, Word.atSide, Side.select, Word.total,
              show Side.left.opp = Side.right from rfl, reduceCtorEq, ↓reduceIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_zero,
              if_pos ht, Finset.card_univ, Fintype.card_fin]
            change (∑ i : Fin 1, ([(0, a - 2)].get i).2) + _ = _
            rw [Fin.sum_univ_one]; simp
          · rw [hq_side] at hu ⊢
            have hu_neg : u < 0 := by have : (0 : ℝ) < (-1 : ℝ) * u := hu; linarith
            have hatm1 : q.atReal (-1) = -x⁻¹ := by
              unfold Pocket.atReal; rw [show (-1 : ℝ) = q.side.sign by rw [hq_side]; rfl, hq.2.2.1]
              change (-(x⁻¹ : ℝ) : ℂ).re = -x⁻¹; exact Complex.ofReal_re _
            have hat_neg : q.atReal u < 0 := by
              have hbase : q.chart (realPt u) ∈ q.base := ⟨realPt u, ⟨u, by rw [hq_side]; exact hu, rfl⟩, rfl⟩
              obtain ⟨y, hy, hye⟩ := hq.1.2.2.2.2.2.1 hbase
              rw [hq_side] at hy
              have : q.atReal u = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
              rw [this]; have : (0 : ℝ) < (-1 : ℝ) * y := hy; linarith
            have hmono := N5_3.pocket_atReal_strictMono hq.1
            have hiff : 1 ≤ |u| ↔ x⁻¹ ≤ |q.atReal u| := by
              rw [abs_of_neg hu_neg, abs_of_neg hat_neg]
              have h1 : u ≤ -1 ↔ q.atReal u ≤ q.atReal (-1) :=
                (hmono.le_iff_le (by show 0 < q.side.sign * u; rw [hq_side]; exact hu)
                  (by show 0 < q.side.sign * (-1); rw [hq_side, Side.sign]; norm_num)).symm
              rw [hatm1] at h1
              constructor <;> intro h
              · have := h1.1 (by linarith); linarith
              · have := h1.2 (by linarith); linarith
            rw [N14_1.cum_list', Pocket.read, hq_side, N14_1.cum_list']
            simp [firstWord, hw0_r, Word.check, Word.checkSide, Word.atSide, Side.select, N7_1H.total_eq,
              abs_nonneg, abs_of_pos hx_pos, hx0, hiff]
        rw [hwi0] at hsr_i0
        rw [hwj0] at hsr_j0
        have hae_q_meas : AEMeasurable (fun y => sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q y)) (LCs j0) :=
          (measurable_sideTiltMeas k [(0, r0), (1, b)]).comp_aemeasurable hsr_j0.1
        let g0M := fun y => max 0 (hae_q_meas.mk _ y)
        have hg0M_m : Measurable g0M := measurable_const.max hae_q_meas.measurable_mk
        have hg0M_0 : ∀ y, 0 ≤ g0M y := fun y => le_max_left 0 _
        have hg0M_ae : ∀ᵐ y ∂LCs j0, g0M y = sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q y) := by
          filter_upwards [hae_q_meas.ae_eq_mk] with y hy
          dsimp [g0M]; rw [← hy, max_eq_right (sideTiltMeas_nonneg _ _ _)]
        -- Push `hdir1` forward along `q.chart`!
        have hTilt_m : IsTilt (reverseLaw (chordal k (firstWord a r0 1 b)))
            (chordal k (firstWord a r0 1 b).check) (sideTiltMeas k [(0, r0), (1, b)]) := by
          refine isTilt_congr_ae hdir1 ?_
          filter_upwards [ae_sideTiltMeas_eq_check hk' (firstWord_legal ha0 hr0_gt hr1_gt one_pos) .right] with d hd
          unfold powers
          have hl1 : sideTilt k (firstWord a r0 1 b).left d = 1 := by unfold sideTilt; simp [firstWord]
          rw [hl1, mul_one]; exact hd.symm
        -- Note `LCs j0 = inChart q.chart (chordal k (firstWord a r0 1 b).check)` and
        -- `LC i0 = inChart p.chart (chordal k (firstWord a r0 1 b))`!
        have hLCi0_eq : LC i0 = inChart p.chart (chordal k (firstWord a r0 1 b)) := by
          have hpiece := N5_3.sideDisk_piece hk' hw0_leg hρ i0
          have hae_back : ∀ᵐ y ∂LC i0, (N3_2.pullArc p y).map p.chart = y := by
            filter_upwards [hpiece] with y hy
            have hy_tr : y.trace ⊆ closure (onSphere p.dom) := by
              have h1 := hy.2.2.2; rw [show i0.1 = p.dom from rfl] at h1; exact h1
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            have hpc := hp.1.2.2.2.2.1.1.1.2
            have hKi : IsCompact (p.chart '' closure half) := hK.image_of_continuousOn hpc
            have hcl_eq : p.chart '' closure half = closure (onSphere p.dom) :=
              N6_6Branch.closed_image hp.1
            have hi := N14_1.continuousOn_inverseOn hK hpc hp.1.2.2.2.2.1.2
            rw [N3_2.pullArc, N17_2Chart.map_map hKi hK (hcl_eq ▸ hy_tr) hi (fun z hz => by
              obtain ⟨w, hw, rfl⟩ := hz
              rw [N6_6Branch.inverse_at hp.1 hw]; exact hw) hpc,
              N17_2Chart.map_congr (g := id) (hcl_eq ▸ hy_tr) (fun z hz => by
                obtain ⟨w, hw, rfl⟩ := hz
                simp only [Function.comp_apply, N6_6Branch.inverse_at hp.1 hw, id_eq])]
            exact N1_1.map_id y
          have hae_map := N14_1.aemeasurable_map_chordal hk.1 (firstWord_ordered a r0 b one_pos)
            hp.1.2.2.2.2.1.1.1.2
          rw [inChart, ← hsr_i0.2, AEMeasurable.map_map_of_aemeasurable (hsr_i0.2 ▸ hae_map) hsr_i0.1]
          change LC i0 = Measure.map (fun x => (N3_2.pullArc p x).map p.chart) (LC i0)
          rw [Measure.map_congr hae_back]; exact Measure.map_id'.symm
        have hLCsj0_eq : LCs j0 = inChart q.chart (chordal k (firstWord a r0 1 b).check) := by
          have hpiece := N5_3.sideDisk_piece hk' hw0_chk hρ j0
          have hae_back : ∀ᵐ y ∂LCs j0, (N3_2.pullArc q y).map q.chart = y := by
            filter_upwards [hpiece] with y hy
            have hy_tr : y.trace ⊆ closure (onSphere q.dom) := by
              have h1 := hy.2.2.2; rw [show j0.1 = q.dom from rfl] at h1; exact h1
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            have hpc := hq.1.2.2.2.2.1.1.1.2
            have hKi : IsCompact (q.chart '' closure half) := hK.image_of_continuousOn hpc
            have hcl_eq : q.chart '' closure half = closure (onSphere q.dom) :=
              N6_6Branch.closed_image hq.1
            have hi := N14_1.continuousOn_inverseOn hK hpc hq.1.2.2.2.2.1.2
            rw [N3_2.pullArc, N17_2Chart.map_map hKi hK (hcl_eq ▸ hy_tr) hi (fun z hz => by
              obtain ⟨w, hw, rfl⟩ := hz
              rw [N6_6Branch.inverse_at hq.1 hw]; exact hw) hpc,
              N17_2Chart.map_congr (g := id) (hcl_eq ▸ hy_tr) (fun z hz => by
                obtain ⟨w, hw, rfl⟩ := hz
                simp only [Function.comp_apply, N6_6Branch.inverse_at hq.1 hw, id_eq])]
            exact N1_1.map_id y
          have hae_map := N14_1.aemeasurable_map_chordal hk.1
            (N7_1K.ordered_check (firstWord_ordered a r0 b one_pos)) hq.1.2.2.2.2.1.1.1.2
          rw [inChart, ← hsr_j0.2, AEMeasurable.map_map_of_aemeasurable (hsr_j0.2 ▸ hae_map) hsr_j0.1]
          change LCs j0 = Measure.map (fun x => (N3_2.pullArc q x).map q.chart) (LCs j0)
          rw [Measure.map_congr hae_back]; exact Measure.map_id'.symm
        -- Under `q.chart`, `pullArc q (d.map q.chart) = d` for `chordal`-a.e. `d`, and
        -- `changeEnds (d.map p.chart) = (changeEnds d).map q.chart`!
        have hqch_aem := N14_1.aemeasurable_map_chordal hk.1
          (N7_1K.ordered_check (firstWord_ordered a r0 b one_pos)) hq.1.2.2.2.2.1.1.1.2
        have hpch_aem := N14_1.aemeasurable_map_chordal hk.1 (firstWord_ordered a r0 b one_pos)
          hp.1.2.2.2.2.1.1.1.2
        let qchM := hqch_aem.mk (fun d : Curve => d.map q.chart)
        have hqchM_m : Measurable qchM := hqch_aem.measurable_mk
        have hqchM_ae : (fun d : Curve => d.map q.chart) =ᵐ[chordal k (firstWord a r0 1 b).check] qchM :=
          hqch_aem.ae_eq_mk
        have hLCsj0_m : LCs j0 = (chordal k (firstWord a r0 1 b).check).map qchM := by
          rw [hLCsj0_eq, inChart, Measure.map_congr hqchM_ae]
        have hfactor_ae : ∀ᵐ d ∂chordal k (firstWord a r0 1 b).check,
            g0M (qchM d) = sideTiltMeas k [(0, r0), (1, b)] d := by
          have h1 := ae_of_ae_map hqchM_m.aemeasurable (hLCsj0_m ▸ hg0M_ae)
          filter_upwards [h1, hqchM_ae, N5_3.ae_legal_chord hk' (N7_1K.legal_check (firstWord_legal ha0 hr0_gt hr1_gt one_pos))]
            with d hd1 hd2 hleg_d
          rw [hd1, ← hd2]
          have hpull : N3_2.pullArc q (d.map q.chart) = d :=
            N3_2.undo_chart hq.1 hleg_d.2
          rw [hpull]
        have hTilt_fac : IsTilt (reverseLaw (chordal k (firstWord a r0 1 b)))
            (chordal k (firstWord a r0 1 b).check) (fun d => g0M (qchM d)) :=
          isTilt_congr_ae hTilt_m (hfactor_ae.mono fun _ h => h.symm)
        obtain ⟨hTilt_q, hint_q⟩ := isTilt_map_factor hqchM_m hg0M_m hg0M_0 hTilt_fac
        rw [← hLCsj0_m] at hTilt_q hint_q
        have hint_norm : (∫ y, g0M y ∂LCs j0) = firstCaseNorm k a r0 b := by
          rw [hint_q, integral_congr_ae hfactor_ae]
          exact integral_congr_ae (ae_sideTiltMeas_eq_check hk' (firstWord_legal ha0 hr0_gt hr1_gt one_pos) .right)
        -- Identify `(reverseLaw (chordal k (firstWord a r0 1 b))).map qchM = reverseLaw (LC i0)`!
        have hlhs_eq : (reverseLaw (chordal k (firstWord a r0 1 b))).map qchM = reverseLaw (LC i0) := by
          have hac : reverseLaw (chordal k (firstWord a r0 1 b)) ≪ chordal k (firstWord a r0 1 b).check := by
            rw [hTilt_m.2.2.2]; unfold normalize weight; exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
          have hqch_rev : (fun d : Curve => d.map q.chart) =ᵐ[reverseLaw (chordal k (firstWord a r0 1 b))] qchM :=
            hac.ae_le hqchM_ae
          rw [← Measure.map_congr hqch_rev, hLCi0_eq]
          unfold reverseLaw inChart
          rw [AEMeasurable.map_map_of_aemeasurable N17_2Rev.measurable_changeEnds.aemeasurable hpch_aem,
            AEMeasurable.map_map_of_aemeasurable (hqchM_m.aemeasurable.congr hqch_rev.symm)
              N17_2Rev.measurable_changeEnds.aemeasurable]
          refine Measure.map_congr ?_
          filter_upwards [N3_2.ae_trace hk.1 (firstWord_ordered a r0 b one_pos)] with d hd
          simp only [Function.comp_apply]
          have hch_d_tr : (changeEnds d).trace ⊆ closure half := N17_2Ends.trace_changeEnds_subset hd
          rw [N17_2Chart.map_congr hch_d_tr (fun z hz => hchart_pq hz)]
          unfold changeEnds
          rw [N17_2Chart.map_eq isClosed_closure.isCompact hd hp.1.2.2.2.2.1.1.1.2,
            N17_2Rev.rev_ofRaw,
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
            N17_2Rev.rev_eq d,
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
            N17_2Chart.map_ofRaw isClosed_closure.isCompact
              (fun u => exchange_mapsTo_closure_half (hd (N17_2Chart.rep_mem_trace d _)))
              (N17_2Rev.continuous_exchange.comp_continuousOn (hp.1.2.2.2.2.1.1.1.2.comp
                N17_2Rev.continuous_exchange.continuousOn exchange_mapsTo_closure_half))]
          congr 1; ext u
          simp [N17_2Chart.comp, N17_2Rev.revRaw, N3_2.exchange_exchange]
        rw [hlhs_eq] at hTilt_q
        exact ⟨g0M, hg0M_m, hg0M_0, hg0M_ae, hTilt_q.1, hint_norm, hTilt_q.2.2.2⟩
      obtain ⟨g0M, hg0M_m, hg0M_0, hg0M_ae, hg0M_I, hg0M_int, hg0M_eq⟩ := hmarked_law
      -- Apply `infinitePi_withDensity_coord` on `LCs` at coordinate `j0`!
      obtain ⟨hpi_tilt, hpi_int⟩ :=
        infinitePi_withDensity_coord LCs j0 hg0M_m hg0M_0 hg0M_I (hg0M_int.symm ▸ hnorm_pos)
      rw [hg0M_int] at hpi_int
      -- Transport `Measure.infinitePi LC` to `Measure.infinitePi (Function.update LCs j0 (normalize (weight (LCs j0) g0M)))`
      -- via `Ψ (Y) j := changeEnds (Y (e.symm j))`!
      let Ψ : (N5_3.SideDisks .right C → Curve) → (N5_3.SideDisks .left (changeEnds C) → Curve) :=
        fun Y j => changeEnds (Y (e.symm j))
      have hΨm : Measurable Ψ :=
        measurable_pi_iff.2 fun j => N17_2Rev.measurable_changeEnds.comp (measurable_pi_apply (e.symm j))
      have hΨ_law : (Measure.infinitePi LC).map Ψ =
          Measure.infinitePi (Function.update LCs j0 (normalize (weight (LCs j0) g0M))) := by
        have hlaw_j : ∀ j, Function.update LCs j0 (normalize (weight (LCs j0) g0M)) j =
            reverseLaw (LC (e.symm j)) := fun j => by
          by_cases hj : j = j0
          · subst hj
            rw [Function.update_self, ← hg0M_eq]
            have : e.symm j0 = i0 := by rw [← he_i0, e.symm_apply_apply]
            rw [this]
          · rw [Function.update_of_ne hj, hunmarked j hj]
        have hcomp_pi : (Measure.infinitePi LC).map Ψ =
            Measure.infinitePi (fun j => reverseLaw (LC (e.symm j))) := by
          -- Factor `Ψ = (fun Z j => changeEnds (Z j)) ∘ (MeasurableEquiv.piCongrLeft ... e)`!
          let πe := MeasurableEquiv.piCongrLeft (fun _ : N5_3.SideDisks .left (changeEnds C) => Curve) e
          have h1 : (Measure.infinitePi LC).map πe = Measure.infinitePi (fun j => LC (e.symm j)) := by
            have := Measure.infinitePi_map_piCongrLeft (fun j => LC (e.symm j)) e
            rw [← this]; congr 1
            exact N6_4.infinitePi_congr fun i => by simp
          let Φ : (N5_3.SideDisks .left (changeEnds C) → Curve) →
              (N5_3.SideDisks .left (changeEnds C) → Curve) := fun Z j => changeEnds (Z j)
          have hΦm : Measurable Φ :=
            measurable_pi_iff.2 fun j => N17_2Rev.measurable_changeEnds.comp (measurable_pi_apply j)
          have hΨ_eq : Ψ = Φ ∘ πe := by
            funext Y j
            simp only [Ψ, Φ, πe, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
              Equiv.piCongrLeft_apply, eq_rec_constant]
          haveI hLC_prob : ∀ i : N5_3.SideDisks .right C, IsProbabilityMeasure (LC i) := fun i =>
            StageLaw.isProbabilityMeasure_chordal hk.1 (N5_3.representative_word hw0_leg hρ i).1.1
              |> fun h => (Measure.isProbabilityMeasure_map_iff
                (N14_1.aemeasurable_map_chordal hk.1 (N5_3.representative_word hw0_leg hρ i).1.1
                  (N5_3.side_rep_info i).1.2.2.2.2.1.1.1.2)).2 h
          haveI hLC_symm_prob : ∀ j : N5_3.SideDisks .left (changeEnds C),
              IsProbabilityMeasure (LC (e.symm j)) := fun j => hLC_prob (e.symm j)
          haveI hrev_prob : ∀ j : N5_3.SideDisks .left (changeEnds C),
              IsProbabilityMeasure (reverseLaw (LC (e.symm j))) := fun j =>
            (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 (hLC_prob (e.symm j))
          rw [hΨ_eq, ← Measure.map_map hΦm πe.measurable, h1]
          exact Measure.eq_infinitePi (μ := fun j => reverseLaw (LC (e.symm j))) fun s S hS => by
            rw [Measure.map_apply hΦm (MeasurableSet.pi s.countable_toSet fun j _ => hS j)]
            have hpre : Φ ⁻¹' ((s : Set _) |>.pi S) = (s : Set _).pi (fun j => changeEnds ⁻¹' S j) := by
              ext Z; simp [Φ, Set.mem_pi]
            rw [hpre, Measure.infinitePi_pi _ (fun j _ => N17_2Rev.measurable_changeEnds (hS j))]
            refine Finset.prod_congr rfl fun j _ => ?_
            exact (Measure.map_apply N17_2Rev.measurable_changeEnds (hS j)).symm
        haveI hLC_prob' : ∀ i : N5_3.SideDisks .right C, IsProbabilityMeasure (LC i) := fun i =>
          StageLaw.isProbabilityMeasure_chordal hk.1 (N5_3.representative_word hw0_leg hρ i).1.1
            |> fun h => (Measure.isProbabilityMeasure_map_iff
              (N14_1.aemeasurable_map_chordal hk.1 (N5_3.representative_word hw0_leg hρ i).1.1
                (N5_3.side_rep_info i).1.2.2.2.2.1.1.1.2)).2 h
        haveI hrev_prob' : ∀ j : N5_3.SideDisks .left (changeEnds C),
            IsProbabilityMeasure (reverseLaw (LC (e.symm j))) := fun j =>
          (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 (hLC_prob' (e.symm j))
        haveI hupd_prob : ∀ j : N5_3.SideDisks .left (changeEnds C),
            IsProbabilityMeasure (Function.update LCs j0 (normalize (weight (LCs j0) g0M)) j) := fun j => by
          rw [hlaw_j j]; exact hrev_prob' j
        rw [hcomp_pi]
        exact N6_4.infinitePi_congr fun j => (hlaw_j j).symm
      -- Now push `hpi_tilt` forward by `FCs`, using `n6_6` (`sideD_chain`) to factor `g0M (Y' j0)` through `FCs Y'`!
      have hCstar_ST_pos : 0 < sideTilt k w0.right (changeEnds C) := by
        rw [← hCstar_tilt_eq]
        exact sideTilt_pos_of hCstar_pos
      have hfactor_FCs : ∀ᵐ Y' ∂Measure.infinitePi LCs,
          g0M (Y' j0) = (sideTilt k w0.right (changeEnds C))⁻¹ * sideTiltMeas k w0.right (FCs Y') := by
        have h1 : ∀ᵐ Y' ∂Measure.infinitePi LCs, g0M (Y' j0) =
            sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q (Y' j0)) := by
          rw [← Measure.infinitePi_map_eval LCs j0] at hg0M_ae
          exact ae_of_ae_map (measurable_pi_apply j0).aemeasurable hg0M_ae
        have hmiss_j0 : ∀ᵐ Y' ∂Measure.infinitePi LCs, realPt (-1) ∉ (N3_2.pullArc q (Y' j0)).trace := by
          have hsr_j0 := N5_3.sideDisk_read hk' hw0_chk hρ ⟨hCs', hCh'⟩ hq.1 hq_side
          have hleg_q := (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hw0_chk hρ).1
          have hm := N5_3.ae_ordinary_word_polar hk' hleg_q (side := .left) (x := -1)
            (by show 0 < (-1 : ℝ) * (-1); norm_num)
          rw [← hsr_j0.2] at hm
          have h2 := ae_of_ae_map hsr_j0.1 hm
          change ∀ᵐ x ∂LCs j0, realPt (-1) ∉ (N3_2.pullArc q x).trace at h2
          rw [← Measure.infinitePi_map_eval LCs j0] at h2
          exact ae_of_ae_map (measurable_pi_apply j0).aemeasurable h2
        filter_upwards [h1, hFCsa, hmiss_j0] with Y' h1' ⟨hY', hFY'⟩ hmiss_br
        set y := FCs Y' with hydef
        have hyP : Pasted (changeEnds C) y .left := by
          rw [hFY']; exact N6_4.pasted_of_noRealInterval ⟨hCs', hCh'⟩ hY' hCstar_no
        -- `q.branch y = pullArc q (Y' j0)`!
        have hbr_eq : q.branch y = N3_2.pullArc q (Y' j0) := by
          rw [hFY', Pocket.branch, N5_3.between_pasted ⟨hCs', hCh'⟩ hY' hq.1 hq_side]; rfl
        have hy_miss : realPt (-x⁻¹) ∉ y.trace := by
          intro hmem
          have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
          have hloc := N6_6Region.pasted_local hq.1 hCs' hyP ⟨hmem, Or.inr hq.2.1⟩
          rw [← hbp.2.2.2.2] at hloc
          obtain ⟨u, hu, huq⟩ := hloc
          have hu1 : u = realPt (-1) :=
            hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half (-1))
              (huq.trans (by rw [show (-1 : ℝ) = q.side.sign by rw [hq_side]; rfl]; exact hq.2.2.1.symm))
          rw [hbr_eq] at hu
          exact hmiss_br (hu1 ▸ hu)
        have hloc : y.trace ∩ (onSphere q.dom ∪ q.base) ⊆ (y.between q.entry q.exit).trace :=
          N6_6Region.pasted_local hq.1 hCs' hyP
        have hfq : q.follows y := hyP.2.2.2.1 q hq.1 hq_side
        obtain ⟨qy, hqy⟩ := N6_6Pocket.exists_ispec hyP.2.1 hyP.1.1 hyP.1.2.1 hyP.1.2.2 hy_miss
        obtain ⟨b_br, hb_br⟩ := N6_6Branch.branch_incident hq hyP.2.1 hfq hy_miss
        have hcomp_ch := N6_6Compose.composite_chart hq hyP.2.1 hfq hloc hb_br hqy
        obtain ⟨_, hchain⟩ := N6_6.sideD_chain hq hb_br hqy hcomp_ch
        have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 hfq
        have hST_y : sideTiltMeas k w0.right y = sideTilt k w0.right y :=
          sideTiltMeas_eq_of_simple hyP.2.1 hyP.1 fun m hm hm0 => by
            rw [hw0_r] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact (hm0 rfl).elim
            · exact hy_miss
        have hST_br : sideTiltMeas k [(0, r0), (1, b)] (N3_2.pullArc q (Y' j0)) =
            sideTilt k [(0, r0), (1, b)] (q.branch y) := by
          rw [← hbr_eq]
          exact sideTiltMeas_eq_of_simple hbp.1 ⟨hbp.2.1, hbp.2.2.1, hbp.2.2.2.1⟩ fun m hm hm0 => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact (hm0 rfl).elim
            · simpa [hbr_eq] using hmiss_br
        rw [h1', hST_br, hST_y]
        have hST_eq_all : sideTilt k w0.right y = sideTilt k w0.right (changeEnds C) *
            sideTilt k [(0, r0), (1, b)] (q.branch y) := by
          have hST_exp : ∀ (l : List (ℝ × ℝ)) (hl : l = [(0, r0), (x, b)]) (d : Curve),
              sideTilt k l d = sideD d (-x⁻¹) ^ reversalExponent k (-b) := fun l hl d => by
            subst hl; unfold sideTilt
            change (∏ i : Fin 2, let m := [(0, r0), (x, b)].get i; if m.1 = 0 then 1 else sideD d (-m.1⁻¹) ^ reversalExponent k (-m.2)) = _
            rw [Fin.prod_univ_two]; simp [hx0]
          have hST_exp1 : ∀ (d : Curve),
              sideTilt k [(0, r0), (1, b)] d = sideD d (-1) ^ reversalExponent k (-b) := fun d => by
            unfold sideTilt
            change (∏ i : Fin 2, let m := [(0, r0), (1, b)].get i; if m.1 = 0 then 1 else sideD d (-m.1⁻¹) ^ reversalExponent k (-m.2)) = _
            rw [Fin.prod_univ_two]; simp
          rw [hST_exp w0.right hw0_r y, hST_exp w0.right hw0_r (changeEnds C), hST_exp1 (q.branch y),
            hchain, Real.mul_rpow (N6_6.sideD_nonneg _ _) (N6_6.withinHolderD_nonneg _ _ _),
            N6_6.withinHolderD_eq hq, N6_6.realInv_at hq, hq_side]
          rfl
        rw [hST_eq_all, ← mul_assoc, inv_mul_cancel₀ hCstar_ST_pos.ne', one_mul]
      -- Push `hpi_tilt` forward by `FCs` using `isTilt_map_factor`!
      have hpi_tilt_fac : IsTilt (Measure.infinitePi (Function.update LCs j0 (normalize (weight (LCs j0) g0M))))
          (Measure.infinitePi LCs)
          (fun Y' => (sideTilt k w0.right (changeEnds C))⁻¹ * sideTiltMeas k w0.right (FCs Y')) :=
        isTilt_congr_ae hpi_tilt hfactor_FCs
      obtain ⟨hTilt_Cs, hint_Cs⟩ := isTilt_map_factor hFCsm
        (measurable_const.mul (measurable_sideTiltMeas k w0.right))
        (fun y => mul_nonneg (inv_nonneg.2 hCstar_ST_pos.le) (sideTiltMeas_nonneg k w0.right y))
        hpi_tilt_fac
      rw [← hFCs_eq] at hTilt_Cs hint_Cs
      -- Show `(Measure.infinitePi (update ...)).map FCs = reverseLaw (holderDraw k w0 .right (a - 2) C)`!
      have hlhs_FCs : (Measure.infinitePi (Function.update LCs j0 (normalize (weight (LCs j0) g0M)))).map FCs =
          reverseLaw (holderDraw k w0 .right (a - 2) C) := by
        rw [← hΨ_law, hFC_eq]
        unfold reverseLaw
        rw [Measure.map_map hFCsm hΨm, Measure.map_map N17_2Rev.measurable_changeEnds hFCm]
        refine Measure.map_congr ?_
        have hΨ_good : ∀ᵐ Y ∂Measure.infinitePi LC,
            ∃ h : ∀ j, N5_3.SidePiece .left (changeEnds C) j (Ψ Y j),
              FCs (Ψ Y) = N5_3.pastedPath ⟨hCs', hCh'⟩ h := by
          have hac : Measure.infinitePi (Function.update LCs j0 (normalize (weight (LCs j0) g0M))) ≪
              Measure.infinitePi LCs := by
            rw [hpi_tilt.2.2.2]; unfold normalize weight; exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
          have h1 := hac.ae_le hFCsa
          rw [← hΨ_law] at h1
          exact ae_of_ae_map hΨm.aemeasurable h1
        filter_upwards [hFCa, hΨ_good] with Y ⟨hY, hFCY⟩ ⟨hY', hFCsY⟩
        simp only [Function.comp_apply]
        rw [hFCY, hFCsY]
        -- Both `pastedPath hY'` and `changeEnds (pastedPath hY)` are simple half-chords with the EXACT SAME trace!
        have hP_ch : Pasted (changeEnds C) (changeEnds (N5_3.pastedPath ⟨hC.1, hC.2.1⟩ hY)) .left := by
          have := pasted_changeEnds hC.1 hC.2.1 (N6_4.pasted_of_noRealInterval ⟨hC.1, hC.2.1⟩ hY hC.2.2.1)
          rwa [show Side.right.opp = Side.left from rfl] at this
        have hP_new : Pasted (changeEnds C) (N5_3.pastedPath ⟨hCs', hCh'⟩ hY') .left :=
          N6_4.pasted_of_noRealInterval ⟨hCs', hCh'⟩ hY' hCstar_no
        refine N6_4.eq_of_trace hP_new.2.1 hP_ch.2.1 ?_
          (hP_new.1.1.trans hP_ch.1.1.symm) (hP_new.1.2.1.trans hP_ch.1.2.1.symm)
        rw [N6_4.pasted_trace_eq ⟨hCs', hCh'⟩ hY', N6_6Pocket.trace_changeEnds,
          N6_6Pocket.trace_changeEnds, N6_4.pasted_trace_eq _ hY, image_union, image_iUnion]
        congr 1
        · ext z
          rw [mem_inter_iff]
          constructor
          · rintro ⟨⟨w', hw', rfl⟩, hsh⟩
            refine ⟨w', ⟨hw', ?_⟩, rfl⟩
            have : exchange '' N5_3.sideShore .right = N5_3.sideShore .left := by
              unfold N5_3.sideShore
              rw [← N6_6Exchange.flip_closure, exchange_physicalRay]
              rfl
            rw [← this, N6_6Exchange.flip_mem] at hsh
            exact hsh
          · rintro ⟨w', ⟨hw', hsh⟩, rfl⟩
            refine ⟨⟨w', hw', rfl⟩, ?_⟩
            have : exchange '' N5_3.sideShore .right = N5_3.sideShore .left := by
              unfold N5_3.sideShore
              rw [← N6_6Exchange.flip_closure, exchange_physicalRay]
              rfl
            rw [← this, N6_6Exchange.flip_mem]
            exact hsh
        · rw [← e.symm.surjective.iUnion_comp fun i => exchange '' (Y i).trace]
          refine iUnion_congr fun j => ?_
          exact N6_6Pocket.trace_changeEnds (Y (e.symm j))
      rw [hlhs_FCs] at hTilt_Cs
      -- Multiply `hTilt_Cs` by the fixed positive constant `sideTilt k w0.right (changeEnds C)` and convert `sideTiltMeas k w0.right` to `sideTilt k w.right`!
      have hTilt_scaled := isTilt_const_mul hCstar_ST_pos hTilt_Cs
      have hae_ST_w : (fun y => sideTilt k w0.right (changeEnds C) *
          ((sideTilt k w0.right (changeEnds C))⁻¹ * sideTiltMeas k w0.right y)) =ᵐ[holderDraw k w0.check .left (a - 2) (changeEnds C)]
          sideTilt k w.right := by
        have hae_miss_x : ∀ᵐ y ∂holderDraw k w0.check .left (a - 2) (changeEnds C),
            realPt (-x⁻¹) ∉ y.trace := by
          obtain ⟨vq, hvq_read, hvq_law⟩ := hHL_Cs.2.2.1 q hq.1 hq_side
          have hvq_leg : vq.legal := by
            refine ⟨hvq_read.1, fun s t ht => ?_⟩
            rw [N5_3.readsWord_cum_eq hvq_read (N5_3.pocketWord_reads hq.1 w0.check (a - 2)) s t ht]
            exact (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hw0_chk hρ).1.2 s t ht
          have hm := N5_3.ae_ordinary_word_polar hk' hvq_leg (side := .left) (x := -1)
            (by show 0 < (-1 : ℝ) * (-1); norm_num)
          rw [← hvq_law.2] at hm
          filter_upwards [hHL_Cs.2.1, ae_of_ae_map hvq_law.1 hm] with y hyP hmb hmem
          have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
          have hloc := N6_6Region.pasted_local hq.1 hCs' hyP ⟨hmem, Or.inr hq.2.1⟩
          rw [← hbp.2.2.2.2] at hloc
          obtain ⟨u, hu, huq⟩ := hloc
          have hu1 : u = realPt (-1) :=
            hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half (-1))
              (huq.trans (by rw [show (-1 : ℝ) = q.side.sign by rw [hq_side]; rfl]; exact hq.2.2.1.symm))
          exact hmb (hu1 ▸ hu)
        filter_upwards [hHL_Cs.2.1, hae_miss_x] with y hyP hmy
        rw [← mul_assoc, mul_inv_cancel₀ hCstar_ST_pos.ne', one_mul]
        have hpos_y : ∀ m ∈ w.atSide .right, m.1 ≠ 0 → 0 < sideD y (-(m.1)⁻¹) := fun m hm hm0 => by
          have hmx : m.1 = x := eq_of_sepMark hat hsep ⟨⟨m.2, hm⟩, hm0⟩
          exact sideD_pos_of_simple hyP.2.1 hyP.1 (hmx ▸ hmy)
        rw [show w.right = w.atSide .right from rfl, sideTilt_canonSide hat .right hpos_y]
        change sideTiltMeas k w0.right y = sideTilt k w0.right y
        exact sideTiltMeas_eq_of_simple (l := w0.right) hyP.2.1 hyP.1 fun m hm hm0 => by
          rw [hw0_r] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact (hm0 rfl).elim
          · exact hmy
      have hTilt_final := isTilt_congr_ae hTilt_scaled hae_ST_w
      have hint_final : (∫ y, sideTilt k w.right y ∂holderDraw k w0.check .left (a - 2) (changeEnds C)) =
          firstCaseNorm k a r0 b * sideTilt k w.right (changeEnds C) := by
        have hmap_int : ∫ y, (sideTilt k w0.right (changeEnds C))⁻¹ * sideTiltMeas k w0.right y
            ∂holderDraw k w0.check .left (a - 2) (changeEnds C) =
            ∫ Y', (sideTilt k w0.right (changeEnds C))⁻¹ * sideTiltMeas k w0.right (FCs Y')
            ∂Measure.infinitePi LCs := by
          rw [hFCs_eq]
          exact integral_map hFCsm.aemeasurable
            ((measurable_const.mul (measurable_sideTiltMeas k w0.right)).aestronglyMeasurable)
        rw [← integral_congr_ae hae_ST_w, integral_const_mul, hmap_int,
          integral_congr_ae (hfactor_FCs.mono fun _ h => h.symm), hpi_int, mul_comm, hCstar_tilt_eq]
      rw [hhd_w, hhd_chk]
      exact ⟨hnorm_pos, hTilt_final, hint_final⟩

/-- **First case beside every simple `.left` holder**, obtained from `firstCase_holder_right`
by mirror symmetry (`N6_5Mirror`). -/
theorem firstCase_holder_left {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {w : Word} (hw : w.legal) (hat : w.atMostOne)
    {C : Curve} (hC : Holder C .left w)
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    0 < firstCaseHolderNorm k a w .left ∧
    IsTilt (reverseLaw (holderDraw k w .left (a - 2) C))
      (holderDraw k w.check .right (a - 2) (changeEnds C)) (sideTilt k w.left) ∧
    (∫ y, sideTilt k w.left y ∂holderDraw k w.check .right (a - 2) (changeEnds C)) =
      firstCaseHolderNorm k a w .left * sideTilt k w.left (changeEnds C) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hρ : -2 < a - 2 := by linarith
  have hw_sw_leg : w.swap.legal := by
    refine ⟨N15_3.ordered_swap hw.1, fun s r hr => ?_⟩
    cases s with
    | right => rw [N15_3.cum_swap_right]; exact hw.2 .left r hr
    | left =>
      have hsw_l : w.swap.cum .left r = w.cum .right r := by
        rw [N14_1.cum_list', N14_1.cum_list']
        show ((w.right.map fun p => (-p.1, p.2)).map _).sum = _
        rw [List.map_map]
        congr 1; refine List.map_congr_left fun m _ => by simp
      rw [hsw_l]; exact hw.2 .right r hr
  have hw_sw_at : w.swap.atMostOne := by
    intro s x hx y hy
    have hmem : ∀ z, z ∈ w.swap.sites s \ {0} → -z ∈ w.sites s.opp \ {0} := by
      rintro z ⟨⟨b', hm⟩, hz0⟩
      have hat_eq : w.swap.atSide s = (w.atSide s.opp).map (fun m => (-m.1, m.2)) := by
        cases s <;> rfl
      rw [hat_eq, List.mem_map] at hm
      obtain ⟨m0, hm0, hmeq⟩ := hm
      have h1 : -z = m0.1 := by
        have := congrArg Prod.fst hmeq; dsimp at this; linarith
      exact ⟨⟨m0.2, h1 ▸ hm0⟩, fun h => by
        rw [Set.mem_singleton_iff] at h
        exact hz0 (Set.mem_singleton_iff.2 (by linarith))⟩
    have := hat s.opp (hmem x hx) (hmem y hy)
    linarith
  have hCm : Holder (C.map mirror) .right w.swap := holder_mirror hC
  obtain ⟨hpos_sw, hTilt_sw, hint_sw⟩ :=
    firstCase_holder_right hk ha0 ha2 hw_sw_leg hw_sw_at hCm h32 hrect hOne
  -- Notice `firstCaseHolderNorm k a w.swap .right = firstCaseHolderNorm k a w .left`!
  have hnorm_eq : firstCaseHolderNorm k a w.swap .right = firstCaseHolderNorm k a w .left := by
    unfold firstCaseHolderNorm
    have hcum0 : w.swap.cum .right 0 = w.cum .left 0 := N15_3.cum_swap_right w 0
    have htot : w.swap.total .right = w.total .left := by
      rw [N7_1H.total_eq, N7_1H.total_eq]
      show ((w.left.map fun m => (-m.1, m.2)).map Prod.snd).sum = _
      rw [List.map_map]; rfl
    have hne_iff : (w.swap.sites .right \ {0}).Nonempty ↔ (w.sites .left \ {0}).Nonempty := by
      constructor
      · rintro ⟨x, ⟨⟨b', hm⟩, hx0⟩⟩
        rw [show w.swap.atSide .right = w.left.map (fun m => (-m.1, m.2)) from rfl, List.mem_map] at hm
        obtain ⟨m0, hm0, hmeq⟩ := hm
        have h1 : -m0.1 = x := congrArg Prod.fst hmeq
        exact ⟨m0.1, ⟨⟨m0.2, hm0⟩, fun h => hx0 (by rw [Set.mem_singleton_iff] at h ⊢; rw [← h1, h, neg_zero])⟩⟩
      · rintro ⟨x, ⟨⟨b', hm⟩, hx0⟩⟩
        exact ⟨-x, ⟨b', List.mem_map.2 ⟨(x, b'), hm, rfl⟩⟩, neg_ne_zero.2 hx0⟩
    cases h1 : sepMark w.swap .right with
    | none =>
      have h2 : sepMark w .left = none := by
        rw [sepMark_eq_none_iff] at h1 ⊢
        by_contra hne
        have := hne_iff.2 (Set.nonempty_iff_ne_empty.2 hne)
        rw [h1] at this; exact this.ne_empty rfl
      rw [h2]
    | some x1 =>
      have hne1 : (w.swap.sites .right \ {0}).Nonempty := ⟨x1, sepMark_mem h1⟩
      have hne2 : (w.sites .left \ {0}).Nonempty := hne_iff.1 hne1
      cases h2 : sepMark w .left with
      | none =>
        exfalso; rw [sepMark_eq_none_iff] at h2; rw [h2] at hne2; exact hne2.ne_empty rfl
      | some x2 =>
        simp [hcum0, htot]
  -- Push `hTilt_sw` and `hint_sw` back through `mirror`!
  have hmir_m : Measurable (fun c : Curve => c.map mirror) :=
    (N17_2Chart.continuous_mapCurve N1_1.iso_mirror.continuous).measurable
  -- `holderDraw k w.swap .right (a - 2) (C.map mirror) = (holderDraw k w .left (a - 2) C).map (·.map mirror)`
  -- and `holderDraw k w.swap.check .left (a - 2) (changeEnds (C.map mirror)) = (holderDraw k w.check .right (a - 2) (changeEnds C)).map (·.map mirror)`!
  have hhd_mir : ∀ (u : Word) (hu : u.legal) (s : Side) (D : Curve) (hD : Holder D s u),
      (holderDraw k u s (a - 2) D).map (fun y => y.map mirror) =
        holderDraw k u.swap s.opp (a - 2) (D.map mirror) := by
    intro u hu s D hD
    have hu_sw : u.swap.legal := by
      refine ⟨N15_3.ordered_swap hu.1, fun e r hr => ?_⟩
      cases e with
      | right => rw [N15_3.cum_swap_right]; exact hu.2 .left r hr
      | left =>
        have h1 : u.swap.cum .left r = u.cum .right r := by
          rw [N14_1.cum_list', N14_1.cum_list']; show ((u.right.map _).map _).sum = _; rw [List.map_map]
          congr 1; refine List.map_congr_left fun m _ => by simp
        rw [h1]; exact hu.2 .right r hr
    have hHD := N6_4.holderLaw_holderDraw hk hu.1 (fun t ht => hu.2 s t ht) hρ hD
    haveI := hHD.1
    have hDm := holder_mirror hD
    -- Verify `HolderLaw k u.swap s.opp (a - 2) (D.map mirror) ((holderDraw k u s (a - 2) D).map (·.map mirror))`!
    have hHL_m : HolderLaw k u.swap s.opp (a - 2) (D.map mirror)
        ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror)) := by
      have hprob : IsProbabilityMeasure ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror)) :=
        (Measure.isProbabilityMeasure_map_iff hmir_m.aemeasurable).2 inferInstance
      have hpast : ∀ᵐ y ∂(holderDraw k u s (a - 2) D).map (fun y => y.map mirror),
          Pasted (D.map mirror) y s.opp := by
        refine N1_1.ae_map_invol hmir_m map_mirror_mirror ?_
        filter_upwards [hHD.2.1] with y hy
        exact pasted_mirror hD.1 hD.2.1 hy
      -- Branch laws & independence under `mirror`: each pocket `q` of `D.map mirror` corresponds to
      -- pocket `p` of `D` with `q.branch (y.map mirror) = (p.branch y).map mirror`, and `chordal k v.swap = (chordal k v).map mirror`!
      have hbr : ∀ q : Pocket, q.ofChord (D.map mirror) → q.side = s.opp →
          ∃ v, q.readsWord u.swap v (a - 2) ∧
            HasLawOn ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror)) q.branch (chordal k v) ∧
            ∃ p : Pocket, p.ofChord D ∧ p.side = s ∧
              mirror '' onSphere p.dom = onSphere q.dom ∧
              (∀ᵐ y ∂holderDraw k u s (a - 2) D, q.branch (y.map mirror) = (p.branch y).map mirror) := by
        intro q hq hqs
        have hsign : q.side.sign ∈ q.side.ray := by
          show 0 < q.side.sign * q.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
        have hbm : q.chart (realPt q.side.sign) ∈ q.base := ⟨realPt q.side.sign, ⟨q.side.sign, hsign, rfl⟩, rfl⟩
        obtain ⟨x0, hx0ray, hqx0⟩ := hq.2.2.2.2.2.1 hbm
        obtain ⟨q', hq'⟩ := N6_6Pocket.ispec_of_chart hq hsign hqx0.symm
        obtain ⟨_, _, hchart_q'⟩ := ispec_eqOn_of_chart hq hx0ray hqx0.symm hq'
        have hmx0 : realPt (-x0) ∉ D.trace := by
          intro hm
          exact Set.disjoint_left.1 hq.2.2.2.2.2.2.1 (hqx0 ▸ hbm)
            (trace_map_mirror D ▸ ⟨realPt (-x0), hm, by rw [mirror_realPt, neg_neg]⟩)
        obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hD.1 hD.2.1.1 hD.2.1.2.1 hD.2.1.2.2 hmx0
        have hq'_m : N9_8.ispec (D.map mirror) (-(-x0)) q' := by rwa [neg_neg]
        have hch_m := mirror_ispec_chart hp hq'_m
        have hch_eq : EqOn q.chart (mirror ∘ p.chart ∘ mirror) (closure half) := fun z hz =>
          (hchart_q' hz).symm.trans (hch_m hz)
        have hps : p.side = s := by
          refine N6_6.side_eq_of_sign (N6_6.ispec_sign hp) ?_
          rw [hqs] at hx0ray; show 0 < s.sign * (-x0)
          have h1 : 0 < s.opp.sign * x0 := hx0ray; rw [N6_6.opp_sign] at h1; linarith
        have hdom_m : mirror '' onSphere p.dom = onSphere q.dom := by
          ext z; rw [← N9_8.image_half hp.1, ← N9_8.image_half hq]
          constructor
          · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
            refine ⟨mirror u', mirror_mapsTo_half hu', ?_⟩
            rw [hch_eq (subset_closure (mirror_mapsTo_half hu')), Function.comp_apply,
              Function.comp_apply, N1_1.mirror_mirror]
          · rintro ⟨u', hu', rfl⟩
            rw [hch_eq (subset_closure hu'), Function.comp_apply, Function.comp_apply]
            exact ⟨p.chart (mirror u'), ⟨mirror u', mirror_mapsTo_half hu', rfl⟩, rfl⟩
        obtain ⟨v0, hv0_read, hv0_law⟩ := hHD.2.2.1 p hp.1 hps
        have hv0_sw_read : q.readsWord u.swap v0.swap (a - 2) := by
          refine ⟨N15_3.ordered_swap hv0_read.1, fun t ht => ?_, fun t ht => ?_⟩
          · have h1 : v0.swap.cum q.side.opp t = v0.cum p.side.opp t := by
              rw [hqs, hps]
              cases s with
              | left =>
                rw [N14_1.cum_list', N14_1.cum_list']
                show ((v0.right.map (fun m => (-m.1, m.2))).map (fun p => if |p.1| ≤ t then p.2 else 0)).sum = _
                rw [List.map_map]; congr 1; refine List.map_congr_left fun m _ => by simp
              | right => exact N15_3.cum_swap_right v0 t
            rw [h1]; exact hv0_read.2.1 t ht
          · have h1 : v0.swap.cum q.side |t| = v0.cum p.side |-t| := by
              rw [abs_neg, hqs, hps]
              cases s with
              | left => exact N15_3.cum_swap_right v0 |t|
              | right =>
                rw [N14_1.cum_list', N14_1.cum_list']
                show ((v0.right.map (fun m => (-m.1, m.2))).map (fun p => if |p.1| ≤ |t| then p.2 else 0)).sum = _
                rw [List.map_map]; congr 1; refine List.map_congr_left fun m _ => by simp
            have hmt : -t ∈ p.side.ray := by
              rw [hqs] at ht; rw [hps]
              have : 0 < s.opp.sign * t := ht; show 0 < s.sign * (-t)
              rw [N6_6.opp_sign] at this; linarith
            rw [h1, hv0_read.2.2 (-t) hmt]
            unfold Pocket.read
            have hqat : q.atReal t = -(p.atReal (-t)) := by
              unfold Pocket.atReal
              rw [hch_eq (N9_8.realPt_mem_closure_half t), Function.comp_apply, Function.comp_apply,
                mirror_realPt]
              cases p.chart (realPt (-t)) using OnePoint.rec with
              | infty => show (value (mirror pole)).re = -(value pole).re; rw [N1_1.mirror_pole]; simp [value, pole]
              | coe w => show (Option.elim (pt (-(starRingEnd ℂ) w)) 0 id).re = -w.re; change (-(starRingEnd ℂ) w).re = -w.re; simp
            rw [hqat, abs_neg, hqs, hps]
            cases s with
            | left => exact (N15_3.cum_swap_right u |p.atReal (-t)|).symm
            | right =>
              rw [N14_1.cum_list', N14_1.cum_list']; show _ = ((u.right.map _).map _).sum; rw [List.map_map]
              congr 1; refine List.map_congr_left fun m _ => by simp
        have hae_br : ∀ᵐ y ∂holderDraw k u s (a - 2) D, q.branch (y.map mirror) = (p.branch y).map mirror := by
          filter_upwards [hHD.2.1] with y hyP
          have hfp := hyP.2.2.2.1 p hp.1 hps
          have hfq := (pasted_mirror hD.1 hD.2.1 hyP).2.2.2.1 q hq hqs
          have hbp := N6_6Branch.branch_geometry hp.1 hyP.2.1 hfp
          have hbq := N6_6Branch.branch_geometry hq (simple_map_mirror hyP.2.1) hfq
          refine N6_4.eq_of_trace hbq.1 (simple_map_mirror hbp.1) ?_
            (hbq.2.1.trans (by
              rw [N1_1.map_eq_cmap N1_1.iso_mirror]; show _ = (N1_1.cmap N1_1.iso_mirror (p.branch y)).run 0
              rw [N1_3.run_cmap, show (p.branch y).run 0 = (p.branch y).start from rfl, hbp.2.1, N1_1.mirror_pt]; simp))
            (hbq.2.2.1.trans (by
              rw [N1_1.map_eq_cmap N1_1.iso_mirror]; show _ = (N1_1.cmap N1_1.iso_mirror (p.branch y)).run 1
              rw [N1_3.run_cmap, show (p.branch y).run 1 = (p.branch y).finish from rfl, hbp.2.2.1, N1_1.mirror_pole]))
          -- Traces match under the injective `q.chart` on `closure half`!
          have hinj := hq.2.2.2.2.1.2
          have htr_r : ((p.branch y).map mirror).trace ⊆ closure half := by
            rw [trace_map_mirror]; rintro _ ⟨z, hz, rfl⟩; exact mirror_mapsTo_closure_half (hbp.2.2.2.1 hz)
          have hrun_m : ∀ t : unitInterval, (y.map mirror).run t = mirror (y.run t) := fun t => by
            rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror y t
          have hft_m : ∀ z ∈ y.trace, (y.map mirror).firstTime {mirror z} = y.firstTime {z} := by
            intro z hz
            obtain ⟨ht, he⟩ := N17_2Step.firstTime_spec hz
            obtain ⟨ht', he'⟩ := N17_2Step.firstTime_spec (trace_map_mirror y ▸ mem_image_of_mem _ hz)
            exact (simple_map_mirror hyP.2.1) ht' ht (he'.trans (by rw [hrun_m ⟨_, ht⟩, he]))
          have hent : q.entry = mirror p.entry := by
            unfold Pocket.entry; rw [hch_eq N6_6.pt_zero_mem_closure_half, Function.comp_apply,
              Function.comp_apply, N1_1.mirror_pt]; simp
          have hext : q.exit = mirror p.exit := by
            unfold Pocket.exit; rw [hch_eq N4_5.pole_mem_closure_half, Function.comp_apply,
              Function.comp_apply, N1_1.mirror_pole]
          have htr_seg : ((y.map mirror).between q.entry q.exit).trace =
              mirror '' (y.between p.entry p.exit).trace := by
            rw [hent, hext]; unfold Curve.between
            rw [hft_m _ hfp.1.1, hft_m _ hfp.1.2.1]
            obtain ⟨u1, _⟩ := N17_2Step.firstTime_spec hfp.1.1
            obtain ⟨v1, _⟩ := N17_2Step.firstTime_spec hfp.1.2.1
            rw [N15_1.trace_part _ u1.1 hfp.1.2.2 v1.2, N15_1.trace_part _ u1.1 hfp.1.2.2 v1.2]
            ext z; constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨y.run t, ⟨t, ht, rfl⟩, (hrun_m ⟨t, Icc_subset_Icc u1.1 v1.2 ht⟩).symm⟩
            · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, hrun_m ⟨t, Icc_subset_Icc u1.1 v1.2 ht⟩⟩
          have himg : q.chart '' (q.branch (y.map mirror)).trace =
              q.chart '' ((p.branch y).map mirror).trace := by
            rw [hbq.2.2.2.2, htr_seg, trace_map_mirror, ← hbp.2.2.2.2]
            ext z; constructor
            · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
              refine ⟨mirror u', ⟨u', hu', rfl⟩, ?_⟩
              rw [hch_eq (mirror_mapsTo_closure_half (hbp.2.2.2.1 hu')), Function.comp_apply,
                Function.comp_apply, N1_1.mirror_mirror]
            · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
              rw [hch_eq (mirror_mapsTo_closure_half (hbp.2.2.2.1 hu')), Function.comp_apply,
                Function.comp_apply, N1_1.mirror_mirror]
              exact ⟨p.chart u', ⟨u', hu', rfl⟩, rfl⟩
          ext z; constructor
          · intro hz
            obtain ⟨w', hw', hwz⟩ := himg ▸ mem_image_of_mem q.chart hz
            rwa [hinj (htr_r hw') (hbq.2.2.2.1 hz) hwz] at hw'
          · intro hz
            obtain ⟨w', hw', hwz⟩ := himg.symm ▸ mem_image_of_mem q.chart hz
            rwa [hinj (hbq.2.2.2.1 hw') (htr_r hz) hwz] at hw'
        have hqbr_aem : AEMeasurable q.branch ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror)) := by
          have h1 : AEMeasurable (q.branch ∘ fun y => y.map mirror) (holderDraw k u s (a - 2) D) :=
            (hmir_m.comp_aemeasurable hv0_law.1).congr (hae_br.mono fun _ h => h.symm)
          have hinv : ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror)).map (fun y => y.map mirror) =
              holderDraw k u s (a - 2) D := by
            rw [Measure.map_map hmir_m hmir_m]
            have : ((fun y : Curve => y.map mirror) ∘ fun y => y.map mirror) = id := funext map_mirror_mirror
            rw [this, Measure.map_id]
          rw [← hinv] at h1
          refine (h1.comp_aemeasurable hmir_m.aemeasurable).congr (ae_of_all _ fun y => ?_)
          simp only [Function.comp_apply, map_mirror_mirror]
        have hlaw_q : HasLawOn ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror))
            q.branch (chordal k v0.swap) := by
          refine ⟨hqbr_aem, ?_⟩
          rw [AEMeasurable.map_map_of_aemeasurable hqbr_aem hmir_m.aemeasurable]
          change Measure.map (fun x => q.branch (x.map mirror)) (holderDraw k u s (a - 2) D) = chordal k v0.swap
          rw [Measure.map_congr hae_br]
          change Measure.map ((fun c => c.map mirror) ∘ p.branch) (holderDraw k u s (a - 2) D) = chordal k v0.swap
          rw [← AEMeasurable.map_map_of_aemeasurable hmir_m.aemeasurable hv0_law.1, hv0_law.2,
            N15_3.chordal_swap hk.1 hv0_read.1, N1_1.map_eq_cmap' N1_1.iso_mirror]
        exact ⟨v0.swap, hv0_sw_read, hlaw_q, p, hp.1, hps, hdom_m, hae_br⟩
      have hacross : Across ((holderDraw k u s (a - 2) D).map (fun y => y.map mirror))
          (fun q => q.ofChord (D.map mirror) ∧ q.side = s.opp) Pocket.branch := by
        intro n qs hqs hinj
        choose v hv_read hv_law p hp hps hdom hbr using fun i => hbr (qs i) (hqs i).1 (hqs i).2
        have hpinj : Function.Injective (Pocket.dom ∘ p) := by
          intro i j hij
          apply hinj; apply TopologicalSpace.Opens.ext
          have hsph : onSphere (qs i).dom = onSphere (qs j).dom := by
            rw [← hdom i, ← hdom j, show (p i).dom = (p j).dom from hij]
          exact set_eq_of_onSphere_eq hsph
        exact N3_2.across_factor hmir_m (fun i => (hv_law i).1)
          ((hHD.2.2.2 n p (fun i => ⟨hp i, hps i⟩) hpinj).comp (fun _ => fun y => y.map mirror)
            (fun _ => hmir_m))
          (fun i => (hbr i).mono fun _ h => h.symm)
      exact ⟨hprob, hpast, fun q hq hqs => by obtain ⟨v, h1, h2, -⟩ := hbr q hq hqs; exact ⟨v, h1, h2⟩,
        hacross⟩
    exact (holderDraw_eq_of_holderLaw hk' hu_sw hρ ⟨hDm.1, hDm.2.1⟩ hDm.2.2.1 hHL_m).symm
  -- Note `w.swap.check` has the same cumulatives as `w.check.swap`!
  have hchk_swap_cum : ∀ s r, 0 ≤ r → w.swap.check.cum s r = w.check.swap.cum s r := by
    intro s r hr
    have h1 : w.swap.check.atSide s = w.swap.checkSide s.opp := by cases s <;> rfl
    have h2 : w.check.swap.atSide s = (w.checkSide s).map (fun m => (-m.1, m.2)) := by cases s <;> rfl
    rw [N14_1.cum_list', N14_1.cum_list', h1, h2, List.map_map]
    unfold Word.checkSide
    have htot : w.swap.total s.opp = w.total s := by
      rw [N7_1H.total_eq, N7_1H.total_eq]
      have : w.swap.atSide s.opp = (w.atSide s).map (fun m => (-m.1, m.2)) := by cases s <;> rfl
      rw [this, List.map_map]; rfl
    have hat_eq : w.swap.atSide s.opp = (w.atSide s).map (fun m => (-m.1, m.2)) := by cases s <;> rfl
    rw [htot, hat_eq]
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_zero, abs_zero, if_pos hr]
    congr 1
    have hfilt : ((w.atSide s).map (fun m => (-m.1, m.2))).filter (fun m => m.1 ≠ 0) =
        ((w.atSide s).filter (fun m => m.1 ≠ 0)).map (fun m => (-m.1, m.2)) := by
      rw [List.filter_map]; congr 1; congr 1; funext m; simp
    rw [hfilt, ← List.map_reverse, List.map_map, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun m _ => ?_
    simp [inv_neg]
  have hchk_leg : w.check.legal := N7_1K.legal_check hw
  have hCstar_hold_chk : Holder (changeEnds C) .right w.check := by
    -- Directly: `changeEnds C` is simple, halfChord, `noRealInterval .right`, misses `w.check.sites .right \ {0}`!
    refine ⟨N6_6Pocket.simple_changeEnds hC.1, halfChord_changeEnds hC.2.1, ?_, ?_⟩
    · have hCs_m := hCm.2.2.1
      -- Actually `C*` is `(changeEnds (C.map mirror)).map mirror`; deduce `noRealInterval` directly from `hC.2.2.1`!
      unfold noRealInterval
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
      rw [mem_interior] at hy
      obtain ⟨U, hUsub, hUo, hyU⟩ := hy
      have hy0 : y ≠ 0 := by rintro rfl; have := (hUsub hyU).2; simp [Side.ray] at this
      have hpre : (fun t : ℝ => -t⁻¹) ⁻¹' U ∈ 𝓝 (-y⁻¹) :=
        ((continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hy0))).neg) (hUo.mem_nhds (by simp [hyU]))
      obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1 hpre
      have hVray : V ∩ Side.left.ray ⊆ C.realTrace ∩ Side.left.ray := by
        rintro t ⟨htV, htray⟩
        have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
        refine ⟨?_, htray⟩
        change realPt t ∈ C.trace
        have h1 : realPt (-t⁻¹) ∈ (changeEnds C).trace := (hUsub (hVsub htV)).1
        rw [N6_6Pocket.trace_changeEnds] at h1
        obtain ⟨z, hz, hze⟩ := h1
        have hz_eq : z = realPt t := by
          have := congrArg exchange hze
          rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))] at this
          simpa using this
        exact hz_eq ▸ hz
      have hmem_ray : -y⁻¹ ∈ Side.left.ray := by
        have : (0 : ℝ) < (1 : ℝ) * y := (hUsub hyU).2
        show 0 < (-1 : ℝ) * (-y⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; linarith
      have hint := interior_maximal hVray (hVo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
        ⟨hVmem, hmem_ray⟩
      rw [show interior (C.realTrace ∩ Side.left.ray) = ∅ from hC.2.2.1] at hint
      exact hint
    · rw [Set.disjoint_left]
      rintro y ⟨⟨b', hm⟩, hy0⟩ hmem
      change (y, b') ∈ w.checkSide .left at hm
      unfold Word.checkSide at hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm
      · exact hy0 rfl
      · rw [List.mem_map] at hm
        obtain ⟨m, hm1, hm2⟩ := hm
        rw [List.mem_reverse, List.mem_filter] at hm1
        have hm0 : m.1 ≠ 0 := of_decide_eq_true hm1.2
        have hy_eq : -(m.1)⁻¹ = y := congrArg Prod.fst hm2
        change realPt y ∈ (changeEnds C).trace at hmem
        rw [N6_6Pocket.trace_changeEnds] at hmem
        obtain ⟨z, hz, hze⟩ := hmem
        have hz1 : z = realPt m.1 := by
          have := congrArg exchange hze
          rw [N3_2.exchange_exchange, ← hy_eq, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
          simpa using this
        exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm1.1⟩, hm0⟩ (show realPt m.1 ∈ C.trace from hz1 ▸ hz)
  have hhd_lhs : reverseLaw (holderDraw k w.swap .right (a - 2) (C.map mirror)) =
      (reverseLaw (holderDraw k w .left (a - 2) C)).map (fun y => y.map mirror) := by
    have h1 := hhd_mir w hw .left C hC
    rw [show Side.left.opp = Side.right from rfl] at h1
    rw [← h1]
    unfold reverseLaw
    rw [Measure.map_map N17_2Rev.measurable_changeEnds hmir_m,
      Measure.map_map hmir_m N17_2Rev.measurable_changeEnds]
    congr 1; funext y; exact changeEnds_mirror y
  have hhd_rhs : holderDraw k w.swap.check .left (a - 2) (changeEnds (C.map mirror)) =
      (holderDraw k w.check .right (a - 2) (changeEnds C)).map (fun y => y.map mirror) := by
    have h1 := hhd_mir w.check hchk_leg .right (changeEnds C) hCstar_hold_chk
    rw [show Side.right.opp = Side.left from rfl] at h1
    rw [changeEnds_mirror, N5_3.holderDraw_congr hchk_swap_cum k .left (a - 2) ((changeEnds C).map mirror),
      ← h1]
  rw [hnorm_eq] at hpos_sw hint_sw
  have hhd_lhs' : reverseLaw (holderDraw k w.swap .right (a - 2) (C.map mirror)) =
      (reverseLaw (holderDraw k w .left (a - 2) C)).map (fun y => y.map mirror) := hhd_lhs
  have hhd_rhs' : holderDraw k w.swap.check .left (a - 2) (changeEnds (C.map mirror)) =
      (holderDraw k w.check .right (a - 2) (changeEnds C)).map (fun y => y.map mirror) := hhd_rhs
  rw [hhd_lhs', hhd_rhs'] at hTilt_sw
  rw [hhd_rhs'] at hint_sw
  -- Pull `hTilt_sw` back through the involution `y ↦ y.map mirror`!
  have hST_mir_ae : ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
      sideTilt k w.swap.right (y.map mirror) = sideTilt k w.left y := by
    have hHL_r := N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun t ht => hchk_leg.2 .right t ht) hρ hCstar_hold_chk
    -- Under `holderDraw k w.check .right (a - 2) (changeEnds C)`, `y` is simple halfChord and misses every `-(m.1)⁻¹` for `m ∈ w.left`!
    have hmiss : ∀ m ∈ w.left, m.1 ≠ 0 → ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
        realPt (-(m.1)⁻¹) ∉ y.trace := by
      intro m hm hm0
      have hCx : realPt (-(m.1)⁻¹) ∉ (changeEnds C).trace := by
        intro hmem
        rw [N6_6Pocket.trace_changeEnds] at hmem
        obtain ⟨z, hz, hze⟩ := hmem
        have hz1 : z = realPt m.1 := by
          have := congrArg exchange hze
          rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
          simpa using this
        exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (show realPt m.1 ∈ C.trace from hz1 ▸ hz)
      obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hCstar_hold_chk.1 hCstar_hold_chk.2.1.1
        hCstar_hold_chk.2.1.2.1 hCstar_hold_chk.2.1.2.2 hCx
      have hq_side : q.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by
        have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw.1 hm) hm0
        show 0 < (1 : ℝ) * (-(m.1)⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hlt)
      obtain ⟨vq, hvq_read, hvq_law⟩ := hHL_r.2.2.1 q hq.1 hq_side
      have hvq_leg : vq.legal := by
        refine ⟨hvq_read.1, fun s t ht => ?_⟩
        rw [N5_3.readsWord_cum_eq hvq_read (N5_3.pocketWord_reads hq.1 w.check (a - 2)) s t ht]
        exact (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hchk_leg hρ).1.2 s t ht
      have hmb := N5_3.ae_ordinary_word_polar hk' hvq_leg (side := .right) (x := 1)
        (by show 0 < (1 : ℝ) * 1; norm_num)
      rw [← hvq_law.2] at hmb
      filter_upwards [hHL_r.2.1, ae_of_ae_map hvq_law.1 hmb] with y hyP hmbr hmem
      have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
      have hloc := N6_6Region.pasted_local hq.1 hCstar_hold_chk.1 hyP ⟨hmem, Or.inr hq.2.1⟩
      rw [← hbp.2.2.2.2] at hloc
      obtain ⟨u, hu, huq⟩ := hloc
      have hu1 : u = realPt 1 :=
        hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half 1)
          (huq.trans (by rw [show (1 : ℝ) = q.side.sign by rw [hq_side]; rfl]; exact hq.2.2.1.symm))
      exact hmbr (hu1 ▸ hu)
    have hall : ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
        ∀ m ∈ w.atSide .left, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
      have h1 : ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
          ∀ m ∈ (w.left.toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro m hm
        by_cases hm0 : m.1 = 0
        · exact ae_of_all _ fun _ h => absurd hm0 h
        · exact (hmiss m (List.mem_toFinset.1 (Finset.mem_coe.1 hm)) hm0).mono fun _ h _ => h
      exact h1.mono fun y hy m hm => hy m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
    filter_upwards [hHL_r.2.1, hall] with y hyP hmy
    exact sideTilt_swap (k := k) .left hyP.2.1 hyP.1 hmy
  have hST_C_eq : sideTilt k w.swap.right (changeEnds (C.map mirror)) = sideTilt k w.left (changeEnds C) := by
    rw [changeEnds_mirror]
    exact sideTilt_swap (k := k) .left hCstar_hold_chk.1 hCstar_hold_chk.2.1 fun m hm hm0 hmem => by
      rw [N6_6Pocket.trace_changeEnds] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      have hz1 : z = realPt m.1 := by
        have := congrArg exchange hze
        rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
        simpa using this
      exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (show realPt m.1 ∈ C.trace from hz1 ▸ hz)
  -- Under `μ_sw := (holderDraw k w.check .right (a - 2) (changeEnds C)).map (·.map mirror)`,
  -- `sideTilt k w.swap.right` agrees a.e. with `fun y => sideTiltMeas k w.left (y.map mirror)`!
  have hHL_r := N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun t ht => hchk_leg.2 .right t ht) hρ hCstar_hold_chk
  have hmiss_l : ∀ m ∈ w.left, m.1 ≠ 0 → ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
      realPt (-(m.1)⁻¹) ∉ y.trace := by
    intro m hm hm0
    have hCx : realPt (-(m.1)⁻¹) ∉ (changeEnds C).trace := by
      intro hmem
      rw [N6_6Pocket.trace_changeEnds] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      have hz1 : z = realPt m.1 := by
        have := congrArg exchange hze
        rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
        simpa using this
      exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (show realPt m.1 ∈ C.trace from hz1 ▸ hz)
    obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hCstar_hold_chk.1 hCstar_hold_chk.2.1.1
      hCstar_hold_chk.2.1.2.1 hCstar_hold_chk.2.1.2.2 hCx
    have hq_side : q.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by
      have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw.1 hm) hm0
      show 0 < (1 : ℝ) * (-(m.1)⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hlt)
    obtain ⟨vq, hvq_read, hvq_law⟩ := hHL_r.2.2.1 q hq.1 hq_side
    have hvq_leg : vq.legal := by
      refine ⟨hvq_read.1, fun s t ht => ?_⟩
      rw [N5_3.readsWord_cum_eq hvq_read (N5_3.pocketWord_reads hq.1 w.check (a - 2)) s t ht]
      exact (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hchk_leg hρ).1.2 s t ht
    have hmb := N5_3.ae_ordinary_word_polar hk' hvq_leg (side := .right) (x := 1)
      (by show 0 < (1 : ℝ) * 1; norm_num)
    rw [← hvq_law.2] at hmb
    filter_upwards [hHL_r.2.1, ae_of_ae_map hvq_law.1 hmb] with y hyP hmbr hmem
    have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
    have hloc := N6_6Region.pasted_local hq.1 hCstar_hold_chk.1 hyP ⟨hmem, Or.inr hq.2.1⟩
    rw [← hbp.2.2.2.2] at hloc
    obtain ⟨u, hu, huq⟩ := hloc
    have hu1 : u = realPt 1 :=
      hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half 1)
        (huq.trans (by rw [show (1 : ℝ) = q.side.sign by rw [hq_side]; rfl]; exact hq.2.2.1.symm))
    exact hmbr (hu1 ▸ hu)
  have hall_l : ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
      ∀ m ∈ w.left, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
    have h1 : ∀ᵐ y ∂holderDraw k w.check .right (a - 2) (changeEnds C),
        ∀ m ∈ (w.left.toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro m hm
      by_cases hm0 : m.1 = 0
      · exact ae_of_all _ fun _ h => absurd hm0 h
      · exact (hmiss_l m (List.mem_toFinset.1 (Finset.mem_coe.1 hm)) hm0).mono fun _ h _ => h
    exact h1.mono fun y hy m hm => hy m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
  have hST_eq_meas : sideTilt k w.left =ᵐ[holderDraw k w.check .right (a - 2) (changeEnds C)]
      sideTiltMeas k w.left := by
    filter_upwards [hHL_r.2.1, hall_l] with y hyP hmy
    exact (sideTiltMeas_eq_of_simple hyP.2.1 hyP.1 hmy).symm
  have hST_sw_ae : sideTilt k w.swap.right =ᵐ[(holderDraw k w.check .right (a - 2) (changeEnds C)).map (fun y => y.map mirror)]
      (fun y => sideTiltMeas k w.left (y.map mirror)) := by
    refine N1_1.ae_map_invol hmir_m map_mirror_mirror ?_
    filter_upwards [hST_mir_ae, hST_eq_meas] with y hy1 hy2
    rw [map_mirror_mirror, hy1, hy2]
  have hTilt_fac := isTilt_map_factor hmir_m (measurable_sideTiltMeas k w.left)
    (sideTiltMeas_nonneg k w.left) (isTilt_congr_ae hTilt_sw hST_sw_ae)
  have hmap_invol : ∀ μ : Measure Curve, (μ.map (fun y => y.map mirror)).map (fun y => y.map mirror) = μ := fun μ => by
    rw [Measure.map_map hmir_m hmir_m]
    have : ((fun y : Curve => y.map mirror) ∘ fun y => y.map mirror) = id := by
      funext y; exact map_mirror_mirror y
    rw [this, Measure.map_id]
  rw [hmap_invol, hmap_invol] at hTilt_fac
  have hTilt_out : IsTilt (reverseLaw (holderDraw k w .left (a - 2) C))
      (holderDraw k w.check .right (a - 2) (changeEnds C)) (sideTilt k w.left) :=
    isTilt_congr_ae hTilt_fac.1 hST_eq_meas.symm
  have hint_out : (∫ y, sideTilt k w.left y ∂holderDraw k w.check .right (a - 2) (changeEnds C)) =
      firstCaseHolderNorm k a w .left * sideTilt k w.left (changeEnds C) := by
    rw [integral_congr_ae hST_eq_meas, hTilt_fac.2, ← integral_congr_ae hST_sw_ae, hint_sw, hST_C_eq]
  exact ⟨hpos_sw, hTilt_out, hint_out⟩

end IGBlueprint.Lib.N6_5

