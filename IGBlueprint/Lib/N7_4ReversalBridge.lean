import IGBlueprint.Updates
import IGBlueprint.S03Data
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_2Root
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4Stationary
import IGBlueprint.Lib.N7_4WallAlgebra
import IGBlueprint.Lib.N5_1Full

/-!
# Node 7.4, Module 7 (board draft): `n7_2` reversal bridge between `upPass` and `downPass`

Proves strictly (standard axioms only, taking the exact frozen conclusion of `IGBlueprint.n7_2`
as explicit premise):
1. **`Wall.valid_reverse`**, **`Wall.valid_flip`**, **`Wall.val_flip_nonneg`**:
   if `u.valid`, `u.endsOK`, and `∀ x ≥ 0, u.val x ≤ 0` (the exact output of `upPass` from `n7_3`),
   then `u.bottom = 0`, `u.top = 0`, `u.flip.valid`, `u.flip.endsOK`, and `∀ x ≥ 0, 0 ≤ u.flip.val x`!
2. **`Profile.turned_valid`** and **`Profile.turned_endsOK_of_nonpos`**:
   if every required side of `p` has `(p.wall s).endsOK` and `≤ 0` everywhere (the state after
   running `upPass` on all required sides!), then `p.turned.valid`, `p.turned.endsOK`, AND every
   required side of `p.turned` is nonnegative everywhere!
3. **`reverseLaw_ordinaryLaw_eq_turned`**:
   from `n7_2` on `p` and `p.turned`, whenever `p.endsOK` and `p.turned.endsOK`,
   `reverseLaw (p.ordinaryLaw k) = p.turned.ordinaryLaw k`!
4. **`ordinaryLaw_zero_eq_adjLaw`**:
   when every required side of `p` has `u.val x = 0` for all `x ≥ 0` (the state after running
   `downPass` on all required sides, by `n7_3`!), `p.ordinaryLaw k = adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### `Wall.reverse` and `Wall.flip` validity and sign preservation -/

theorem Wall.valid_reverse {u : Wall} (hu : u.valid) : u.reverse.valid := by
  have hlen : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
  have hpos_rev : ∀ i : u.reverse.Idx,
      u.reverse.pos i = (u.pos ⟨u.steps.length - 1 - i.1, by have := i.2; omega⟩)⁻¹ := fun i => by
    have hi : i.1 < (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length := i.2
    have hi' : i.1 < u.steps.reverse.length := by simpa using hi
    have hi'' : u.steps.length - 1 - i.1 < u.steps.length := by have := i.2; omega
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    change ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2))[i.1]'hi).1 =
      (u.steps[u.steps.length - 1 - i.1]'hi'').1⁻¹
    rw [List.getElem_map, List.getElem_reverse]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hpos_rev i, hpos_rev j]
    have hi_gt : (⟨u.steps.length - 1 - j.1, by omega⟩ : u.Idx) < ⟨u.steps.length - 1 - i.1, by omega⟩ := by
      show u.steps.length - 1 - j.1 < u.steps.length - 1 - i.1
      have : i.1 < j.1 := hij
      omega
    exact inv_strictAnti₀ (hu.2 _) (hu.1 hi_gt)
  · rw [hpos_rev i]
    exact inv_pos.2 (hu.2 _)

theorem Wall.valid_flip {u : Wall} (hu : u.valid) : u.flip.valid :=
  Wall.valid_change (Wall.valid_reverse hu) (fun x => -x)

theorem Wall.top_eq_val_large {u : Wall} (hu : u.valid) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r ≥ R, u.val r = u.top := by
  let R : ℝ := ∑ i : u.Idx, u.pos i
  refine ⟨R, Finset.sum_nonneg fun i _ => (hu.2 i).le, fun r hr => ?_⟩
  unfold Wall.val Wall.top
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : u.pos i ≤ R :=
    Finset.single_le_sum (fun j _ => (hu.2 j).le) (Finset.mem_univ i)
  rw [if_pos (hle.trans hr)]

theorem Wall.top_reverse (u : Wall) : u.reverse.top = u.bottom := by
  unfold Wall.top Wall.reverse Wall.diff
  have hsum : (∑ i : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length,
      ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).2) = -(∑ i : u.Idx, u.diff i) := by
    have h1 : (∑ i : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length,
        ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).2) =
        ∑ i : Fin u.steps.length, -(u.steps.get ⟨u.steps.length - 1 - i.1, by omega⟩).2 := by
      refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
      simp [List.getElem_reverse]
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    let e : Fin u.steps.length ≃ Fin u.steps.length :=
      { toFun := fun i => ⟨u.steps.length - 1 - i.1, by omega⟩
        invFun := fun i => ⟨u.steps.length - 1 - i.1, by omega⟩
        left_inv := fun i => Fin.ext (by have := i.2; dsimp; omega)
        right_inv := fun i => Fin.ext (by have := i.2; dsimp; omega) }
    exact Fintype.sum_equiv e _ _ fun i => rfl
  simp only [hsum]
  show u.top + -(∑ i : u.Idx, u.diff i) = u.bottom
  unfold Wall.top
  ring

/-- For a valid wall `u` with `u.endsOK` and `∀ x ≥ 0, u.val x ≤ 0`, we have `u.bottom = 0`,
`u.top = 0`, `u.flip.endsOK`, and `∀ x ≥ 0, 0 ≤ u.flip.val x`. -/
theorem Wall.flip_props_of_nonpos {u : Wall} (hu : u.valid) (he : u.endsOK)
    (hle : ∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) :
    u.bottom = 0 ∧ u.top = 0 ∧ u.flip.valid ∧ u.flip.endsOK ∧
    ∀ x : ℝ, 0 ≤ x → 0 ≤ u.flip.val x := by
  have hb0 : u.bottom = 0 := by
    have h1 := he.1
    have h2 : u.bottom ≤ 0 := Wall.val_zero hu ▸ hle 0 le_rfl
    linarith
  have ht0 : u.top = 0 := by
    obtain ⟨R, hR0, hR⟩ := Wall.top_eq_val_large hu
    have h1 := he.2
    have h2 : u.top ≤ 0 := (hR R le_rfl) ▸ hle R hR0
    linarith
  have hrv : u.reverse.valid := Wall.valid_reverse hu
  have hfv : u.flip.valid := Wall.valid_flip hu
  -- Compute `u.reverse.val r ≤ 0` for all `r ≥ 0`
  have hrev_le : ∀ r : ℝ, 0 ≤ r → u.reverse.val r ≤ 0 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hrpos
    · rw [Wall.val_zero hrv]; show u.top ≤ 0; rw [ht0]
    · -- `u.reverse.val r = u.prior r⁻¹` (or equals `u.val x` for `x` slightly below `r⁻¹`), hence `≤ 0`
      have heq_prior : u.reverse.val r = u.prior r⁻¹ := by
        unfold Wall.val Wall.prior Wall.reverse Wall.pos Wall.diff Wall.top
        have hlen : (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length = u.steps.length := by simp
        have hsum : (∑ i : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length,
            if ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).1 ≤ r then
              ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).2 else 0) =
            -(∑ j : u.Idx, if r⁻¹ ≤ u.pos j then u.diff j else 0) := by
          let e : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length ≃ u.Idx :=
            (finCongr hlen).trans
              { toFun := fun i => ⟨u.steps.length - 1 - i.1, by omega⟩
                invFun := fun i => ⟨u.steps.length - 1 - i.1, by omega⟩
                left_inv := fun i => Fin.ext (by have := i.2; dsimp; omega)
                right_inv := fun i => Fin.ext (by have := i.2; dsimp; omega) }
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv e _ _ fun i => ?_
          simp only [e, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, List.get_eq_getElem,
            List.getElem_map, List.getElem_reverse, Fin.val_cast]
          have hpos_j : 0 < u.pos ⟨u.steps.length - 1 - i.1, by omega⟩ := hu.2 _
          have hiff : (u.pos ⟨u.steps.length - 1 - i.1, by omega⟩)⁻¹ ≤ r ↔
              r⁻¹ ≤ u.pos ⟨u.steps.length - 1 - i.1, by omega⟩ :=
            inv_le_comm₀ hpos_j hrpos
          change (if (u.pos ⟨u.steps.length - 1 - i.1, by omega⟩)⁻¹ ≤ r then
            -(u.diff ⟨u.steps.length - 1 - i.1, by omega⟩) else 0) =
            -(if r⁻¹ ≤ u.pos ⟨u.steps.length - 1 - i.1, by omega⟩ then
              u.diff ⟨u.steps.length - 1 - i.1, by omega⟩ else 0)
          by_cases h : r⁻¹ ≤ u.pos ⟨u.steps.length - 1 - i.1, by omega⟩
          · rw [if_pos (hiff.2 h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, neg_zero]
        rw [hsum]
        have hpart : (∑ j : u.Idx, u.diff j) =
            (∑ j : u.Idx, if u.pos j < r⁻¹ then u.diff j else 0) +
            (∑ j : u.Idx, if r⁻¹ ≤ u.pos j then u.diff j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : u.pos j < r⁻¹
          · rw [if_pos h, if_neg (not_le.2 h), add_zero]
          · rw [if_neg h, if_pos (not_lt.1 h), zero_add]
        change (u.bottom + ∑ j : u.Idx, u.diff j) + -(∑ j : u.Idx, if r⁻¹ ≤ u.pos j then u.diff j else 0) =
          u.bottom + ∑ j : u.Idx, if u.pos j < r⁻¹ then u.diff j else 0
        linarith
      rw [heq_prior]
      -- Pick `x ∈ [0, r⁻¹)` strictly above all `u.pos j < r⁻¹`, so `u.prior r⁻¹ = u.val x ≤ 0`
      let S_lt : Finset u.Idx := Finset.univ.filter fun j => u.pos j < r⁻¹
      by_cases hne : S_lt.Nonempty
      · obtain ⟨j0, hj0, hj0_max⟩ := S_lt.exists_max_image u.pos hne
        have hj0_lt : u.pos j0 < r⁻¹ := (Finset.mem_filter.1 hj0).2
        have hEq : u.prior r⁻¹ = u.val (u.pos j0) := by
          unfold Wall.prior Wall.val
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : u.pos j < r⁻¹ ↔ u.pos j ≤ u.pos j0 :=
            ⟨fun h => hj0_max j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩),
             fun h => h.trans_lt hj0_lt⟩
          simp [hiff]
        rw [hEq]
        exact hle (u.pos j0) (hu.2 j0).le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hEq : u.prior r⁻¹ = u.val 0 := by
          rw [Wall.val_zero hu]; unfold Wall.prior
          have : ∑ j : u.Idx, (if u.pos j < r⁻¹ then u.diff j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg fun h => by
              have : j ∈ S_lt := Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩
              rw [hne] at this; exact Finset.notMem_empty j this
          rw [this, add_zero]
        rw [hEq]
        exact hle 0 le_rfl
  have hflip_ge : ∀ x : ℝ, 0 ≤ x → 0 ≤ u.flip.val x := fun x hx => by
    unfold Wall.flip
    rw [Wall.val_change_eq hrv]
    linarith [hrev_le x hx]
  have hf_ends : u.flip.endsOK := by
    refine ⟨?_, ?_⟩
    · have := hflip_ge 0 le_rfl; rwa [Wall.val_zero hfv] at this
    · obtain ⟨R, hR0, hR⟩ := Wall.top_eq_val_large hfv
      rw [← hR R le_rfl]; exact hflip_ge R hR0
  exact ⟨hb0, ht0, hfv, hf_ends, hflip_ge⟩

theorem Profile.turned_valid {p : Profile} (hp : p.valid) : p.turned.valid := by
  refine ⟨fun s => Wall.valid_flip (hp.1 s.opp), fun hne => ?_⟩
  apply hp.2
  intro hnone
  apply hne
  simp [Profile.turned, hnone]

theorem Profile.turned_required_iff (p : Profile) (s : Side) :
    p.turned.required s ↔ p.required s.opp := by
  unfold Profile.required Profile.turned
  cases hp : p.one with
  | none => simp
  | some t =>
    cases t <;> cases s <;> simp [Side.opp]

theorem Profile.turned_endsOK_of_nonpos {p : Profile} (hp : p.valid) (he : p.endsOK)
    (hnp : ∀ s, p.required s → ∀ x : ℝ, 0 ≤ x → (p.wall s).val x ≤ 0) :
    p.turned.endsOK ∧ ∀ s, p.turned.required s → ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.turned.wall s).val x := by
  refine ⟨fun s hs => ?_, fun s hs x hx => ?_⟩
  · have hs' : p.required s.opp := (Profile.turned_required_iff p s).1 hs
    exact (Wall.flip_props_of_nonpos (hp.1 s.opp) (he s.opp hs') (hnp s.opp hs')).2.2.2.1
  · have hs' : p.required s.opp := (Profile.turned_required_iff p s).1 hs
    exact (Wall.flip_props_of_nonpos (hp.1 s.opp) (he s.opp hs') (hnp s.opp hs')).2.2.2.2 x hx

/-! ### Reversal of `Profile.ordinaryLaw` from `n7_2` -/

theorem reverseLaw_ordinaryLaw_eq_turned {k : ℝ} {p : Profile}
    (he : p.endsOK) (het : p.turned.endsOK)
    (h72 : IsProbabilityMeasure (p.reference k) ∧
      (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
      0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
      (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
        proportional (p.weighted k) (p.restricted k)))
    (h72t : IsProbabilityMeasure (p.turned.reference k) ∧
      (∀ᵐ c ∂p.turned.reference k, p.turned.isMiddle c ∧ 0 < p.turned.density k c) ∧
      0 < p.turned.weighted k univ ∧ proportional (reverseLaw (p.turned.weighted k)) (p.turned.turned.weighted k) ∧
      (p.turned.endsOK → p.turned.weighted k univ < ⊤ ∧ 0 < p.turned.mass k ∧
        proportional (p.turned.weighted k) (p.turned.restricted k))) :
    reverseLaw (p.ordinaryLaw k) = p.turned.ordinaryLaw k := by
  obtain ⟨_, _, hQ, _, _⟩ := ordinaryLaw_of_n7_2 he h72
  obtain ⟨_, _, hQt, _, _⟩ := ordinaryLaw_of_n7_2 het h72t
  obtain ⟨a, ha0, hprop⟩ := h72.2.2.2.1
  have ha0' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha0.ne'
  have ha_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [hQ, hQt]
  unfold Profile.Q normalize reverseLaw
  have hce_m : Measurable changeEnds :=
    measurable_map_exchange.comp N17_2Rev.continuous_rev.measurable
  have hrev_univ : (p.weighted k) univ =
      (((p.weighted k).map changeEnds) univ) := by
    rw [Measure.map_apply hce_m MeasurableSet.univ]
    rfl
  rw [Measure.map_smul]
  · rw [hrev_univ]
    change (reverseLaw (p.weighted k) univ)⁻¹ • reverseLaw (p.weighted k) = _
    rw [hprop]
    ext s hs
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl ha0') (Or.inl ha_top), mul_comm ((a : ℝ≥0∞)⁻¹),
      mul_assoc, ← mul_assoc (a : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel ha0' ha_top, one_mul]
  · exact hce_m.aemeasurable

private theorem ae_freeLeft_adj_local {k a b : ℝ} (hk : ordinary k) (ha : avoid k ≤ a) (hb : -2 < b) :
    ∀ᵐ c ∂adjLaw k a b, FreeLeft c := by
  have ha' : -2 < a := by unfold avoid at ha; linarith [hk.1]
  have hleg : (Word.adjacent a b).legal := legal_adjacent ha' hb
  have hJ : OpenReading (Word.adjacent a b) .left (Iio 0) a :=
    ⟨isOpen_Iio, isConnected_Iio, fun x hx => by
        show 0 < Side.left.sign * x; simp only [Side.sign]; linarith [show x < 0 from hx],
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h51 := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ ha
  filter_upwards [good_adjacent hk ha' hb, h51] with c hc hdis
  refine ⟨hc.1, hc.2, ?_⟩
  convert hdis using 1; ext x; simp [Side.ray, Side.sign]

private theorem ae_free_adj_local {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : avoid k ≤ b) :
    ∀ᵐ c ∂adjLaw k a b, Free c := by
  have hb' : -2 < b := by unfold avoid at hb; linarith [hk.1]
  have hleg : (Word.adjacent a b).legal := legal_adjacent ha hb'
  have hJ : OpenReading (Word.adjacent a b) .right (Ioi 0) b :=
    ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by
        show 0 < Side.right.sign * x; simp only [Side.sign]; linarith [show 0 < x from hx],
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h51 := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ hb
  filter_upwards [good_adjacent hk ha hb', h51] with c hc hdis
  refine ⟨hc.1, hc.2, ?_⟩
  convert hdis using 1; ext x; simp [Side.ray, Side.sign]

/-- When every required wall of `p` vanishes identically on `[0, ∞)` (the state after `downPass`
completes, by `n7_3`), `p.ordinaryLaw k` equals the adjacent law with redraw weights
`(p.redrawWeight k .left, p.redrawWeight k .right)`. -/
theorem ordinaryLaw_zero_eq_adjLaw {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (hzero : ∀ s, p.required s → ∀ x : ℝ, 0 ≤ x → (p.wall s).val x = 0) :
    p.ordinaryLaw k = adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right) := by
  let w0 := Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)
  have hcum : ∀ s r, 0 ≤ r → (p.actual k).cum s r = w0.cum s r := fun s r hr => by
    rw [N3_2.cum_adjacent_side _ _ s hr]
    by_cases hs : p.required s
    · rw [Profile.actual_cum_required hp k hs hr, hzero s hs r hr, add_zero]
      cases s <;> simp [Profile.redrawWeight, Side.select, hs]
    · rw [Profile.actual_cum_free k hs hr]
      cases s <;> simp [Profile.redrawWeight, Side.select, hs]
  have hchord : chordal k (p.actual k) = adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right) :=
    N14_1.chordal_eq_of_cum hk.1 (Profile.wordFor_ordered hp k id) (ordered_adj _ _) hcum
  have hwL : -2 < p.redrawWeight k .left := by
    unfold Profile.redrawWeight
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 fun hnone => h (Or.inl hnone)
  have hwR : -2 < p.redrawWeight k .right := by
    unfold Profile.redrawWeight
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 fun hnone => h (Or.inl hnone)
  have hav_ae : ∀ᵐ c ∂adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right), p.avoids c := by
    have hgood := good_adjacent hk hwL hwR
    have hL : ∀ᵐ c ∂adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right),
        p.required .left → Disjoint c.trace Side.left.physicalRay := by
      by_cases h : p.required .left
      · have hfl := ae_freeLeft_adj_local (a := p.redrawWeight k .left) hk
          (by unfold Profile.redrawWeight; rw [if_pos h]) hwR
        filter_upwards [hfl] with c hc _
        refine disjoint_left.2 fun z hz ⟨x, hxr, hxe⟩ =>
          disjoint_left.1 hc.2.2 (show realPt x ∈ c.trace from hxe.symm ▸ hz) hxr
      · exact Eventually.of_forall fun _ h' => (h h').elim
    have hR : ∀ᵐ c ∂adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right),
        p.required .right → Disjoint c.trace Side.right.physicalRay := by
      by_cases h : p.required .right
      · have hfr := ae_free_adj_local (b := p.redrawWeight k .right) hk hwL
          (by unfold Profile.redrawWeight; rw [if_pos h])
        filter_upwards [hfr] with c hc _
        refine disjoint_left.2 fun z hz ⟨x, hxr, hxe⟩ =>
          disjoint_left.1 hc.2.2 (show realPt x ∈ c.trace from hxe.symm ▸ hz) hxr
      · exact Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [hgood, hL, hR] with c hc hcL hcR
    refine ⟨hc.2.2.1, fun s hs => ?_⟩
    cases s
    · exact hcL hs
    · exact hcR hs
  have hres : p.restricted k = adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right) := by
    unfold Profile.restricted
    rw [hchord]
    exact Measure.restrict_eq_self_of_ae_mem hav_ae
  haveI : IsProbabilityMeasure (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  unfold Profile.ordinaryLaw normalize
  rw [hres, measure_univ, inv_one, one_smul]

end IGBlueprint.Lib.N7_4
