import IGBlueprint.Lib.N6_4Compare
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N15_5PlaneArms

/-!
# Node 15.7 (board draft): strict positive probability of missing a compact real interval

Uses C2's verified published `N6_4.chordal_map_ac` with the identity `MatchChart` and
`N6_4.ae_miss_Icc` to prove strictly (standard axioms only, zero open `n6_4` dependency!) that
for every `flowing k`, `-2 < a`, `-2 < b`, and `0 < x₁ < x₂`:
  `0 < adjLaw k a b {c : Curve | Disjoint c.realTrace (Icc x₁ x₂)}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_4 IGBlueprint.Lib.N15_5

/-- Auxiliary word matching `Word.adjacent ρL ρR` outside `[-x₂, -x₁]` with cumulative `0` on
`(-x₂, -x₁)`. -/
def zeroIntervalWord (ρL ρR x₁ x₂ : ℝ) : Word :=
  ⟨[(0, ρL), (-x₁, -ρL), (-x₂, ρL)], [(0, ρR)]⟩

theorem zeroIntervalWord_ordered {ρL ρR x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    (zeroIntervalWord ρL ρR x₁ x₂).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [zeroIntervalWord, Word.xL] at hij ⊢ <;> linarith
  · intro i
    fin_cases i <;> simp [zeroIntervalWord, Word.xL] <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [zeroIntervalWord, Word.xR]
  · intro i
    fin_cases i; simp [zeroIntervalWord, Word.xR]

theorem zeroIntervalWord_cum_right (ρL ρR x₁ x₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (zeroIntervalWord ρL ρR x₁ x₂).cum .right r = ρR := by
  change (∑ i : Fin 1, if |([(0, ρR)].get i).1| ≤ r then ([(0, ρR)].get i).2 else 0) = ρR
  rw [Fin.sum_univ_one]
  simp [hr]

theorem zeroIntervalWord_cum_left {ρL ρR x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    {r : ℝ} (hr : 0 ≤ r) :
    (zeroIntervalWord ρL ρR x₁ x₂).cum .left r =
      if r < x₁ then ρL else if r < x₂ then 0 else ρL := by
  have hx₂ : 0 < x₂ := hx₁.trans hx
  change (∑ i : Fin 3,
      if |([(0, ρL), (-x₁, -ρL), (-x₂, ρL)].get i).1| ≤ r
      then ([(0, ρL), (-x₁, -ρL), (-x₂, ρL)].get i).2 else 0) = _
  rw [Fin.sum_univ_three]
  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getElem_cons_zero, List.getElem_cons_succ, abs_zero, abs_neg,
    abs_of_pos hx₁, abs_of_pos hx₂, ite_eq_left hr]
  by_cases h1 : r < x₁
  · have h2 : r < x₂ := h1.trans hx
    rw [if_pos h1, if_neg (not_le.2 h1), if_neg (not_le.2 h2)]; ring
  · rw [if_neg h1, if_pos (not_lt.1 h1)]
    by_cases h2 : r < x₂
    · rw [if_pos h2, if_neg (not_le.2 h2)]; ring
    · rw [if_neg h2, if_pos (not_lt.1 h2)]; ring

theorem zeroIntervalWord_legal {ρL ρR x₁ x₂ : ℝ} (hL : -2 < ρL) (hR : -2 < ρR)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    (zeroIntervalWord ρL ρR x₁ x₂).legal := by
  refine ⟨zeroIntervalWord_ordered hx₁ hx, fun s r hr => ?_⟩
  cases s with
  | left =>
    rw [zeroIntervalWord_cum_left hx₁ hx hr]
    split_ifs <;> linarith
  | right =>
    rw [zeroIntervalWord_cum_right ρL ρR x₁ x₂ hr]
    exact hR

/-- Identity `MatchChart` between `zeroIntervalWord ρL ρR x₁ x₂` and `Word.adjacent ρL ρR`
off `[-x₂, -x₁]`. -/
def idMatchChart {ρL ρR x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    MatchChart (zeroIntervalWord ρL ρR x₁ x₂) (Word.adjacent ρL ρR) where
  Φ := id
  f := id
  a := fun _ => 0
  W := hWin
  I := (Icc (-x₂) (-x₁))ᶜ
  W_sub := subset_rfl
  I_open := isClosed_Icc.isOpen_compl
  collar := fun x _ => ⟨1, one_pos, fun z _ hz => hz⟩
  Φ_pt := fun _ _ => rfl
  cont := continuousOn_id
  inj := injOn_id _
  diff := differentiableOn_id
  maps := mapsTo_id _
  real := fun _ _ => Complex.ofReal_im _
  mono := fun _ _ _ _ h => by simpa using h
  lift := ⟨continuousOn_const, fun _ _ => by simp [ArgOf, deriv_id', cis]⟩
  arg_lim := fun _ _ => tendsto_const_nhds
  side := fun _ _ _ h => by simpa using h
  marks := fun x _ hxnv hxw => by
    simp only [id_eq, Complex.ofReal_re, N6_3Nest.adj_marks, mem_singleton_iff] at hxw
    subst hxw
    exact hxnv (mem_insert 0 _)
  cum := fun x hxI s hxs => by
    simp only [id_eq, Complex.ofReal_re]
    have hx0 : 0 ≤ |x| := abs_nonneg x
    rw [N3_2.cum_adjacent_side ρL ρR s hx0]
    cases s with
    | right =>
      exact zeroIntervalWord_cum_right ρL ρR x₁ x₂ hx0
    | left =>
      have hxneg : x < 0 := by simpa [Side.ray, Side.sign] using hxs
      rw [zeroIntervalWord_cum_left hx₁ hx hx0, abs_of_neg hxneg]
      by_cases h1 : -x < x₁
      · rw [if_pos h1]; rfl
      · rw [if_neg h1]
        have h2 : ¬ (-x < x₂) := fun hlt => hxI ⟨by linarith, by linarith⟩
        rw [if_neg h2]; rfl

theorem positive_miss_Icc_left_adj {k ρL ρR x₁ x₂ : ℝ} (hk : flowing k)
    (hL : -2 < ρL) (hR : -2 < ρR) (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    0 < adjLaw k ρL ρR {c : Curve | Disjoint c.realTrace (Icc (-x₂) (-x₁))} := by
  let v := zeroIntervalWord ρL ρR x₁ x₂
  let w := Word.adjacent ρL ρR
  have hv : v.legal := zeroIntervalWord_legal hL hR hx₁ hx
  have hw : w.legal := legal_adjacent hL hR
  have hvr : v.ready := N5_2.ready_of_legal hv
  have hwr : w.ready := N5_2.ready_of_legal hw
  have h41 : N4_6.Launch41 k := fun N A1 B1 hN hA1 hB1 hAB => by
    have hE := N4_1.experiment_equiv_actual_record hk.1 hN hA1 hB1 hAB
    exact ⟨hE, N4_1.agreement_common hk.1 hN hA1 hB1 hE⟩
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have ha_mem : -x₂ ∈ v.marks := by
    refine mem_insert_of_mem _ (Or.inl ⟨⟨2, by simp [v, zeroIntervalWord]⟩, rfl⟩)
  have hb_mem : -x₁ ∈ v.marks := by
    refine mem_insert_of_mem _ (Or.inl ⟨⟨1, by simp [v, zeroIntervalWord]⟩, rfl⟩)
  have hcum0 : ∀ x ∈ Ioo (-x₂) (-x₁), v.cum .left |x| = 0 := fun x hxI => by
    have hxneg : x < 0 := hxI.2.trans (neg_lt_zero.2 hx₁)
    rw [zeroIntervalWord_cum_left hx₁ hx (abs_nonneg x), abs_of_neg hxneg,
      if_neg (by linarith [hxI.2]), if_pos (by linarith [hxI.1])]
  have hcL : ∀ m ∈ v.left, -x₂ ≤ m.1 := by
    intro m hm
    simp only [v, zeroIntervalWord, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> dsimp <;> linarith
  have hac := chordal_map_ac hko h41 hv hw hvr hwr
    (fun s => by
      cases s with
      | left =>
        rw [zeroIntervalWord_cum_left hx₁ hx le_rfl, ite_eq_left hx₁,
          N3_2.cum_adjacent_side ρL ρR .left le_rfl]; rfl
      | right =>
        rw [zeroIntervalWord_cum_right ρL ρR x₁ x₂ le_rfl,
          N3_2.cum_adjacent_side ρL ρR .right le_rfl]; rfl)
    (idMatchChart hx₁ hx) rfl rfl continuousOn_id (fun _ hz => hz)
    (neg_lt_neg hx) (neg_lt_zero.2 hx₁) ha_mem hb_mem hcum0 hcL
    (fun _ hx => hx) (R0 := 0) (B := 0) (fun _ _ _ => by simp [idMatchChart])
    (fun K _ hK => by
      obtain ⟨R1, hR1⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨max R1 0 + 1, fun ζ _ hζ hKζ => by
        have := hR1 hKζ
        rw [Metric.mem_closedBall, dist_zero_right] at this
        have hle1 : ‖ζ‖ ≤ max R1 0 := this.trans (le_max_left R1 0)
        linarith⟩)
  have hmap_id : (chordal k v).map (fun c : Curve => c.map (idMatchChart (ρL := ρL) (ρR := ρR) hx₁ hx).Φ) = chordal k v := by
    have : (fun c : Curve => c.map (idMatchChart (ρL := ρL) (ρR := ρR) hx₁ hx).Φ) = id := funext fun c => N1_1.map_id c
    rw [this, Measure.map_id]
  rw [hmap_id] at hac
  have hmiss := ae_miss_Icc hko hv hvr (neg_lt_neg hx) (neg_lt_zero.2 hx₁) ha_mem hb_mem hcum0
  haveI : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  by_contra hzero
  have hw0 : adjLaw k ρL ρR {c : Curve | Disjoint c.realTrace (Icc (-x₂) (-x₁))} = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hzero)
  have hv0 : chordal k v {c : Curve | Disjoint c.realTrace (Icc (-x₂) (-x₁))} = 0 := hac hw0
  have hae0 : ∀ᵐ c ∂chordal k v, ¬ Disjoint c.realTrace (Icc (-x₂) (-x₁)) :=
    measure_eq_zero_iff_ae_notMem.1 hv0
  have hcontra : ∀ᵐ c ∂chordal k v, False := by
    filter_upwards [hmiss, hae0] with c h1 h2
    exact h2 h1
  have huniv0 : chordal k v univ = 0 := by simpa using ae_iff.1 hcontra
  rw [measure_univ] at huniv0
  exact one_ne_zero huniv0

/-- Strict positive probability of missing any compact positive real interval `[x₁, x₂] ⊆ (0, ∞)`
under `adjLaw k a b` (for all `flowing k`, `-2 < a`, `-2 < b`). -/
theorem positive_miss_Icc_right_adj {k a b x₁ x₂ : ℝ} (hk : flowing k)
    (ha : -2 < a) (hb : -2 < b) (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    0 < adjLaw k a b {c : Curve | Disjoint c.realTrace (Icc x₁ x₂)} := by
  have hL := positive_miss_Icc_left_adj hk hb ha hx₁ hx
  have hmir : adjLaw k a b = (adjLaw k b a).map (fun c => c.map mirror) :=
    (N3_2.adj_mirror k a b hk.1).symm
  rw [hmir]
  have hpre : (fun c : Curve => c.map mirror) ⁻¹'
      {c : Curve | Disjoint c.realTrace (Icc x₁ x₂)} =
      {c : Curve | Disjoint c.realTrace (Icc (-x₂) (-x₁))} := by
    ext c
    simp only [mem_preimage, mem_ofPred_eq, Set.disjoint_left]
    constructor
    · intro h y hy hyI
      have hmy : -y ∈ (c.map mirror).realTrace := by
        change realPt (-y) ∈ (c.map mirror).trace
        rw [← mirror_real y, mirror_trace_iff]; exact hy
      exact h hmy ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
    · intro h y hy hyI
      have hmy : -y ∈ c.realTrace := by
        change realPt (-y) ∈ c.trace
        rw [← mirror_trace_iff, mirror_real (-y), neg_neg]
        exact hy
      exact h hmy ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
  have hle : (adjLaw k b a) {c : Curve | Disjoint c.realTrace (Icc (-x₂) (-x₁))} ≤
      ((adjLaw k b a).map (fun c => c.map mirror)) {c : Curve | Disjoint c.realTrace (Icc x₁ x₂)} := by
    rw [← hpre]
    exact Measure.le_map_apply measurable_map_mirror.aemeasurable _
  exact hL.trans_le hle

end IGBlueprint.Lib.N15_7
