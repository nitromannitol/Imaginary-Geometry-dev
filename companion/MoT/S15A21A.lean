import IGBlueprint.Lib.N72_7FinAcs
import IGBlueprint.Lib.ReadUpGen
import MoT.Sk15Def

/-!
# 15.A21, the change of the target

`chordal_point_one`: the chord with the forces `w-2` at `0+` and `-4` at `1` is the image under `z ↦ z/(1+z)` of the complete chord of `armWord`
(forces `w-2` at `0+`, `k-w` at `-1`). The library coupling `target_ready` makes the image a beginning of the first chord. It ends at `1`, and
the first chord is at `1` only at its end (`ae_trace_ne_bad_and_marks`: the weight up to `1` is `w-6 ≤ -2`), so it is the whole chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A21

open MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {γ w : ℝ}

theorem flowing_sq (hγ : γ ∈ Ioo 0 2) : flowing (γ ^ 2) :=
  ⟨by have := hγ.1; positivity, by have := hγ.1; have := hγ.2; nlinarith⟩

theorem cum_arm_left (γ w r : ℝ) : (armWord γ w).cum .left r = if 1 ≤ r then γ ^ 2 - w else 0 := by
  show (∑ i : Fin 1, if |(([(-1, γ ^ 2 - w)] : Marks).get i).1| ≤ r then (([(-1, γ ^ 2 - w)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; simp

theorem cum_arm_right (γ w : ℝ) {r : ℝ} (hr : 0 ≤ r) : (armWord γ w).cum .right r = w - 2 := by
  show (∑ i : Fin 1, if |(([(0, w - 2)] : Marks).get i).1| ≤ r then (([(0, w - 2)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; simp [hr]

theorem arm_ordered (γ w : ℝ) : (armWord γ w).ordered := by
  refine ⟨fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_, fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; show (-1 : ℝ) ≤ 0; norm_num
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)

theorem arm_legal (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : (armWord γ w).legal := by
  refine ⟨arm_ordered γ w, fun s r hr => ?_⟩
  cases s
  · rw [cum_arm_left]; split_ifs <;> linarith
  · rw [cum_arm_right γ w hr]; linarith

theorem point_ordered (w : ℝ) {x : ℝ} (hx : 0 < x) : (pointWord w x).ordered := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun (i j : Fin 2) h => ?_, fun (i : Fin 2) => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact le_refl (0 : ℝ)
    · exact hx.le
    · exact absurd h (Nat.not_succ_le_zero 0)
    · exact le_refl x
  · fin_cases i
    · exact le_refl (0 : ℝ)
    · exact hx.le

theorem cum_point_left (w x r : ℝ) : (pointWord w x).cum .left r = 0 := Finset.sum_empty

theorem cum_point_right (w x : ℝ) {r : ℝ} (hr : 0 ≤ r) : (pointWord w x).cum .right r = w - 2 + if |x| ≤ r then -4 else 0 := by
  show (∑ i : Fin 2, if |(([(0, w - 2), (x, -4)] : Marks).get i).1| ≤ r then (([(0, w - 2), (x, -4)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_two]
  simp [hr]

theorem point_ready (hw : 0 < w) {x : ℝ} (hx : 0 < x) : (pointWord w x).ready := by
  refine N61_1.ready_of (point_ordered w hx) fun s => ?_
  cases s
  · rw [cum_point_left]; norm_num
  · rw [cum_point_right w x le_rfl, ite_eq_right (not_le.2 (abs_pos.2 hx.ne'))]; linarith

/-- Seen from the target `1`, the word of the point `1` is the word of the arm. -/
theorem retarget_point (γ w : ℝ) : (pointWord w 1).retarget (γ ^ 2) 1 = armWord γ w := by
  have h1 : (pointWord w 1).total .left = 0 := Finset.sum_empty
  have h2 : (pointWord w 1).total .right = w - 2 + -4 := by
    show (∑ i : Fin 2, (([(0, w - 2), (1, -4)] : Marks).get i).2) = _
    rw [Fin.sum_univ_two]; rfl
  have e : (pointWord w 1).balance (γ ^ 2) = γ ^ 2 - w := by unfold Word.balance; rw [h1, h2]; ring
  unfold Word.retarget Word.positiveTarget
  rw [ite_eq_left one_pos, e]
  simp [pointWord, armWord]

theorem point_wdil (w : ℝ) {x : ℝ} : pointWord w x = N61_1.wdil x (pointWord w 1) := by
  simp [N61_1.wdil, pointWord]

/-- The path of the point word is at `1` only at its end. -/
theorem ae_not_before (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ q ∂coupled (γ ^ 2) (pointWord w 1), ∀ t ∈ Ioo (0 : ℝ) 1, q.1.path.run t ≠ realPt 1 := by
  have hk := flowing_sq hγ
  filter_upwards [N7_4.ae_trace_ne_bad_and_marks ⟨hk.1, hk.2.le⟩ (point_ready hw one_pos) .right] with q hq t ht e
  have h1 := (hq t ht 1 (by show 0 < (1 : ℝ) * 1; norm_num) e).1
  rw [cum_point_right w 1 (abs_nonneg _), ite_eq_left le_rfl] at h1
  linarith [hk.2]

/-- **A simple path `D` from `0` to `∞` off `(-∞,-1]`, all of whose images are beginnings of `G`, has the image `G`.** -/
theorem whole {D G : Curve} (hD : D.Simple) (h1 : D.run 1 = pole) (hoff : ∀ y ≤ (-1 : ℝ), realPt y ∉ D.trace)
    (hG0 : G.run 0 = pt 0) (hG : ∀ t ∈ Ioo (0 : ℝ) 1, G.run t ≠ realPt 1)
    (h : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, D.run t ≠ pole ∧ ∀ y : ℝ, D.run t = realPt y → 0 < (1 : ℝ) * (y + 1)) →
      ((D.part 0 T).map (targetMap 1)).Prefix G) : D.map (targetMap 1) = G := by
  have hF : Continuous (targetMap 1) := N33_1Fin.continuous_targetMap one_ne_zero
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have key : Ico (0 : ℝ) 1 ⊆ {T : ℝ | ((D.part 0 T).map (targetMap 1)).Prefix G} := fun T hT => by
    refine h T ⟨hT.1, hT.2.le⟩ fun t ht => ?_
    have ht1 : t < 1 := ht.2.trans_lt hT.2
    refine ⟨fun e => ht1.ne (hD ⟨ht.1, ht1.le⟩ I1 (e.trans h1.symm)), fun y hy => ?_⟩
    by_contra hn
    exact hoff y (by linarith) ⟨t, ⟨ht.1, ht1.le⟩, hy⟩
  have hcl : IsClosed {T : ℝ | ((D.part 0 T).map (targetMap 1)).Prefix G} :=
    (N72_2Fin.Leg.isClosed_prefix G).preimage ((N17_2Chart.continuous_mapCurve hF).comp (N5_4.continuous_prefix D))
  have h2 := closure_minimal key hcl
  rw [closure_Ico zero_ne_one] at h2
  have h3 : ((D.part 0 1).map (targetMap 1)).Prefix G := h2 I1
  rw [N1_1.part_zero_one] at h3
  obtain ⟨τ, hτ, e⟩ := h3
  have h4 : G.run τ = realPt 1 := by
    rw [← N1_1J.part_finish G 0 τ, e, N6_3Fin.map_finish_of hF, show D.finish = pole from h1]; rfl
  rcases hτ.1.eq_or_lt with h5 | h5
  · rw [← h5, hG0] at h4
    exact absurd (OnePoint.coe_injective h4) (by simp)
  rcases hτ.2.lt_or_eq with h6 | h6
  · exact absurd h4 (hG τ ⟨h5, h6⟩)
  · rw [← e, h6, N1_1.part_zero_one]

theorem coupled_snd {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) : (coupled k v).map Prod.snd = v.field k := by
  rw [← N37_3.paired_snd hk hv]
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N4_5K.aem_pair hk hv)]
  rfl

theorem chordal_eq {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) : (v.field k).map (graphPath k v) = chordal k v := by
  have hG := N15_6.fieldGraph_graphPath hk hv
  rw [← N37_3.paired_snd hk hv, ← N15_6.paired_fst hk hv, Measure.map_map hG.1 measurable_snd]
  exact Measure.map_congr hG.2

/-- The facts on the arm. -/
theorem arm_facts (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ c ∂chordal (γ ^ 2) (armWord γ w), c.Simple ∧ c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half ∧
      ∀ y ≤ (-1 : ℝ), realPt y ∉ c.trace := by
  have hk := flowing_sq hγ
  have hk' : ordinary (γ ^ 2) := ⟨hk.1, hk.2.le⟩
  have ha := arm_legal hw hw'
  have h1 : ∀ r, 0 ≤ r → avoid (γ ^ 2) ≤ (armWord γ w).cum .left r := fun r _ => by
    rw [cum_arm_left]; unfold avoid; split_ifs <;> linarith [hk.2]
  filter_upwards [R11w.Redrawn.ae_chord_up hk' ha, N14_1.ae_avoid_full_of_threshold hk' ha .left h1] with c ⟨h2, h3, _⟩ h4
  refine ⟨h2, h3.1, h3.2.1, h3.2.2, fun y hy hc => disjoint_left.1 h4 hc ?_⟩
  show 0 < (-1 : ℝ) * y
  linarith

/-- **15.A21, the change of the target at the point `1`.** -/
theorem chordal_point_one (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    chordal (γ ^ 2) (pointWord w 1) = (chordal (γ ^ 2) (armWord γ w)).map fun c => c.map (targetMap 1) := by
  have hk := flowing_sq hγ
  have ho := point_ordered w one_pos
  have ha := arm_legal hw hw'
  have hF : Continuous (targetMap 1) := N33_1Fin.continuous_targetMap one_ne_zero
  have hT := N33_1FinBd.measurable_targetField (K := γ ^ 2) (one_ne_zero (α := ℝ))
  have hv := retarget_point γ w
  have h1 := N72_7Fin.Fot.target_ready hk.1 (point_ready hw one_pos) one_ne_zero (by rw [hv]; exact N5_2.ready_of_legal ha)
  rw [hv] at h1
  have hlaw := N49_3Fin.target_law hk.1 ho (one_ne_zero (α := ℝ))
  rw [hv] at hlaw
  have mA := (N15_6.fieldGraph_graphPath hk.1 ha.1).1
  have mG := (N15_6.fieldGraph_graphPath hk.1 ho).1
  have h2 := arm_facts hγ hw hw'
  rw [← chordal_eq hk.1 ha.1] at h2
  have h2 := ae_of_ae_map mA.aemeasurable h2
  rw [← hlaw] at h2
  have h2 := ae_of_ae_map hT.aemeasurable h2
  have h3 := N5_4.ae_graph_geom hk.1 ho
  have h4 := h1.and (h2.and h3)
  rw [← coupled_snd hk.1 ho] at h4
  have h4 := ae_of_ae_map measurable_snd.aemeasurable h4
  have h5 : ∀ᵐ q ∂coupled (γ ^ 2) (pointWord w 1), graphPath (γ ^ 2) (pointWord w 1) q.2 = q.1.path :=
    ae_of_ae_map (N4_5K.aem_pair hk.1 ho) (N15_6.fieldGraph_graphPath hk.1 ho).2
  have key : ∀ᵐ q ∂coupled (γ ^ 2) (pointWord w 1),
      graphPath (γ ^ 2) (pointWord w 1) q.2 = (graphPath (γ ^ 2) (armWord γ w) (targetField (γ ^ 2) 1 q.2)).map (targetMap 1) := by
    filter_upwards [h4, h5, ae_not_before hγ hw hw'] with q ⟨a1, ⟨b1, _, b3, _, b5⟩, c1, _⟩ a2 a3
    refine (whole b1 b3 b5 c1 (fun t ht => ?_) a1).symm
    rw [a2]; exact a3 t ht
  have mF : Measurable fun c : Curve => c.map (targetMap 1) := N61_1.measurable_cmap hF
  rw [← chordal_eq hk.1 ho, ← chordal_eq hk.1 ha.1, ← hlaw, ← coupled_snd hk.1 ho, Measure.map_map hT measurable_snd,
    Measure.map_map mA (hT.comp measurable_snd), Measure.map_map mF (mA.comp (hT.comp measurable_snd)), Measure.map_map mG measurable_snd]
  exact Measure.map_congr key

end MoT.S15A21
