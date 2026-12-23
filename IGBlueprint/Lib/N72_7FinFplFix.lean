import IGBlueprint.Lib.N72_7FinFplSub
import IGBlueprint.Lib.N72_7FinFtuAsm
import IGBlueprint.Lib.N69_4FinSeeWor
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N40_4FinFbs
import IGBlueprint.Lib.N53_2FinTra

/-!
# Node 72.7, `PairStep`: two fixed words, the points of the strands

`tf_eq`: the change of the field is the change of the target followed by a dilation. `sub_of_prefix` (not random): the comparison of the curves gives the comparison
of the strands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu
open IGBlueprint.Lib.N61_1 (wdil)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {k e κ : ℝ} {a a' : Stage} {v v' w w' : Word}

theorem mul_H (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : (κ : ℂ) * z ∈ H := by
  show 0 < ((κ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hκ hz

theorem tf_eq (he : 0 < e) (hκ : 0 < κ) (h : HField) : tf e κ k h = dilField (inv_pos.2 hκ) (targetField k e h) := by
  rw [ExtWangWuLevel.dilField_eq_pull, ExtWangWuLevel.pull_congr (m' := fun z => κ * z) (fun z _ => by simp [mul_comm])]
  unfold ExtWangWuLevel.pull targetField tf coordField
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := N44_2Fin.psi e) (g := fun z => κ * z)
    (a := fun z => -chi k * targetArgument e z) (b := fun _ => 0) (fun z hz => (N44_2Fin.psi_deriv (N44_2Fin.H_ne' hz)).differentiableAt.differentiableWithinAt)
    (fun z hz y hy h => N44_2Fin.psi_inj he.ne' (N44_2Fin.H_ne' hz) (N44_2Fin.H_ne' hy) h) (fun z hz => N44_2Fin.psi_H he.ne' hz)
    (continuousOn_const.mul N33_1FinBd.cont_targetArgument) (by fun_prop)
    (fun z _ y _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hκ.ne') h) (fun z hz => mul_H hκ hz) continuousOn_const h
  simp only [add_zero] at h1
  exact h1.symm

/-- **From the curves to the strands.** -/
theorem sub_of_prefix (he : 0 < e) (hκ : 0 < κ) (ha : a.generated) (ha' : a'.generated) {c : Curve} (hc : a'.path = c.map (dilation κ⁻¹))
    (h : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, c.run t ≠ pole ∧ ∀ y : ℝ, c.run t = realPt y → 0 < e * (y + e)) → ((c.part 0 T).map (targetMap e)).Prefix a.path) :
    Sub e κ a a' := by
  intro t ht hg
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (N4_3Start.fromTime_continuousOn ha')
  change N17_3Fin.Clocked a'.path a'.fromTime φ at hφ
  have hDc : Continuous (dilation κ⁻¹) := N61_1.continuous_dilation (inv_ne_zero hκ.ne')
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun (hDc.comp (N17_2Window.continuous_run c)).continuousOn
  rw [← N17_3Fin.map_fun, ← hc] at hψ
  have hback : ∀ s ∈ unitInterval, ∀ x ∈ unitInterval, ψ s = φ x → c.run s = dilation κ (a'.fromTime x) := fun s hs x hx hsx => by
    rw [← hφ.run x hx, ← hsx, hψ.run s hs]
    show _ = (dilation κ ∘ dilation κ⁻¹) (c.run s)
    rw [ExtWangWuLevel.dilation_comp, mul_inv_cancel₀ hκ.ne']
    generalize c.run s = q
    cases q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt z = pt _; simp
  set u : ℝ := t / (1 + t) with hu
  have h1t : (0 : ℝ) < 1 + t := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one h1t]; linarith
  have huI : u ∈ unitInterval := ⟨by positivity, hu1.le⟩
  have hft : ∀ x ∈ unitInterval, x ≤ u → ∃ r ≤ t, a'.fromTime x = pt (a'.η r) := fun x hx hxu => by
    refine ⟨(x / (1 - x)).toNNReal, ?_, ite_eq_left (hxu.trans_lt hu1)⟩
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by linarith)]
    have h2 : x * (1 + t) ≤ t := by rwa [hu, le_div_iff₀ h1t] at hxu
    linarith
  have hfu : a'.fromTime u = pt (a'.η t) := by
    show (if u < 1 then _ else _) = _
    rw [ite_eq_left hu1]
    congr 2
    have h2 : u / (1 - u) = t := by rw [hu]; field_simp; ring
    rw [h2, Real.toNNReal_coe]
  obtain ⟨s, hs, hsu⟩ := hψ.surj (hφ.maps huI)
  have h3 := h s hs fun r hr => by
    have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans hs.2⟩
    obtain ⟨x, hx, hxr⟩ := hφ.surj (hψ.maps hrI)
    obtain ⟨x', hx', hxu, hxr'⟩ : ∃ x' ∈ unitInterval, x' ≤ u ∧ φ x' = ψ r := by
      rcases le_total x u with h4 | h4
      · exact ⟨x, hx, h4, hxr⟩
      · exact ⟨u, huI, le_rfl, le_antisymm ((hφ.mono huI hx h4).trans hxr.le) ((hψ.mono hrI hs hr.2).trans hsu.le)⟩
    obtain ⟨q, hq, hq'⟩ := hft x' hx' hxu
    have h5 : c.run r = pt (κ * a'.η q) := by rw [hback r hrI x' hx' hxr'.symm, hq']; rfl
    refine ⟨by rw [h5]; exact OnePoint.coe_ne_infty _, fun y hy => ?_⟩
    rw [h5] at hy
    have h6 : (κ : ℂ) * a'.η q = y := OnePoint.coe_injective hy
    have h7 := hg q hq
    have h8 : κ * (a'.η q).re = y := by have := congrArg Complex.re h6; simpa using this
    have h9 : (a'.η q).im = 0 := by have := congrArg Complex.im h6; simpa [hκ.ne'] using this
    unfold Gd at h7
    rw [h9, h8, abs_zero] at h7
    exact mul_pos he (by rcases lt_max_iff.1 h7 with h | h <;> linarith)
  have h4 : c.run s = pt (κ * a'.η t) := by rw [hback s hs u huI hsu, hfu]; rfl
  have hTc : Continuous (targetMap e) := N33_1Fin.continuous_targetMap he.ne'
  refine (mem_trace_iff ha).1 (N72_2Fin.Leg.trace_mono h3 ?_)
  rw [N53_2Fin.trace_map_on hTc.continuousOn, N15_1.trace_part c le_rfl hs.1 hs.2]
  exact ⟨_, ⟨s, ⟨hs.1, le_rfl⟩, h4⟩, mv_pt ((hg t le_rfl).ne hκ)⟩

/-! ### The words and the laws -/

/-- The word with the target `e`, dilated. -/
def dw (e κ k : ℝ) (w : Word) : Word := wdil κ⁻¹ (w.retarget k e)

theorem retarget_ord (he : 0 < e) (hw : w.ordered) : (w.retarget k e).ordered := by
  unfold Word.retarget
  rw [ite_eq_left he]; exact N35_3.positive_ordered hw k he

theorem dw_ord (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) : (dw e κ k w).ordered := N61_1.ordered_wdil (inv_pos.2 hκ) (retarget_ord he hw)

theorem dw_heights (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) (h : Hr k e κ w w') :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, w'.heights k y = (dw e κ k w).heights k y := by
  obtain ⟨E, hE, h1⟩ := h
  obtain ⟨S, hS, h2⟩ := N33_1FinBd.heights_retarget (K := k) hw hk he.ne' (fun h => absurd h (not_lt.2 he.le))
  refine ⟨E ∪ (fun y => κ * y) ⁻¹' S, hE.union (hS.preimage fun a _ b _ h => mul_left_cancel₀ hκ.ne' h), fun y hy => ?_⟩
  unfold dw
  rw [N7_4Fin.heights_wdil (inv_pos.2 hκ), inv_inv, h1 y fun h => hy (Or.inl h), h2 _ fun h => hy (Or.inr h)]
  unfold mr N33_1FinBd.turnAt
  rw [ite_eq_right (not_lt.2 he.le), add_comm (κ * y) e]
  split_ifs <;> ring

theorem dw_paired (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) (hw' : w'.ordered) (h : Hr k e κ w w') : paired k w' = paired k (dw e κ k w) := by
  obtain ⟨S, hS, h1⟩ := dw_heights hk he hκ hw h
  exact N33_1FinBd.paired_eq_of_heights hk hw' (dw_ord he hκ hw) hS h1

theorem retarget_ready (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) (hw' : w'.ready) (h : Hr k e κ w w') : (w.retarget k e).ready := by
  obtain ⟨S, hS, h1⟩ := dw_heights hk he hκ hw h
  refine ready_iff.2 ⟨retarget_ord he hw, fun s => ?_⟩
  rw [← N61_1.cum_wdil_zero (inv_pos.2 hκ)]
  show -2 < (dw e κ k w).cum s 0
  rw [← N8_2Fin.cum_of_heights hk hw'.1 (dw_ord he hκ hw) hS h1 s le_rfl]
  exact (ready_iff.1 hw').2 s

theorem measurable_tf (he : 0 < e) (hκ : 0 < κ) : Measurable (tf e κ k) := by
  rw [show tf e κ k = dilField (inv_pos.2 hκ) ∘ targetField k e from funext fun h => tf_eq he hκ h]
  exact (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _).comp (N33_1FinBd.measurable_targetField he.ne')

/-- The dilated path of a dilated field. -/
theorem graph_dil (hk : 0 < k) (hv : v.ordered) {c : ℝ} (hc : 0 < c) :
    (v.field k).map (dilField hc) = (wdil c v).field k ∧ ∀ᵐ f ∂v.field k, graphPath k (wdil c v) (dilField hc f) = (graphPath k v f).map (dilation c) := by
  have h0 := ExtWangWuLevel.paired_dil hk hv hc
  have hD : Measurable (fun p : Curve × HField => (p.1.map (dilation c), dilField hc p.2)) :=
    ((N61_1.measurable_cmap (N61_1.continuous_dilation hc.ne')).comp measurable_fst).prodMk
      ((InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _).comp measurable_snd)
  constructor
  · rw [← N37_3.paired_snd hk hv, ← N37_3.paired_snd hk (N61_1.ordered_wdil hc hv), ← h0, Measure.map_map measurable_snd hD,
      Measure.map_map (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _) measurable_snd]
    rfl
  · obtain ⟨-, h1⟩ := N15_6.fieldGraph_graphPath hk hv
    obtain ⟨-, h2⟩ := N15_6.fieldGraph_graphPath hk (N61_1.ordered_wdil hc hv)
    rw [← h0] at h2
    have h3 := ae_of_ae_map hD.aemeasurable h2
    have h4 : ∀ᵐ p ∂paired k v, graphPath k (wdil c v) (dilField hc p.2) = (graphPath k v p.2).map (dilation c) := by
      filter_upwards [h1, h3] with p a b
      rw [b, a]
    rw [← N37_3.paired_snd hk hv]
    have m1 := (N15_6.fieldGraph_graphPath hk hv).1
    have m2 := (N15_6.fieldGraph_graphPath hk (N61_1.ordered_wdil hc hv)).1
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (m2.comp (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _))
      ((N61_1.measurable_cmap (N61_1.continuous_dilation hc.ne')).comp m1))).2 h4

theorem tf_law (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) (hw' : w'.ordered) (h : Hr k e κ w w') : (w.field k).map (tf e κ k) = w'.field k := by
  rw [show tf e κ k = dilField (inv_pos.2 hκ) ∘ targetField k e from funext fun h => tf_eq he hκ h,
    ← Measure.map_map (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _) (N33_1FinBd.measurable_targetField he.ne'), N49_3Fin.target_law hk hw he.ne',
    (graph_dil hk (retarget_ord he hw) (inv_pos.2 hκ)).1, ← N37_3.paired_snd hk hw', dw_paired hk he hκ hw hw' h, N37_3.paired_snd hk (dw_ord he hκ hw)]
  rfl

/-- **Two fixed words: the points of the strands.** -/
theorem ae_sub (hk : flowing k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ready) (hw' : w'.ready) (h : Hr k e κ w w') :
    ∀ᵐ g ∂w.field k, Sub e κ (sampleStage (k, w, g)) (sampleStage (k, w', tf e κ k g)) := by
  have hv := retarget_ready hk.1 he hκ hw.1 hw' h
  have hT := N33_1FinBd.measurable_targetField (K := k) he.ne'
  have h1 := Fot.target_ready hk.1 hw he.ne' hv
  have h2 := (graph_dil hk.1 hv.1 (inv_pos.2 hκ)).2
  rw [← N49_3Fin.target_law hk.1 hw.1 he.ne'] at h2
  have h3 := N40_4Fin.smp_graph hk hw'
  have h4 := ae_fn hk hw'
  rw [← tf_law hk.1 he hκ hw.1 hw'.1 h] at h3 h4
  have hm := (measurable_tf (k := k) he hκ).aemeasurable (μ := w.field k)
  have hg : graphPath k w' = graphPath k (dw e κ k w) := by
    unfold graphPath FieldGraph; rw [dw_paired hk.1 he hκ hw.1 hw'.1 h]
  filter_upwards [h1, ae_of_ae_map hT.aemeasurable h2, ae_of_ae_map hm h3, ae_of_ae_map hm h4, N40_4Fin.smp_graph hk hw, ae_fn hk hw] with g g1 g2 g3 g4 g5 g6
  refine sub_of_prefix he hκ g6.2.2.reg.gen g4.2.2.reg.gen (c := graphPath k (w.retarget k e) (targetField k e g)) ?_ ?_
  · rw [g3, hg, tf_eq he hκ]; exact g2
  · rw [g5]; exact g1

theorem ready_ord (h : w.ready) : w.ordered := h.1

/-- **`PairStep`.** -/
theorem pairStep : PairStep := by
  intro k e κ w w' hk he hκ hw hw' hh r hr
  have h4 := ae_fn hk hw'
  rw [← tf_law hk.1 he hκ hw.1 hw'.1 hh] at h4
  filter_upwards [ae_sub hk he hκ hw hw' hh, ae_fn hk hw, ae_of_ae_map (measurable_tf he hκ).aemeasurable h4] with g h1 h2 h3
  exact ⟨cmp_of hk.1 he hκ hw.1 hw'.1 hh h2.2.2 h3.2.2 h1, fun h0 => lst_of hk he hκ hw.1 hw'.1 hh h2.2.2 h3.2.2 h1 (h0 ▸ hr)⟩

end IGBlueprint.Lib.N72_7Fin.Fpl
