import IGBlueprint.Lib.N8_2FinCap
import IGBlueprint.Lib.N8_2FinFar
import IGBlueprint.Lib.N8_3FinPair

/-!
# Node 8.2: coupling with a word that has one more remote mark

`far_coupling`: the chords of `w` are coupled with those of `ext w (Y j) c`, `Y j → -∞`, so that their
parts in larger and larger balls agree with probability tending to one. `far_loc`: the images of the remote
marks are remote.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N6_1 (massTot absMass absMass_nonneg)
open IGBlueprint.Lib.N6_3Fin (Miss through_miss through_hit)
open IGBlueprint.Lib.N7_3Fin (Drv pushed loc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

theorem eq_of_through {R : ℝ} {c d : Curve} (hc : c ∈ Miss (outB R))
    (h : c.through (outB R) = d.through (outB R)) : d = c := by
  have h1 := through_miss hc
  by_cases hd : d ∈ Miss (outB R)
  · rw [← h1, h, through_miss hd]
  · refine absurd ?_ (through_hit (isClosed_outB R) hd)
    rw [← h, h1]
    exact hc

theorem far_tv {v : Word} {R X : ℝ} (hk : 0 < k) (hw : w.ready) (hv : v.ready) (hR : 0 < R)
    (hX : 10 * R ≤ X) (hc : ∀ s r, 0 ≤ r → r < X → w.cum s r = v.cum s r) {A : Set Curve}
    (hA : MeasurableSet A) :
    chordal k w ((fun c => c.through (outB R)) ⁻¹' A) ≤ chordal k v ((fun c => c.through (outB R)) ⁻¹' A) +
      ENNReal.ofReal (√(Real.exp (2 * (massTot w v * R / X) ^ 2 / k) - 1)) := by
  have h1 := N8_2Cmp.tv_stopA_le hk (far_cmp hk hw hv hR hX hc)
  have hm := N6_1C.measurable_through (isClosed_outB R)
  have : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk hw.1
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk hv.1
  have e : ∀ u, N8_2Cmp.stopA (outB R) k u A = chordal k u ((fun c => c.through (outB R)) ⁻¹' A) :=
    fun u => Measure.map_apply hm hA
  have : IsFiniteMeasure (N8_2Cmp.stopA (outB R) k w) := by unfold N8_2Cmp.stopA; infer_instance
  have : IsFiniteMeasure (N8_2Cmp.stopA (outB R) k v) := by unfold N8_2Cmp.stopA; infer_instance
  have h2 := (N25_2.le_tv (μ := N8_2Cmp.stopA (outB R) k w) (ν := N8_2Cmp.stopA (outB R) k v) hA).trans h1
  rw [e, e] at h2
  have h3 := (le_abs_self _).trans h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k w) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (chordal k v) _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem ext_mass (w : Word) (Y c : ℝ) : massTot w (ext w Y c) = massTot w w + |c| := by
  have h : ∀ l : Marks, absMass l = (l.map fun m => |m.2|).sum := fun l => by
    unfold absMass
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp
  unfold massTot ext
  simp only [h, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **Coupling with one more remote mark.** -/
theorem far_coupling (hk : ordinary k) (hw : w.ready) {Y : ℕ → ℝ} (hY : Tendsto Y atTop atBot) (c : ℝ)
    (hr : ∀ j, (ext w (Y j) c).ready) :
    ∃ (R : ℕ → ℝ) (J : ℕ → Measure (Curve × Curve)), Tendsto R atTop atTop ∧
      (∀ j, (J j).map Prod.fst = chordal k w ∧ (J j).map Prod.snd = chordal k (ext w (Y j) c)) ∧
      Tendsto (fun j => J j {p | p.1.through (outB (R j)) ≠ p.2.through (outB (R j))}) atTop (𝓝 0) := by
  have hdiag : MeasurableSet {p : Curve × Curve | p.1 = p.2} := isClosed_diagonal.measurableSet
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hPv : ∀ j, IsProbabilityMeasure (chordal k (ext w (Y j) c)) := fun j =>
    StageLaw.isProbabilityMeasure_chordal hk.1 (hr j).1
  set Z : ℕ → ℝ := fun j => |Y j| with hZ
  have hZt : Tendsto Z atTop atTop := tendsto_abs_atBot_atTop.comp hY
  have hst : Tendsto (fun j => √(Z j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hZt
  set M := massTot w w + |c| with hM
  set ε : ℕ → ℝ≥0∞ := fun j => if 10 ≤ √(Z j) then
    ENNReal.ofReal (√(Real.exp (2 * (M * √(Z j) / Z j) ^ 2 / k) - 1)) else 1 with hε
  have key : ∀ j, ∃ J : Measure (Curve × Curve), J.map Prod.fst = chordal k w ∧
      J.map Prod.snd = chordal k (ext w (Y j) c) ∧
      J {p | p.1.through (outB (√(Z j))) ≠ p.2.through (outB (√(Z j)))} ≤ ε j := fun j => by
    have hm := N6_1C.measurable_through (isClosed_outB (√(Z j)))
    refine N8_3Fin.fiber_coupling _ _ hm hm hdiag fun A hA => ?_
    simp only [hε]
    split_ifs with h
    · have h0 : 0 < √(Z j) := by linarith
      have h1 : √(Z j) * √(Z j) = Z j := Real.mul_self_sqrt (abs_nonneg _)
      have h2 := far_tv hk.1 hw (hr j) h0 (X := Z j) (by nlinarith) (fun s r hr0 hrX => ?_) hA
      · rwa [ext_mass] at h2
      · cases s
        · rw [(ext_cum w (Y j) c r).1, ite_eq_right (not_le.2 hrX), add_zero]
        · rw [(ext_cum w (Y j) c r).2]
    · exact prob_le_one.trans le_add_self
  choose J h1 h2 h3 using key
  refine ⟨fun j => √(Z j), J, hst, fun j => ⟨h1 j, h2 j⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun j => zero_le) h3
  have e1 : ∀ᶠ j in atTop, ENNReal.ofReal (√(Real.exp (2 * (M / √(Z j)) ^ 2 / k) - 1)) = ε j := by
    filter_upwards [hst.eventually_ge_atTop 10] with j hj
    simp only [hε]
    rw [ite_eq_left hj]
    have h0 : 0 < √(Z j) := by linarith
    have h1 : √(Z j) * √(Z j) = Z j := Real.mul_self_sqrt (abs_nonneg _)
    have h2 : M / √(Z j) = M * √(Z j) / Z j := by
      have h3 : 0 < Z j := by rw [← h1]; positivity
      rw [eq_div_iff h3.ne', div_mul_eq_mul_div, div_eq_iff h0.ne', mul_assoc, h1]
    rw [h2]
  refine Tendsto.congr' e1 ?_
  have h4 : Tendsto (fun j => 2 * (M / √(Z j)) ^ 2 / k) atTop (𝓝 0) := by
    have := (((hst.const_div_atTop M).pow 2).const_mul 2).div_const k
    simpa using this
  have h5 := ((Real.continuous_exp.tendsto 0).comp h4).sub_const 1
  rw [Real.exp_zero, sub_self] at h5
  have h6 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h5)
  rwa [Real.sqrt_zero, ENNReal.ofReal_zero] at h6

/-! ### Images -/

theorem pushed_ordered {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) (hw : w.ordered) : (pushed w W t).ordered := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (N7_1K.ordered_iff w).1 hw
  refine (N7_1K.ordered_iff _).2 ⟨⟨List.pairwise_map.2 (h1.imp fun {a b} hab => ?_), fun m hm => ?_⟩,
    List.pairwise_map.2 (h3.imp fun {a b} hab => ?_), fun m hm => ?_⟩
  · have := loc_mono h .left (m := a.1) (m' := b.1) (by simp only [Side.sign]; linarith)
    simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at this
    exact this
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    have := loc_nonneg h .left n.1
    simp only [Side.sign, neg_mul, one_mul] at this
    exact neg_nonneg.1 this
  · have := loc_mono h .right (m := a.1) (m' := b.1) (by simp only [Side.sign]; linarith)
    simp only [Side.sign, one_mul] at this
    exact this
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    have := loc_nonneg h .right n.1
    simp only [Side.sign, one_mul] at this
    exact this

theorem far_loc {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {Y : ℕ → ℝ} (hY : Tendsto Y atTop atBot) :
    Tendsto (fun j => loc .left W t (Y j)) atTop atBot := by
  refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (-W t) hY)
  filter_upwards [hY.eventually_le_atBot 0] with j hj
  rw [N7_3Fin.Drv.loc_left]
  have h1 := rightImg_mono_time h.neg.cont (-Y j) le_rfl h.pos.le
  rw [rightImg_zero h.neg.cont h.neg.zero (by linarith)] at h1
  show -(rightImg (fun s => -W s) (-Y j) t - -W t) ≤ Y j + -W t
  linarith

end IGBlueprint.Lib.N8_2Fin
