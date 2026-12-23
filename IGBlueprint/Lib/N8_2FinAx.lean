import IGBlueprint.Lib.N8_2FinEsc

/-!
# Node 8.2: the second pass with a bottom step that disappears

`est_ini`: the wall with bottom `w₀ > 0` and the steps `(y i, d i)` against the walls with bottom zero,
a first step `w₀` at `e j → 0+` and the steps `(ys j i, d i)`: the value of the pass along the first is
at most the lower limit of the values along the others, with one more piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Facts pushed valid_iff val_eq change_steps Emb)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k w₀ : ℝ} {m : ℕ}

theorem ini_word {l : Marks} (hv : (⟨w₀, l⟩ : Wall).valid) :
    passWord k .right ⟨w₀, l⟩ = cw k (w₀ - 2) 0 0 l := by
  unfold passWord cw
  rw [change_steps hv, neg_zero, show -2 + w₀ = w₀ - 2 by ring]
  simp [Side.select, Wall.marks, Side.sign]

/-- The wall with a first step at `e`. -/
def ax (w₀ e : ℝ) (d y : Fin m → ℝ) : Wall := ⟨0, (e, w₀) :: mk d y⟩

theorem wall_valid {d y : Fin m → ℝ} (h0 : ∀ i, 0 < y i) (hy : StrictMono y) :
    (⟨w₀, mk d y⟩ : Wall).valid :=
  (valid_iff _).2 ⟨mk_pairwise hy, fun a ha => by obtain ⟨i, rfl⟩ := mem_mk.1 ha; exact h0 i⟩

theorem ax_lt {d y : Fin m → ℝ} {e : ℝ} (hv : (ax w₀ e d y).valid) :
    0 < e ∧ (∀ i, e < y i) ∧ StrictMono y := by
  obtain ⟨h1, h2⟩ := (valid_iff _).1 hv
  obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h1
  refine ⟨h2 _ List.mem_cons_self, fun i => h3 _ (mem_mk.2 ⟨i, rfl⟩), fun i j hij => ?_⟩
  unfold mk at h4
  rw [List.pairwise_ofFn] at h4
  exact h4 hij

theorem ax_root (hk : ordinary k) (hw : 0 < w₀) {d y : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {e : ℝ}
    (hv : (ax w₀ e d y).valid) :
    Rel k .right ((passWord k .right (ax w₀ e d y)).atNewRoot k e)
      (cw k (w₀ - 2) e 0 (mk d fun i => y i - e)) := by
  obtain ⟨he, h3, h4⟩ := ax_lt hv
  refine root_rel hk hv (by linarith) he le_rfl (mk_pairwise fun i j hij => sub_lt_sub_right (h4 hij) _)
    (fun a ha => ?_) (fun r hr hrp => ?_) fun z hz => ?_
  · obtain ⟨i, rfl⟩ := mem_mk.1 ha
    exact ⟨sub_pos.2 (h3 i), hd i⟩
  · rw [val_eq]
    show 0 + _ = _
    rw [zero_add]
    refine sum_none fun a ha => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hrp
    · obtain ⟨i, rfl⟩ := mem_mk.1 ha
      exact hrp.trans (h3 i)
  · rw [val_eq]
    show 0 + (((e, w₀) :: mk d y).map _).sum = _
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mk_sum, mk_sum]
    simp only [show e ≤ z + e by linarith, hz.le, if_true, ← sub_le_iff_le_add]
    ring

/-- The state after the first connector. -/
def axS (k w₀ e : ℝ) (d y : Fin m → ℝ) : St :=
  ((conS k .right (ini k .right (ax w₀ e d y))).1, cw k (w₀ - 2) e 0 (mk d fun i => y i - e),
    (conS k .right (ini k .right (ax w₀ e d y))).2.2)

theorem axS_facts (hk : ordinary k) (hw : 0 < w₀) {d y : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {e : ℝ}
    (hv : (ax w₀ e d y).valid) (HD : ∀ u : Wall, u.valid → Dbl k .right u) {Φ : Curve → ℝ≥0∞}
    (hΦ : Continuous Φ) (n : ℕ) :
    Near (axS k w₀ e d y) (Real.pi * e) ∧ Ame k .right Φ n (axS k w₀ e d y) ∧
      val k .right Φ (n + 2) (ini k .right (ax w₀ e d y)) = val k .right Φ (n + 1) (axS k w₀ e d y) := by
  obtain ⟨he, h3, h4⟩ := ax_lt hv
  obtain ⟨f1, f2, f3⟩ : ¬ (passWord k .right (ax w₀ e d y)).ready ∧
      sit .right (passWord k .right (ax w₀ e d y)) ≠ ∅ ∧ nxt .right (passWord k .right (ax w₀ e d y)) = e :=
    site_first (k := k) hv
  set v := ax w₀ e d y with hvd
  set z := conS k .right (ini k .right v) with hz
  have hI : Inv k .right v z := (inv_con hk (inv_ini hv) f1 f2).2
  have hrel : Rel k .right z.2.1 (axS k w₀ e d y).2.1 := by
    show Rel k .right ((passWord k .right v).atNewRoot k (nxt .right (passWord k .right v))) _
    rw [f3]
    exact ax_root hk hw hd hv
  have hrdy : (axS k w₀ e d y).2.1.ready :=
    cw_ready hk (by linarith) he.le le_rfl (mk_pairwise fun i j hij => sub_lt_sub_right (h4 hij) _)
      fun a ha => by obtain ⟨i, rfl⟩ := mem_mk.1 ha; exact sub_pos.2 (h3 i)
  have hrz := hrel.ready_iff.2 hrdy
  have hc := val_congr hk (aeFit hk .right) Φ (n + 1) (x := z) (x' := axS k w₀ e d y) rfl rfl hrel
  refine ⟨⟨hI.trav.tip, fun p hp => ?_, fun q hq => ?_⟩, ?_, ?_⟩
  · have h1 : ch (axS k w₀ e d y) p = translate ((e : ℝ) : ℂ) p := by
      show N3_2.fillChart (bk (N3_2.fillChart (ini k .right v).2.2 ∘
        translate ((nxt .right (passWord k .right v) : ℝ) : ℂ))) p = _
      rw [f3]
      exact (fill_bk (comp_cont (ch_cont (ini k .right v)) (emb_translate e)) hp).trans
        (ch_ini v ((emb_translate e).maps hp))
    rw [h1]
    exact translate_near he.le p
  · have h1 : (axS k w₀ e d y).1 = arcOf (bs (passWord k .right v)) (linePiece 0 e) := by
      show arcOf (ini k .right v) (linePiece 0 (nxt .right (passWord k .right v))) = _
      rw [f3]
      rfl
    have h5 := cont_line e
    have h6 := N7_3Fin.map_facts h5.1 (ch_cont (bs (passWord k .right v)))
    have h7 : (bs (passWord k .right v)).1.finish =
        ((linePiece 0 e).map (ch (bs (passWord k .right v)))).start := by
      rw [h6.1, h5.2]; exact tipped_bs _
    rw [h1, show (arcOf (bs (passWord k .right v)) (linePiece 0 e)).trace = _ from
      N7_3Fin.trace_join h7, show ((linePiece 0 e).map
        (N3_2.fillChart (bs (passWord k .right v)).2.2)).trace = _ from h6.2.2] at hq
    rcases hq with hq | ⟨q', hq', rfl⟩
    · exact ((near_bs (passWord k .right v)).trace q hq).trans (by positivity)
    · rw [ch_bs _ (h5.1 hq')]
      exact line_near he.le q' hq'
  · have h1 := (((gd_cont hk (HD v hv) hΦ (n + 2)).2.2 f1).2 f2).2.1 hrz |>.1
    have h2 := AEMeasurable.congr h1 (hc.2 n rfl hrz)
    rw [(hrel.stages hk (aeFit hk .right) hrz).1] at h2
    exact h2
  · rw [← hc.1]
    show (if (passWord k .right v).ready then _ else
      if sit .right (passWord k .right v) = ∅ then _ else _) = _
    rw [ite_eq_right f1, ite_eq_right f2]

/-- **The second pass with a bottom step that disappears.** -/
theorem est_ini (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) {Φ : Curve → ℝ≥0∞} (hΦ : Continuous Φ) (hU : UC Φ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, Φ c ≤ M) (n : ℕ) {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {y : Fin m → ℝ}
    {ys : ℕ → Fin m → ℝ} (hys : Tendsto ys atTop (𝓝 y)) (h0 : ∀ i, 0 < y i) (hy : StrictMono y)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hv : ∀ j, (ax w₀ (e j) d (ys j)).valid) :
    val k .right Φ n (ini k .right ⟨w₀, mk d y⟩) ≤
      liminf (fun j => val k .right Φ (n + 1) (ini k .right (ax w₀ (e j) d (ys j)))) atTop := by
  cases n with
  | zero => exact zero_le
  | succ n =>
    have hu : (⟨w₀, mk d y⟩ : Wall).valid := wall_valid h0 hy
    have hword : (ini k .right ⟨w₀, mk d y⟩).2.1 = cw k (w₀ - 2) 0 0 (mk d y) := ini_word hu
    have hF := fun j => axS_facts hk hw hd (hv j) HD hΦ n
    have he0 := fun j => (ax_lt (hv j)).1
    have hr : (ini k .right ⟨w₀, mk d y⟩).2.1.ready := by
      rw [hword]
      exact cw_ready hk (by linarith) le_rfl le_rfl (mk_pairwise hy)
        fun a ha => by obtain ⟨i, rfl⟩ := mem_mk.1 ha; exact h0 i
    refine (est_axis (x := ini k .right ⟨w₀, mk d y⟩) (xs := fun j => axS k w₀ (e j) d (ys j))
      hk h81 HD (by linarith) hΦ hU hM hb n hd (ys := fun j i => ys j i - e j) (y := y) ?_ h0 hy he0 he
      hword (fun j => rfl) (near_bs _) (fun j => (hF j).1) ?_ ?_ fun j => (hF j).2.1).trans ?_
    · refine tendsto_pi_nhds.2 fun i => ?_
      simpa using ((tendsto_pi_nhds.1 hys) i).sub he
    · simpa using he.const_mul Real.pi
    · exact ((gd_cont hk (HD _ hu) hΦ (n + 1)).2.1 hr).1
    · simp only [(hF _).2.2]
      exact le_rfl

end IGBlueprint.Lib.N8_2Fin
