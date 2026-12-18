import IGBlueprint.Lib.N6_3Leg

/-!
# Node 61.1: legal words live forever

For a legal word the continuation threshold is never met. At a state where the force points are
ordered around the driver and marks starting together stay together, the marks hitting the
driver on one side form a prefix of that side up to ties, so their weights sum to `0` or to a
cumulative of the word at a mark (`N6_3.sum_tie`), which is `> -2` by legality. Before the
lifetime these conditions hold (`left_eq_before`, `right_eq_before`), and they pass to the limit
at a finite lifetime by continuity.

* `not_threshold_of_legal`: the pathwise statement.
* `life_eq_top_of_legal`, `ae_life_top`: the lifetime is infinite almost surely.
* `ae_legal_reword'`: the restarted word is legal almost surely before the lifetime.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-- One side: the weights of the marks sitting at the driver sum to more than `-2`. -/
theorem side_sum {n : ℕ} (x v ρ : Fin n → ℝ) (w₀ : ℝ) (hx : Monotone x) (hv : Monotone v)
    (hge : ∀ i, w₀ ≤ v i) (htie : ∀ i j, x i = x j → v i = v j)
    (hcum : ∀ j0, -2 < ∑ j, if x j ≤ x j0 then ρ j else 0) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v i = w₀), ρ i := by
  have e : ∑ i ∈ Finset.univ.filter (fun i => v i = w₀), ρ i =
      ∑ j, if v j ≤ w₀ then ρ j else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : v j ≤ w₀
    · rw [if_pos (le_antisymm h (hge j)), if_pos h]
    · rw [if_neg (fun h' => h h'.le), if_neg h]
  rw [e]
  rcases N6_3.sum_tie x v ρ hx hv htie w₀ with h0 | ⟨j0, hj0⟩
  · rw [h0]
    norm_num
  · rw [hj0]
    exact hcum j0

/-- **No threshold for a legal word** at an ordered state where tied marks stay tied. -/
theorem not_threshold_of_legal {w : Word} (hw : w.legal) (w₀ : ℝ)
    (vL : Fin w.left.length → ℝ) (vR : Fin w.right.length → ℝ)
    (hLa : Antitone vL) (hLle : ∀ i, vL i ≤ w₀) (hRm : Monotone vR) (hRge : ∀ i, w₀ ≤ vR i)
    (htL : ∀ i j, w.xL i = w.xL j → vL i = vL j) (htR : ∀ i j, w.xR i = w.xR j → vR i = vR j) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR w₀ vL vR := by
  obtain ⟨hxa, hxl, hxm, hxr⟩ := hw.1
  rintro (h | h)
  · have hs : -2 < ∑ i ∈ Finset.univ.filter (fun i => -vL i = -w₀), w.ρL i :=
      side_sum (fun i => -w.xL i) (fun i => -vL i) w.ρL (-w₀)
      (fun i j hij => show -w.xL i ≤ -w.xL j by linarith [hxa hij])
      (fun i j hij => show -vL i ≤ -vL j by linarith [hLa hij])
      (fun i => show -w₀ ≤ -vL i by linarith [hLle i])
      (fun i j hij => by
        have hij' : -w.xL i = -w.xL j := hij
        show -vL i = -vL j
        rw [htL i j (neg_inj.1 hij')])
      (fun j0 => by
        have hc := hw.2 .left (-w.xL j0) (by linarith [hxl j0])
        have e2 : w.cum .left (-w.xL j0) = ∑ i : Fin w.left.length,
            if -w.xL i ≤ -w.xL j0 then w.ρL i else 0 := by
          show (∑ i : Fin w.left.length, if |w.xL i| ≤ -w.xL j0 then w.ρL i else 0) = _
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonpos (hxl i)]
        rw [e2] at hc
        exact hc)
    have hf : Finset.univ.filter (fun i => -vL i = -w₀) =
        Finset.univ.filter (fun i => vL i = w₀) :=
      Finset.filter_congr fun i _ => neg_inj
    rw [hf] at hs
    linarith
  · have hs := side_sum w.xR vR w.ρR w₀ hxm hRm hRge htR
      (fun j0 => by
        have hc := hw.2 .right (w.xR j0) (hxr j0)
        have e2 : w.cum .right (w.xR j0) = ∑ j : Fin w.right.length,
            if w.xR j ≤ w.xR j0 then w.ρR j else 0 := by
          show (∑ j : Fin w.right.length, if |w.xR j| ≤ w.xR j0 then w.ρR j else 0) = _
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_of_nonneg (hxr j)]
        rw [e2] at hc
        exact hc)
    linarith

theorem lt_life_of_le {a : Drive} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {u : ℝ}
    (hu : u ≤ t) : (u.toNNReal : ℝ≥0∞) < a.life :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu)) ht

/-- **Equal starting positions give equal left force processes** before the lifetime. -/
theorem left_eq_before {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < a.life) (i j : Fin w.left.length) (hij : i ≤ j)
    (hx : w.xL i = w.xL j) : a.V .left i t = a.V .left j t := by
  obtain ⟨-, -, -, -, -, -, hanti, hLle, -, -, hintL, -, -, hvLeq, -, hcol, -⟩ := hp
  have hfun : ∀ k : Fin w.left.length,
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .left k u.toNNReal)⁻¹ := fun k => by
    funext u
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  have hgi : ∀ k : Fin w.left.length, IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k
    rw [hfun k]
    exact (hintL t ht k).const_mul (-2)
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .left i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  have hle : a.V .left j t ≤ a.V .left i t := hanti t ht hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi i)
      (hgi j) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hlu := lt_life_of_le ht hu.2
    have hne : a.W u.toNNReal ≠ a.V .left i u.toNNReal := fun h => hn ⟨hu.1, hlu, h⟩
    have hWi : a.V .left i u.toNNReal < a.W u.toNNReal :=
      lt_of_le_of_ne (hLle _ hlu i) (Ne.symm hne)
    have hij' : a.V .left j u.toNNReal ≤ a.V .left i u.toNNReal := hanti _ hlu hij
    have h2 : 2 / (a.W u.toNNReal - a.V .left j u.toNNReal) ≤
        2 / (a.W u.toNNReal - a.V .left i u.toNNReal) :=
      div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
    have e1 : ∀ k : Fin w.left.length, 2 / (a.V .left k u.toNNReal - a.W u.toNNReal) =
        -(2 / (a.W u.toNNReal - a.V .left k u.toNNReal)) := fun k => by
      rw [← neg_sub, div_neg]
    rw [e1 i, e1 j]
    linarith
  have e1 : a.V .left i t =
      w.xL i + ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) :=
    hvLeq t ht i
  have e2 : a.V .left j t =
      w.xL j + ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) :=
    hvLeq t ht j
  linarith

/-- **Equal starting positions give equal right force processes** before the lifetime. -/
theorem right_eq_before {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < a.life) (i j : Fin w.right.length) (hij : i ≤ j)
    (hx : w.xR i = w.xR j) : a.V .right i t = a.V .right j t := by
  obtain ⟨-, -, -, -, -, -, -, -, hRge, hmono, -, hintR, -, -, hvReq, -, hcol, -⟩ := hp
  have hfun : ∀ k : Fin w.right.length,
      (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .right k u.toNNReal)⁻¹ := fun k => by
    funext u
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  have hgi : ∀ k : Fin w.right.length, IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k
    rw [hfun k]
    exact (hintR t ht k).const_mul (-2)
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .right i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  have hle : a.V .right i t ≤ a.V .right j t := hmono t ht hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi j)
      (hgi i) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hlu := lt_life_of_le ht hu.2
    have hne : a.W u.toNNReal ≠ a.V .right i u.toNNReal := fun h => hn ⟨hu.1, hlu, h⟩
    have hWi : a.W u.toNNReal < a.V .right i u.toNNReal :=
      lt_of_le_of_ne (hRge _ hlu i) hne
    have hij' : a.V .right i u.toNNReal ≤ a.V .right j u.toNNReal := hmono _ hlu hij
    exact div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
  have e1 : a.V .right i t =
      w.xR i + ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) :=
    hvReq t ht i
  have e2 : a.V .right j t =
      w.xR j + ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) :=
    hvReq t ht j
  linarith

/-- A non-strict inequality between continuous functions before a positive time holds at it. -/
theorem le_at_of_before {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {T : ℝ≥0}
    (hT : 0 < T) (h : ∀ t, t < T → f t ≤ g t) : f T ≤ g T := by
  have hc : IsClosed {t | f t ≤ g t} := isClosed_le hf hg
  have hsub : closure (Iio T) ⊆ {t | f t ≤ g t} := hc.closure_subset_iff.2 fun t ht => h t ht
  have hne : (Iio T).Nonempty := ⟨0, hT⟩
  rw [closure_Iio' hne] at hsub
  exact hsub (le_refl T)

/-- **A legal word lives forever** along a continuous integrated path. -/
theorem life_eq_top_of_path {q : ℝ} {w : Word} (hw : w.legal) {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) : a.life = ⊤ := by
  obtain ⟨hxa, hxl, hxm, hxr⟩ := hw.1
  have hp' := hp
  obtain ⟨-, -, -, -, -, -, hanti, hLle, hRge, hmono, -, -, -, -, -, -, -, -, h0, hT⟩ := hp'
  by_contra hne
  have hT' : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hne
  rcases (zero_le : (0 : ℝ≥0) ≤ a.life.toNNReal).eq_or_lt with h | h
  · refine not_threshold_of_legal hw 0 w.xL w.xR hxa hxl hxm hxr
      (fun i j hij => hij) (fun i j hij => hij) (h0 ?_)
    rw [← hT', ← h]
    rfl
  · set T := a.life.toNNReal with hTdef
    have hlt : ∀ t, t < T → (t : ℝ≥0∞) < a.life := fun t ht => by
      rw [← hT']
      exact ENNReal.coe_lt_coe.2 ht
    refine not_threshold_of_legal hw (a.W T) (fun i => a.left w i T) (fun i => a.right w i T)
      (fun i j hij => le_at_of_before (hV .left j.val) (hV .left i.val) h
        fun t ht => hanti t (hlt t ht) hij)
      (fun i => le_at_of_before (hV .left i.val) hW h fun t ht => hLle t (hlt t ht) i)
      (fun i j hij => le_at_of_before (hV .right i.val) (hV .right j.val) h
        fun t ht => hmono t (hlt t ht) hij)
      (fun i => le_at_of_before hW (hV .right i.val) h fun t ht => hRge t (hlt t ht) i)
      (fun i j hx => ?_) (fun i j hx => ?_)
      (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
    · have key : ∀ i j : Fin w.left.length, i ≤ j → w.xL i = w.xL j →
          a.left w i T = a.left w j T := fun i j hij hx => le_antisymm
        (le_at_of_before (hV .left i.val) (hV .left j.val) h fun t ht =>
          (left_eq_before hp t (hlt t ht) i j hij hx).le)
        (le_at_of_before (hV .left j.val) (hV .left i.val) h fun t ht =>
          (left_eq_before hp t (hlt t ht) i j hij hx).ge)
      rcases le_total i j with hij | hij
      · exact key i j hij hx
      · exact (key j i hij hx.symm).symm
    · have key : ∀ i j : Fin w.right.length, i ≤ j → w.xR i = w.xR j →
          a.right w i T = a.right w j T := fun i j hij hx => le_antisymm
        (le_at_of_before (hV .right i.val) (hV .right j.val) h fun t ht =>
          (right_eq_before hp t (hlt t ht) i j hij hx).le)
        (le_at_of_before (hV .right j.val) (hV .right i.val) h fun t ht =>
          (right_eq_before hp t (hlt t ht) i j hij hx).ge)
      rcases le_total i j with hij | hij
      · exact key i j hij hx
      · exact (key j i hij hx.symm).symm
    · exact hW.prodMk ((continuous_pi fun (i : Fin w.left.length) => hV .left i.val).prodMk
        (continuous_pi fun (i : Fin w.right.length) => hV .right i.val))

/-- **A legal word lives forever** almost surely along a run. -/
theorem life_eq_top_of_legal {q : ℝ} {w : Word} (hw : w.legal) {e : Experiment}
    {X : e.space → Stage} (hrun : Runs q w e.law X) : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hrun
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  obtain ⟨hW, hV, -⟩ := hfg.1
  exact life_eq_top_of_path hw hp hW hV

/-- **The stage law of a legal word has infinite lifetime** almost surely. -/
theorem ae_life_top {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, a.life = ⊤ := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  rw [← hlaw]
  exact (ae_map_iff hXa (measurableSet_eq_fun PathMeasurable.measurable_life
    measurable_const)).2 (life_eq_top_of_legal hw hR)

/-- **The restarted word is legal** almost surely before the lifetime. -/
theorem ae_legal_reword' {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (t : ℝ≥0) :
    ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal :=
  N6_3.ae_legal_reword hk hw t (ae_life_top hk hw)

end IGBlueprint.Lib.N61_1
