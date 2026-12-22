import IGBlueprint.Lib.N8_2FinUpl
import IGBlueprint.Lib.N8_2FinInf
import IGBlueprint.Lib.N8_1FinAlign

/-!
# Node 8.2: the means along walls with changed top displacement

`top_low`: the truncated values of the double pass along `u` are at most the lower limit of those along
`u.changeTop (b j)`, `b j → ∞`, with one more piece in each pass. `top_lower`: the same for the means of
continuous nonnegative tests. `shield_top`: the shields converge weakly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (valid_iff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {u : Wall}

theorem ct_valid (hu : u.valid) {b : ℝ} (h0 : 0 < b) (h : ∀ m ∈ u.steps, m.1 < b) : (u.changeTop b).valid := by
  rw [valid_iff] at hu ⊢
  refine ⟨List.pairwise_append.2 ⟨hu.1, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩, fun m hm => ?_⟩
  · rw [List.mem_singleton.1 hc]; exact h a ha
  · rcases List.mem_append.1 hm with hm | hm
    · exact hu.2 m hm
    · rw [List.mem_singleton.1 hm]; exact h0

/-- The word of the changed wall has one more remote mark. -/
theorem ct_word (hu : u.valid) {b : ℝ} (hv : (u.changeTop b).valid) :
    passWord k .left (u.changeTop b) = ext (passWord k .left u) (-b) (2 * -u.top) := by
  obtain ⟨h1, h2⟩ := N8_4Fin.pw_side (k := k) .left hu
  obtain ⟨h3, h4⟩ := N8_4Fin.pw_side (k := k) .left hv
  refine N8_4Fin.tw_ext .left ?_ ?_
  · rw [h3, ext_left, h1]
    simp only [Wall.changeTop, List.map_append, List.map_cons, List.map_nil, List.cons_append, Side.sign,
      neg_mul, one_mul, mul_neg]
  · show _ = (ext (passWord k .left u) (-b) (2 * -u.top)).atSide .right
    rw [h4, ext_right]
    exact h2.symm

theorem pw_total (hu : u.valid) : (passWord k .left u).total .left = -2 + u.top := by
  rw [N8_3Fin.total_eq_sum, (N8_4Fin.pw_side (k := k) .left hu).1, top_eq]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
  ring

/-- **The truncated values.** -/
theorem top_low (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u)
    (hu : u.valid) (ht : u.top < 0) {g : Curve → ℝ≥0∞} (hg : Continuous g) (hU : UC g) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hgM : ∀ c, g c ≤ M) {b : ℕ → ℝ} (hbv : ∀ j, (u.changeTop (b j)).valid)
    (hb : Tendsto b atTop atTop) (n m : ℕ) :
    W k .left g n m u ≤ liminf (fun j => W k .left g (n + 1) (m + 1) (u.changeTop (b j))) atTop := by
  refine up_low hk h81 (HD .right) (w₀ := -u.top) (by linarith) hg hU hM hgM m n (fun j => u.changeTop (b j))
    (fun j => ini k .left (u.changeTop (b j))) (ini k .left u) (fun j => -b j)
    ⟨fun _ => rfl, fun _ => rfl, fun j => ?_, tendsto_neg_atTop_atBot.comp hb⟩ (fun j => inv_ini (hbv j))
    (inv_ini hu) ?_ (fun j => (up_value hk (HD .left _ (hbv j)) hg (n + 1) (m + 1)).2)
    (up_value hk (HD .left u hu) hg n m).2
  · show Rel k .left (passWord k .left (u.changeTop (b j))) (ext (passWord k .left u) (-b j) (2 * -u.top))
    rw [← ct_word hu (hbv j)]
    exact Rel.refl (N7_3Fin.passWord_ordered (hbv j)) fun r hr => (N8_4Fin.pw_cum .left (hbv j) hr).2.ge
  · show (passWord k .left u).total .left = _
    rw [pw_total hu]
    ring

theorem uc_lip {G : Curve → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x y, |G x - G y| ≤ K * dist x y) :
    UC fun x => ENNReal.ofReal (G x) := by
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr1 : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨r / (K + 1), by positivity, fun a b hab => ?_⟩
  have h1 : G a ≤ G b + r := by
    have h2 := (le_abs_self _).trans (h a b)
    have h3 : K * dist a b ≤ r := by
      calc K * dist a b ≤ K * (r / (K + 1)) := mul_le_mul_of_nonneg_left hab hK
        _ ≤ (K + 1) * (r / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r := by field_simp
    linarith
  calc ENNReal.ofReal (G a) ≤ ENNReal.ofReal (G b + r) := ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (G b) + ENNReal.ofReal r := ENNReal.ofReal_add_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact add_le_add le_rfl hr.le

/-- **The means of tests.** -/
theorem top_lower (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u)
    (hu : u.valid) (ht : u.top < 0) {g : Curve → ℝ≥0∞} (hg : Continuous g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ c, g c ≤ M) {b : ℕ → ℝ} (hbv : ∀ j, (u.changeTop (b j)).valid) (hb : Tendsto b atTop atTop)
    {c : ℝ≥0∞} (hc : c < E k .left g u) : ∀ᶠ j in atTop, c < E k .left g (u.changeTop (b j)) := by
  obtain ⟨G, h0, h1, h2, h3, h4, h5⟩ := exists_lip hg.lowerSemicontinuous hM hgM
  have hGc : ∀ K, Continuous (G K) := fun K => (LipschitzWith.of_dist_le_mul (K := (K : ℝ≥0)) fun x y => by
    rw [Real.dist_eq]
    exact_mod_cast h2 K x y).continuous
  have hGc' : ∀ K, Continuous fun x => ENNReal.ofReal (G K x) := fun K =>
    ENNReal.continuous_ofReal.comp (hGc K)
  have hD := HD .left u hu
  obtain ⟨K, hK⟩ : ∃ K : ℕ, c < E k .left (fun x => ENNReal.ofReal (G K x)) u := by
    have e : E k .left g u = ⨆ K : ℕ, E k .left (fun x => ENNReal.ofReal (G K x)) u := by
      unfold E
      refine (lintegral_congr fun h => (h5 (shield (bothPasses k .left u h))).symm).trans
        (lintegral_iSup' (f := fun K h => ENNReal.ofReal (G K (shield (bothPasses k .left u h))))
          (fun K => (hGc' K).measurable.comp_aemeasurable (aem_shield hD))
          (.of_forall fun x K K' hKK => ENNReal.ofReal_le_ofReal (h3 _ hKK)))
    rw [e] at hc
    exact lt_iSup_iff.1 hc
  have hKM : ∀ x, ENNReal.ofReal (G K x) ≤ M := fun x => (h4 K x).trans (hgM x)
  obtain ⟨n, m, h6⟩ := reach hk hD (hGc' K) hK
  have h7 := h6.trans_le (top_low hk h81 HD hu ht (hGc' K) (uc_lip (Nat.cast_nonneg K) (h2 K)) hM hKM hbv hb n m)
  filter_upwards [eventually_lt_of_lt_liminf h7] with j hj
  refine hj.trans_le ((N8_1Fin.low hk (HD .left _ (hbv j)) (hGc' K) _ _).trans ?_)
  exact lintegral_mono fun x => h4 K _

/-- **Node 8.2** from the part of node 7.3 that is used. -/
theorem shield_top (H : ∀ (s : Side) (u : Wall), u.valid → Base k s u) (hk : ordinary k) {c : Curve}
    (hm : Middle c) (hu : u.valid) (ht : u.top < 0) {b : ℕ → ℝ} (hc : ∀ n, 0 < b n ∧ ∀ m ∈ u.steps, m.1 < b n)
    (hb : Tendsto b atTop atTop) : u.shieldLimit (fun n => u.changeTop (b n)) k .left c := by
  have h81 : StageJoin k := fun w v hM hA => clause_one hk hM hA
  have HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u := fun s u hu => dbl_of (H s u hu)
  have hbv : ∀ j, (u.changeTop (b j)).valid := fun j => ct_valid hu (hc j).1 (hc j).2
  intro f hf ⟨C, hC⟩
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hm .left
  have h1 := N9_3Fin.middle_side1 hm .right
  have hfc : Continuous ((incident c Side.left.sign).chart ∘ fold) :=
    h1.emb.cont.comp_continuous continuous_fold fold_mem
  have hh : Continuous fun d : Curve => (d.rev.map ((incident c Side.left.sign).chart ∘ fold)).rev :=
    continuous_shield.comp ((N17_2Chart.continuous_mapCurve hfc).comp continuous_shield)
  have hf' := cont_of_fd hf
  have key : ∀ w : Wall, w.valid → ∫ d, f d ∂shieldLaw k .left w c =
      ∫ d, f ((d.rev.map ((incident c Side.left.sign).chart ∘ fold)).rev) ∂dirLaw k .left (mvU T w) :=
    fun w hw => by
      rw [shieldLaw_eq (H .left) h0 hT h1.emb.cont hw, integral_map hh.measurable.aemeasurable
        hf'.measurable.aestronglyMeasurable]
  simp only [key _ (hbv _), key u hu]
  -- the walls in the pocket
  have hu' := mvU_valid h0 hu
  have ht' : (mvU T u).top < 0 := by
    have : (mvU T u).top = u.top := by
      rw [top_eq, top_eq]
      simp only [mvU, mvM, List.map_map, Function.comp_def]
    rwa [this]
  have he : ∀ n, mvU T (u.changeTop (b n)) = (mvU T u).changeTop (T (b n)) := fun n => by
    have : (mvU T u).top = u.top := by
      rw [top_eq, top_eq]
      simp only [mvU, mvM, List.map_map, Function.comp_def]
    unfold Wall.changeTop
    rw [this]
    simp only [mvU, mvM, List.map_append, List.map_cons, List.map_nil]
  have hbv' : ∀ n, ((mvU T u).changeTop (T (b n))).valid := fun n => by
    rw [← he]; exact mvU_valid h0 (hbv n)
  simp only [he]
  have := dirLaw_prob (HD .left _ hu')
  have := fun n => dirLaw_prob (HD .left _ (hbv' n))
  refine weak_of_lower (fun g hg M hM hgM a ha => ?_) (hf'.comp hh) fun d => hC _
  rw [dirLaw_test (HD .left _ hu') hg] at ha
  have h2 := top_lower hk h81 HD hu' ht' hg hM hgM hbv' (T.tendsto_atTop.comp hb) ha
  filter_upwards [h2] with n hn
  rwa [dirLaw_test (HD .left _ (hbv' n)) hg]

end IGBlueprint.Lib.N8_2Fin
