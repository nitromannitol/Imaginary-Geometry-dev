import IGBlueprint.Lib.N8_2FinEsb

/-!
# Node 8.2: the last piece with a mark that disappears into the root, conclusion

`est_axis`: let the marks of the words `cw k β (e j) 0 (ys j, d)` converge with `e j → 0+`. Then the
value of the pass from the limit word is at most the lower limit of the values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Facts pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k β : ℝ} {m : ℕ}

/-- The good stages. -/
def Gd (r₁ : ℝ) (t : ℝ≥0) : Set Stage := {a | (t : ℝ≥0∞) < a.life} ∩ Sm r₁ t

theorem measurableSet_gd (r₁ : ℝ) (t : ℝ≥0) : MeasurableSet (Gd r₁ t) :=
  (measurableSet_late t).inter (measurableSet_sm r₁ t)

/-- The words along the sequence. -/
theorem wd_facts (hk : ordinary k) (hβ : -2 < β) {d y : Fin m → ℝ} {e c : ℝ} (he : 0 ≤ e) (hc : 0 < c)
    (h0 : ∀ i, c ≤ y i) (hy : StrictMono y) :
    (cw k β e 0 (mk d y)).ready ∧ (∀ r, avoid k ≤ (cw k β e 0 (mk d y)).cum .left r) ∧
      ∀ s r, 0 ≤ r → r < c → (cw k β e 0 (mk d y)).cum s r = (U (avoid k) β (e, 0)).cum s r := by
  have hl := mk_pairwise (d := d) hy
  have hlq : ∀ a ∈ mk d y, (0 : ℝ) < a.1 := fun a ha => by
    obtain ⟨i, rfl⟩ := mem_mk.1 ha
    exact hc.trans_le (h0 i)
  exact ⟨cw_ready hk hβ he le_rfl hl hlq, cw_opp hk he le_rfl hl fun a ha => (hlq a ha).le,
    cum_near he hy (fun i => hc.trans_le (h0 i)) h0⟩

/-- The mean of a regularized value against the value at one state. -/
theorem one_state (hk : ordinary k) (hβ : -2 < β) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, Φ c ≤ M) {n : ℕ} {d y : Fin m → ℝ} {e c : ℝ} (he : 0 ≤ e) (hc : 0 < c)
    (h0 : ∀ i, c ≤ y i) (hy : StrictMono y) {R r₁ : ℝ} (hR : 0 < R) (hX : 10 * R ≤ c) {t : ℝ≥0}
    (ht : 0 < t) (hr1 : r₁ < 1) (hrR : 24 * r₁ + 8 * √t < R) {ε : ℝ≥0∞} {x : St}
    (hxw : x.2.1 = cw k β e 0 (mk d y)) (hxT : Tipped x) (hA : Ame k .right Φ n x)
    (hcmp : ∀ a : Stage, Facts x.2.1 a → a ∈ Gd r₁ t → pstn e y t a.toDrive.realDriver ∈ Pos m →
      Fv k β d Φ (n + 2) (pstn e y t a.toDrive.realDriver) ≤ val k .right Φ (n + 1) (cutS x t a) + ε)
    {G : ℝ × ℝ × (Fin m → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hG0 : ∀ a, 0 ≤ G a)
    (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hC : ∀ a, G a ≤ M.toReal)
    (hGF : ∀ a, ENNReal.ofReal (G a) ≤ Fv k β d Φ (n + 2) a) :
    ∫⁻ a, ENNReal.ofReal (Hf G e y t a.W) ∂stageLaw k (U (avoid k) β (e, 0)) ≤
      val k .right Φ (n + 1) x + (ε + M * (terr k (|avoid k| + (|β| + ∑ i, |d i|) + |avoid k| + |β|) R c +
        stageLaw k (U (avoid k) β (e, 0)) (Sm r₁ t)ᶜ)) := by
  obtain ⟨w1, w2, w3⟩ := wd_facts (d := d) hk hβ he hc h0 hy
  have hC' : ∀ a, |G a| ≤ M.toReal := fun a => by rw [abs_of_nonneg (hG0 a)]; exact hC a
  have hF := lipF_pos hL hG hC' e y t
  have hG1 : Measurable fun x : Pth => ENNReal.ofReal (Hf G e y t x) := hF.meas.ennreal_ofReal
  have h1 := (transfer hk w1 (legal_U (y := (e, 0)) (avoid_gt hk) hβ he le_rfl) hR hX w3 (t := t) hr1 hrR
    hG1 (C := M) (fun x => (hGF _).trans (Fv_le hk hb _ _))
    fun x x' hx hx' h => by rw [Hf_congr hL hG hC' hx hx' h]).2.1
  rw [massTot_cw] at h1
  refine h1.trans ((add_le_add ?_ le_rfl).trans_eq (add_assoc (val k .right Φ (n + 1) x) ε _))
  have hr : x.2.1.ready := by rw [hxw]; exact w1
  rw [show stageLaw k (cw k β e 0 (mk d y)) = stageLaw k x.2.1 by rw [hxw]]
  refine low_bound (s := .right) hk hxT hr (fun r _ => by rw [hxw]; exact w2 r) ht hA
    (measurableSet_gd r₁ t) inter_subset_left ?_
  filter_upwards [ae_stage hk hr] with a hf ha
  have e1 : rx a.W = a.toDrive.realDriver := rx_eq hf.frozen.1
  show ENNReal.ofReal (G (pstn e y t (rx a.W))) ≤ _
  refine (hGF _).trans ?_
  rw [e1]
  by_cases hP : pstn e y t a.toDrive.realDriver ∈ Pos m
  · exact hcmp a hf ha hP
  · unfold Fv
    rw [ite_eq_right hP]
    exact zero_le

/-- The value at the limit state against the means of the regularized values. -/
theorem limit_state (hk : ordinary k) (hβ : -2 < β) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, Φ c ≤ M) {n : ℕ} {d y : Fin m → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ i, c ≤ y i) (hy : StrictMono y) (hgap : ∀ i j, i < j → y i + c ≤ y j)
    {R r₁ : ℝ} (hR : 0 < R) (hX : 10 * R ≤ c) {t : ℝ≥0}
    (ht : 0 < t) (hr0 : 0 ≤ r₁) (hr1 : r₁ < 1) (hrR : 24 * r₁ + 8 * √t < R) {ε : ℝ≥0∞} {x : St}
    (hxw : x.2.1 = cw k β 0 0 (mk d y)) (hxT : Tipped x) (hA : Ame k .right Φ n x)
    (hsL : ∀ᵐ a ∂stageLaw k x.2.1, (t : ℝ≥0∞) < a.life → a.W t ≠ a.V .left 0 t)
    (hsR : ∀ᵐ a ∂stageLaw k x.2.1, (t : ℝ≥0∞) < a.life → a.W t ≠ a.V .right 0 t)
    (hcmp : ∀ a : Stage, Facts x.2.1 a → a ∈ Gd r₁ t → pstn 0 y t a.toDrive.realDriver ∈ Pos m →
      val k .right Φ (n + 1) (cutS x t a) ≤ Fv k β d Φ (n + 2) (pstn 0 y t a.toDrive.realDriver) + ε)
    {G : ℕ → ℝ × ℝ × (Fin m → ℝ) → ℝ} (hG0 : ∀ K a, 0 ≤ G K a)
    (hG : ∀ K a b, |G K a - G K b| ≤ K * dist a b) (hC : ∀ K a, G K a ≤ M.toReal)
    (hGF : ∀ K a, ENNReal.ofReal (G K a) ≤ Fv k β d Φ (n + 2) a) (hmono : ∀ a, Monotone fun K => G K a)
    (hsup : ∀ a, ⨆ K, ENNReal.ofReal (G K a) = Fv k β d Φ (n + 2) a) {q δ : ℝ≥0∞}
    (hδ : terr k (|avoid k| + (|β| + ∑ i, |d i|) + |avoid k| + |β|) R c +
        stageLaw k (U (avoid k) β (0, 0)) (Sm r₁ t)ᶜ ≤ δ)
    (hq : ∀ K, ∫⁻ a, ENNReal.ofReal (Hf (G K) 0 y t a.W) ∂stageLaw k (U (avoid k) β (0, 0)) ≤ q) :
    val k .right Φ (n + 1) x ≤ q + (M * δ + ε + (M * δ + M * δ)) := by
  obtain ⟨w1, w2, w3⟩ := wd_facts (d := d) hk hβ le_rfl hc h0 hy
  have hr : x.2.1.ready := by rw [hxw]; exact w1
  haveI : IsProbabilityMeasure (stageLaw k x.2.1) := isProb_stage hk.1 hr.1
  have hC' : ∀ K a, |G K a| ≤ M.toReal := fun K a => by rw [abs_of_nonneg (hG0 K a)]; exact hC K a
  have hF := fun K => lipF_pos (Nat.cast_nonneg K) (hG K) (hC' K) 0 y t
  have hG1 : ∀ K, Measurable fun x : Pth => ENNReal.ofReal (Hf (G K) 0 y t x) := fun K =>
    (hF K).meas.ennreal_ofReal
  have h1 := fun K => transfer hk w1 (legal_U (y := (0, 0)) (avoid_gt hk) hβ le_rfl le_rfl) hR hX w3
    (t := t) hr1 hrR (hG1 K) (C := M) (fun x => (hGF K _).trans (Fv_le hk hb _ _))
    fun x x' hx hx' h => by rw [Hf_congr (Nat.cast_nonneg K) (hG K) (hC' K) hx hx' h]
  simp only [massTot_cw] at h1
  rw [show stageLaw k (cw k β 0 0 (mk d y)) = stageLaw k x.2.1 by rw [hxw]] at h1
  have hAc : stageLaw k x.2.1 (Gd r₁ t)ᶜ ≤ δ := (h1 0).2.2.trans hδ
  have h2 : ∀ᵐ a ∂stageLaw k x.2.1, a ∈ Gd r₁ t → val k .right Φ (n + 1) (cutS x t a) ≤
      (⨆ K, ENNReal.ofReal (Hf (G K) 0 y t a.W)) + ε := by
    filter_upwards [ae_stage hk hr, hsL, hsR, N15_1M.ae_ready_reword hk.1 hr.1 t] with a hf hL hR' ho ha
    have e1 : rx a.W = a.toDrive.realDriver := rx_eq hf.frozen.1
    have e2 : (⨆ K, ENNReal.ofReal (Hf (G K) 0 y t a.W)) =
        Fv k β d Φ (n + 2) (pstn 0 y t a.toDrive.realDriver) := by
      rw [← e1]
      exact hsup _
    rw [e2]
    refine hcmp a hf ha ?_
    have hW : Continuous a.toDrive.realDriver := hf.frozen.1.comp continuous_real_toNNReal
    have hs := sm_bound hr1 hf.frozen.1 ha.2
    obtain ⟨p1, p2⟩ := pstn_pos (y := y) (hxw ▸ hf) ha.1 (hxw ▸ ho ha.1).1 (hL ha.1) (hR' ha.1)
    obtain ⟨p3, p4⟩ := pstn_order (y := y) (e := 0) hW t.coe_nonneg hr0
      (fun s hs' => hs _ (Real.toNNReal_le_iff_le_coe.2 hs'.2)) h0 hc hgap
      (by linarith [Real.sqrt_nonneg (t : ℝ)])
    exact ⟨p1, p2, p3, p4⟩
  refine (up_bound (s := .right) hk hb hxT hr (fun r _ => by rw [hxw]; exact w2 r) ht hA
    (measurableSet_gd r₁ t) inter_subset_left h2).trans ?_
  refine (add_le_add (?_ : _ ≤ q + (M * δ + ε))
    (add_le_add (mul_le_mul_right hAc M) (mul_le_mul_right hAc M))).trans_eq (add_assoc _ _ _)
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  refine (add_le_add (?_ : _ ≤ q + M * δ)
    ((mul_le_mul_right prob_le_one _).trans_eq (mul_one _))).trans_eq (add_assoc _ _ _)
  have hG2 : ∀ K, Measurable fun a : Stage => ENNReal.ofReal (Hf (G K) 0 y t a.W) := fun K =>
    (hG1 K).comp measurable_drvOf
  rw [lintegral_iSup hG2 fun K K' hK a => ENNReal.ofReal_le_ofReal (hmono _ hK)]
  refine iSup_le fun K => ((h1 K).1).trans (add_le_add (hq K) ?_)
  exact mul_le_mul_right hδ M

theorem exists_typical_time {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume : Measure ℝ), p t) {b : ℝ} (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < b ∧ p t := by
  haveI : (ae (volume.restrict (Ioo (0 : ℝ) b))).NeBot := ae_neBot.2 fun h0 => by
    have := congrArg (fun μ : Measure ℝ => μ univ) h0
    simp [hb] at this
    linarith
  have h3 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b), p t := ae_restrict_of_ae h
  obtain ⟨t, h1, h2⟩ := (h3.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨t, h2.1, h2.2, h1⟩

/-- **A mark that disappears into the root.** -/
theorem est_axis (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hβ : -2 < β) {Φ : Curve → ℝ≥0∞} (hΦ : Continuous Φ) (hU : UC Φ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, Φ c ≤ M) (n : ℕ) {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {y : Fin m → ℝ}
    {ys : ℕ → Fin m → ℝ} (hys : Tendsto ys atTop (𝓝 y)) (h0 : ∀ i, 0 < y i) (hy : StrictMono y)
    {e : ℕ → ℝ} (he0 : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0)) {x : St} {xs : ℕ → St}
    (hxw : x.2.1 = cw k β 0 0 (mk d y)) (hxs : ∀ j, (xs j).2.1 = cw k β (e j) 0 (mk d (ys j)))
    {r : ℕ → ℝ} (hN : Near x 0) (hNs : ∀ j, Near (xs j) (r j)) (hr : Tendsto r atTop (𝓝 0))
    (hA : Ame k .right Φ n x) (hAs : ∀ j, Ame k .right Φ n (xs j)) :
    val k .right Φ (n + 1) x ≤ liminf (fun j => val k .right Φ (n + 1) (xs j)) atTop := by
  have hα := avoid_gt hk
  refine ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ => ?_
  -- the constants
  set ε : ℝ≥0 := ε₀ / 10 with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  set η : ℝ≥0 := ε / (2 * (M.toNNReal + 1)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hMη : M * (2 * η : ℝ≥0) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hM, ← ENNReal.coe_mul, ENNReal.coe_le_coe, hη]
    have h1 : (0 : ℝ≥0) < M.toNNReal + 1 := by positivity
    rw [show M.toNNReal * (2 * (ε / (2 * (M.toNNReal + 1)))) = ε * (M.toNNReal / (M.toNNReal + 1)) by
      field_simp]
    exact mul_le_of_le_one_right zero_le ((div_le_one₀ h1).2 (le_add_of_nonneg_right zero_le_one))
  obtain ⟨r₀, hr₀, hcmp⟩ := org_compare hk hU (ε := (ε : ℝ≥0∞)) (ENNReal.coe_pos.2 hε0)
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_gap h0
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_gap (ι := {p : Fin m × Fin m // p.1 < p.2})
    (f := fun p => y p.1.2 - y p.1.1) fun p => sub_pos.2 (hy p.2)
  set c : ℝ := min c₁ c₂ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; have := lt_min hc₁ hc₂; positivity
  have hcy : ∀ i, 2 * c ≤ y i := fun i => by
    have := (min_le_left c₁ c₂).trans (hc₁' i); rw [hc]; linarith
  have hcg : ∀ i j, i < j → y i + 2 * c ≤ y j := fun i j hij => by
    have := (min_le_right c₁ c₂).trans (hc₂' ⟨(i, j), hij⟩); rw [hc]; simp only at this; linarith
  set Z : ℝ := |avoid k| + (|β| + ∑ i, |d i|) + |avoid k| + |β| with hZ
  obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ := (((terr_tendsto k Z c).eventually (gt_mem_nhds (ENNReal.coe_pos.2 hη0))).and
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < c / 10 by positivity)))).and
      self_mem_nhdsWithin |>.exists
  have hR0 : 0 < R := hR
  have hRX : 10 * R ≤ c := by have : R ≤ c / 10 := hR2; linarith
  set r₁ : ℝ := min r₀ (min (1 / 2) (R / 40)) with hr₁
  have hr10 : 0 < r₁ := by rw [hr₁]; positivity
  have hr1a : r₁ ≤ r₀ := min_le_left _ _
  have hr1b : r₁ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hr1c : r₁ ≤ R / 40 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ, hτ, hτ'⟩ := exists_time hk hα hβ (η := η * r₁) (by positivity)
  have hw := wd_facts (d := d) hk hβ le_rfl (mul_pos two_pos hc0) hcy hy
  have hxr : x.2.1.ready := by rw [hxw]; exact hw.1
  obtain ⟨t', ht0, htb, ht1, ht2⟩ := exists_typical_time
    ((ae_sep hk hxr .left (i := 0) (by rw [hxw]; simp [cw, Word.atSide, Side.select])).and
      (ae_sep hk hxr .right (i := 0) (by rw [hxw]; simp [cw, Word.atSide, Side.select])))
    (b := min (τ : ℝ) (r₁ ^ 2)) (lt_min hτ (by positivity))
  obtain ⟨t, rfl⟩ : ∃ t : ℝ≥0, (t : ℝ) = t' := ⟨⟨t', ht0.le⟩, rfl⟩
  have hsL := ht1 ht0.le
  have hsR := ht2 ht0.le
  simp only [Real.toNNReal_coe] at hsL hsR
  have ht : 0 < t := NNReal.coe_pos.1 ht0
  have htτ : t ≤ τ := NNReal.coe_le_coe.1 (htb.le.trans (min_le_left _ _))
  have hst : √(t : ℝ) ≤ r₁ := Real.sqrt_le_iff.2 ⟨hr10.le, htb.le.trans (min_le_right _ _)⟩
  have hrR : 24 * r₁ + 8 * √(t : ℝ) < R := by linarith
  -- the probability of a large driver
  have hsm : ∀ e' : ℝ, 0 ≤ e' → phi k (avoid k) β (oA t 1) (e', 0) < η * r₁ →
      terr k Z R c + stageLaw k (U (avoid k) β (e', 0)) (Sm r₁ t)ᶜ ≤ (2 * η : ℝ≥0) := fun e' he' h => by
    have h1 := sm_compl hk hα hβ (y := (e', 0)) he' le_rfl hr10 (t := t)
    have h2 : ENNReal.ofReal (phi k (avoid k) β (oA t 1) (e', 0) / r₁) ≤ (η : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr10).2 h.le)
    rw [two_mul, ENNReal.coe_add]
    exact add_le_add hR1.le (h1.trans h2)
  -- the regularized values
  obtain ⟨G, g0, g1, g2, g3, g4, g5⟩ := exists_lip (lsc_Fv (β := β) (d := d) hk HD hΦ hM hb (n + 2)) hM
    (Fv_le hk hb (n + 2))
  have hsmall : ∀ {w : Word} {a : Stage}, Facts w a → a ∈ Gd r₁ t →
      ∀ u : ℝ≥0, u ≤ t → |a.W u| ≤ r₀ := fun hf ha u hu => (sm_bound hr1b hf.frozen.1 ha.2 u hu).trans hr1a
  have key := limit_state (q := liminf (fun j => val k .right Φ (n + 1) (xs j)) atTop + (ε + ε))
    hk hβ hM hb hc0 (fun i => by linarith [hcy i]) hy (fun i j hij => by linarith [hcg i j hij])
    hR0 hRX ht hr10.le hr1b hrR hxw hN.tip hA hsL hsR (ε := ε) (fun a hf ha hP => ?_) g0 g2 g1 g4 g3 g5
    (hsm 0 le_rfl (hτ' t htτ)) fun K => ?_
  · refine key.trans ?_
    have h2 : (ε : ℝ≥0∞) + ε + (M * (2 * η : ℝ≥0) + ε + (M * (2 * η : ℝ≥0) + M * (2 * η : ℝ≥0))) ≤ ε₀ := by
      calc _ ≤ (ε : ℝ≥0∞) + ε + (ε + ε + (ε + ε)) := by gcongr
        _ ≤ ε₀ := by
          simp only [← ENNReal.coe_add]
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
          have : (ε : ℝ) = ε₀ / 10 := by rw [hε]; push_cast; ring
          push_cast
          linarith [ε₀.coe_nonneg]
    rw [add_assoc]
    exact add_le_add le_rfl h2
  · obtain ⟨Q, w, T⟩ := x
    simp only at hxw
    subst hxw
    exact (hcmp (n + 1) (hN.mono hr₀.le) hβ hd le_rfl hr₀.le ht (hst.trans hr1a) ha.1 (Pre.of_facts hf)
      (hsmall hf ha) hP).1
  · -- the means along the sequence
    have h1 := mean_low hk h81 hβ (Nat.cast_nonneg K) (g0 K) (g2 K) (g1 K) he0 he hys t
    refine lim_le_add h1 ?_ ?_
    · haveI := isProb_stage hk.1 (legal_U (y := (0, 0)) hα hβ le_rfl le_rfl).1
      refine ne_top_of_le_ne_top hM ((lintegral_mono fun a => (g4 K _).trans (Fv_le hk hb _ _)).trans ?_)
      rw [lintegral_const, measure_univ, mul_one]
    have a1 := (phi_axis_tendsto hk h81 hα hβ (lipF_oA (T := t) (h := 1) (by simp)) he0 he).eventually
      (gt_mem_nhds (hτ' t htτ))
    have a2 : ∀ᶠ j in atTop, dist (ys j) y < c / 2 :=
      (tendsto_iff_dist_tendsto_zero.1 hys).eventually (gt_mem_nhds (by positivity))
    filter_upwards [a1, a2, he.eventually (gt_mem_nhds hr₀), hr.eventually (gt_mem_nhds hr₀)]
      with j b1 b2 b3 b4
    have b5 : ∀ i, |ys j i - y i| < c / 2 := fun i => (dist_le_pi_dist (ys j) y i).trans_lt b2
    have hyj : StrictMono (ys j) := fun i i' hi => by
      have := (abs_lt.1 (b5 i)).2
      have := (abs_lt.1 (b5 i')).1
      linarith [hcg i i' hi]
    have hcj : ∀ i, c ≤ ys j i := fun i => by
      have := (abs_lt.1 (b5 i)).1
      linarith [hcy i]
    have hxj := hxs j
    refine (one_state hk hβ hM hb (he0 j).le hc0 hcj hyj hR0 hRX ht hr1b hrR (ε := ε) hxj (hNs j).tip
      (hAs j) (fun a hf ha hP => ?_) (Nat.cast_nonneg K) (g0 K) (g2 K) (g1 K) (g4 K)).trans ?_
    · have hNj := hNs j
      revert hf hNj hxj
      generalize xs j = x'
      obtain ⟨Q, w, T⟩ := x'
      intro hxj hf hNj
      simp only at hxj
      subst hxj
      exact (hcmp (n + 1) (hNj.mono b4.le) hβ hd (he0 j).le b3.le ht (hst.trans hr1a) ha.1
        (Pre.of_facts hf) (hsmall hf ha) hP).2
    · refine add_le_add le_rfl (add_le_add le_rfl ((mul_le_mul_right ?_ M).trans hMη))
      exact hsm (e j) (he0 j).le b1

end IGBlueprint.Lib.N8_2Fin
