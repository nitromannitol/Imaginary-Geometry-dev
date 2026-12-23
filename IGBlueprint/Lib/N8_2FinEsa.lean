import IGBlueprint.Lib.N8_2FinOlw
import IGBlueprint.Lib.N8_2FinSep
import IGBlueprint.Lib.N8_2FinOrg
import IGBlueprint.Lib.N8_2FinLip
import IGBlueprint.Lib.N8_2FinEnt

/-!
# Node 8.2: preparations for the comparison at a small time

`exists_time`: the driver from two adjacent seeds is small up to a small time. `sm_compl`: the event
that it is not small. `massTot_cw`, `cum_near`: the words of the last piece near the root. `pstn_pos`:
the images of the marks at a small typical time are in the interior.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N7_3Fin (Facts pushed)
open InteractingSLE.MartChar.RealFlow

variable {K k α β : ℝ} {m : ℕ}

theorem oA_time {x : Pth} (hx : Continuous x) (h0 : x 0 = 0) {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => oA (τ n) 1 x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le oA_nonneg, fun a ha => ?_⟩
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ≥0), |x u| < a / 2 := by
    have := (hx.abs.tendsto 0)
    rw [h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨b, hb, hb'⟩ := (nhds_bot_basis (α := ℝ≥0)).eventually_iff.1 h1
  filter_upwards [hτ.eventually (gt_mem_nhds hb)] with n hn
  refine (oA_le fun u hu => ?_).trans_lt (half_lt_self ha)
  rw [one_mul]
  exact (m1_le_abs _).trans (hb' (mem_Iio.2 (hu.trans_lt hn))).le

theorem oA_time_mono {x : Pth} (hx : Continuous x) {t T : ℝ≥0} (h : t ≤ T) : oA t 1 x ≤ oA T 1 x :=
  oA_le fun _ hu => le_oA hx (hu.trans h)

theorem phi_oA_mono (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) {t T : ℝ≥0} (h : t ≤ T) :
    phi K α β (oA t 1) (0, 0) ≤ phi K α β (oA T 1) (0, 0) := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  rw [phi_eq _ measurable_oA, phi_eq _ measurable_oA]
  have hi : ∀ T : ℝ≥0, Integrable (fun a : Stage => oA T 1 a.W) (stageLaw K (U α β (0, 0))) := fun T =>
    Integrable.of_bound (measurable_oA.comp measurable_drvOf).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg oA_nonneg]; exact oA_le_one)
  refine integral_mono_ae (hi t) (hi T) ?_
  filter_upwards [ae_cont hK hl] with a ha
  exact oA_time_mono ha.1 h

theorem exists_time (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ≥0, 0 < τ ∧ ∀ t ≤ τ, phi K α β (oA t 1) (0, 0) < η := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  set τ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hτ
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => phi K α β (oA (τ n) 1) (0, 0)) atTop (𝓝 0) := by
    simp only [phi_eq _ measurable_oA]
    have := tendsto_integral_of_dominated_convergence (μ := stageLaw K (U α β (0, 0)))
      (F := fun n a => oA (τ n) 1 a.W) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_oA.comp measurable_drvOf).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun a => by rw [Real.norm_of_nonneg oA_nonneg]; exact oA_le_one)
      (by filter_upwards [ae_cont hK hl] with a ha using oA_time ha.1 ha.2 hτ0)
    simpa using this
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hη)).exists
  exact ⟨τ n, by positivity, fun t ht => (phi_oA_mono hK hα hβ ht).trans_lt hn⟩

theorem sm_compl (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) {y : ℝ × ℝ} (h1 : 0 ≤ y.1)
    (h2 : 0 ≤ y.2) {r₀ : ℝ} (hr : 0 < r₀) {t : ℝ≥0} :
    stageLaw K (U α β y) (Sm r₀ t)ᶜ ≤ ENNReal.ofReal (phi K α β (oA t 1) y / r₀) := by
  have hl : (U α β y).legal := legal_U hα hβ h1 h2
  haveI := isProb_stage hK.1 hl.1
  have hi : Integrable (fun a : Stage => oA t 1 a.W) (stageLaw K (U α β y)) :=
    Integrable.of_bound (measurable_oA.comp measurable_drvOf).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg oA_nonneg]; exact oA_le_one)
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := stageLaw K (U α β y))
    (f := fun a : Stage => oA t 1 a.W) (ae_of_all _ fun a => oA_nonneg) hi r₀
  rw [phi_eq _ measurable_oA]
  refine (measure_mono (t := {a : Stage | r₀ ≤ oA t 1 a.W}) fun a ha =>
    (not_le.1 (show ¬ oA t 1 a.W ≤ r₀ from ha)).le).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hr).2 h3)

theorem absMass_eq (l : Marks) : absMass l = (l.map fun a => |a.2|).sum := by
  unfold absMass
  rw [← List.sum_ofFn, ← List.ofFn_get (l.map fun a => |a.2|)]
  congr 1
  refine List.ext_get (by simp) fun i h1 h2 => by simp

theorem massTot_cw (d y : Fin m → ℝ) (e e' : ℝ) :
    massTot (cw k β e 0 (mk d y)) (U (avoid k) β (e', 0)) =
      |avoid k| + (|β| + ∑ i, |d i|) + |avoid k| + |β| := by
  simp only [massTot, absMass_eq, cw, U, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, add_zero]

theorem cum_near {d y : Fin m → ℝ} {e X : ℝ} (he : 0 ≤ e) (hy : StrictMono y) (h0 : ∀ i, 0 < y i)
    (hX : ∀ i, X ≤ y i) (s : Side) (r : ℝ) (hr : 0 ≤ r) (hrX : r < X) :
    (cw k β e 0 (mk d y)).cum s r = (U (avoid k) β (e, 0)).cum s r := by
  have hl := mk_pairwise (d := d) hy
  have hlq : ∀ a ∈ mk d y, (0 : ℝ) ≤ a.1 := fun a ha => by
    obtain ⟨i, rfl⟩ := mem_mk.1 ha
    exact (h0 i).le
  have e1 : U (avoid k) β (e, 0) = cw k β e 0 [] := rfl
  rw [e1]
  cases s
  · rw [cw_left he le_rfl hl hlq, cw_left he le_rfl List.Pairwise.nil (by simp)]
  · rw [cw_right he le_rfl hl hlq, cw_right he le_rfl List.Pairwise.nil (by simp), List.map_cons,
      List.map_cons, List.sum_cons, List.sum_cons, sum_none fun a ha => ?_]
    · simp
    · obtain ⟨i, rfl⟩ := mem_mk.1 ha
      exact hrX.trans_le (hX i)

/-- The first two positions are positive at a typical time. -/
theorem pstn_pos {d y : Fin m → ℝ} {a : Stage} {t : ℝ≥0}
    (hF : Facts (cw k β 0 0 (mk d y)) a) (ht : (t : ℝ≥0∞) < a.life)
    (ho : (a.reword (cw k β 0 0 (mk d y)) t).ordered) (hL : a.W t ≠ a.V .left 0 t)
    (hR : a.W t ≠ a.V .right 0 t) :
    0 < (pstn 0 y t a.toDrive.realDriver).1 ∧ 0 < (pstn 0 y t a.toDrive.realDriver).2.1 := by
  have e1 := reword_lt hF ht
  rw [pushed_cw] at e1
  obtain ⟨-, h1, -, h2⟩ := ho
  have h3 : a.V .left 0 t - a.W t ≤ 0 := by
    have := h1 ⟨0, by simp [Stage.reword, cw]⟩
    simpa [Word.xL, Stage.reword, cw, Drive.left] using this
  have h4 : 0 ≤ a.V .right 0 t - a.W t := by
    have := h2 ⟨0, by simp [Stage.reword, cw]⟩
    simpa [Word.xR, Stage.reword, cw, Drive.right] using this
  have h5 : a.V .left 0 t - a.W t = -(pstn 0 y t a.toDrive.realDriver).1 := by
    have := congrArg (fun w : Word => (w.left.map Prod.fst).head?) e1
    simpa [Stage.reword, cw, Drive.left] using this
  have h6 : a.V .right 0 t - a.W t = (pstn 0 y t a.toDrive.realDriver).2.1 := by
    have := congrArg (fun w : Word => (w.right.map Prod.fst).head?) e1
    simpa [Stage.reword, cw, Drive.right] using this
  refine ⟨?_, ?_⟩
  · have := lt_of_le_of_ne h3 fun h => hL (sub_eq_zero.1 h).symm
    linarith
  · have := lt_of_le_of_ne h4 fun h => hR (sub_eq_zero.1 h.symm).symm
    linarith

/-- The order of the positions of the other marks at a small time. -/
theorem pstn_order {W : ℝ → ℝ} (hW : Continuous W) {t r₀ c : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r₀)
    (h : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ r₀) {y : Fin m → ℝ} (h0 : ∀ i, c ≤ y i) (hc : 0 < c)
    (hy : ∀ i j, i < j → y i + c ≤ y j) (htr : 2 * √t + 4 * r₀ < c) {e : ℝ} :
    (∀ i, (pstn e y t W).2.1 < (pstn e y t W).2.2 i) ∧
      ∀ i j, i < j → (pstn e y t W).2.2 i < (pstn e y t W).2.2 j := by
  have h1 : ∀ x : ℝ, 0 ≤ x → |rightImg W x t - √(x ^ 2 + 4 * t)| ≤ r₀ := fun x hx => by
    have := rightImg_near (W := W) (W' := fun _ => 0) hW continuous_const ht hr
      (fun s hs => by rw [sub_zero]; exact h s hs) x x
    rwa [N1_2.rightImg_zero_driver hx ht, sub_self, abs_zero, add_zero] at this
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ √(x ^ 2 + 4 * t) ∧ √(x ^ 2 + 4 * t) ≤ x + 2 * √t := fun x hx => by
    refine ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, mul_nonneg hx (Real.sqrt_nonneg t)]
  have key : ∀ x x' : ℝ, 0 ≤ x → x + c ≤ x' → N6_4Fin.posR W t x < N6_4Fin.posR W t x' := by
    intro x x' hx hxx
    have hx' : 0 ≤ x' := by linarith
    show rightImg W x t - W t < rightImg W x' t - W t
    have a1 := (abs_le.1 (h1 x hx)).2
    have a2 := (abs_le.1 (h1 x' hx')).1
    linarith [(h2 x hx).2, (h2 x' hx').1]
  exact ⟨fun i => key 0 (y i) le_rfl (by linarith [h0 i]),
    fun i j hij => key (y i) (y j) (hc.le.trans (h0 i)) (hy i j hij)⟩

end IGBlueprint.Lib.N8_2Fin
