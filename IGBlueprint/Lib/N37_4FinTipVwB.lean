import IGBlueprint.Lib.N37_4FinTipVwA
import IGBlueprint.Lib.N37_4FinTipTal
import IGBlueprint.Lib.N37_4FinTipGeo
import IGBlueprint.Lib.N29_6FinTip

/-!
# Node 37.4: the view at the tip of a plane ray

`exists_tip_view`: the chart of the exterior of a plane ray at the time `T`, near the point of the tip, is a slit view at the tip of the curve
`c`, if the ends of both boundary arcs of the chart are ends of `c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N29_6Fin (face off)
open IGBlueprint.Lib.N28_1Fin (cis_add_turn)
open IGBlueprint.Lib.N29_7Fin (exp_mem_D exp_mem_cl)

variable {e : PlaneRay} {T δ : ℝ} {C : Window} {c : Curve}

/-- The chart near the tip, with values in the sphere. -/
def tg (e : PlaneRay) (T : ℝ) (z : ℂ) : Sph := e.inv T (pt (cexp (I * (((-e.U T : ℝ) : ℂ) + z))))

/-- The boundary values. -/
def tb (e : PlaneRay) (T y : ℝ) : Sph := e.inv T (cpt (-e.U T + y))

theorem tg_real (y : ℝ) : tg e T (y : ℂ) = tb e T y := by
  unfold tg tb cpt cis; congr 3; push_cast; ring

theorem shift_im (u : ℝ) (z : ℂ) : (((u : ℝ) : ℂ) + z).im = z.im := by simp

theorem tg_cont (hat : e.atTip T) : ContinuousOn (tg e T) {z | 0 ≤ z.im} := by
  refine hat.1.1.2.comp (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn fun z hz => ?_
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ (exp_mem_cl (by rw [shift_im]; exact hz)))

theorem tb_cont (hat : e.atTip T) : Continuous (tb e T) := by
  have h1 : Continuous fun y : ℝ => tg e T (y : ℂ) := (tg_cont hat).comp_continuous Complex.continuous_ofReal fun y => by simp
  exact h1.congr fun y => tg_real y

theorem tb_zero (hat : e.atTip T) : tb e T 0 = pt (e.η T) := by
  rw [← hat.2]; unfold tb cpt; rw [add_zero, N29_6Fin.cis_w]

/-- The banks in terms of the boundary values. -/
theorem face_tb (s : Side) (x : ℝ) : face e T s x = tb e T (s.select (-(e.X T * (1 - x))) ((2 * π - e.X T) * (1 - x))) := by
  unfold face tb cpt
  cases s
  · have h : off e T .left x - e.U T = -e.U T + -(e.X T * (1 - x)) + 2 * π * (1 : ℤ) := by simp only [off, Side.select, ite_true]; push_cast; ring
    rw [h, cis_add_turn]; rfl
  · have h : off e T .right x - e.U T = -e.U T + (2 * π - e.X T) * (1 - x) := by simp only [off, Side.select, reduceCtorEq, ite_false]; ring
    rw [h]; rfl

theorem face_contT (hat : e.atTip T) (s : Side) : Continuous (face e T s) := by
  have h : face e T s = fun x => tb e T (s.select (-(e.X T * (1 - x))) ((2 * π - e.X T) * (1 - x))) := funext (face_tb s)
  rw [h]
  cases s
  · exact (tb_cont hat).comp (by simp only [Side.select, ite_true]; fun_prop)
  · exact (tb_cont hat).comp (by simp only [Side.select, reduceCtorEq, ite_false]; fun_prop)

/-- A bank is not constant near the tip. -/
theorem face_nconst (hat : e.atTip T) (hX : e.X T ∈ Ioo 0 (2 * π)) (s : Side) : ∀ u ∈ Ico (0 : ℝ) 1, ¬ ∀ x ∈ Icc u 1, face e T s x = face e T s 1 := by
  intro u hu hc
  have key : ∀ k : ℝ, k ≠ 0 → (∀ x, face e T s x = tb e T (k * (1 - x))) → False := by
    intro k hk hf
    have hl : 0 < 1 - u := by linarith [hu.2]
    have h1 : ∀ y, y / k ∈ Ioo 0 (1 - u) → tb e T y = tb e T 0 := fun y hy => by
      have h2 := hc (1 - y / k) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hf, hf] at h2
      simpa [mul_div_cancel₀ _ hk] using h2
    rcases hk.lt_or_gt with h | h
    · refine ArcNonconstancy.not_const_on_arc hat.1.1 (a := -e.U T + k * (1 - u)) (b := -e.U T) (by nlinarith) (tb e T 0) fun t ht => ?_
      have h3 := h1 (t + e.U T) ⟨div_pos_of_neg_of_neg (by linarith [ht.2]) h, by rw [div_lt_iff_of_neg h]; nlinarith [ht.1]⟩
      rw [← h3]; unfold tb; congr 2; ring
    · refine ArcNonconstancy.not_const_on_arc hat.1.1 (a := -e.U T) (b := -e.U T + k * (1 - u)) (by nlinarith) (tb e T 0) fun t ht => ?_
      have h3 := h1 (t + e.U T) ⟨div_pos (by linarith [ht.1]) h, by rw [div_lt_iff₀ h]; nlinarith [ht.2]⟩
      rw [← h3]; unfold tb; congr 2; ring
  cases s
  · exact key (-e.X T) (by linarith [hX.1]) fun x => by rw [face_tb]; simp only [Side.select, ite_true]; congr 1; ring
  · exact key (2 * π - e.X T) (by linarith [hX.2]) fun x => by rw [face_tb]; simp only [Side.select, reduceCtorEq, ite_false]

/-- The bank of the view is a piece of the boundary arc. -/
theorem bank_tb (hat : e.atTip T) (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) (h0 : x ≠ 0) :
    Curve.ofFun (fun t => tb e T (jr δ (t * x))) = Curve.ofFun fun t => tb e T (jr δ x * t) := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ Ioi (-1 : ℝ) := fun t ht => by
    show -1 < t * x
    rcases le_or_gt 0 x with h | h
    · nlinarith [mul_nonneg ht.1 h]
    · nlinarith [ht.2, ht.1]
  have hj : jr δ x ≠ 0 := fun h => h0 ((jr_mono hδ).injOn hx (show (-1 : ℝ) < 0 by norm_num) (h.trans (jr_zero δ).symm))
  have hsg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → jr δ (s * x) / jr δ x ≤ jr δ (t * x) / jr δ x := fun s hs t ht hst => by
    rcases h0.lt_or_gt with h | h
    · have h1 : jr δ x < 0 := by rw [← jr_zero δ]; exact jr_mono hδ hx (show (-1 : ℝ) < 0 by norm_num) h
      exact div_le_div_of_nonpos_of_le h1.le ((jr_mono hδ).monotoneOn (hI t ht) (hI s hs) (by nlinarith))
    · have h1 : 0 < jr δ x := by rw [← jr_zero δ]; exact jr_mono hδ (show (-1 : ℝ) < 0 by norm_num) hx h
      exact div_le_div_of_nonneg_right ((jr_mono hδ).monotoneOn (hI s hs) (hI t ht) (by nlinarith)) h1.le
  rw [← N11_1FinFin.upTo_one, ← N11_1FinFin.upTo_one (F := fun t => tb e T (jr δ x * t))]
  refine N11_1FinFin.upTo_clock (φ := fun t => jr δ (t * x) / jr δ x) zero_le_one (by simp [jr_zero]) (by simp [hj]) hsg ?_ ?_ fun t ht => ?_
  · exact ((jr_cont δ).comp (by fun_prop) hI).div_const _
  · exact ((tb_cont hat).comp (by fun_prop)).continuousOn
  · rw [mul_div_cancel₀ _ hj]

/-- **The view at the tip.** -/
theorem exists_tip_view (hat : e.atTip T) (hX : e.X T ∈ Ioo 0 (2 * π)) (hfin : c.finish = pt (e.η T)) (hC : e.η T ∈ points C)
    (hsub : ∀ z ∈ points C, z ∈ c.finiteTrace → z ∈ e.trace T)
    (htail : ∀ s : Side, ∃ u ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ico u 1, ∃ t ∈ Ico (0 : ℝ) 1, bk (face e T s) r = c.part 1 t) :
    ∃ v : SlitView, v.atTip (Rm C c) c := by
  have hzero : tg e T 0 = pt (e.η T) := by rw [← Complex.ofReal_zero, tg_real, tb_zero hat]
  -- near the tip the values are in the face
  obtain ⟨δ₀, hδ₀, hnear⟩ : ∃ δ₀ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < δ₀ → tg e T z ∈ onSphere C := by
    have h1 : IsOpen (onSphere C) := OnePoint.isOpenEmbedding_coe.isOpenMap _ C.isOpen
    have h2 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, tg e T z ∈ onSphere C :=
      (tg_cont hat 0 (by simp)) (h1.mem_nhds (by rw [hzero]; exact mem_image_of_mem pt hC))
    obtain ⟨δ₀, h3, h4⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨δ₀, h3, fun z hz hn => h4 ⟨by simpa using hn, hz⟩⟩
  obtain ⟨u₁, hu₁, ht₁⟩ := htail .left
  obtain ⟨u₂, hu₂, ht₂⟩ := htail .right
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃, hδ₄⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ π ∧ δ ≤ e.X T * (1 - u₁) ∧ δ ≤ (2 * π - e.X T) * (1 - u₂) :=
    ⟨min (min δ₀ π) (min (e.X T * (1 - u₁)) ((2 * π - e.X T) * (1 - u₂))),
      lt_min (lt_min hδ₀ Real.pi_pos) (lt_min (mul_pos hX.1 (by linarith [hu₁.2])) (mul_pos (by linarith [hX.2]) (by linarith [hu₂.2]))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set S : Set ℂ := H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1) with hS
  have hjS : ∀ z ∈ S, 0 ≤ (jm δ z).im ∧ ‖jm δ z‖ < δ₀ := fun z hz => ⟨by
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact (show 0 < (jm δ z).im from jm_im hδ hz).le
    · simp only; rw [jm_real δ hx, Complex.ofReal_im], (jm_norm hδ hz).trans_le hδ₁⟩
  set φ : ℂ → ℂ := fun z => value (tg e T (jm δ z)) with hφ
  have hval : ∀ z ∈ S, pt (φ z) = tg e T (jm δ z) ∧ φ z ∈ points C := fun z hz => by
    obtain ⟨w, hw, he⟩ := hnear _ (hjS z hz).1 (hjS z hz).2
    have h1 : φ z = w := by rw [hφ]; simp only; rw [← he]; rfl
    rw [h1]; exact ⟨he, hw⟩
  have hexp : ∀ z ∈ H, cexp (I * (((-e.U T : ℝ) : ℂ) + jm δ z)) ∈ (puncDisc : Set ℂ) := fun z hz =>
    ⟨exp_mem_D (by rw [shift_im]; exact jm_im hδ hz), Complex.exp_ne_zero _⟩
  have hbij := isConformalBijection_chart hat.1
  have h1 : (fun x : ℝ => (x : ℂ)) '' Ioi (-1) ⊆ S := subset_union_right
  have hreal : ∀ x : ℝ, -1 < x → pt (φ x) = tb e T (jr δ x) := fun x hx => by
    rw [(hval _ (Or.inr ⟨x, hx, rfl⟩)).1, jm_real δ hx, tg_real]
  have hφ0 : φ 0 = e.η T := by
    have := hreal 0 (by norm_num)
    rw [jr_zero, tb_zero hat] at this
    simpa using OnePoint.coe_injective this
  have hcont : ContinuousOn φ S := by
    have h2 : ContinuousOn (fun z => pt (φ z)) S :=
      ((tg_cont hat).comp (jm_cont δ) fun z hz => (hjS z hz).1).congr fun z hz => (hval z hz).1
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 h2
  -- the banks
  have hbank : ∀ x : ℝ, -1 < x → x ≠ 0 → ∃ t ∈ Ico (0 : ℝ) 1, Curve.ofFun (fun t => pt (φ ((t * x : ℝ) : ℂ))) = c.part 1 t := fun x hx h0 => by
    have h2 : Curve.ofFun (fun t => pt (φ ((t * x : ℝ) : ℂ))) = Curve.ofFun fun t => tb e T (jr δ x * t) := by
      rw [← bank_tb hat hδ hx h0]
      refine N5_2.ofFun_congr fun t ht => hreal _ ?_
      rcases le_or_gt 0 x with h | h
      · nlinarith [mul_nonneg ht.1 h]
      · nlinarith [ht.2, ht.1]
    have h3 := abs_lt.1 (jr_abs hδ hx)
    rcases h0.lt_or_gt with h | h
    · have h4 : jr δ x < 0 := by rw [← jr_zero δ]; exact jr_mono hδ hx (show (-1 : ℝ) < 0 by norm_num) h
      have h5 := hX.1
      obtain ⟨t, ht, h6⟩ := ht₁ (1 + jr δ x / e.X T) ⟨by
        have : -(1 - u₁) ≤ jr δ x / e.X T := by rw [le_div_iff₀ h5]; nlinarith [h3.1]
        linarith, by linarith [div_neg_of_neg_of_pos h4 h5]⟩
      refine ⟨t, ht, h2.trans (Eq.trans ?_ h6)⟩
      unfold bk; congr 1; funext r
      rw [face_tb]; simp only [Side.select, ite_true]; congr 1
      field_simp; ring
    · have h4 : 0 < jr δ x := by rw [← jr_zero δ]; exact jr_mono hδ (show (-1 : ℝ) < 0 by norm_num) hx h
      have h5 : 0 < 2 * π - e.X T := by linarith [hX.2]
      obtain ⟨t, ht, h6⟩ := ht₂ (1 - jr δ x / (2 * π - e.X T)) ⟨by
        have : jr δ x / (2 * π - e.X T) ≤ 1 - u₂ := by rw [div_le_iff₀ h5]; nlinarith [h3.2]
        linarith, by linarith [div_pos h4 h5]⟩
      refine ⟨t, ht, h2.trans (Eq.trans ?_ h6)⟩
      unfold bk; congr 1; funext r
      rw [face_tb]; simp only [Side.select, reduceCtorEq, ite_false]; congr 1
      field_simp; ring
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, pt z = c.run t → z ∈ c.finiteTrace := fun t ht z hz => ⟨t, ht, hz.symm⟩
  have hd : DifferentiableOn ℂ φ H := by
    have h2 : DifferentiableOn ℂ (fun z => cexp (I * (((-e.U T : ℝ) : ℂ) + jm δ z))) H :=
      (((jm_diff δ).const_add _).const_mul I).cexp
    exact hbij.1.comp h2 fun z hz => hexp z hz
  have hi : InjOn φ H := by
    intro z hz w hw h
    have h2 := hbij.2.injOn (hexp z hz) (hexp w hw) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : jm δ z - jm δ w = 2 * π * n := by
      have h4 : I * (jm δ z - jm δ w - 2 * π * n) = 0 := by linear_combination hn
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left I_ne_zero)
    have h4 : ‖jm δ z - jm δ w‖ < 2 * π :=
      (norm_sub_le _ _).trans_lt (by linarith [jm_norm hδ (Or.inl hz : z ∈ S), jm_norm hδ (Or.inl hw : w ∈ S)])
    have h5 : n = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h7 : ‖jm δ z - jm δ w‖ = 2 * π * |(n : ℝ)| := by
        rw [h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp
      nlinarith [Real.pi_pos]
    rw [h5, Int.cast_zero, mul_zero, sub_eq_zero] at h3
    exact jm_inj hδ hz hw h3
  have hm : MapsTo φ H (points (Rm C c)) := by
    intro z hz
    obtain ⟨h2, h3⟩ := hval z (Or.inl hz)
    rw [points_rm]
    refine ⟨h3, fun h4 => ?_⟩
    have h5 : pt (φ z) ∈ unboundedComp (e.trace T) := by
      rw [h2]; exact hat.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hexp z hz).1)
    exact connectedComponentIn_subset _ _ h5 (mem_image_of_mem pt (hsub _ h3 h4))
  have hb : ∀ x ∈ Ioi (-1 : ℝ), φ x ∉ points (Rm C c) := by
    intro x hx h2
    rw [points_rm] at h2
    refine h2.2 ?_
    by_cases h0 : x = 0
    · refine hrun 1 ⟨zero_le_one, le_rfl⟩ _ ?_
      rw [h0, Complex.ofReal_zero, hφ0]; exact hfin.symm
    · obtain ⟨t, ht, h3⟩ := hbank x hx h0
      have hc1 : ContinuousOn (fun r : ℝ => pt (φ ((r * x : ℝ) : ℂ))) unitInterval := by
        refine OnePoint.continuous_coe.comp_continuousOn (hcont.comp (by fun_prop) fun r hr => Or.inr ⟨r * x, ?_, rfl⟩)
        show -1 < r * x
        rcases le_or_gt 0 x with h | h
        · nlinarith [mul_nonneg hr.1 h]
        · nlinarith [hr.2, hr.1, show -1 < x from hx]
      have h4 : pt (φ x) ∈ (c.part 1 t).trace := by
        rw [← h3, N5_2.trace_ofFun hc1]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      unfold Curve.part at h4
      have hm : ∀ r ∈ unitInterval, 1 + (t - 1) * r ∈ unitInterval := fun r hr => by
        constructor <;> nlinarith [ht.1, ht.2, hr.1, hr.2]
      rw [N5_2.trace_ofFun (f := fun r => c.run (1 + (t - 1) * r)) ((N5_2Fin.continuousOn_run c).comp (by fun_prop) hm)] at h4
      obtain ⟨r, hr, h5⟩ := h4
      exact hrun _ (hm r hr) _ h5.symm
  obtain ⟨v, hv, hvI, hvf⟩ := view_of_map (B := Rm C c) (φ := φ) (I := Ioi (-1)) isOpen_Ioi ordConnected_Ioi (by simp) hd hi hm hcont hb
  refine ⟨v, hv, ?_, fun x hx h0 => ?_⟩
  · rw [hvf, hφ0, hfin]
  · rw [hvI] at hx
    obtain ⟨t, ht, h2⟩ := hbank x hx h0
    refine ⟨t, ht, Eq.trans ?_ h2⟩
    unfold SlitView.bank; congr 1; funext r; exact hvf _

end IGBlueprint.Lib.N37_4Fin
