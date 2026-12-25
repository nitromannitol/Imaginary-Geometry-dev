import MoT.S03F4J

/-!
# F4, part K: regular functions in a smaller cell; the conditional form
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The centre of the circle of a cell. -/
def ctr : Cell → ℂ
  | .disk z _ => z
  | .half x _ => x

theorem full_eq (C : Cell) : points C.full = Metric.ball (ctr C) C.rad := by cases C <;> rfl

theorem dom_body (C : Cell) : points C.dom ⊆ C.body := by
  cases C with
  | disk z r => exact subset_rfl
  | half x r => exact fun w hw => ⟨hw.1, le_of_lt (show 0 < w.im from hw.2)⟩

theorem body_compact (C : Cell) {t : ℝ} (ht : t < C.rad) :
    ∃ K, IsCompact K ∧ K ⊆ C.body ∧ C.body ∩ Metric.ball (ctr C) t ⊆ K := by
  cases C with
  | disk z r =>
    exact ⟨Metric.closedBall z t, isCompact_closedBall z t, Metric.closedBall_subset_ball ht,
      fun w hw => Metric.ball_subset_closedBall hw.2⟩
  | half x r =>
    exact ⟨Metric.closedBall (x : ℂ) t ∩ {w | 0 ≤ w.im},
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im),
      fun w hw => ⟨Metric.closedBall_subset_ball ht hw.1, hw.2⟩,
      fun w hw => ⟨Metric.ball_subset_closedBall hw.2, hw.1.2⟩⟩

/-- A Lipschitz function, unchanged in a ball and cut off to zero outside a larger ball. -/
theorem cut_lip {f : ℂ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (a : ℂ) {s t : ℝ} (hst : s < t) :
    ∃ u : ℂ → ℝ, (∃ L', LipschitzWith L' u) ∧ tsupport u ⊆ Metric.closedBall a t ∧
      (∀ z, dist z a < s → u z = f z) ∧ ∀ z, f z = 0 → u z = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall a s).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hts : 0 < t - s := by linarith
  let A : ℝ := |M| / (t - s)
  have hA : 0 ≤ A := by positivity
  let c : ℂ → ℝ := fun z => max 0 (A * (t - dist z a))
  have hc : LipschitzWith A.toNNReal c := by
    refine LipschitzWith.const_max (LipschitzWith.of_dist_le_mul fun x y => ?_) 0
    rw [Real.dist_eq, Real.coe_toNNReal _ hA, ← mul_sub, abs_mul, abs_of_nonneg hA]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [show t - dist x a - (t - dist y a) = dist y a - dist x a by ring, abs_sub_comm]
    exact abs_dist_sub_le x y a
  have hc0 : ∀ z, t ≤ dist z a → c z = 0 := fun z hz =>
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos hA (by linarith))
  refine ⟨fun z => max (-c z) (min (c z) (f z)), ⟨_, hc.neg.max (hc.min hf)⟩, ?_, fun z hd => ?_,
    fun z hz => ?_⟩
  · refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra h
    refine hz ?_
    show max (-c z) (min (c z) (f z)) = 0
    rw [hc0 z (le_of_lt (not_le.1 h))]
    simp
  · have h2 : |f z| ≤ |M| := (hM z (le_of_lt hd)).trans (le_abs_self M)
    have h3 : |M| ≤ c z := by
      refine le_trans ?_ (le_max_right _ _)
      show |M| ≤ |M| / (t - s) * (t - dist z a)
      rw [div_mul_eq_mul_div, le_div_iff₀ hts]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
    have h4 := abs_le.1 (h2.trans h3)
    show max (-c z) (min (c z) (f z)) = f z
    rw [min_eq_right h4.2, max_eq_right h4.1]
  · have h1 : 0 ≤ c z := le_max_left _ _
    show max (-c z) (min (c z) (f z)) = 0
    rw [hz, min_eq_right h1, max_eq_right (by linarith)]

/-- Cutoff near the circle. -/
theorem exists_cut (C : Cell) {s : ℝ} (hsr : s < C.rad) {g : ℂ → ℝ} (hg : C.Reg g) :
    ∃ u ∈ cellDir C, ∀ z ∈ C.body, dist z (ctr C) < s → u z = g z := by
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  obtain ⟨K, hK, hKb, hbK⟩ := body_compact C (t := t) htr
  obtain ⟨L, hL⟩ := (hg.mono hKb).exists_lipschitzOnWith_of_compact hK
  obtain ⟨f, hf, hfg⟩ := hL.extend_real
  obtain ⟨u, h1, h2, h3, -⟩ := cut_lip hf (ctr C) hst
  refine ⟨u, ⟨h1, ?_, ?_⟩, fun z hz hd => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans h2)
  · rw [full_eq]; exact h2.trans (Metric.closedBall_subset_ball htr)
  · rw [h3 z hd]; exact (hfg (hbK ⟨hz, lt_trans hd hst⟩)).symm

theorem conc_le (C : Cell) {s : ℝ} (hsr : s < C.rad) : (C.conc s).dom ≤ C.dom := by
  cases C with
  | disk z r => exact Metric.ball_subset_ball (le_of_lt hsr)
  | half x r => exact fun w hw => ⟨Metric.ball_subset_ball (le_of_lt hsr) hw.1, hw.2⟩

theorem conc_ball (C : Cell) {s : ℝ} : ∀ z ∈ points (C.conc s).dom, dist z (ctr C) < s := by
  cases C with
  | disk z r => exact fun w hw => hw
  | half x r => exact fun w hw => hw.1

theorem reg_loc (C : Cell) {g : ℂ → ℝ} (hg : C.Reg g) : LocallyIntegrableOn g (points C.dom) :=
  (hg.continuousOn.mono (dom_body C)).locallyIntegrableOn (measurableSet_points _)

theorem Equi.map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α}
    (h : Equi μ ν) {f : α → β} (hf : Measurable f) : Equi (μ.map f) (ν.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

theorem local_equiv_aux (C : Cell) {s : ℝ} (hs : 0 < s) (hsr : s < C.rad) {Z : Ω → Fld C.dom}
    (hZ : C.IsLocal P Z) {g : ℂ → ℝ} (hg : C.Reg g) :
    Equi (P.map fun ω => restrictField (C.conc s).dom (Z ω + regular C.dom g))
      (P.map fun ω => restrictField (C.conc s).dom (Z ω)) := by
  obtain ⟨u, hu, hug⟩ := exists_cut C hsr hg
  have hr : 0 < C.rad := hs.trans hsr
  have hle := conc_le C hsr
  have hN := nice_lip C.full C.dom
  obtain ⟨X, -, -, -, hE⟩ := shift_cell_aux C hr hZ
    (FinE.of_mem (V := cellDir C) hu (hN.cont u hu) (hN.grad u hu))
  have hZm : Measurable Z := isLocal_measurable hZ
  have hR := Lib.N2_3R.measurable_restrictField hle
  have h1 := hE.map hR
  have hZa : Measurable fun ω => Z ω + regular C.dom u := (Lib.N25_2.measurable_add_fld _).comp hZm
  rw [Measure.map_map hR hZa, Measure.map_map hR hZm] at h1
  have e : (fun ω => restrictField (C.conc s).dom (Z ω + regular C.dom g)) =
      restrictField (C.conc s).dom ∘ fun ω => Z ω + regular C.dom u := by
    funext ω
    refine DFunLike.ext _ _ fun φ => ?_
    show restrictField (C.conc s).dom (Z ω + regular C.dom g) φ =
      restrictField (C.conc s).dom (Z ω + regular C.dom u) φ
    rw [restrict_eval hle, restrict_eval hle]
    show Z ω _ + regular C.dom g _ = Z ω _ + regular C.dom u _
    rw [regular_eval (reg_loc C hg), regular_eval (hN.loc hu)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_apply hle]
    by_cases hz : z ∈ points (C.conc s).dom
    · rw [hug z (dom_body C (hle hz)) (conc_ball C z hz)]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  rw [e]
  exact h1

theorem reg_aux (C : Cell) {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g C.body) : C.Reg g := by
  have hc : Convex ℝ C.body := by
    cases C with
    | disk z r => exact convex_ball z r
    | half x r => exact (convex_ball (x : ℂ) r).inter (convex_halfSpace_im_ge 0)
  intro z hz
  obtain ⟨K, t, ht, h⟩ := ContDiffWithinAt.exists_lipschitzOnWith (hg z hz) hc
  exact ⟨K, t, ht, h⟩

/-! ## The conditional form -/

theorem measurable_add_two {U : Window} : Measurable fun q : Fld U × Fld U => q.1 + q.2 :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => by
    show Measurable fun q : Fld U × Fld U => q.1 φ + q.2 φ
    exact ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)

theorem local_equiv_cond_aux (C : Cell) {s : ℝ} (hs : 0 < s) (hsr : s < C.rad) {Z : Ω → Fld C.dom}
    (hZ : C.IsLocal P Z) {β : Type} [MeasurableSpace β] {H : Ω → Fld C.dom} {W : Ω → β}
    (hH : AEMeasurable H P) (hW : AEMeasurable W P) (hi : IndepFun Z (fun ω => (H ω, W ω)) P)
    (hr : ∀ᵐ ω ∂P, ∃ g, C.Reg g ∧ H ω = regular C.dom g) :
    (∃ κ : Kernel (Fld C.dom × β) (Fld (C.conc s).dom),
      (P.map fun ω => (H ω, W ω)) ⊗ₘ κ =
        P.map (fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω + H ω))) ∧
      ∀ᵐ p ∂(P.map fun ω => (H ω, W ω)),
        κ p = P.map (fun ω => restrictField (C.conc s).dom (Z ω + p.1)) ∧
        Equi (κ p) (P.map fun ω => restrictField (C.conc s).dom (Z ω))) ∧
    Equi (P.map fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω + H ω)))
      (P.map fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω))) := by
  have hP : IsProbabilityMeasure P := (dir_cell C (hs.trans hsr) hZ).1.prob
  have hle := conc_le C hsr
  have hR := Lib.N2_3R.measurable_restrictField hle
  have hZm : Measurable Z := isLocal_measurable hZ
  have hF : AEMeasurable (fun ω => (H ω, W ω)) P := hH.prodMk hW
  set R : Fld C.dom → Fld (C.conc s).dom := restrictField (C.conc s).dom with hRdef
  set μ := P.map fun ω => (H ω, W ω) with hμ
  set ν := P.map Z with hν
  have hνp : IsProbabilityMeasure ν := inferInstance
  have hμp : IsProbabilityMeasure μ := inferInstance
  have hT : Measurable fun q : (Fld C.dom × β) × Fld C.dom => R (q.2 + q.1.1) :=
    hR.comp (measurable_add_two.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hT0 : Measurable fun q : (Fld C.dom × β) × Fld C.dom => R q.2 := hR.comp measurable_snd
  have hTp : ∀ p : Fld C.dom × β, Measurable fun z => R (z + p.1) := fun p =>
    hT.comp (measurable_const.prodMk measurable_id)
  let κ : Kernel (Fld C.dom × β) (Fld (C.conc s).dom) := ⟨fun p => ν.map fun z => R (z + p.1), by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : (fun p : Fld C.dom × β => (ν.map fun z => R (z + p.1)) A) =
        fun p => ν (Prod.mk p ⁻¹' ((fun q : (Fld C.dom × β) × Fld C.dom => R (q.2 + q.1.1)) ⁻¹' A)) := by
      funext p
      rw [Measure.map_apply (hTp p) hA]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left (hT hA)⟩
  have hκ : ∀ p, κ p = ν.map fun z => R (z + p.1) := fun p => rfl
  have hκm : IsMarkovKernel κ := ⟨fun p => by
    rw [hκ]; infer_instance⟩
  let κ₀ : Kernel (Fld C.dom × β) (Fld (C.conc s).dom) := Kernel.const _ (ν.map R)
  have hκ₀m : IsMarkovKernel κ₀ := by infer_instance
  -- the joint law of `((H, W), Z)`
  have hj : P.map (fun ω => ((H ω, W ω), Z ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hF hZm.aemeasurable).1 hi.symm
  have hpush : ∀ {T : (Fld C.dom × β) × Fld C.dom → Fld (C.conc s).dom}, Measurable T →
      ∀ η : Kernel (Fld C.dom × β) (Fld (C.conc s).dom), IsMarkovKernel η →
      (∀ p, η p = ν.map fun z => T (p, z)) →
      μ ⊗ₘ η = P.map fun ω => ((H ω, W ω), T ((H ω, W ω), Z ω)) := by
    intro T hTm η hη he
    have hG : Measurable fun q : (Fld C.dom × β) × Fld C.dom => (q.1, T q) :=
      measurable_fst.prodMk hTm
    have e : P.map (fun ω => ((H ω, W ω), T ((H ω, W ω), Z ω))) =
        (P.map fun ω => ((H ω, W ω), Z ω)).map fun q => (q.1, T q) :=
      (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (hF.prodMk hZm.aemeasurable)).symm
    rw [e, hj]
    ext A hA
    rw [Measure.compProd_apply hA, Measure.map_apply hG hA, Measure.prod_apply (hG hA)]
    refine lintegral_congr fun p => ?_
    have hTp' : Measurable fun z => T (p, z) := hTm.comp (measurable_const.prodMk measurable_id)
    rw [he, Measure.map_apply hTp' (measurable_prodMk_left hA)]
    rfl
  have e1 := hpush hT κ hκm hκ
  have e2 := hpush hT0 κ₀ hκ₀m fun p => rfl
  have hmap : ∀ p : Fld C.dom × β, κ p = P.map fun ω => R (Z ω + p.1) := fun p => by
    rw [hκ, hν, Measure.map_map (hTp p) hZm]; rfl
  have hmap₀ : ∀ p, κ₀ p = P.map fun ω => R (Z ω) := fun p => by
    show ν.map R = _
    rw [hν, Measure.map_map hR hZm]; rfl
  have hae : ∀ᵐ p ∂μ, κ p ≪ κ₀ p ∧ κ₀ p ≪ κ p := by
    have hms : MeasurableSet {p | κ p ≪ κ₀ p ∧ κ₀ p ≪ κ p} :=
      (Kernel.measurableSet_absolutelyContinuous κ κ₀).inter
        (Kernel.measurableSet_absolutelyContinuous κ₀ κ)
    rw [hμ, ae_map_iff hF hms]
    filter_upwards [hr] with ω hω
    obtain ⟨g, hg, hHg⟩ := hω
    have := local_equiv_aux C hs hsr hZ hg
    rw [hmap, hmap₀]
    simp only [hHg]
    exact this
  refine ⟨⟨κ, e1, ?_⟩, ?_⟩
  · filter_upwards [hae] with p hp
    refine ⟨hmap p, ?_⟩
    rw [← hmap₀ p]
    exact hp
  · have a := Measure.AbsolutelyContinuous.compProd_right (μ := μ) (hae.mono fun p hp => hp.1)
    have b := Measure.AbsolutelyContinuous.compProd_right (μ := μ) (hae.mono fun p hp => hp.2)
    rw [e1, e2] at a b
    exact ⟨a, b⟩

end MoT.S03F4
