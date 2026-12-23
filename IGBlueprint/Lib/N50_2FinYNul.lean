import IGBlueprint.Lib.N50_2FinYDet
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Node 50.2, step `LowStep`: null sets of factors

`null_norm`: the points of the plane with a norm in a null set are a null set. `null_line`: if `F` is a conformal map of the half-plane onto `V`, then
the points `l` for which the coordinate of `p + l v` has a bad norm are a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib
open Function (invFunOn)

theorem null_norm {A : Set ℝ} (hA : volume A = 0) : volume {z : ℂ | z ≠ 0 ∧ ‖z‖⁻¹ ∈ A} = 0 := by
  have h1 : volume ((fun t : ℝ => -Real.log t) '' (A ∩ Ioi 0)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun t ht => (Real.differentiableAt_log (ne_of_gt ht.2)).neg.differentiableWithinAt) (measure_mono_null inter_subset_left hA)
  have h2 : volume (Complex.re ⁻¹' ((fun t : ℝ => -Real.log t) '' (A ∩ Ioi 0))) = 0 := by
    have := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving
    have h3 : Measure.QuasiMeasurePreserving (fun z : ℂ => z.re) volume volume :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp this
    exact h3.preimage_null h1
  have h5 : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have h4 : DifferentiableOn ℝ Complex.exp (Complex.re ⁻¹' ((fun t : ℝ => -Real.log t) '' (A ∩ Ioi 0))) :=
    (h5.restrictScalars ℝ).differentiableOn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h4 h2)
  rintro z ⟨hz, hzA⟩
  have h0 := norm_pos_iff.2 hz
  refine ⟨Complex.log z, ⟨‖z‖⁻¹, ⟨hzA, inv_pos.2 h0⟩, ?_⟩, Complex.exp_log hz⟩
  show -Real.log ‖z‖⁻¹ = (Complex.log z).re
  rw [Real.log_inv, neg_neg, Complex.log_re]

theorem null_line {A : Set ℝ} (hA : volume A = 0) {F : ℂ → ℂ} {V : Set ℂ} (hd : DifferentiableOn ℂ F H) (hb : BijOn F H V) (p : ℂ) {v : ℂ} (hv : v ≠ 0) :
    volume {l : ℂ | p + l * v ∈ V ∧ ‖invFunOn F H (p + l * v)‖⁻¹ ∈ A} = 0 := by
  have h1 : volume (F '' ({z : ℂ | z ≠ 0 ∧ ‖z‖⁻¹ ∈ A} ∩ H)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hd.mono inter_subset_right).restrictScalars ℝ) (measure_mono_null inter_subset_left (null_norm hA))
  have h5 : Differentiable ℂ fun w : ℂ => (w - p) * v⁻¹ := (differentiable_id.sub_const p).mul_const v⁻¹
  have h6 : DifferentiableOn ℝ (fun w : ℂ => (w - p) * v⁻¹) (F '' ({z : ℂ | z ≠ 0 ∧ ‖z‖⁻¹ ∈ A} ∩ H)) := (h5.restrictScalars ℝ).differentiableOn
  have h2 : volume ((fun w : ℂ => (w - p) * v⁻¹) '' (F '' ({z : ℂ | z ≠ 0 ∧ ‖z‖⁻¹ ∈ A} ∩ H))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h6 h1
  refine measure_mono_null ?_ h2
  rintro l ⟨h3, h4⟩
  have m := Function.invFunOn_mem (hb.surjOn h3)
  refine ⟨_, ⟨invFunOn F H (p + l * v), ⟨⟨fun e => ?_, h4⟩, m⟩, Function.invFunOn_eq (hb.surjOn h3)⟩, ?_⟩
  · rw [e] at m; exact lt_irrefl (0:ℝ) m
  · show (p + l * v - p) * v⁻¹ = l
    field_simp; ring

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **The points of a random conformal disk** are a measurable set. -/
theorem img_set {V : Ω → Set ℂ} {F : Ω → ℂ → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => F ω z) μ)
    (hc : ∀ᵐ ω ∂μ, SupercriticalConformalCovariance.IsConformalBijection (F ω) H (V ω)) :
    ∃ S : Set (Ω × ℂ), MeasurableSet S ∧ ∀ᵐ ω ∂μ, ∀ y, (ω, y) ∈ S ↔ y ∈ V ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have oH : IsOpen H := hWin.isOpen
  choose! G mG eG using hF
  let J : Set (ℂ × ℕ) := {d | d.1 ∈ D ∧ Metric.closedBall d.1 (1 / ((d.2 : ℝ) + 1)) ⊆ H}
  have hJ : J.Countable := by
    have h : (D ×ˢ (univ : Set ℕ)).Countable := hDc.prod countable_univ
    have h' : J ⊆ D ×ˢ (univ : Set ℕ) := fun d hd => mem_prod.2 ⟨hd.1, mem_univ d.2⟩
    exact h.mono h'
  let S : Set (Ω × ℂ) := ⋃ d ∈ J, ⋂ m : ℕ, ⋃ e ∈ D ∩ Metric.ball d.1 (1 / ((d.2 : ℝ) + 1)), {x | e ∈ H ∧ dist (G e x.1) x.2 < 1 / ((m : ℝ) + 1)}
  have mS : MeasurableSet S := by
    refine MeasurableSet.biUnion hJ fun d _ => MeasurableSet.iInter fun m => MeasurableSet.biUnion (hDc.mono inter_subset_left) fun e _ => ?_
    by_cases he : e ∈ H
    · have : {x : Ω × ℂ | e ∈ H ∧ dist (G e x.1) x.2 < 1 / ((m : ℝ) + 1)} = {x | dist (G e x.1) x.2 < 1 / ((m : ℝ) + 1)} := by ext x; simp [he]
      rw [this]
      exact measurableSet_lt (((mG e he).comp measurable_fst).dist measurable_snd) measurable_const
    · have : {x : Ω × ℂ | e ∈ H ∧ dist (G e x.1) x.2 < 1 / ((m : ℝ) + 1)} = ∅ := by ext x; simp [he]
      rw [this]; exact MeasurableSet.empty
  refine ⟨S, mS, ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ e ∈ D ∩ H, F ω e = G e ω := (ae_ball_iff (hDc.mono inter_subset_left)).2 fun e he => eG e he.2
  filter_upwards [h1, hc] with ω g1 g2 y
  have cF := g2.1.continuousOn
  constructor
  · intro h
    simp only [S, mem_iUnion, mem_iInter] at h
    obtain ⟨d, hd, h2⟩ := h
    have cK : IsCompact (F ω '' Metric.closedBall d.1 (1 / ((d.2 : ℝ) + 1))) := (isCompact_closedBall _ _).image_of_continuousOn (cF.mono hd.2)
    have h3 : y ∈ closure (F ω '' Metric.closedBall d.1 (1 / ((d.2 : ℝ) + 1))) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨e, he, he2, he3⟩ := h2 m
      refine ⟨F ω e, ⟨e, Metric.ball_subset_closedBall he.2, rfl⟩, ?_⟩
      rw [g1 e ⟨he.1, he2⟩, dist_comm]; exact he3.trans hm
    rw [cK.isClosed.closure_eq] at h3
    obtain ⟨z, hz, rfl⟩ := h3
    exact g2.2.mapsTo (hd.2 hz)
  · intro hy
    obtain ⟨z, hz, rfl⟩ := g2.2.surjOn hy
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 oH z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨d, hd, h3⟩ := hDd.exists_dist_lt z (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
    have hsub : Metric.closedBall d (1 / ((n : ℝ) + 1)) ⊆ H := fun x hx => h2 (by
      have := Metric.mem_closedBall.1 hx
      rw [Metric.mem_ball]
      calc dist x z ≤ dist x d + dist d z := dist_triangle _ _ _
        _ < ε := by rw [dist_comm d z]; linarith)
    simp only [S, mem_iUnion, mem_iInter]
    refine ⟨(d, n), ⟨hd, hsub⟩, fun m => ?_⟩
    have h4 : ∀ᶠ x in 𝓝 z, dist (F ω x) (F ω z) < 1 / ((m : ℝ) + 1) :=
      ((cF z hz).continuousAt (oH.mem_nhds hz)).eventually (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat)
    have h5 : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball d (1 / ((n : ℝ) + 1)) := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 h3)
    obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhds_iff.1 (h4.and h5)
    obtain ⟨e, heO, heD⟩ := hDd.inter_open_nonempty O hO2 ⟨z, hO3⟩
    have he := hO1 heO
    have heH : e ∈ H := hsub (Metric.ball_subset_closedBall he.2)
    exact ⟨e, ⟨heD, he.2⟩, heH, by rw [← g1 e ⟨heD, heH⟩]; exact he.1⟩

/-- **A generic target.** For almost every factor `l`, the coordinate of the point `p + l v` in a random disk has a norm which is good for the random
variable `g`. -/
theorem fub {V : Ω → Set ℂ} {F : Ω → ℂ → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => F ω z) μ)
    (hc : ∀ᵐ ω ∂μ, SupercriticalConformalCovariance.IsConformalBijection (F ω) H (V ω)) {p : Ω → ℂ} (hp : AEMeasurable p μ) {g : Ω → X} (hg : AEMeasurable g μ)
    {B : Set (ℝ × X)} (mB : MeasurableSet B) (hB : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), (t, g ω) ∉ B) {v : ℂ} (hv : v ≠ 0) :
    ∀ᵐ l ∂(volume : Measure ℂ), ∀ᵐ ω ∂μ, p ω + l * v ∈ V ω → (‖invFunOn (F ω) H (p ω + l * v)‖⁻¹, g ω) ∉ B := by
  obtain ⟨S₀, mS₀, eW⟩ := img_set hF hc
  set π₁ := μ.prod (volume : Measure ℂ) with hπ
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : Ω × ℂ → Ω) π₁ μ := Measure.quasiMeasurePreserving_fst
  have up : ∀ {Z : Type} [MeasurableSpace Z] {f : Ω → Z}, AEMeasurable f μ → AEMeasurable (fun x : Ω × ℂ => f x.1) π₁ := fun h => h.comp_quasiMeasurePreserving q1
  have hy : AEMeasurable (fun x : Ω × ℂ => p x.1 + x.2 * v) π₁ := (up hp).add (measurable_snd.mul_const v).aemeasurable
  obtain ⟨y, my, ey⟩ := hy
  let S : Set (Ω × ℂ) := {x | (x.1, y x) ∈ S₀}
  have mS : MeasurableSet S := (measurable_fst.prodMk my) mS₀
  set ν := π₁.restrict S with hν
  have aS : ∀ᵐ x ∂ν, x ∈ S := ae_restrict_mem mS
  have ac : ν ≪ π₁ := Measure.restrict_le_self.absolutelyContinuous
  have h1 : AEMeasurable (fun x : Ω × ℂ => invFunOn (F x.1) H (y x)) ν := by
    refine N48_2Fin.rnd_inv (F := fun x : Ω × ℂ => F x.1) (V := fun x => V x.1) (fun z hz => (up (hF z hz)).mono_ac ac) my.aemeasurable ?_ (ac.ae_le (q1.ae hc))
    filter_upwards [aS, ac.ae_le (q1.ae eW)] with x h2 h3
    exact (h3 _).1 h2
  have h2 : AEMeasurable (fun x : Ω × ℂ => (‖invFunOn (F x.1) H (y x)‖⁻¹, g x.1)) ν := h1.norm.inv.prodMk ((up hg).mono_ac ac)
  obtain ⟨Z, mZ, eZ⟩ := h2
  have h3 : ∀ᵐ x ∂π₁, x ∈ S → Z x = (‖invFunOn (F x.1) H (y x)‖⁻¹, g x.1) := by
    have := (ae_restrict_iff' mS).1 eZ
    filter_upwards [this] with x h hx using (h hx).symm
  have h4 : ∀ᵐ x ∂π₁, x ∉ S ∩ Z ⁻¹' B := by
    refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null (mS.inter (mZ mB))).2 ?_)
    filter_upwards [Measure.ae_ae_of_ae_prod h3, Measure.ae_ae_of_ae_prod ey, hB, hc, eW] with ω g1 g2 g3 g4 g5
    have g6 := null_line (A := {t | (t, g ω) ∈ B}) (by simpa using ae_iff.1 g3) g4.1 g4.2 (p ω) hv
    refine measure_mono_null (t := {l : ℂ | p ω + l * v ∈ V ω ∧ ‖invFunOn (F ω) H (p ω + l * v)‖⁻¹ ∈ {t | (t, g ω) ∈ B}} ∪
      ({l | ¬ ((ω, l) ∈ S → Z (ω, l) = (‖invFunOn (F ω) H (y (ω, l))‖⁻¹, g ω))} ∪ {l | ¬ (p ω + l * v = y (ω, l))})) (fun l hl => ?_)
      (measure_union_null g6 (measure_union_null (ae_iff.1 g1) (ae_iff.1 g2)))
    by_cases k1 : p ω + l * v = y (ω, l)
    · by_cases k2 : (ω, l) ∈ S → Z (ω, l) = (‖invFunOn (F ω) H (y (ω, l))‖⁻¹, g ω)
      · refine .inl ⟨?_, ?_⟩
        · rw [k1]; exact (g5 _).1 hl.1
        · show (_, g ω) ∈ B
          rw [k1, ← k2 hl.1]; exact hl.2
      · exact .inr (.inl k2)
    · exact .inr (.inr k1)
  have h5 : ∀ᵐ x ∂π₁, p x.1 + x.2 * v ∈ V x.1 → (‖invFunOn (F x.1) H (p x.1 + x.2 * v)‖⁻¹, g x.1) ∉ B := by
    filter_upwards [h4, h3, ey, q1.ae eW] with x k1 k2 k3 k4 hx hn
    have hxS : x ∈ S := by show (x.1, y x) ∈ S₀; rw [← k3]; exact (k4 _).2 hx
    exact k1 ⟨hxS, by show Z x ∈ B; rw [k2 hxS, ← k3]; exact hn⟩
  have h6 := (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := μ)).quasiMeasurePreserving.ae h5
  exact Measure.ae_ae_of_ae_prod h6

end IGBlueprint.Lib.N50_2Fin.LowY
