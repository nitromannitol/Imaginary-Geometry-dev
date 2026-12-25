import MoT.S13GH

/-!
# 13.G, part I: a weld from its pieces

Lemmas for `weld_of` (part J): the clauses of `Weldable` on the measure `ray`, read from the measures on the times of the two rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open S05M5

variable {γ : ℝ} {h : HField} {W : Curve} {s : Side} {d e : CutData} {p : Piece}

section arcs
variable {ρ : Side → Measure ℝ} {O : Side → Set ℝ} (h0 : ∀ σ, ρ σ (O σ)ᶜ = 0) (hO : ∀ σ, O σ ⊆ Ioo 0 1)
include h0 hO

theorem ray_arc (σ : Side) {E : Set ℝ} (hE : E ⊆ Ioo 0 1) (hm : MeasurableSet E) : rayM ρ (realPt ⁻¹' ((rayCurve σ).run '' E)) = ρ σ E := by
  have hm' := meas_run (ray_simple σ) (hE.trans Ioo_subset_Icc_self) hm
  refine rayM_eq h0 (embed_real.measurable hm') σ (fun t ht => ⟨?_, fun h => ?_⟩) fun t ht => ?_
  · rintro ⟨v, ⟨r, hr, e⟩, e'⟩
    exact ray_simple σ (Ioo_subset_Icc_self (hE hr)) (Ioo_subset_Icc_self (hO σ ht)) (e.trans e') ▸ hr
  · obtain ⟨a, -, e⟩ := ray_pt σ (hO σ ht)
    exact ⟨a, ⟨t, h, e⟩, e.symm⟩
  · rintro ⟨v, ⟨r, hr, e⟩, e'⟩
    obtain ⟨a, ha, e1⟩ := ray_pt σ (hE hr)
    obtain ⟨b, hb, e2⟩ := ray_pt σ.opp (hO _ ht)
    have : a = b := embed_real.injective (by rw [← e1, e, e', e2])
    exact ray_disj ha (this ▸ hb)

omit hO in
theorem ray_null {A : Set ℝ} (hA : MeasurableSet A) (hn : ∀ σ, ∀ t ∈ O σ, (rayCurve σ).run t ∉ realPt '' A) : rayM ρ A = 0 :=
  (rayM_eq (E := ∅) h0 hA .left (fun t ht => iff_of_false (hn _ t ht) (notMem_empty t)) (hn _)).trans measure_empty

omit h0 hO in
theorem ray_ge {A : Set ℝ} (hA : MeasurableSet A) (σ : Side) {E : Set ℝ} (hi : ∀ t ∈ E, (rayCurve σ).run t ∈ realPt '' A) : ρ σ E ≤ rayM ρ A := by
  have hA' := embed_real.measurableSet_image.2 hA
  have h1 : ρ σ E ≤ (ρ σ).map (rayCurve σ).run (realPt '' A) := by
    rw [Measure.map_apply (N17_2Window.continuous_run _).measurable hA']; exact measure_mono hi
  rw [rayM, embed_real.comap_apply, Measure.add_apply]
  cases σ
  · exact h1.trans le_self_add
  · exact h1.trans le_add_self

theorem ray_diff (hat : ∀ σ t, ρ σ {t} = 0) (hpos : ∀ σ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ρ σ (Ioo a b)) :
    rayM ρ {0} = 0 ∧ diffuseSupport {0}ᶜ (rayM ρ) := by
  have z0 : rayM ρ {0} = 0 := by
    refine ray_null h0 (measurableSet_singleton _) fun σ t ht => ?_
    rintro ⟨v, hv, e⟩
    obtain ⟨a, ha, e1⟩ := ray_pt σ (hO σ ht)
    have h1 : v = a := embed_real.injective (e.trans e1)
    have h2 : 0 < σ.sign * a := ha
    rw [← h1, mem_singleton_iff.1 hv, mul_zero] at h2; exact lt_irrefl _ h2
  have side : ∀ x : ℝ, x ≠ 0 → ∃ σ : Side, ∃ t ∈ Ioo (0 : ℝ) 1, (rayCurve σ).run t = realPt x := fun x hx => by
    have : ∃ σ : Side, x ∈ σ.ray := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
      · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩
    obtain ⟨σ, hσ⟩ := this
    obtain ⟨t, ht, e⟩ : realPt x ∈ (rayCurve σ).run '' Ioo 0 1 := by rw [ray_open]; exact ⟨x, hσ, rfl⟩
    exact ⟨σ, t, ht, e⟩
  refine ⟨z0, fun x => ?_, fun B hB ho hn => ?_⟩
  · by_cases hx : x = 0
    · rw [hx]; exact z0
    · obtain ⟨σ, t, ht, e⟩ := side x hx
      have h1 : ({x} : Set ℝ) = realPt ⁻¹' ((rayCurve σ).run '' {t}) := by
        rw [image_singleton, e]; ext v
        exact ⟨fun h => congrArg realPt h, fun h => embed_real.injective h⟩
      rw [h1, ray_arc h0 hO σ (singleton_subset_iff.2 ht) (measurableSet_singleton t)]; exact hat σ t
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨σ, t, ht, e⟩ := side x (hB hx)
    have hV : IsOpen ((rayCurve σ).run ⁻¹' (pt '' {z : ℂ | z.re ∈ B})) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (ho.preimage Complex.continuous_re)).preimage (N17_2Window.continuous_run _)
    have htV : t ∈ (rayCurve σ).run ⁻¹' (pt '' {z : ℂ | z.re ∈ B}) := by
      show (rayCurve σ).run t ∈ pt '' {z : ℂ | z.re ∈ B}
      rw [e]; exact ⟨(x : ℂ), show (x : ℂ).re ∈ B by rwa [Complex.ofReal_re], rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV t htV
    have h1 : t < min (t + ε) 1 := lt_min (by linarith) ht.2
    refine (hpos σ t _ ht.1.le h1 (min_le_right _ _)).trans_le (ray_ge ho.measurableSet σ fun r hr => ?_)
    have hr1 := hr.2.trans_le (min_le_left _ _)
    obtain ⟨z, hz, ez⟩ := hb (show r ∈ Metric.ball t ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1])
    obtain ⟨a, -, ea⟩ := ray_pt σ (t := r) ⟨ht.1.trans hr.1, hr.2.trans_le (min_le_right _ _)⟩
    have : z = (a : ℂ) := embed_pt.injective (ez.trans ea)
    exact ⟨a, by have hz' : z.re ∈ B := hz; rwa [this, Complex.ofReal_re] at hz', ea.symm⟩

omit h0 hO in
theorem meas_raySet (σ : Side) {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (raySet σ B) := by
  have : raySet σ B = (fun x => σ.sign * x) ⁻¹' B := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; show σ.sign * (σ.sign * y) ∈ B; rwa [sign_mul]
    · exact fun hx => ⟨σ.sign * x, hx, sign_mul σ x⟩
  rw [this]; exact measurable_const_mul _ hB

theorem ray_finite (hf : ∀ σ, ∀ t < 1, ρ σ (Iio t) < ⊤) (σ : Side) (a : ℝ) : rayM ρ (raySet σ (Ioc 0 a)) < ⊤ := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Ioc_eq_empty (not_lt.2 ha), raySet, image_empty, measure_empty]; exact ENNReal.zero_lt_top
  obtain ⟨y, my, hy⟩ := ray_run σ
  obtain ⟨t, ht, e⟩ : realPt (σ.sign * a) ∈ (rayCurve σ).run '' Ioo 0 1 := by rw [ray_open]; exact ⟨_, (ray_mem σ ha).1, rfl⟩
  have hya : y t = a := mul_left_cancel₀ (sign_ne σ) (embed_real.injective ((hy t ht).2.symm.trans e))
  rw [rayM_eq (E := Iic t) h0 (meas_raySet σ measurableSet_Ioc) σ (fun r hr => ?_) fun r hr => ?_]
  · obtain ⟨t', h1, h2⟩ := exists_between ht.2
    exact (measure_mono fun r (hr : r ≤ t) => hr.trans_lt h1).trans_lt (hf σ t' h2)
  · have hr' := hO σ hr
    rw [(hy r hr').2]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, e'⟩
      have h1 : x = y r := mul_left_cancel₀ (sign_ne σ) (embed_real.injective e')
      exact (my.le_iff_le hr' ht).1 (by rw [← h1, hya]; exact hx.2)
    · exact fun h => ⟨_, ⟨y r, ⟨(hy r hr').1, hya ▸ (my.le_iff_le hr' ht).2 h⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e'⟩
    obtain ⟨b, hb, e2⟩ := ray_pt σ.opp (hO _ hr)
    have : σ.sign * x = b := embed_real.injective (e'.trans e2)
    exact ray_disj (ray_mem σ hx.1).1 (this ▸ hb)

theorem ray_total (ht : ∀ σ, ρ σ univ = ⊤) (σ : Side) : rayM ρ (raySet σ (Ioi 0)) = ⊤ := by
  have h1 : ρ σ (O σ) = ⊤ := top_unique (by
    rw [← ht σ, ← union_compl_self (O σ)]; exact (measure_union_le _ _).trans (by rw [h0, add_zero]))
  refine top_unique (h1 ▸ ray_ge (meas_raySet σ measurableSet_Ioi) σ fun t ht => ?_)
  obtain ⟨a, ha, e⟩ := ray_pt σ (hO σ ht)
  exact ⟨a, ⟨σ.sign * a, ha, sign_mul σ a⟩, e.symm⟩

end arcs

/-- The part of the chord at the times `E`. -/
theorem seam_arc (hc : Good W) {μ : Measure ℝ} {O : Set ℝ} (h0 : μ Oᶜ = 0) (hO : O ⊆ Ioo 0 1) {E : Set ℝ} (hE : E ⊆ Ioo 0 1) (hm : MeasurableSet E) :
    seamM μ W (pt ⁻¹' (W.run '' E)) = μ E := by
  refine seamM_eq h0 (embed_pt.measurable (meas_run hc.1 (hE.trans Ioo_subset_Icc_self) hm)) fun t ht => ⟨?_, fun h => ?_⟩
  · rintro ⟨v, ⟨r, hr, e⟩, e'⟩
    exact hc.1 (Ioo_subset_Icc_self (hE hr)) (Ioo_subset_Icc_self (hO ht)) (e.trans e') ▸ hr
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole hc (Ioo_subset_Ico_self (hO ht)))
    exact ⟨z, ⟨t, h, hz.symm⟩, hz⟩

end MoT.S13G
