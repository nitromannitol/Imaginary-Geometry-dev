import MoT.S09FC
import MoT.S09D2H

/-!
# Piece 9f, part D: one sample

* `late_fin`: only finitely many components closed after a given time have area `≥ δ`: they are disjoint and lie in one bounded domain.
* `good_beads`: so the components are a good family.
* `lists_agree`: fields `F k` which are identical to `h` off balls about `0` which shrink to `0`, with small area, have the same list `𝓛_ε` as `h` for all large
  `k`. The components closed by the time `0` keep away from `0`; of the others only finitely many have area `≥ ε/2`, and each of these keeps away from `0`.
  All components which meet the small ball have area `< ε` for both fields. No collision near `0` has to be chosen.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S08K4 S09D2

variable {γ : ℝ} {a : PlaneRay} {h : PlaneField}

/-- The area of the field of a component is that of the image. -/
theorem field_area (hγ : γ ∈ Ioo 0 2) (A : Ray a) (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {g : SlitGap a} {f : HField}
    (hf : g.IsField γ h f) {R : Set ℂ} (hR : IsImg a g.1.1 g.1.2 R) : qArea γ f univ = planeArea γ h R := by
  obtain ⟨F, c, rfl, hI⟩ := field_img hf
  rw [← img_unique A.geom.ln hI hR, area_image hγ le_top H c]; rfl

theorem exists_img (A : Ray a) (g : SlitGap a) : ∃ R, IsImg a g.1.1 g.1.2 R ∧ IsOpen R := by
  obtain ⟨F, c, -, hI⟩ := field_img (field_exists (γ := 1) A 0 g)
  exact ⟨_, hI, image_open c⟩

/-- **Only finitely many components closed after the time `m` have area `≥ δ`.** -/
theorem late_fin (hγ : γ ∈ Ioo 0 2) (A : Ray a) (hbd : ∀ t : ℝ, Bornology.IsBounded (rayChart a t '' D))
    (H : Sk03.AreaGood γ (restrictField deletedPlane h)) (hfin : ∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤) (m : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    {g : SlitGap a | m < g.1.2 ∧ δ ≤ qArea γ (gapField γ h g) univ}.Finite := by
  choose R hI hO using exists_img A
  obtain ⟨r, hr⟩ := (hbd (-m)).subset_ball 0
  have h1 := Measure.finite_const_le_meas_of_disjoint_iUnion (planeArea γ h) hδ (As := fun g : {g : SlitGap a // m < g.1.2} => R g.1)
    (fun g => (hO g.1).measurableSet) (fun g g' hg => img_disj A.geom (fun e => hg (Subtype.ext e)) (hI g.1) (hI g'.1))
    ((measure_mono (iUnion_subset fun g : {g : SlitGap a // m < g.1.2} => ((hI g.1).sub A.geom.ln g.2).trans hr)).trans_lt (hfin r)).ne
  refine (h1.image Subtype.val).subset fun g ⟨hg, hd⟩ => ⟨⟨g, hg⟩, ?_, rfl⟩
  rw [field_area hγ A H (field_exists A h g) (hI g)] at hd
  exact hd

/-- **The components are a good family.** -/
theorem good_beads (hγ : γ ∈ Ioo 0 2) (H : Fit γ a h) (hbd : ∀ t : ℝ, Bornology.IsBounded (rayChart a t '' D))
    (hfin : ∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤) : GoodBeads γ SlitGap.before (gapField γ h (a := a)) := by
  have O := ord_gap a
  refine ⟨O.irrefl, O.trans, O.total, fun g => ready_of_ok hγ (H.ok hγ g), fun g => ⟨(H.ok hγ g).pos, (H.ok hγ g).fin⟩,
    fun g => half_unique hγ (H.ok hγ g) (H.has g), fun ε hε g => ?_⟩
  exact (late_fin hγ H.ray hbd H.amb.good hfin g.1.2 (ENNReal.ofReal_pos.2 hε)).subset fun j hj => ⟨hj.1, hj.2.le⟩

/-- **The lists agree for all large `k`.** -/
theorem lists_agree (hγ : γ ∈ Ioo 0 2) (A : Ray a) (hbd : ∀ t : ℝ, Bornology.IsBounded (rayChart a t '' D))
    {F : ℕ → PlaneField} {D : ℕ → ℝ} (N : Near γ h F D) (hfin : ∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, slitBig γ ε a (F k) = slitBig γ ε a h := by
  choose R hI hO using exists_img A
  choose r M hr hrM using fun g => img_compact A.geom.ln (hI g)
  obtain ⟨C, hC0, hC⟩ := eta_bdd A.geom.ln 0
  have hδ : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  have hM := late_fin hγ A hbd N.good hfin 0 hδ
  have hexp : Tendsto (fun k => Real.exp (-D k)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp N.far
  have e1 : ∀ᶠ k in atTop, Real.exp (-D k) < C⁻¹ := hexp.eventually (gt_mem_nhds (inv_pos.2 hC0))
  have e2 : ∀ᶠ k in atTop, ∀ g ∈ {g : SlitGap a | 0 < g.1.2 ∧ ENNReal.ofReal (ε / 2) ≤ qArea γ (gapField γ h g) univ}, Real.exp (-D k) < r g :=
    (eventually_all_finite hM).2 fun g _ => hexp.eventually (gt_mem_nhds (hr g))
  have e3 : ∀ᶠ k in atTop, planeArea γ (F k) (Metric.closedBall 0 (Real.exp (-D k))) < ENNReal.ofReal (ε / 2) :=
    N.smalls.eventually (gt_mem_nhds hδ)
  filter_upwards [e1, e2, e3] with k k1 k2 k3
  let φ : {g : SlitGap a // R g ⊆ points (outside (D k))} → SlitGap a := Subtype.val
  -- components which meet the small ball are small for both fields
  have small : ∀ g : SlitGap a, ¬ R g ⊆ points (outside (D k)) →
      qArea γ (gapField γ h g) univ ≤ ENNReal.ofReal ε ∧ qArea γ (gapField γ (F k) g) univ ≤ ENNReal.ofReal ε := fun g hg => by
    have h1 : 0 < g.1.2 := by
      by_contra hle
      refine hg fun z hz => mem_outside.2 (k1.trans_le ?_)
      exact (inv_le_iff_one_le_mul₀' hC0).2 (img_low A.geom.ln (hI g) (fun t ht => hC t (ht.trans (not_lt.1 hle))) z hz)
    have h2 : planeArea γ h (R g) < ENNReal.ofReal (ε / 2) := by
      by_contra hge
      refine hg fun z hz => mem_outside.2 ((k2 g ⟨h1, ?_⟩).trans_le (hrM g z hz).1)
      rw [field_area hγ A N.good (field_exists A h g) (hI g)]; exact not_lt.1 hge
    have h3 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    rw [field_area hγ A N.good (field_exists A h g) (hI g), field_area hγ A (N.goods k) (field_exists A (F k) g) (hI g)]
    refine ⟨h2.le.trans (ENNReal.ofReal_le_ofReal (half_le_self hε.le)), ?_⟩
    calc planeArea γ (F k) (R g) ≤ planeArea γ (F k) (R g \ Metric.closedBall 0 (Real.exp (-D k))) +
          planeArea γ (F k) (Metric.closedBall 0 (Real.exp (-D k))) := (measure_mono fun z hz => by
            by_cases h : z ∈ Metric.closedBall (0 : ℂ) (Real.exp (-D k))
            exacts [Or.inr h, Or.inl ⟨hz, h⟩]).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          refine add_le_add ?_ k3.le
          rw [N.area_off k ((hO g).measurableSet.diff measurableSet_closedBall) fun z hz => not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)]
          exact (measure_mono sdiff_subset).trans h2.le
      _ = _ := h3
  -- the others have the same field
  have same : ∀ g : {g : SlitGap a // R g ⊆ points (outside (D k))}, gapField γ (F k) g.1 = gapField γ h g.1 := fun g => by
    have hW : ∀ R', IsImg a g.1.1.1 g.1.1.2 R' → R' ⊆ points (outside (D k)) := fun R' h' => img_unique A.geom.ln (hI g.1) h' ▸ g.2
    exact congrArg Classical.epsilon (funext fun f => propext ⟨field_agree (N.agree k) hW, field_agree (N.agree k).symm hW⟩)
  have big : ∀ q : PlaneField, (∀ g : SlitGap a, ¬ R g ⊆ points (outside (D k)) → qArea γ (gapField γ q g) univ ≤ ENNReal.ofReal ε) →
      ∀ g : SlitGap a, ENNReal.ofReal ε < qArea γ (gapField γ q g) univ → g ∈ range φ := fun q hq g hg => by
    by_contra hn
    exact absurd hg (not_lt.2 (hq g fun hs => hn ⟨⟨g, hs⟩, rfl⟩))
  have p1 := nthB_part (T := fun h : HField => qArea γ h univ) (N := halfChart γ) (T' := fun h : HField => qArea γ h univ) (N' := halfChart γ) (ε := ε)
    (mark := gapField γ (F k)) (before' := fun g g' => (φ g).before (φ g')) (mark' := fun g => gapField γ h (φ g)) (ord_gap a) φ Subtype.val_injective
    (fun _ _ => Iff.rfl) (fun g => by rw [same g]) (fun g => by rw [same g]) (big _ fun g hg => (small g hg).2)
  have p2 := nthB_part (T := fun h : HField => qArea γ h univ) (N := halfChart γ) (T' := fun h : HField => qArea γ h univ) (N' := halfChart γ) (ε := ε)
    (mark := gapField γ h) (before' := fun g g' => (φ g).before (φ g')) (mark' := fun g => gapField γ h (φ g)) (ord_gap a) φ Subtype.val_injective
    (fun _ _ => Iff.rfl) (fun g => rfl) (fun g => rfl) (big _ fun g hg => (small g hg).1)
  exact p1.symm.trans p2

end MoT.S09F
