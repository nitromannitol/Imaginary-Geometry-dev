import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N32_3FinCo
import IGBlueprint.Lib.WindSwap
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 36.2, step `WideStep`: the change of the colors

`swp k h` is the field `h + r/2`, reduced modulo the period `r`. It has the law of the plane field (`law_swp`). The two families of
rays change their places (`rays_swp`), so the contour of `swp k h` is the reversed contour of `h` (`side_swp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full Cell Thru)
open IGBlueprint.Lib.N32_3Fin (ctr seeds)

/-! ### The reversed contour -/

section Rev

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v : ℂ}

/-- The reversed contour. -/
def rc (c : Contour) : Contour := ⟨fun t => c.η (-t)⟩

theorem lt_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) : Lt e' u v ↔ Lt e v u := by
  by_cases h : u = v
  · subst h; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have h1 := rightStep k e e' S W v hv u hu (Ne.symm h)
  have h2 := antiStep k e' e S W.swap u hu v hv h
  rw [h2, ← h1]
  obtain ⟨-, i, hi, hu'⟩ := shiftStep k e' e S W.swap v hv u hu (Ne.symm h)
  constructor
  · intro h3
    fin_cases i
    · exact absurd ⟨Ne.symm h, hi⟩ h3
    · exact hi
  · intro h3 h4
    exact absurd ((hu' _ h3).trans (hu' _ h4.2).symm) (by decide)

theorem image_rc (c : Contour) (s t : ℝ) : (rc c).η '' Icc s t = c.η '' Icc (-t) (-s) := by
  have : (rc c).η = c.η ∘ Neg.neg := rfl
  rw [this, image_comp, image_neg_Icc]

/-- The end points of the two parts of a walk. -/
theorem finiteTrace_swap {a b : Curve} (h : a.finish = b.start) (h' : b.finish = a.start) :
    (b.join a).finiteTrace = (a.join b).finiteTrace := by
  unfold Curve.finiteTrace
  rw [N7_3Fin.trace_join h, N7_3Fin.trace_join h', union_comm]

theorem ends_joinPath {a b : Curve} (hne : a.start ≠ b.start) (hm : IsLeast (a.tailPairs b) (a.merger b)) :
    (a.joinPath b).start = a.start ∧ (a.joinPath b).finish = b.start := by
  obtain ⟨-, -, h3⟩ := N31_6.merger_mem hm
  have hj : (a.part 0 (a.merger b).1).finish = (b.part 0 (a.merger b).2).rev.start := by
    rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, h3]
  have e : a.joinPath b = (a.part 0 (a.merger b).1).join (b.part 0 (a.merger b).2).rev := by
    unfold Curve.joinPath
    rw [ite_eq_right hne]
  rw [e]
  constructor
  · rw [N31_6.start_join hj, N31_6.start_part]; rfl
  · rw [N31_6.finish_join hj, N31_6.finish_rev, N31_6.start_part]; rfl

theorem start_cv (W : World k e e' S) (hu : u ∈ S) : (cv e u).start = pt u := run_zero (W.ridge hu)

theorem cell_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {B : Set ℂ}
    (h : Cell (wlk e e' v u) B) : Cell (wlk e' e u v) B := by
  have hne : ∀ {a b : ℂ}, a ≠ b → pt a ≠ pt b := fun h h' => h (OnePoint.coe_injective h')
  obtain ⟨a1, a2⟩ := ends_joinPath (a := cv e v) (b := cv e u) (by rw [start_cv W hv, start_cv W hu]; exact hne huv.symm)
    (least_merger W hv hu huv.symm)
  obtain ⟨b1, b2⟩ := ends_joinPath (a := cv e' u) (b := cv e' v) (by rw [start_cv W.swap hv, start_cv W.swap hu]; exact hne huv)
    (least_merger W.swap hu hv huv)
  rw [start_cv W hv] at a1
  rw [start_cv W hu] at a2
  rw [start_cv W.swap hu] at b1
  rw [start_cv W.swap hv] at b2
  have h1 : ((cv e v).joinPath (cv e u)).finish = ((cv e' u).joinPath (cv e' v)).start := a2.trans b1.symm
  have h2 : ((cv e' u).joinPath (cv e' v)).finish = ((cv e v).joinPath (cv e u)).start := b2.trans a1.symm
  have h3 : (wlk e' e u v).finiteTrace = (wlk e e' v u).finiteTrace := finiteTrace_swap h1 h2
  have h4 : ∀ w n, (wlk e' e u v).winds w n ↔ (wlk e e' v u).winds w n := fun w n =>
    ⟨WindSwap.winds_join_swap h2 h1, WindSwap.winds_join_swap h1 h2⟩
  have h5 : ∀ w, (wlk e' e u v).indexAt w = (wlk e e' v u).indexAt w := fun w => by
    unfold Curve.indexAt
    exact congrArg _ (funext fun n => propext (h4 w n))
  refine ⟨h.1, by rw [h3]; exact h.2.1, fun w hw => ?_⟩
  rw [h3] at hw
  rw [h4, h5]
  exact h.2.2 w hw

/-- **The reversed contour has the other family on its left side.** -/
theorem full_rc (W : World k e e' S) (F : Full e e' S c T) : Full e' e S (rc c) (fun v => -T v) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨⟨a1, a2, a3⟩, a4, a5⟩, h6, h7, h8⟩ := F
  refine ⟨⟨h1.comp continuous_neg, ?_, fun u hu v hv => ?_, fun u hu => ?_⟩, ⟨⟨h1.comp continuous_neg, ?_, ?_⟩, ?_, ?_⟩, ?_,
    fun u hu t ht => ?_, fun u hu v hv huv => ?_⟩
  · have : (fun v => -T v) '' S = Homeomorph.neg ℝ '' (T '' S) := by rw [image_image]; rfl
    rw [this]
    exact (Homeomorph.neg ℝ).surjective.denseRange.dense_image (Homeomorph.neg ℝ).continuous h2
  · rw [lt_swap W hu hv, h3 v hv u hu, neg_lt_neg_iff]
  · show c.η (- -T u) = u
    rw [neg_neg]; exact h4 u hu
  · exact a3.comp tendsto_neg_atBot_atTop
  · exact a2.comp tendsto_neg_atTop_atBot
  · exact a4.comp (Homeomorph.neg ℝ).surjective
  · intro s t hst
    show volume ((rc c).η '' Icc s t) = _
    rw [image_rc, show t - s = -s - -t by ring]
    exact a5 _ _ (neg_le_neg hst)
  · rw [h6, neg_zero]
  · rw [← h7 u hu (-t) ht, neg_neg]
  · rw [image_rc, neg_neg, neg_neg]
    exact cell_swap W hu hv huv.1 (h8 v hv u hu ((lt_swap W hu hv).1 huv))

/-- The sides of the reversed contour. -/
theorem side_rc (F : Full e e' S c T) (F' : Full e' e S (rc c) (fun v => -T v)) (hv : v ∈ S) :
    (rc c).side v .right = (c.side v .left).rev := by
  have e1 : (rc c).through v = -T v := N32_3Fin.through_eq F' hv
  have e2 : c.through v = T v := N32_3Fin.through_eq F hv
  unfold Contour.side
  rw [e1, e2]
  have s1 : ∀ a b : Curve, Side.right.select a b = b := fun a b => ite_eq_right (by decide)
  have s2 : ∀ a b : Curve, Side.left.select a b = a := fun a b => ite_eq_left rfl
  simp only [s1, s2]
  rw [N14_1.rev_rev_curve]
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [hu, ite_true]
    show pt (c.η (-(-T v + _))) = _
    congr 2
    simp only [Side.sign]
    ring
  · simp only [hu, ite_false]

end Rev

/-! ### The change of the field -/

section Swp

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The field with the colors exchanged. -/
def swp (k : ℝ) (h : PlaneField) : PlaneField := (nf (sd k).r 0 ((sd k).r / 2) h).rep

theorem measurable_swp (hk : flowing k) : Measurable (swp k) :=
  (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)

theorem law_swp (hk : flowing k) : (plaw (sd k)).map (swp k) = plaw (sd k) := law_rep_nf (good hk) 0 _

theorem nf_swp (hk : flowing k) (z : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r z c (swp k h) = nf (sd k).r z (c + (sd k).r / 2) h := by
  obtain ⟨m, hm⟩ := rep_nf (N21_2.seed_r_pos (good hk)) 0 ((sd k).r / 2) h
  show reduceField _ (moveField ⊤ z c (nf (sd k).r 0 ((sd k).r / 2) h).rep) = reduceField _ _
  have h1 : moveField ⊤ z c (shift (moveField ⊤ 0 ((sd k).r / 2) h) (m * (sd k).r)) =
      shift (moveField ⊤ z c (moveField ⊤ 0 ((sd k).r / 2) h)) (m * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z), N25_2Pin.shift_apply, mass_bk]; ring
  rw [hm, h1, reduce_shift_int]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply (maps_top z), moveField_apply (maps_top 0), moveField_apply (maps_top z), mass_bk]
  have : bk 0 (maps_top 0) (bk z (maps_top z) φ) = bk z (maps_top z) φ := by
    ext w
    rw [bk_apply, sub_zero]
  rw [this]; ring

theorem ray_swp (hk : flowing k) (h : PlaneField) :
    rays F (π / 2) (swp k h) = rays F (-π / 2) h ∧ rays F (-π / 2) (swp k h) = rays F (π / 2) h := by
  have hr : (sd k).r = 2 * π * chi k := sd_r hk
  constructor <;> funext z
  · show F (nf _ z _ (swp k h)) = F (nf _ z _ h)
    rw [nf_swp hk]
    congr 1
    have e1 : π / 2 * (sd k).σ + (sd k).r / 2 = -π / 2 * (sd k).σ + (1 : ℤ) * (sd k).r := by
      rw [hr, sd_σ]; push_cast; ring
    rw [e1]
    show reduceField _ _ = reduceField _ _
    have e2 : moveField ⊤ z (-π / 2 * (sd k).σ + (1 : ℤ) * (sd k).r) h =
        shift (moveField ⊤ z (-π / 2 * (sd k).σ) h) ((1 : ℤ) * (sd k).r) := by
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z)]; ring
    rw [e2, reduce_shift_int]
  · show F (nf _ z _ (swp k h)) = F (nf _ z _ h)
    rw [nf_swp hk, show -π / 2 * (sd k).σ + (sd k).r / 2 = π / 2 * (sd k).σ by rw [hr, sd_σ]; ring]

/-- **The contour of the field with the colors exchanged is the reversed contour.** -/
theorem side_swp (hk : flowing k) (hF : PlaneVersion (sd k) F) (z : ℂ) : ∀ᵐ h ∂plaw (sd k),
    (ctr k (swp k h)).side z .right = ((ctr k h).side z .left).rev := by
  have h1 := N32_3Fin.good_ctr hk hF z
  have h2 := h1
  rw [← law_swp hk] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2] with h ⟨W, F₁⟩ ⟨W', F₂⟩
  obtain ⟨e1, e2⟩ := ray_swp (F := F) hk h
  rw [e1, e2] at W' F₂
  have F₃ := full_rc W F₁
  have hz : z ∈ seeds z := mem_insert _ _
  rw [← side_rc F₁ F₃ hz]
  exact N32_3Fin.codeStep k _ _ _ _ _ W' W.swap (N32_3Fin.dy_sub z) _ _ _ _ F₂ F₃ z hz .right fun u _ w _ => Iff.rfl

theorem open_swp (hk : flowing k) (hF : PlaneVersion (sd k) F) (z : ℂ) : ∀ᵐ h ∂plaw (sd k),
    (ctr k (swp k h)).openSide z .right = (ctr k h).openSide z .left := by
  filter_upwards [side_swp hk hF z] with h h1
  unfold Contour.openSide Curve.finiteTrace
  rw [h1, N14_1.trace_rev_eq]

end Swp

end IGBlueprint.Lib.N36_2Fin
