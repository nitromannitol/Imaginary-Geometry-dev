import IGBlueprint.Lib.N32_3FinDefs
import IGBlueprint.Lib.N32_1FinBr

/-!
# Node 32.3, step `CodeStep`: the order of the seeds on one side determines the curve on that side

The contour is parametrized by area. So the time between the visits to `v` and to a dyadic seed `w` is the area of the closure of
the dyadic seeds between them (`vol_btw`), which is read from the order on the side of `w`. The visits to the dyadic seeds are
dense, so the curve on this side is determined by continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)

variable {k : ℝ} {e e' e₁ e₁' : ℂ → PlaneRay} {S : Set ℂ} {c c₁ : Contour} {T T₁ : ℂ → ℝ} {u v w : ℂ}

/-- A curve depends on the values of the function on the unit interval only. -/
theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u ∈ unitInterval, f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  have : (fun p : RawCurve => ∀ u, p u = f u) = fun p : RawCurve => ∀ u, p u = g u :=
    funext fun p => propext (forall_congr' fun u => by rw [h u u.2])
  unfold Curve.ofFun
  rw [this]

theorem through_eq (F : Full e e' S c T) (hv : v ∈ S) : c.through v = T v := by
  have : c.η ⁻¹' {v} = {T v} := by
    ext t
    exact ⟨fun h => F.once v hv t h, fun h => by rw [mem_singleton_iff.1 h]; exact F.thru.val v hv⟩
  rw [Contour.through, this, csInf_singleton]

/-- The visits to the dyadic seeds are dense. -/
theorem dy_time (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) {x y : ℝ} (h : x < y) :
    ∃ w ∈ dyadicSeeds ⊤, x < T w ∧ T w < y := by
  obtain ⟨_, ⟨h1, h2⟩, p, hp, rfl⟩ := F.thru.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 h)
  obtain ⟨_, ⟨h3, h4⟩, q, hq, rfl⟩ := F.thru.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 h2)
  obtain ⟨w, hw, h5, h6⟩ := betweenStep k e e' S W _ hD dense_dy p hp q hq ((F.thru.lt p hp q hq).2 h3)
  exact ⟨w, hw, h1.trans ((F.thru.lt p hp w (hD hw)).1 h5), ((F.thru.lt w (hD hw) q hq).1 h6).trans h4⟩

/-- **The time between two seeds is the area of the closure of the dyadic seeds between them.** -/
theorem vol_btw (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) (hu : u ∈ S) (hv : v ∈ S)
    (h : Lt e u v) : volume (closure {a ∈ dyadicSeeds ⊤ | Lt e u a ∧ Lt e a v}) = ENNReal.ofReal (T v - T u) := by
  have huv := (F.thru.lt u hu v hv).1 h
  set A := {a ∈ dyadicSeeds ⊤ | Lt e u a ∧ Lt e a v} with hA
  have hAv : c.η '' (T '' A) = A := by
    rw [image_image]
    exact (image_congr fun a ha => F.thru.val a (hD ha.1)).trans (image_id' A)
  have h1 : Icc (T u) (T v) ⊆ closure (T '' A) := by
    rw [← closure_Ioo huv.ne]
    refine closure_minimal (fun t ht => Metric.mem_closure_iff.2 fun ε hε => ?_) isClosed_closure
    obtain ⟨a, ha, h2, h3⟩ := dy_time W hD F (lt_min ht.2 (by linarith : t < t + ε))
    refine ⟨T a, ⟨a, ⟨ha, (F.thru.lt u hu a (hD ha)).2 (ht.1.trans h2),
      (F.thru.lt a (hD ha) v hv).2 (h3.trans_le (min_le_left _ _))⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right (T v) (t + ε)]
  have h2 : closure A = c.η '' Icc (T u) (T v) := by
    refine subset_antisymm (closure_minimal (fun a ha => ?_) (isCompact_Icc.image F.thru.cont).isClosed) ?_
    · exact ⟨T a, ⟨((F.thru.lt u hu a (hD ha.1)).1 ha.2.1).le, ((F.thru.lt a (hD ha.1) v hv).1 ha.2.2).le⟩,
        F.thru.val a (hD ha.1)⟩
    · calc c.η '' Icc (T u) (T v) ⊆ c.η '' closure (T '' A) := image_mono h1
        _ ⊆ closure (c.η '' (T '' A)) := image_closure_subset_closure_image F.thru.cont
        _ = closure A := by rw [hAv]
  rw [h2]
  exact F.area.2.2 _ _ huv.le

/-- The two contours visit a dyadic seed of the side at the same time, counted from the visit to `v`. -/
theorem same_time (W : World k e e' S) (W₁ : World k e₁ e₁' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T)
    (F₁ : Full e₁ e₁' S c₁ T₁) (hv : v ∈ S) {s : Side}
    (h : ∀ u ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, On e v s u w ↔ On e₁ v s u w) (hw : w ∈ dyadicSeeds ⊤)
    (hs : 0 < s.sign * (T w - T v)) : T₁ w - T₁ v = T w - T v := by
  have hwS := hD hw
  cases s with
  | left =>
    have hs : T w < T v := by simp only [Side.sign] at hs; linarith
    have h' : ∀ u ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, (Lt e u w ∧ Lt e w v ↔ Lt e₁ u w ∧ Lt e₁ w v) := h
    obtain ⟨a, ha, h1, h2⟩ := dy_time W hD F hs
    have h3 := (h' w hw a ha).1 ⟨(F.thru.lt w hwS a (hD ha)).2 h1, (F.thru.lt a (hD ha) v hv).2 h2⟩
    have h4 := ((F₁.thru.lt w hwS a (hD ha)).1 h3.1).trans ((F₁.thru.lt a (hD ha) v hv).1 h3.2)
    have h5 := vol_btw W hD F hwS hv ((F.thru.lt w hwS v hv).2 hs)
    have h6 := vol_btw W₁ hD F₁ hwS hv ((F₁.thru.lt w hwS v hv).2 h4)
    have h7 : {a ∈ dyadicSeeds ⊤ | Lt e w a ∧ Lt e a v} = {a ∈ dyadicSeeds ⊤ | Lt e₁ w a ∧ Lt e₁ a v} :=
      ext fun a => and_congr_right fun ha => h' w hw a ha
    rw [h7, h6, ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h5
    linarith
  | right =>
    have hs : T v < T w := by simp only [Side.sign] at hs; linarith
    have h' : ∀ u ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, (Lt e v u ∧ Lt e u w ↔ Lt e₁ v u ∧ Lt e₁ u w) := h
    obtain ⟨a, ha, h1, h2⟩ := dy_time W hD F hs
    have h3 := (h' a ha w hw).1 ⟨(F.thru.lt v hv a (hD ha)).2 h1, (F.thru.lt a (hD ha) w hwS).2 h2⟩
    have h4 := ((F₁.thru.lt v hv a (hD ha)).1 h3.1).trans ((F₁.thru.lt a (hD ha) w hwS).1 h3.2)
    have h5 := vol_btw W hD F hv hwS ((F.thru.lt v hv w hwS).2 hs)
    have h6 := vol_btw W₁ hD F₁ hv hwS ((F₁.thru.lt v hv w hwS).2 h4)
    have h7 : {a ∈ dyadicSeeds ⊤ | Lt e v a ∧ Lt e a w} = {a ∈ dyadicSeeds ⊤ | Lt e₁ v a ∧ Lt e₁ a w} :=
      ext fun a => and_congr_right fun ha => h' a ha w hw
    rw [h7, h6, ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h5
    linarith

/-- **The curve on the side, counted from the visit to `v`.** -/
theorem same_side (W : World k e e' S) (W₁ : World k e₁ e₁' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T)
    (F₁ : Full e₁ e₁' S c₁ T₁) (hv : v ∈ S) {s : Side}
    (h : ∀ u ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, On e v s u w ↔ On e₁ v s u w) {t : ℝ} (ht : 0 ≤ t) :
    c.η (T v + s.sign * t) = c₁.η (T₁ v + s.sign * t) := by
  have hσ : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hσ' : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hcl : IsClosed {t : ℝ | c.η (T v + s.sign * t) = c₁.η (T₁ v + s.sign * t)} :=
    isClosed_eq (F.thru.cont.comp (by fun_prop)) (F₁.thru.cont.comp (by fun_prop))
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨w, hw, r, hr, hrw⟩ : ∃ w ∈ dyadicSeeds ⊤, ∃ r ∈ Ioo t (t + ε), T w = T v + s.sign * r := by
    rcases hσ' with h1 | h1
    · obtain ⟨w, hw, h2, h3⟩ := dy_time W hD F (by linarith : T v + t < T v + (t + ε))
      exact ⟨w, hw, T w - T v, ⟨by linarith, by linarith⟩, by rw [h1]; ring⟩
    · obtain ⟨w, hw, h2, h3⟩ := dy_time W hD F (by linarith : T v - (t + ε) < T v - t)
      exact ⟨w, hw, T v - T w, ⟨by linarith, by linarith⟩, by rw [h1]; ring⟩
  refine ⟨r, ?_, ?_⟩
  · have h1 := same_time W W₁ hD F F₁ hv h hw (by
      rw [hrw, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]; linarith [hr.1])
    show c.η (T v + s.sign * r) = c₁.η (T₁ v + s.sign * r)
    rw [← hrw, show T₁ v + s.sign * r = T₁ w by linarith, F.thru.val w (hD hw), F₁.thru.val w (hD hw)]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]

/-- **The order of the seeds on one side determines the curve on that side.** -/
theorem codeStep : CodeStep := by
  intro k e e' e₁ e₁' S W W₁ hD c T c₁ T₁ F F₁ v hv s h
  have key : (Curve.ofFun fun u => if u < 1 then pt (c.η (c.through v + s.sign * u / (1 - u))) else pole) =
      Curve.ofFun fun u => if u < 1 then pt (c₁.η (c₁.through v + s.sign * u / (1 - u))) else pole := by
    refine ofFun_congr fun u hu => ?_
    by_cases h1 : u < 1
    · simp only [h1, ite_true]
      rw [through_eq F hv, through_eq F₁ hv, mul_div_assoc,
        same_side W W₁ hD F F₁ hv h (div_nonneg hu.1 (sub_nonneg.2 h1.le))]
    · simp only [h1, ite_false]
  unfold Contour.side
  simp only [key]

end IGBlueprint.Lib.N32_3Fin
