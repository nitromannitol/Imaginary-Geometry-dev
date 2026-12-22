import IGBlueprint.Lib.N40_2CorGlue
import IGBlueprint.Lib.N73_1FinJoin
import IGBlueprint.Lib.N26_1FinPast

/-!
# Node 40.2, corrected form: continuing a plane ray by a radial driver

`cont e s W X` follows the plane ray `e` before time `s`, and then the radial driver `W` with gap `X` in the
chart of the exterior at time `s`. This is the form of the ray in `change'`. It is generated, and the
niceness of the drivers passes to it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N20_0

/-- The ray which follows `e` before `s` and the radial pair `W`, `X` afterwards. -/
def cont (e : PlaneRay) (s : ℝ) (W X : Angle) : PlaneRay :=
  ⟨fun t => if t < s then e.U t else -W (t - s).toNNReal,
    fun t => if t < s then e.X t else X (t - s).toNNReal,
    fun t => if t < s then e.η t else value (e.inv s (pt (radialTip W (t - s).toNNReal)))⟩

variable {e : PlaneRay} {s : ℝ} {W X : Angle}

theorem cont_U_lt {t : ℝ} (ht : t < s) : (cont e s W X).U t = e.U t := ite_eq_left ht
theorem cont_X_lt {t : ℝ} (ht : t < s) : (cont e s W X).X t = e.X t := ite_eq_left ht
theorem cont_η_lt {t : ℝ} (ht : t < s) : (cont e s W X).η t = e.η t := ite_eq_left ht

theorem cont_U_add (u : ℝ≥0) : (cont e s W X).U (s + u) = -W u := by
  change (if s + (u : ℝ) < s then _ else _) = _
  rw [ite_eq_right (by linarith [u.coe_nonneg]), add_sub_cancel_left, Real.toNNReal_coe]

theorem cont_X_add (u : ℝ≥0) : (cont e s W X).X (s + u) = X u := by
  change (if s + (u : ℝ) < s then _ else _) = _
  rw [ite_eq_right (by linarith [u.coe_nonneg]), add_sub_cancel_left, Real.toNNReal_coe]

theorem cont_η_add (u : ℝ≥0) :
    (cont e s W X).η (s + u) = value (e.inv s (pt (radialTip W u))) := by
  change (if s + (u : ℝ) < s then _ else _) = _
  rw [ite_eq_right (by linarith [u.coe_nonneg]), add_sub_cancel_left, Real.toNNReal_coe]

theorem cont_U_le (h0 : W 0 = -e.U s) {t : ℝ} (ht : t ≤ s) : (cont e s W X).U t = e.U t := by
  rcases ht.lt_or_eq with h | rfl
  · exact cont_U_lt h
  · have := cont_U_add (e := e) (s := t) (W := W) (X := X) 0
    simpa [h0] using this

theorem cont_X_le (h0 : X 0 = e.X s) {t : ℝ} (ht : t ≤ s) : (cont e s W X).X t = e.X t := by
  rcases ht.lt_or_eq with h | rfl
  · exact cont_X_lt h
  · have := cont_X_add (e := e) (s := t) (W := W) (X := X) 0
    simpa [h0] using this

/-- The driver of the exterior read from an earlier time is the spliced driver. -/
theorem cont_driver (h0 : W 0 = -e.U s) {a : ℝ} (ha : a ≤ s) :
    exteriorDriver (cont e s W X).U a = splice (exteriorDriver e.U a) W (s - a).toNNReal := by
  have hc : ((s - a).toNNReal : ℝ) = s - a := Real.coe_toNNReal _ (sub_nonneg.2 ha)
  have hj : exteriorDriver e.U a (s - a).toNNReal = W 0 := by
    simp only [exteriorDriver, hc, add_sub_cancel, h0]
  funext u
  rcases le_total u (s - a).toNNReal with h | h
  · rw [splice_le hj h]
    have : (u : ℝ) ≤ s - a := hc ▸ NNReal.coe_le_coe.2 h
    simp only [exteriorDriver]
    rw [cont_U_le h0 (by linarith)]
  · obtain ⟨v, rfl⟩ := exists_add_of_le h
    rw [splice_add]
    simp only [exteriorDriver, NNReal.coe_add, hc]
    rw [show a + (s - a + (v : ℝ)) = s + v by ring, cont_U_add, neg_neg]

theorem cont_gap (h0 : X 0 = e.X s) {a : ℝ} (ha : a ≤ s) :
    (fun u : ℝ≥0 => fullTurn - (cont e s W X).X (a + u)) =
      splice (fun u => fullTurn - e.X (a + u)) (fun u => fullTurn - X u) (s - a).toNNReal := by
  have hc : ((s - a).toNNReal : ℝ) = s - a := Real.coe_toNNReal _ (sub_nonneg.2 ha)
  have hj : (fun u : ℝ≥0 => fullTurn - e.X (a + u)) (s - a).toNNReal = (fun u => fullTurn - X u) 0 := by
    simp only [hc, add_sub_cancel, h0]
  funext u
  rcases le_total u (s - a).toNNReal with h | h
  · rw [splice_le hj h]
    have : (u : ℝ) ≤ s - a := hc ▸ NNReal.coe_le_coe.2 h
    rw [cont_X_le h0 (by linarith)]
  · obtain ⟨v, rfl⟩ := exists_add_of_le h
    rw [splice_add]
    simp only [NNReal.coe_add, hc]
    rw [show a + (s - a + (v : ℝ)) = s + v by ring, cont_X_add]

theorem allGen_exterior {U : ℝ → ℝ} (hU : Continuous U) (h : exteriorGenerated U) (a : ℝ) :
    AllGen (exteriorDriver U a) := by
  have key (v : ℝ≥0) : shiftW (exteriorDriver U a) v = exteriorDriver U (a + v) := by
    funext u; simp only [shiftW, exteriorDriver, NNReal.coe_add, add_assoc]
  exact ⟨continuous_exteriorDriver hU a, fun v u => by rw [key]; exact (h _).2 u,
    fun v => by rw [key]; exact (h _).1⟩

theorem continuous_cont_U (hU : Continuous e.U) (hW : Continuous W) (h0 : W 0 = -e.U s) :
    Continuous (cont e s W X).U := by
  have : (cont e s W X).U = fun t => if t ≤ s then e.U t else -W (t - s).toNNReal := by
    funext t
    split_ifs with h
    · exact cont_U_le h0 h
    · exact ite_eq_right fun h' => h h'.le
  rw [this]
  refine Continuous.if_le hU (hW.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).neg
    continuous_id continuous_const ?_
  rintro t rfl
  simp [h0]

theorem continuous_cont_X (hX' : Continuous e.X) (hX : Continuous X) (h0 : X 0 = e.X s) :
    Continuous (cont e s W X).X := by
  have : (cont e s W X).X = fun t => if t ≤ s then e.X t else X (t - s).toNNReal := by
    funext t
    split_ifs with h
    · exact cont_X_le h0 h
    · exact ite_eq_right fun h' => h h'.le
  rw [this]
  refine Continuous.if_le hX' (hX.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)))
    continuous_id continuous_const ?_
  rintro t rfl
  simp [h0]

theorem exteriorGenerated_cont (he : e.generated) (hW : AllGen W) (h0 : W 0 = -e.U s) :
    exteriorGenerated (cont e s W X).U := by
  have hU := (continuous_of_generated he).1
  intro a
  rcases le_total a s with ha | ha
  · rw [cont_driver h0 ha]
    have h := allGen_splice (allGen_exterior hU (exteriorGenerated_of_generated he) a) hW
      (T := (s - a).toNNReal) (by
        simp only [exteriorDriver, Real.coe_toNNReal _ (sub_nonneg.2 ha), add_sub_cancel, h0])
    exact ⟨h.tip0, h.gen0⟩
  · have : exteriorDriver (cont e s W X).U a = shiftW W (a - s).toNNReal := by
      funext u
      simp only [exteriorDriver, shiftW]
      have := cont_U_add (e := e) (s := s) (W := W) (X := X) ((a - s).toNNReal + u)
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 ha), show s + (a - s + (u : ℝ)) = a + u by ring] at this
      rw [this, neg_neg]
    rw [this]
    exact ⟨hW.tip _, hW.gen _⟩

/-- **The continued ray is generated.** -/
theorem cont_generated (he : e.generated) (hW : AllGen W) (hXm : ∀ t, X t ∈ Icc 0 (2 * π))
    (h0 : W 0 = -e.U s) : (cont e s W X).generated := by
  have hU := (continuous_of_generated he).1
  have hUc := continuous_cont_U (X := X) hU hW.cont h0
  have hm : ∀ t, (cont e s W X).X t ∈ Icc 0 (2 * π) := by
    intro t
    change (if t < s then _ else _) ∈ _
    split_ifs
    · exact N73_1Fin.mem_Icc_of_generated he t
    · exact hXm _
  have hg := generated_of_exteriorGenerated hUc (exteriorGenerated_cont (X := X) he hW h0) hm
  set b : PlaneRay := ⟨(cont e s W X).U, (cont e s W X).X, exteriorTipM (cont e s W X).U⟩ with hb
  have hold {t : ℝ} (ht : t ≤ s) : b.η t = e.η t :=
    exteriorTipM_of_prefix he hUc fun r hr => by rw [cont_U_le h0 (hr.trans ht)]
  have hinv : b.inv s = e.inv s := by
    unfold PlaneRay.inv PlaneRay.trace
    rw [(show EqOn b.η e.η (Iic s) from fun t ht => hold ht).image_eq]
  have htip (u : ℝ≥0) : radialTip (b.inward s).W u = radialTip W u := by
    have hc : ∀ u, cis ((b.inward s).W u) = cis (W u) := by
      intro u
      rw [inward_cis_exteriorDriver b s u]
      change cis (-(cont e s W X).U (s + u)) = _
      rw [cont_U_add, neg_neg]
    rw [(radial_geometry_of_cis hc).2.2.2]
  have hη : b.η = (cont e s W X).η := by
    funext t
    rcases lt_or_ge t s with h | h
    · rw [cont_η_lt h, hold h.le]
    · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = s + u :=
        ⟨(t - s).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 h)]; ring⟩
      have hstep := (N24_5.step_of_generated hg s u).2.1
      rw [cont_η_add, ← htip u, ← hinv]
      exact (congrArg value hstep).symm
  have : b = cont e s W X := by
    rw [hb]
    exact congrArg (fun η => (⟨(cont e s W X).U, (cont e s W X).X, η⟩ : PlaneRay)) hη
  rwa [← this]

/-- Nice drivers from arbitrarily early times. -/
def RayNice (e : PlaneRay) : Prop :=
  ∀ N : ℝ, ∃ a ≤ N, Nice (exteriorDriver e.U a) (fun u => fullTurn - e.X (a + u))

theorem RayNice.cont (h : RayNice e) {X' : Angle} (hW : Nice W X') (h0 : W 0 = -e.U s) (hX : X 0 = e.X s)
    (hX' : ∀ u, X' u = fullTurn - X u) : RayNice (cont e s W X) := by
  intro N
  obtain ⟨a, ha, hn⟩ := h (min N s)
  have has : a ≤ s := ha.trans (min_le_right _ _)
  have hc : ((s - a).toNNReal : ℝ) = s - a := Real.coe_toNNReal _ (sub_nonneg.2 has)
  refine ⟨a, ha.trans (min_le_left _ _), ?_⟩
  rw [cont_driver h0 has, cont_gap hX has]
  have : X' = fun u => fullTurn - X u := funext hX'
  rw [← this]
  refine hn.glue hW ?_ ?_
  · simp only [exteriorDriver, hc, add_sub_cancel, h0]
  · simp only [hc, add_sub_cancel, hX', hX]

end IGBlueprint.Lib.N40_2Cor
