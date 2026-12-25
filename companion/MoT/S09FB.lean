import MoT.S09FA
import MoT.S05M4D
import MoT.S08K4A
import MoT.S09D2E

/-!
# Pieces 9f1 and 9f, part B: the fields of all components of one ray

* `Amb`: the ambient field is good for the area on the punctured plane, without atoms, positive on open sets; it holds for the class (`amb_of_loc`) and is kept by constants.
* `BeadOk`: the same for a bead, with finite area. `field_ok`: every component of an ambient field `Amb` is such a bead, and its area is that of the image.
* `ready_of_ok`, `half_unique`: these are the rules of 3.1, and there is only one radius with half the area.
* `has_loc`: for a fixed ray and a law of the class, almost surely all components have a radius with half the area.
* `exists_chain`: the components can be listed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S08K4 S09D2

variable {γ : ℝ} {a : PlaneRay}

/-! ## Good beads -/

/-- A bead which is good for the area, with a finite area without atoms, positive on open sets. -/
structure BeadOk (γ : ℝ) (f : HField) : Prop where
  good : Sk03.AreaGood γ f
  diff : diffuseSupport (points hWin) (qArea γ f)
  fin : qArea γ f univ < ⊤

theorem ready_of_ok (hγ : γ ∈ Ioo 0 2) {f : HField} (H : BeadOk γ f) : AreaReadings γ f :=
  ⟨H.good.lim, H.diff, fun _ hu => (S03A2M.area_add hγ H.good hu).2, fun _ _ hψ => (S03A4.area_chart hγ H.good hψ).2⟩

theorem BeadOk.pos {f : HField} (H : BeadOk γ f) : 0 < qArea γ f univ :=
  (H.diff.2 _ Subset.rfl hWin.isOpen ⟨Complex.I, by show 0 < Complex.I.im; simp⟩).trans_le (measure_mono (subset_univ _))

/-- **There is exactly one radius with half the area.** -/
theorem half_unique (hγ : γ ∈ Ioo 0 2) {f : HField} (H : BeadOk γ f) (K : Has γ f) :
    ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ f x = qArea γ f univ / 2 := by
  have r := rule_of_good hγ H.good
  have key : ∀ {x y : ℝ}, 0 < x → x < y → qArea γ f (Metric.ball 0 x) < qArea γ f (Metric.ball 0 y) := by
    intro x y hx hxy
    set O : Set ℂ := {z | x < ‖z‖ ∧ ‖z‖ < y} ∩ points hWin
    have hO : IsOpen O := ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter hWin.isOpen
    have hne : O.Nonempty := by
      refine ⟨((x + y) / 2 : ℝ) * Complex.I, ?_, ?_⟩
      · show x < ‖_‖ ∧ ‖_‖ < y
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor <;> linarith
      · show 0 < (((x + y) / 2 : ℝ) * Complex.I).im
        rw [Complex.im_ofReal_mul, Complex.I_im]; linarith
    have hd : Disjoint (Metric.ball (0 : ℂ) x) O := disjoint_left.2 fun z hz hz' => (mem_ball_zero_iff.1 hz).not_gt hz'.1.1
    calc qArea γ f (Metric.ball 0 x) < qArea γ f (Metric.ball 0 x) + qArea γ f O :=
          ENNReal.lt_add_right ((measure_mono (subset_univ _)).trans_lt H.fin).ne (H.diff.2 O inter_subset_right hO hne).ne'
      _ = qArea γ f (Metric.ball 0 x ∪ O) := (measure_union hd hO.measurableSet).symm
      _ ≤ _ := measure_mono (union_subset (Metric.ball_subset_ball hxy.le) fun z hz => mem_ball_zero_iff.2 hz.1.2)
  refine ⟨(gau γ f).toReal, ⟨ENNReal.toReal_pos K.1.ne' K.2.1.ne, ?_⟩, fun y ⟨hy, e⟩ => ?_⟩
  · rw [size_eq, ← mass_eq r, K.2.2, tot_eq r]
  · have e' : qArea γ f (Metric.ball 0 (gau γ f).toReal) = qArea γ f univ / 2 := by rw [← mass_eq r, K.2.2, tot_eq r]
    rw [size_eq] at e
    rcases lt_trichotomy y (gau γ f).toReal with h | h | h
    · exact absurd (e.trans e'.symm) (key hy h).ne
    · exact h
    · exact absurd (e'.trans e.symm) (key (ENNReal.toReal_pos K.1.ne' K.2.1.ne) h).ne

/-- A finite bead without mass on circles has a radius with half the area. -/
theorem has_of_circles (hγ : γ ∈ Ioo 0 2) {f : HField} (H : BeadOk γ f) (hs : ∀ r : ℝ, qArea γ f (Metric.sphere 0 r) = 0) : Has γ f := by
  obtain ⟨x, hx⟩ := S05M4.root_half (qArea_compl f) H.pos H.fin hs H.diff.2
  refine has_of_half (rule_of_good hγ H.good) ⟨x, ⟨hx.pos, by rw [size_eq]; exact hx.eq⟩, fun y hy => ?_⟩
  exact hx.only y hy.1 (by rw [← size_eq]; exact hy.2)

/-! ## The ambient field -/

/-- The ambient field: good for the area on the punctured plane, no atoms, positive on open sets. -/
structure Amb (γ : ℝ) (h : PlaneField) : Prop where
  good : Sk03.AreaGood γ (restrictField deletedPlane h)
  diff : diffuseSupport (points deletedPlane) (planeArea γ h)

theorem meas_rest : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) := Lib.N2_3R.measurable_restrictField le_top

/-- The good event for one law of the class. -/
theorem good_class (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, Sk03.AreaGood γ h ∧ diffuseSupport (points U) (qArea γ h) := by
  filter_upwards [S03A2.area_class hγ U _ hμ, S03A2M.class_test.1 U _ hμ, (S03A5.diffuse_support hγ).1 _ _ hμ] with h h1 h2 h3
  exact ⟨⟨h1.self.lim, h1.self.bands, h2⟩, h3⟩

theorem amb_of_loc (hγ : γ ∈ Ioo 0 2) {μ : Measure PlaneField} (hμ : LocGFF deletedPlane (μ.map (restrictField deletedPlane))) :
    ∀ᵐ h ∂μ, Amb γ h :=
  (ae_of_ae_map meas_rest.aemeasurable (good_class hγ hμ)).mono fun _ h => ⟨h.1, h.2⟩

/-- A constant multiplies the area of the plane. -/
theorem area_const (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) (t : ℝ) :
    Sk03.AreaGood γ (restrictField deletedPlane (shift h t)) ∧
      ∀ B, planeArea γ (shift h t) B = ENNReal.ofReal (Real.exp (γ * t)) * planeArea γ h B := by
  have h1 := fun B => area_shift hγ H t B
  unfold planeArea
  rw [rest_shift le_top]
  exact ⟨(h1 univ).1, fun B => (h1 B).2⟩

theorem Amb.shift (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Amb γ h) (t : ℝ) : Amb γ (shift h t) := by
  obtain ⟨h1, h2⟩ := area_const hγ H.good t
  refine ⟨h1, fun x => by rw [h2, H.diff.1, mul_zero], fun B hB ho hn => ?_⟩
  rw [h2]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (H.diff.2 B hB ho hn).ne'

theorem mem_del {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior ({0}ᶜ : Set ℂ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl

/-- A ring about `0` has finite area. -/
theorem ring_fin {h : PlaneField} (H : Amb γ h) {r M : ℝ} (hr : 0 < r) : planeArea γ h {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ M} < ⊤ := by
  have hc : IsCompact {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ M} := (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  exact H.good.lim.2.1 _ hc fun z hz => mem_del.2 (norm_pos_iff.1 (hr.trans_le hz.1))

/-- **Every component is a good bead**, and its area is that of its image. -/
theorem field_ok (hγ : γ ∈ Ioo 0 2) (A : Ray a) {h : PlaneField} (H : Amb γ h) {g : SlitGap a} {f : HField} (hf : g.IsField γ h f) :
    BeadOk γ f ∧ ∀ R, IsImg a g.1.1 g.1.2 R → qArea γ f univ = planeArea γ h R := by
  obtain ⟨F, c, rfl, hI⟩ := field_img hf
  obtain ⟨g1, g2⟩ := S03A4.area_chart hγ H.good c
  rw [S03S2.chg_rest γ c le_top h] at g1 g2
  have e : ∀ R, IsImg a g.1.1 g.1.2 R → qArea γ (chg γ hWin F h) univ = planeArea γ h R := fun R hR => by
    rw [← img_unique A.geom.ln hI hR, area_image hγ le_top H.good c]; rfl
  refine ⟨⟨g1, ⟨fun x => ?_, fun B hB ho hn => ?_⟩, ?_⟩, e⟩
  · by_cases hx : x ∈ points hWin
    · rw [g2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.diff.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hx) (qArea_compl _)
  · rw [g2 B hB ho.measurableSet]
    exact H.diff.2 _ (image_subset_iff.2 fun z hz => c.maps (hB hz)) (QuantumZipper.CA.isOpen_image_of_injOn' ho (c.diff.mono hB) (c.inj.mono hB))
      (hn.image F)
  · obtain ⟨r, M, hr, hb⟩ := img_compact A.geom.ln hI
    rw [e _ hI]
    exact (measure_mono hb).trans_lt (ring_fin H hr)

/-! ## All components at once -/

theorem gap_countable (A : Ray a) : Countable (SlitGap a) := by
  choose F c _ hI using fun g : SlitGap a => field_img (field_exists (γ := 1) A 0 g)
  refine Pairwise.countable_of_isOpen_disjoint (s := fun g => F g '' points hWin) (fun g g' hg => img_disj A.geom hg (hI g) (hI g'))
    (fun g => image_open (c g)) fun g => ⟨_, Complex.I, ?_, rfl⟩
  show 0 < Complex.I.im
  simp

/-- `Has` is a property of the bead. -/
theorem has_congr {f f' : HField} (e : Bead.of γ f = Bead.of γ f') (H : Has γ f) : Has γ f' :=
  (bHas_of f').1 (e ▸ (bHas_of f).2 H)

/-- **For a fixed ray and a law of the class, almost surely all components have a radius with half the area.** -/
theorem has_loc (hγ : γ ∈ Ioo 0 2) (A : Ray a) {μ : Measure PlaneField} (hμ : LocGFF deletedPlane (μ.map (restrictField deletedPlane))) :
    ∀ᵐ h ∂μ, ∀ g : SlitGap a, Has γ (gapField γ h g) := by
  have := gap_countable A
  refine ae_all_iff.2 fun g => ?_
  -- one chart for all fields
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, -⟩ := field_exists (γ := γ) A 0 g
  have c1 := conf_exp h7
  have c := c1.comp conf_log
  set F := (fun z => Complex.exp (Ψ z)) ∘ Complex.log with hF
  have hf : ∀ h : PlaneField, g.IsField γ h (chg γ hWin F h) := fun h => by
    refine ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, ?_⟩
    exact (chg_comp γ (⟨c1.diff, c1.inj, fun _ _ => trivial⟩ : Conf _ quantumStrip ⊤) conf_log h).symm
  have mF : Measurable (chg (U := deletedPlane) γ hWin F) := measurable_chg γ c
  have L : LocGFF hWin ((μ.map (restrictField deletedPlane)).map (chg γ hWin F)) := (S03S2.closed γ).2.1 F c hμ
  have hs := ae_of_ae_map meas_rest.aemeasurable (ae_of_ae_map mF.aemeasurable ((S03A8.sections_null hγ hWin _ L).2 0))
  filter_upwards [hs, amb_of_loc hγ hμ] with h k1 k2
  rw [S03S2.chg_rest γ c le_top h] at k1
  exact has_congr (bead_same A (hf h) (field_exists A h g)) (has_of_circles hγ (field_ok hγ A k2 (hf h)).1 k1)

/-- **The components can be listed**, in the order of closing; all lists give the same chain. -/
theorem exists_chain (A : Ray a) (mark : SlitGap a → Bead γ) : ∃ R : RawChain (Bead γ), Lists SlitGap.before mark R ∧
    IsChainOf SlitGap.before mark (Chain.mk R) := by
  have := gap_countable A
  obtain ⟨n, hn⟩ := exists_injective_nat (SlitGap a)
  let R : RawChain (Bead γ) := fun m => if H : ∃ g, n g = m then some (-H.choose.1.2, mark H.choose) else none
  have hR : ∀ g, R (n g) = some (-g.1.2, mark g) := fun g => by
    have H : ∃ g', n g' = n g := ⟨g, rfl⟩
    show (if H : ∃ g', n g' = n g then _ else _) = _
    rw [dite_eq_left H, hn H.choose_spec]
  have hs : ∀ g, (R (n g)).isSome := fun g => by rw [hR]; rfl
  let e : SlitGap a ≃ {m // (R m).isSome} := Equiv.ofBijective (fun g => ⟨n g, hs g⟩)
    ⟨fun g g' h => hn (congrArg Subtype.val h), fun ⟨m, hm⟩ => by
      by_cases H : ∃ g, n g = m
      · obtain ⟨g, rfl⟩ := H; exact ⟨g, rfl⟩
      · have : R m = none := dite_eq_right H
        rw [this] at hm; exact absurd hm (by simp)⟩
  have hg : ∀ g, (R (e g).1).get (e g).2 = (-g.1.2, mark g) := fun g => Option.get_of_eq_some _ (hR g)
  have hL : Lists SlitGap.before mark R := by
    refine ⟨e.symm, fun m => ?_, fun m m' => ?_⟩
    · obtain ⟨g, rfl⟩ := e.surjective m; rw [hg, e.symm_apply_apply]
    · obtain ⟨g, rfl⟩ := e.surjective m
      obtain ⟨g', rfl⟩ := e.surjective m'
      rw [hg, hg, e.symm_apply_apply, e.symm_apply_apply]
      exact neg_lt_neg_iff
  refine ⟨R, hL, ⟨R, hL⟩, fun R' hL' => ?_⟩
  obtain ⟨d, h1, h2⟩ := hL
  obtain ⟨d', h1', h2'⟩ := hL'
  refine Quotient.sound ⟨d.trans d'.symm, fun n => ?_, fun n m => ?_⟩
  · rw [h1, h1']; simp
  · rw [h2, h2']; simp

end MoT.S09F
