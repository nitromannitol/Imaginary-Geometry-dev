import IGBlueprint.Lib.S2_N11_4FrCTop
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 11.4, `ChartStep`: the chart and its two arcs on the line

* `exists_chart`: the chart of the alternative domain from the end to `F (r₀, 0)`.
* `uniq_line`, `uniq_wall`: the points over the line inside the window, and over the wall `re = r₀`, have one preimage.
* `wall_arc`, `line_arc`: these two arcs, drawn on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrC

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

/-- The point `F (r₀, y)` of the wall. -/
def wl (J : Junction) (r₀ y : ℝ) : Sph := (J.box .free).F.box.F ⟨r₀, y⟩

theorem U_half (D : FreeDomain J r₀ K₁ U S) : U ⊆ half := fun _ hp => by
  by_contra k
  exact region_sub D hp (Or.inl k)

theorem U_cl (D : FreeDomain J r₀ K₁ U S) : closure U ⊆ closure half := closure_mono (U_half D)

theorem pole_U (D : FreeDomain J r₀ K₁ U S) : pole ∉ U := fun h => pole_off (U_half D h)

/-- A boundary point of the domain lies on the cut. -/
theorem cl_cut (D : FreeDomain J r₀ K₁ U S) {p : Sph} (hp : p ∈ closure U) (hn : p ∉ U) : p ∈ halfᶜ ∪ K₁ := by
  by_contra k
  obtain ⟨z, hz, e⟩ := D.comp
  have hc : IsConnected U := e ▸ isConnected_connectedComponentIn_iff.2 hz
  have h1 : IsPreconnected (insert p U) := hc.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  have hzU : z ∈ U := e ▸ mem_connectedComponentIn hz
  have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem p hzU) (insert_subset k (region_sub D))
  rw [← e] at h2
  exact hn (h2 (mem_insert _ _))

theorem line_K (D : FreeDomain J r₀ K₁ U S) {p : Sph} (hn : p ∉ half) (hw : p ∈ Win J) : p ∉ K₁ := fun h => D.low ⟨h, hn⟩ hw

theorem line_clU (D : FreeDomain J r₀ K₁ U S) {p : Sph} (hc : p ∈ closure half) (hn : p ∉ half) (hw : p ∈ Win J) : p ∈ closure U := by
  have h1 := mem_closure_iff_nhdsWithin_neBot.1 hc
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  have h2 := (D.shore p hn hw).and (mem_nhdsWithin_of_mem_nhds hO)
  obtain ⟨q, hq⟩ := h2.exists
  exact ⟨q, hq.2, hq.1⟩

theorem wall_mem (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| < 8 / 5) : wl J r₀ y ∈ half ∧ wl J r₀ y ∈ K₁ ∧ wl J r₀ y ∈ closure U := by
  have hf := wall_frame D (hy.le.trans (by norm_num))
  refine ⟨(box_valid hJ).2.2 ⟨_, hf, rfl⟩, in_block D hy, ?_⟩
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} with hO
  have hOf : O ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, D.range.2]⟩, hz.2.le.trans (by norm_num)⟩
  have h1 : (⟨r₀, y⟩ : ℂ) ∈ closure O := by
    have e : O = Ioo (-1 : ℝ) r₀ ×ℂ Ioo (-(8 / 5) : ℝ) (8 / 5) := by
      ext z
      simp only [hO, Complex.mem_reProdIm, mem_ofPred_eq, mem_Ioo, abs_lt]
    rw [e, Complex.closure_reProdIm, closure_Ioo (by linarith [D.range.1]), closure_Ioo (by norm_num)]
    have := abs_lt.1 hy
    exact ⟨⟨by show (-1 : ℝ) ≤ r₀; linarith [D.range.1], le_rfl⟩, this.1.le, this.2.le⟩
  exact closure_mono D.inner ((((box_valid hJ).1 _ hf).mono hOf).mem_closure_image h1)

theorem turn_ne (e : End) : e.turn (pt 0) ∉ half := fun h => by
  obtain ⟨w, hw, h'⟩ := (turn_mem_half e (pt 0)).1 h
  rw [OnePoint.coe_injective h'] at hw
  exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)

theorem line_turn (e : End) (t : ℝ) : e.turn (realPt t) ∉ half := fun h => line_off t ((turn_mem_half e _).1 h)

theorem turn_cl (e : End) {p : Sph} (h : p ∈ closure half) : e.turn p ∈ closure half := by
  refine map_mem_closure (turnHomeo e).continuous h fun q hq => ?_
  exact (turn_mem_half e q).2 hq

theorem turn_win (J : Junction) {t : ℝ} : J.e.turn (realPt t) ∈ Win J ↔ |t| < Real.exp (12 * J.L) := by
  unfold Win
  rw [near_eq_preimage, neg_neg, mem_preimage,
    show turnHomeo J.e (J.e.turn (realPt t)) = realPt t from (turnHomeo J.e).symm_apply_apply (realPt t)]
  constructor
  · rintro ⟨w, hw, e⟩
    obtain rfl := OnePoint.coe_injective e
    rwa [mem_ball_zero_iff, Complex.norm_real] at hw
  · intro h
    exact ⟨t, by rwa [mem_ball_zero_iff, Complex.norm_real], rfl⟩

/-- **The chart from the end to `F (r₀, 0)`.** -/
theorem exists_chart (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) : ∃ f, ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0) := by
  have h0 : |(0 : ℝ)| < 8 / 5 := by norm_num
  obtain ⟨b1, b2, b3⟩ := wall_mem hJ D h0
  have hc : IsConnected (halfᶜ ∪ K₁) := by
    obtain ⟨z, hz, e⟩ := D.comp
    have h1 := cut_punctured D (subset_closure (by_contra fun k => hz (Or.inl k))) fun k => hz (Or.inr k)
    rw [sdiff_singleton_eq_self hz] at h1
    exact ⟨⟨pole, Or.inl pole_off⟩, h1⟩
  have hw : J.e.turn (pt 0) ∈ Win J := by
    have := (turn_win J (t := 0)).2 (by rw [abs_zero]; exact Real.exp_pos _)
    simpa [realPt] using this
  refine N77_3Fin.exists_chordChart (N17_2Far.isOpen_half.isClosed_compl.union D.closed).isCompact hc
    ⟨pole, Or.inl pole_off, pt 0, Or.inl (turn_ne .bottom), OnePoint.infty_ne_coe 0⟩ D.loc D.comp
    ⟨line_clU D (turn_cl _ (by simpa [realPt] using line_cl 0)) (turn_ne _) hw, fun h => turn_ne _ (U_half D h)⟩
    ⟨b3, fun h => region_sub D h (Or.inr b2)⟩ fun e => turn_ne J.e (e ▸ b1)

section Chart

variable {f : SphereMap}

theorem im_cl (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u : Sph} (hu : u ∈ closure half) : f u ∈ closure U :=
  (N77_3Fin.closure_eq hf.1) ▸ mem_image_of_mem _ hu

theorem im_ex (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {p : Sph} (hp : p ∈ closure U) : ∃ u ∈ closure half, f u = p := by
  rwa [N77_3Fin.closure_eq hf.1] at hp

theorem im_out (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u : Sph}
    (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ U :=
  N77_3Fin.chart_out (pole_U D) hf (fun h => region_sub D h (Or.inr (wall_mem hJ D (by norm_num : |(0 : ℝ)| < 8 / 5)).2.1)) hu hn

theorem im_in (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u : Sph} (hu : u ∈ half) : f u ∈ U := hf.1.1.2.2.1.mapsTo hu

/-- Off `K₁` the chart is one to one. -/
theorem uniq_off (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u v : Sph}
    (hu : u ∈ closure half) (hv : v ∈ closure half) (hK : f u ∉ K₁) (e : f v = f u) : v = u := by
  by_cases h : f u ∈ U
  · have h1 : u ∈ half := by_contra fun k => im_out hJ D hf hu k h
    have h2 : v ∈ half := by_contra fun k => im_out hJ D hf hv k (e ▸ h)
    exact hf.1.1.2.2.1.injOn h2 h1 e
  · exact preimage_unique (N17_2Far.isOpen_half.isClosed_compl.union D.closed) D.comp hf.1 (cl_cut D (im_cl hf hu) h)
      (cut_punctured D (U_cl D (im_cl hf hu)) hK) hv hu e rfl

/-- Over the wall the chart is one to one. -/
theorem uniq_wall (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {y : ℝ} (hy : |y| < 8 / 5)
    {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (e1 : f u = wl J r₀ y) (e2 : f v = wl J r₀ y) : v = u :=
  preimage_unique (N17_2Far.isOpen_half.isClosed_compl.union D.closed) D.comp hf.1 (Or.inr (wall_mem hJ D hy).2.1)
    (wall_punct hJ D hy) hv hu e2 e1

theorem wall_off (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {y : ℝ} (hy : |y| < 8 / 5)
    {u : Sph} (e : f u = wl J r₀ y) : u ∉ half := fun h =>
  region_sub D (im_in hf h) (Or.inr (e ▸ (wall_mem hJ D hy).2.1))

theorem exch_half {u : Sph} : exchange u ∈ half ↔ u ∈ half := turn_mem_half .top u

/-- **The wall on the line**, in the coordinate `-1/x`. -/
theorem wall_arc (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ k : ℝ → ℝ, k 0 = 0 ∧ (StrictMonoOn k (Ioo (-(8 / 5)) (8 / 5)) ∨ StrictAntiOn k (Ioo (-(8 / 5)) (8 / 5))) ∧
      ContinuousOn k (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (k y))) = wl J r₀ y := by
  have hE := box_valid hJ
  have hab : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → |y| < 8 / 5 := fun h => abs_lt.2 h
  have hfr : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), (⟨r₀, y⟩ : ℂ) ∈ EndBox.frame := fun y hy => wall_frame D ((hab hy).le.trans (by norm_num))
  obtain ⟨k, k1, k2, k3⟩ := pull (f := f ∘ exchange) (I := Ioo (-(8 / 5)) (8 / 5)) (γ := wl J r₀)
    (hf.1.2.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
    (hE.1.comp (Continuous.continuousOn (by
      have : (fun y : ℝ => (⟨r₀, y⟩ : ℂ)) = fun y : ℝ => (r₀ : ℂ) + y * I := by
        ext y; apply Complex.ext <;> simp
      have h2 : Continuous fun y : ℝ => (r₀ : ℂ) + y * I := by fun_prop
      rw [← this] at h2
      exact h2)) hfr)
    (fun y hy z hz e => congrArg Complex.im (hE.2.1 (hfr y hy) (hfr z hz) e))
    (fun y hy => by
      obtain ⟨u, hu, e⟩ := im_ex hf (wall_mem hJ D (hab hy)).2.2
      refine ⟨exchange u, N3_2.mapsTo_exchange hu, fun h => wall_off hJ D hf (hab hy) e (exch_half.1 h), fun h => ?_, ?_⟩
      · have h1 : u = pt 0 := by rw [← N3_2.exchange_exchange u, h, N33_1Fin.exchange_pole]
        rw [h1, hf.2.1] at e
        exact turn_ne J.e (e ▸ (wall_mem hJ D (hab hy)).1)
      · show f (exchange (exchange u)) = _
        rw [N3_2.exchange_exchange, e])
    fun y hy u hu v hv e1 e2 => by
      have := uniq_wall hJ D hf (hab hy) (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) e1 e2
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]
  have h0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  refine ⟨k, ?_, k1.strictMonoOn_of_injOn_Ioo (by norm_num) k2, k1, k3⟩
  have h1 := uniq_wall hJ D hf (hab h0) (N3_2.mapsTo_exchange (line_cl (k 0))) N4_5.pole_mem_closure_half (k3 0 h0) hf.2.2
  have h2 : realPt (k 0) = pt 0 := by rw [← N3_2.exchange_exchange (realPt (k 0)), ← h1, N33_1Fin.exchange_pole]
  exact_mod_cast OnePoint.coe_injective h2

/-- **The line on the line**: the part inside the window. -/
theorem line_arc (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ InjOn g (Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) ∧
      ContinuousOn g (Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) ∧
      ∀ t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)), f (realPt (g t)) = J.e.turn (realPt t) := by
  have hw : ∀ {t : ℝ}, t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) → J.e.turn (realPt t) ∈ Win J := fun h =>
    (turn_win J).2 (abs_lt.2 h)
  have hK : ∀ {t : ℝ}, t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) → J.e.turn (realPt t) ∉ K₁ := fun h =>
    line_K D (line_turn _ _) (hw h)
  obtain ⟨g, g1, g2, g3⟩ := pull (f := f) (I := Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) (γ := fun t => J.e.turn (realPt t)) hf.1.2
    ((turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).continuousOn
    (fun s _ t _ e => by exact_mod_cast OnePoint.coe_injective ((turnHomeo J.e).injective e))
    (fun t ht => by
      obtain ⟨u, hu, e⟩ := im_ex hf (line_clU D (turn_cl J.e (line_cl t)) (line_turn _ _) (hw ht))
      refine ⟨u, hu, fun h => line_turn J.e t (e ▸ U_half D (im_in hf h)), fun h => ?_, e⟩
      rw [h, hf.2.2] at e
      exact line_turn J.e t (e ▸ (wall_mem hJ D (by norm_num : |(0 : ℝ)| < 8 / 5)).1))
    fun t ht u hu v hv e1 e2 => uniq_off hJ D hf hu hv (e1 ▸ hK ht) (e2.trans e1.symm)
  have h0 : (0 : ℝ) ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) := ⟨neg_lt_zero.2 (Real.exp_pos _), Real.exp_pos _⟩
  refine ⟨g, ?_, g2, g1, g3⟩
  have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have h1 : f (realPt 0) = J.e.turn (realPt 0) := by rw [← e0, hf.2.1]
  have h2 := uniq_off hJ D hf (line_cl (g 0)) (line_cl 0) ((g3 0 h0).symm ▸ hK h0) (h1.trans (g3 0 h0).symm)
  exact_mod_cast (OnePoint.coe_injective h2).symm

end Chart

end Lib.N11_4FrC
end IGBlueprint
