import MoT.S13C0A
import MoT.S13C0E
import MoT.Anc11Def
import MoT.SrfOpen

/-!
# 13.O, part B: the chart of a piece carries its outer ray into the real line; the rule of the length there
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsVagueLimitOnR)
open scoped ENNReal

namespace MoT.S13O

open MoT.Anc

variable {γ : ℝ} {h : HField} {s : Side} {c : Fin 1 → Curve} {p : Piece}

private theorem sgn (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

/-- The outer wall of a side is the real ray. -/
theorem outer_wall (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s = rayCurve s := by
  cases s <;> simp [walls, sideOf, Side.select]

theorem realPt_inj {x y : ℝ} (e : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective e)

theorem isInducing_realPt : IsInducing realPt :=
  OnePoint.isOpenEmbedding_coe.isInducing.comp Complex.isometry_ofReal.isEmbedding.isInducing

/-- A piece lies in the half-plane; its chart is a conformal map of the half-plane into itself. -/
theorem piece_fin (hp : IsPiece half (walls (sideOf s) c) p) :
    Conf (localCoord p.F) hWin hWin ∧ ∀ z ∈ H, p.F (pt z) = pt (localCoord p.F z) := by
  have hU : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpole : pole ∉ p.U := fun h => by
    obtain ⟨z, -, e⟩ := hU h
    exact OnePoint.coe_ne_infty z e
  obtain ⟨h1, h2, h3⟩ := S13C0.chart_fin (hp.2 s).1 hpole
  exact ⟨⟨h2, h3.injOn, fun z hz => S13C0.pt_mem.1 (hU (h3.mapsTo hz))⟩, h1⟩

/-- The outer ray in the chart: strictly increasing and continuous distances. -/
theorem outer_ray (hp : IsPiece half (walls (sideOf s) c) p) : ∃ G : ℝ → ℝ, (∀ x > 0, 0 < G x) ∧ StrictMonoOn G (Ioi 0) ∧
    ContinuousOn G (Ioi 0) ∧ ∀ x > 0, p.F (realPt (s.sign * x)) = realPt (s.sign * G x) := by
  obtain ⟨hC, ha, -, hb, -, hu, him, hr⟩ := hp.2 s
  rw [outer_wall] at hr
  obtain ⟨y, my, hy⟩ := S13C0.ray_run s
  have hm : ∀ x > 0, p.u s x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 : p.u s x ∈ Ioo (p.a s) (p.b s) := him ▸ mem_image_of_mem _ hx
    exact ⟨ha.trans_lt h1.1, h1.2.trans_le hb⟩
  have key : ∀ x > 0, p.F (realPt (s.sign * x)) = realPt (s.sign * y (p.u s x)) := fun x hx =>
    (hr x hx).trans (hy _ (hm x hx)).2
  refine ⟨fun x => y (p.u s x), fun x hx => (hy _ (hm x hx)).1, fun x hx x' hx' h => my (hm x hx) (hm x' hx') (hu hx hx' h), ?_, key⟩
  have h1 : Continuous fun x : ℝ => realPt (s.sign * x) := isInducing_realPt.continuous.comp (continuous_const.mul continuous_id)
  have h2 : ContinuousOn (fun x : ℝ => p.F (realPt (s.sign * x))) (Ioi 0) :=
    hC.1.2.comp h1.continuousOn fun x _ => Lib.N9_8.realPt_mem_closure_half _
  have h3 : ContinuousOn (fun x => s.sign * y (p.u s x)) (Ioi 0) :=
    isInducing_realPt.continuousOn_iff.2 (h2.congr fun x hx => (key x hx).symm)
  exact (continuousOn_const.mul h3).congr fun x _ => (sgn s _).symm

/-- An open set of outer bank points has positive length in the ambient field. -/
theorem outer_pos (hL : LengthReadings γ h) (hp : IsPiece half (walls (sideOf s) c) p) {V : Set ℝ} (hV : V ⊆ Ioi 0) (ho : IsOpen V)
    (hn : V.Nonempty) : 0 < qLen γ h (outerImage p.F s V) := by
  obtain ⟨G, hG, mG, cG, e⟩ := outer_ray hp
  obtain ⟨x, hx⟩ := hn
  obtain ⟨a, b, hab, hI⟩ : ∃ a b, a < b ∧ Icc a b ⊆ V := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x hx
    refine ⟨x, x + ε / 2, by linarith, fun z hz => hb ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have ha : a ∈ Ioi (0 : ℝ) := hV (hI ⟨le_rfl, hab.le⟩)
  have hb : b ∈ Ioi (0 : ℝ) := hV (hI ⟨hab.le, le_rfl⟩)
  let W : Set ℝ := (fun v => s.sign * v) ⁻¹' Ioo (G a) (G b)
  have hW : IsOpen W := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 (mG ha hb hab)
  refine (hL.diffuse.2 W (fun v hv h0 => ?_) hW ⟨s.sign * w, by show s.sign * (s.sign * w) ∈ Ioo (G a) (G b); rwa [sgn]⟩).trans_le
    (measure_mono fun v hv => ?_)
  · have h1 : G a < s.sign * v := hv.1
    rw [mem_singleton_iff.1 h0, mul_zero] at h1
    exact lt_asymm h1 (hG a ha)
  · obtain ⟨t, ht, e'⟩ := intermediate_value_Ioo hab.le (cG.mono (hI.trans hV)) hv
    have e'' : G t = s.sign * v := e'
    refine ⟨t, hI (Ioo_subset_Icc_self ht), ?_⟩
    rw [e t (hV (hI (Ioo_subset_Icc_self ht))), e'', sgn]

/-- **The outer length of a piece is the ambient length**: it exists on the outer ray, is diffuse with full support, and the chart carries it. -/
theorem piece_length (hL : LengthReadings γ h) (hp : IsPiece half (walls (sideOf s) c) p) :
    (IsVagueLimitOnR s.ray (lenSeq γ (chg γ hWin (localCoord p.F) h)) (qLenOn γ s.ray (chg γ hWin (localCoord p.F) h)) ∧
      diffuseSupport s.ray (qLenOn γ s.ray (chg γ hWin (localCoord p.F) h))) ∧
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → qLenOn γ s.ray (chg γ hWin (localCoord p.F) h) ((fun x => s.sign * x) '' B) =
      qLen γ h (outerImage p.F s B) := by
  set g := chg γ hWin (localCoord p.F) h with hg
  obtain ⟨hC, hF⟩ := piece_fin hp
  obtain ⟨G, hG, mG, cG, e⟩ := outer_ray hp
  have him : ∀ B : Set ℝ, (fun x => s.sign * x) '' B = (fun x => s.sign * x) ⁻¹' B := fun B =>
    congrFun (Set.image_eq_preimage_of_inverse (sgn s) (sgn s)) B
  have hop : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hrule : ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → qLenOn γ s.ray g ((fun x => s.sign * x) '' B) = qLen γ h (outerImage p.F s B) := by
    intro B hB hm
    have h1 := hL.chart (localCoord p.F) hC s.ray hop (fun v => s.sign * G (s.sign * v)) (fun v hv => ⟨?_, ?_⟩)
      ((fun x => s.sign * x) '' B) (by rw [him]; exact fun x hx => hB hx) (by rw [him]; exact measurable_const_mul _ hm)
    · rw [h1]
      congr 1
      ext v
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [e x (hB hx)]; simp only [sgn]⟩
      · rintro ⟨x, hx, h2⟩
        rw [e x (hB hx)] at h2
        exact ⟨_, ⟨x, hx, rfl⟩, by simp only [sgn]; exact realPt_inj h2⟩
    · have h2 := hG _ hv
      cases s <;> simp only [Side.sign] at h2 ⊢ <;> linarith [h2]
    · have h2 : Tendsto (fun z => p.F (pt z)) (𝓝[H] (v : ℂ)) (𝓝 (p.F (realPt v))) :=
        Lib.N6_6.tendsto_chart (hp.2 s).1.1.2 (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
      have h3 : p.F (realPt v) = realPt (s.sign * G (s.sign * v)) := by
        have := e _ hv
        rwa [sgn] at this
      rw [h3] at h2
      refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz using hF z hz
  have hlim : IsVagueLimitOnR s.ray (lenSeq γ g) (qLenOn γ s.ray g) := by
    by_cases he : ∃ ν, IsVagueLimitOnR s.ray (lenSeq γ g) ν
    · have h1 : qLenOn γ s.ray g = he.choose := dite_eq_left he
      rw [h1]; exact he.choose_spec
    · have h1 : qLenOn γ s.ray g = 0 := dite_eq_right he
      have h2 := outer_pos hL hp subset_rfl isOpen_Ioi nonempty_Ioi
      rw [← hrule _ subset_rfl measurableSet_Ioi, h1] at h2
      simp at h2
  refine ⟨⟨hlim, fun x => ?_, fun B hB hBo hBn => ?_⟩, hrule⟩
  · by_cases hx : x ∈ s.ray
    · have h1 := hrule {s.sign * x} (by rintro _ rfl; exact hx) (measurableSet_singleton _)
      rw [image_singleton, sgn] at h1
      rw [h1]
      refine measure_mono_null ?_ (hL.diffuse.1 (s.sign * G (s.sign * x)))
      rintro v ⟨t, rfl, h2⟩
      rw [e _ hx] at h2
      exact (realPt_inj h2).symm
    · exact measure_mono_null (singleton_subset_iff.2 hx) hlim.1
  · have h1 : (fun x => s.sign * x) '' ((fun x => s.sign * x) ⁻¹' B) = B := by
      rw [him, ← preimage_comp]
      ext x; simp only [mem_preimage, Function.comp_apply, sgn]
    have h2 : (fun x => s.sign * x) ⁻¹' B ⊆ Ioi 0 := fun x hx => by
      have : 0 < s.sign * (s.sign * x) := hB hx
      rwa [sgn] at this
    have h3 : IsOpen ((fun x => s.sign * x) ⁻¹' B) := hBo.preimage (continuous_const.mul continuous_id)
    rw [← h1, hrule _ h2 h3.measurableSet]
    obtain ⟨x, hx⟩ := hBn
    exact outer_pos hL hp h2 h3 ⟨s.sign * x, by show s.sign * (s.sign * x) ∈ B; rwa [sgn]⟩

end MoT.S13O
