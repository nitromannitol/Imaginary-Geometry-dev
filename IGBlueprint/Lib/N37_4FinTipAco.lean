import IGBlueprint.Lib.N37_4FinTipEnd
import IGBlueprint.Lib.N37_4FinTipAcv
import IGBlueprint.Lib.N37_4FinGeqFit
import IGBlueprint.Lib.N28_4FinNode

/-!
# Node 37.4: the field in the chart of an index, given the past of the ray

`fld_ac`: if the field given the past has the Green form of a window `B` with a harmonic mean, the chart of the index `i` has its values in `B` and its
boundary values off `B`, and almost every field is flat at the base of the chart (which is known from the ray itself), then the field in the chart is
absolutely continuous to the field of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N37_2Fin (Nice)

/-- The index with larger outer caps. -/
def Chx.wide (i : Chx) : Chx := { i with a₃ := (2 * i.a₄ + 1) / 3, a₄ := (i.a₄ + 2) / 3 }

theorem Chx.Ok.wide {i : Chx} (h : i.Ok) : i.wide.Ok ∧ (i.a₄ : ℝ) < i.wide.a₃ := by
  have h4 := h.h₄
  have h5 := h.h₅
  have e3 : ((i.wide.a₃ : ℚ) : ℝ) = (2 * i.a₄ + 1) / 3 := by show (((2 * i.a₄ + 1) / 3 : ℚ) : ℝ) = _; push_cast; ring
  have e4 : ((i.wide.a₄ : ℚ) : ℝ) = (i.a₄ + 2) / 3 := by show (((i.a₄ + 2) / 3 : ℚ) : ℝ) = _; push_cast; ring
  have h3 := h.h₃
  refine ⟨⟨h.mem, h.pole, h.hh, h.h₁, h.h₂, ?_, ?_, ?_⟩, ?_⟩
  · rw [e3]; show (i.a₂ : ℝ) < _; linarith
  · rw [e3, e4]; linarith
  · rw [e4]; linarith
  · rw [e3]; linarith

theorem Fit.wide {i : Chx} {ρ : ℝ} {e : PlaneRay} {V : Set ℂ} (h : Fit ρ e V i) : Fit ρ e V i.wide := ⟨h.val, h.unf, h.clr, h.pole, h.maps⟩

/-- Continuity on the sphere from the plane. -/
theorem contOn_pt {χ : ℂ → ℂ} {A : Set ℂ} (h : ContinuousOn χ A) : ContinuousOn (atInfinity χ) (pt '' A) := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 : Tendsto (fun w => pt (χ w)) (𝓝[A] z) (𝓝 (pt (χ z))) := (OnePoint.continuous_coe.tendsto _).comp (h z hz)
  show Tendsto (atInfinity χ) (𝓝[pt '' A] (pt z)) (𝓝 (pt (χ z)))
  have h2 : 𝓝[pt '' A] (pt z) = map pt (𝓝[A] z) := (OnePoint.isOpenEmbedding_coe.isInducing.map_nhdsWithin_eq A z).symm
  rw [h2]
  exact h1

/-- The view of a chart. -/
def chv (χ : ℂ → ℂ) (r : ℝ) : SlitView := ⟨win (χ '' H), Ioo (-r) r, atInfinity χ⟩

/-- **The view of a chart is valid** in each window which contains its values and not its boundary values. -/
theorem chv_valid {χ : ℂ → ℂ} {B : Window} {r : ℝ} (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hB : MapsTo χ H (points B)) (hr : 0 < r) (hr1 : r < 1)
    (hc : ContinuousOn χ Hi) (hw : ∀ z ∈ Hi, z.im = 0 → χ z ∉ points B) :
    (chv χ r).valid B ∧ points (chv χ r).W = χ '' H := by
  have ho : IsOpen (χ '' H) := QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hd hi QuantumZipper.isOpen_H subset_rfl
  have hW : points (win (χ '' H)) = χ '' H := ho.interior_eq
  have hI : ∀ x ∈ Ioo (-r) r, (x : ℂ) ∈ Hi := fun x hx => Or.inr ⟨Complex.ofReal_im x, by
    rw [Complex.ofReal_re, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hHi : (H : Set ℂ) ⊆ Hi := fun z hz => Or.inl hz
  refine ⟨⟨fun z hz => ?_, isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, hr⟩, ⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, hW⟩
  · have h1 : z ∈ χ '' H := hW ▸ hz
    obtain ⟨w, hw', rfl⟩ := h1; exact hB hw'
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (TopologicalSpace.Opens.isOpen _)
  · show IsConnected (pt '' points (win (χ '' H)))
    rw [hW]
    have h1 : IsConnected (H : Set ℂ) := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N27_1Fin.convex_H.isPreconnected⟩
    exact (h1.image _ hd.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨χ z, by rw [show (chv χ r).W = win (χ '' H) from rfl, hW]; exact ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw', rfl⟩ h
    exact congrArg pt (hi hz hw' (OnePoint.coe_injective h))
  · rintro _ ⟨y, hy, rfl⟩
    rw [show (chv χ r).W = win (χ '' H) from rfl, hW] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · exact contOn_pt hd.continuousOn
  · rintro z ⟨w, hw', h⟩ -
    rw [← OnePoint.coe_injective h]
    exact hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw')
  · have e : half ∪ realPt '' Ioo (-r) r = pt '' (H ∪ Complex.ofReal '' Ioo (-r) r) := by
      rw [image_union, image_image]; rfl
    show ContinuousOn (atInfinity χ) (half ∪ realPt '' Ioo (-r) r)
    rw [e]
    exact contOn_pt (hc.mono (union_subset hHi (by rintro _ ⟨x, hx, rfl⟩; exact hI x hx)))
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : IsOpen (onSphere B) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (TopologicalSpace.Opens.isOpen _)
    rw [h1.frontier_eq]
    refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨χ x, ?_, rfl⟩, ?_⟩
    · have h2 : (x : ℂ) ∈ closure (H : Set ℂ) := N27_1Fin.real_closure_H x
      exact ((hc _ (hI x hx)).mono hHi).mem_closure h2 hB
    · rintro ⟨w, hw', h⟩
      rw [OnePoint.coe_injective h] at hw'
      exact hw _ (hI x hx) (Complex.ofReal_im x) hw'

/-- The field of the view of a chart in a window. -/
theorem chv_fld {p : Seed} {U A : Window} {χ Λ : ℂ → ℂ} {α : ℂ → ℝ} (hA : A ≤ hWin) (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H)
    (hm : MapsTo χ H (points U)) (hb : Brs χ Λ α) (r φ : ℝ) (k : Fld U) :
    restrictField A ((chv χ r).field p φ Λ α k) = shift (pullAdd A χ (brn p Λ α) k) (φ * p.σ) := by
  have hAH : points A ⊆ H := fun z hz => by have := hA hz; rwa [← N4_1.points_hWin]
  have e : (fun z => φ * p.σ - p.A * (Λ z).im - p.b * (Λ z).re - p.σ * α z) = fun z => brn p Λ α z + φ * p.σ := funext fun z => by
    unfold brn; ring
  show restrictField A (pullAdd hWin χ (fun z => φ * p.σ - p.A * (Λ z).im - p.b * (Λ z).re - p.σ * α z) k) = _
  rw [e, restrict_view (g := fun z => brn p Λ α z + φ * p.σ) hA hd hi hm (hb.cont.add continuousOn_const)]
  exact N28_2P3.pullAdd_const (hd.mono hAH) (hi.mono hAH) (hm.mono_left hAH) (hb.cont.mono hAH) (φ * p.σ) k

variable {p : Seed} {U B : Window} {i : Chx} {e : PlaneRay} {T : ℝ} {V : Set ℂ} {Λ : ℂ → ℂ} {α : ℂ → ℝ} {M : Fld U}

/-- **The field in the chart of an index, given the past.** -/
theorem fld_ac (hq : flowing p.q) (hU : LQGMetric.ZBAdmissible U) (hBU : B ≤ U) (hB : Greenian B) (hi : i.Ok) (hg : e.geometricTo T)
    (hs : (i.s : ℝ) ≤ T) (hf : Fit p.ρ e V i) (hoff : MapsTo (i.χ p.ρ e) H (points B)) (hwall : ∀ z ∈ Hi, z.im = 0 → i.χ p.ρ e z ∉ points B)
    (hb : Brs (i.χ p.ρ e) Λ α) (hM : HarmonicDist M (points B)) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hG : ∀ ψ : Test U, ∫ k, cis (k ψ) ∂κ = charGaussian (M ψ) (greenCov (points B) ψ ψ))
    (hown : ∀ᵐ k ∂κ, fldIn p i.wide.N₀ (i.χ p.ρ e) Λ α k ∈ Vn p.q i.wide.N₀.middle.inside) :
    κ.map (fun k => fldIn p i.N₀ (i.χ p.ρ e) Λ α k) ≪ (coupled p.q Word.bare).map fun w => restrictField i.N₀.middle.inside w.2 := by
  have hK := N24_3Fin.hull_trace hg hs
  obtain ⟨hw, hw4⟩ := hi.wide
  have hd := hf.χ_diff hi hK
  have hj := hf.χ_inj hi hK
  have hc : ContinuousOn (i.χ p.ρ e) Hi := chi_cont hi hg hs hf.pole
  have h4 : 0 < (i.a₄ : ℝ) := ((hi.h₁.trans hi.h₂).trans hi.h₃).trans hi.h₄
  set r : ℝ := (i.wide.a₃ : ℝ) with hr
  have hr0 : 0 < r := h4.trans hw4
  have hr1 : r < 1 := hw.h₄.trans hw.h₅
  obtain ⟨hv, hvW⟩ := chv_valid (r := r) hd hj hoff hr0 hr1 hc hwall
  have hmU : MapsTo (i.χ p.ρ e) H (points U) := fun z hz => hBU (hoff hz)
  have hL : (chv (i.χ p.ρ e) r).lifts Λ α := ⟨hb.log, hb.exp, hb.lift⟩
  set A := i.wide.N₀.middle.inside with hAd
  have hA : A ≤ hWin := N4_1.inside_le_hWin hw.valid₀.2.1
  have hN := hi.valid₀
  have hA₀ : i.N₀.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
  have hσ : p.σ ≠ 0 := (N28_4Fin.chi_pos' hq).ne'
  -- one good sample
  have hnice : ∀ᵐ k ∂κ, ∀ x s : ℚ, 0 < s → Ioo ((x : ℝ) - s) (x + s) ⊆ (chv (i.χ p.ρ e) r).I →
      Nice s (pullAdd (hCap s) (fun w => localCoord (chv (i.χ p.ρ e) r).f (w + ((x : ℝ) : ℂ))) (fun _ => 0) (k - M)) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun s => ?_
    by_cases h : 0 < s ∧ Ioo ((x : ℝ) - s) (x + s) ⊆ (chv (i.χ p.ρ e) r).I
    · have h1 := N27_6Fin.char_nice (X := id) hU measurable_id hBU hG (view_bank hv (show (0 : ℝ) < s by exact_mod_cast h.1) h.2)
      filter_upwards [h1] with k hk _ _ using hk
    · exact ae_of_all _ fun k h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨k₀, k1, k2⟩ := (hown.and hnice).exists
  set φ : ℝ := pinc p.q A (pullAdd A (i.χ p.ρ e) (brn p Λ α) k₀) / p.σ with hφ
  have hφσ : φ * p.σ = pinc p.q A (pullAdd A (i.χ p.ρ e) (brn p Λ α) k₀) := div_mul_cancel₀ _ hσ
  have hval : bankHeights (chv (i.χ p.ρ e) r) p φ 0 0 Λ α M := by
    refine valid_of_vn hq hBU hv hL hM hA (fun x hx => ?_) (h := k₀) ?_ k2
    · obtain ⟨ε, hε, h1, -⟩ := N28_2P2b.base_ball hw.valid₀.2.1 (x := x) hx
      refine ⟨ε, hε, fun w hw' => h1 _ ?_ (N43_5Fin.shift_mem hw'.1 x)⟩
      have := hw'.2
      rw [mem_ball_zero_iff] at this
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact this
    · rw [chv_fld hA hd hj hmU hb, hφσ]; exact k1
  have hac := view_ac (κ := κ) hU hBU hB hv hL hM hG hval.2 hN (fun x hx => by
    have h1 : -(i.a₄ : ℝ) ≤ x ∧ x ≤ i.a₄ := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  rw [adj_paired hq] at hac
  -- the constant is the same
  have hr' : Measurable fun w : Curve × HField => restrictField i.N₀.middle.inside w.2 := (N37_3.measurable_restrict_middle hN).comp measurable_snd
  have hvn : ∀ᵐ k ∂κ, restrictField i.N₀.middle.inside ((chv (i.χ p.ρ e) r).field p φ Λ α k) ∈ Vn p.q i.N₀.middle.inside := by
    have h1 : ∀ᵐ x ∂(paired p.q Word.bare).map fun w => restrictField i.N₀.middle.inside w.2, x ∈ Vn p.q i.N₀.middle.inside :=
      (ae_map_iff hr'.aemeasurable (measurableSet_vn _ _)).2 (vn_ae hq.1 hA₀)
    have hm : Measurable fun k : Fld U => restrictField i.N₀.middle.inside ((chv (i.χ p.ρ e) r).field p φ Λ α k) :=
      (N37_3.measurable_restrict_middle hN).comp (by
        have e1 : ((chv (i.χ p.ρ e) r).field p φ Λ α : Fld U → HField) = fun k => viewField (chv (i.χ p.ρ e) r) p φ Λ α (restrictField B k) :=
          funext fun k => viewField_restrict hBU hv hL k
        rw [e1]; exact (measurable_viewField hv hL).comp (N2_3R.measurable_restrictField hBU))
    exact ae_of_ae_map hm.aemeasurable (hac.ae_le h1)
  have heq : (fun k => fldIn p i.N₀ (i.χ p.ρ e) Λ α k) =ᵐ[κ]
      fun k => restrictField i.N₀.middle.inside ((chv (i.χ p.ρ e) r).field p φ Λ α k) := by
    filter_upwards [hvn] with k hk
    rw [chv_fld hA₀ hd hj hmU hb] at hk ⊢
    exact pin_shift (rim_cap hN.2.1) hk
  rw [Measure.map_congr heq]
  have h2 : (coupled p.q Word.bare).map (fun w => restrictField i.N₀.middle.inside w.2) =
      (paired p.q Word.bare).map fun w => restrictField i.N₀.middle.inside w.2 := by
    have h3 : Measurable fun k : HField => restrictField i.N₀.middle.inside k := N37_3.measurable_restrict_middle hN
    have h4 := N4_1.coupled_snd' hq.1 N1_3.ordered_bare
    have h5 := N4_1.paired_snd' hq.1 N1_3.ordered_bare
    show (coupled p.q Word.bare).map ((fun k : HField => restrictField i.N₀.middle.inside k) ∘ Prod.snd) =
      (paired p.q Word.bare).map ((fun k : HField => restrictField i.N₀.middle.inside k) ∘ Prod.snd)
    rw [← Measure.map_map h3 measurable_snd, ← Measure.map_map h3 measurable_snd, h4, h5]
  rw [h2]; exact hac

end IGBlueprint.Lib.N37_4Fin
