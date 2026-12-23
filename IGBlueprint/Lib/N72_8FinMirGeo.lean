import IGBlueprint.Lib.N72_8FinMirPas
import IGBlueprint.Lib.N72_6FinCelMir
import IGBlueprint.Lib.N72_6FinJoi

/-!
# Node 72.8, `MirStep`: charts, secants, heights and windows under the mirror

`chord_mir`, `wk_of`: the mirrored chart. `sec_mir`, `cal_mir`: the secants and the calibration. `mark_mir'`: the marks of the reflected profile.
`rd`, `restr_flip`: the mirrored window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (mirror_mirror)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N72_5Fin (reflected SecantLift Calibrated)
open IGBlueprint.Lib.N72_6Fin (ne0)
open IGBlueprint.Lib.N72_6Fin.Mir (star2)
open IGBlueprint.Lib.N43_3Fin (flip flip_apply sigma_H)

variable {p : ConeProfile} {f : SphereMap} {a : ℂ → ℝ} {U : Region} {B R : Curve}

theorem mirror_inj : Function.Injective mirror := Function.LeftInverse.injective mirror_mirror

theorem img_pre (S : Region) : mirror '' S = mirror ⁻¹' S := by
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; show mirror (mirror w) ∈ S; rwa [mirror_mirror], fun h => ⟨mirror z, h, mirror_mirror z⟩⟩

theorem pole_half : pole ∉ half := fun ⟨_, _, hz⟩ => OnePoint.coe_ne_infty _ hz

/-! ### Charts -/

theorem chord_mir (h : ChordChart f U (f (pt 0)) (f pole)) (hU : pole ∉ U) : ChordChart (fM f) (mirror '' U) (fM f (pt 0)) (fM f pole) := by
  obtain ⟨⟨⟨hH, hR, hb, -, hd⟩, hc⟩, -, -⟩ := h
  have hmh : BijOn mirror half half := ⟨fun z hz => (N5_4.mirror_mem_half_iff z).2 hz, mirror_inj.injOn, fun z hz =>
    ⟨mirror z, (N5_4.mirror_mem_half_iff z).2 hz, mirror_mirror z⟩⟩
  have hc' : ContinuousOn (fM f) (closure half) :=
    N3_2.continuous_mirror.comp_continuousOn (hc.comp N3_2.continuous_mirror.continuousOn fun _ hz => N3_2.mapsTo_mirror hz)
  have ho : IsOpen (mirror '' U) := by rw [img_pre]; exact hR.1.preimage N3_2.continuous_mirror
  refine ⟨⟨⟨hH, ⟨ho, hR.2.image _ N3_2.continuous_mirror.continuousOn⟩, (mirror_inj.injOn.bijOn_image).comp (hb.comp hmh), hc'.mono subset_closure, fun z hz _ => ?_⟩, hc'⟩, rfl, rfl⟩
  have h2 : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := fun w hw =>
    (hd w (N17_2Chart.mem_half.2 hw) fun h => hU (h ▸ hb.mapsTo (N17_2Chart.mem_half.2 hw))).differentiableWithinAt
  exact (N6_4Fin.fl_diff .right h2).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))

theorem wk_of (h : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) (hi : InjOn coneProjection U) : Wk f := by
  obtain ⟨⟨⟨-, -, hb, -, hd⟩, -⟩, -, -⟩ := h
  have h1 : ∀ z ∈ H, ∃ w ∈ H, f (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, e⟩ := hU (hb.mapsTo ⟨z, hz, rfl⟩)
    exact ⟨w, hw, e.symm⟩
  have h2 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, -, e⟩ := h1 z hz
    show _ = pt (value (f (pt z)))
    rw [e]; rfl
  have h3 : MapsTo (localCoord f) H H := fun z hz => by
    obtain ⟨w, hw, e⟩ := h1 z hz
    show value (f (pt z)) ∈ H
    rw [e]; exact hw
  refine ⟨h2, fun z hz => (hd z ⟨z, hz, rfl⟩ fun e => pole_half (e ▸ hU (hb.mapsTo ⟨z, hz, rfl⟩))).differentiableWithinAt, h3, fun z hz w hw e => ?_⟩
  have h4 : ∀ y ∈ H, coneProjection (f (pt y)) = pt (eC f y) := fun y hy => by rw [h2 y hy, N72_6Fin.cone_pt (ne0 (h3 hy))]; rfl
  have h5 := hi (hb.mapsTo ⟨z, hz, rfl⟩) (hb.mapsTo ⟨w, hw, rfl⟩) (by rw [h4 z hz, h4 w hw, e])
  exact OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h5)

theorem inj_mir (hi : InjOn coneProjection U) : InjOn coneProjection (mirror '' U) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  rw [N72_6Fin.cone_mir, N72_6Fin.cone_mir] at e
  rw [hi hz hw (N72_3Fin.cj.injective e)]

theorem fM_real (y : ℝ) : fM f (realPt y) = mirror (f (realPt (-y))) := by
  show mirror (f (mirror (realPt y))) = _
  rw [N8_4Fin.mirror_real]

theorem fM_eq {y t : ℝ} (h : fM f (realPt y) = realPt t) : f (realPt (-y)) = realPt (-t) := by
  rw [fM_real] at h
  have h1 := congrArg mirror h
  rwa [mirror_mirror, N8_4Fin.mirror_real t] at h1

theorem front_mir {z : Sph} (h : z ∈ frontier half) : mirror z ∈ frontier half := by
  have h1 : (N5_4.mirrorHomeo : Sph → Sph) '' half = half := by
    show mirror '' half = half
    rw [img_pre]; ext z; exact N5_4.mirror_mem_half_iff z
  have h2 := N5_4.mirrorHomeo.image_frontier half
  rw [h1] at h2
  rw [← h2]; exact ⟨z, h, rfl⟩

/-! ### Marks -/

theorem refl_refl (p : ConeProfile) : reflected (reflected p) = p := by
  rcases p with ⟨K, r, b, w, c⟩
  show (⟨K, r, - -b, w.swap.swap, fullTurn - (fullTurn - c)⟩ : ConeProfile) = _
  rw [neg_neg, N8_4Fin.swap_twice, sub_sub_cancel]

theorem mark_mir' {t : ℝ} (h : p.realMark t) : (reflected p).realMark (-t) :=
  N72_6Fin.Cel.mark_mir (p := reflected p) (t := -t) (by rw [refl_refl, neg_neg]; exact h)

/-! ### Secants -/

theorem mir_eq (c : Curve) : c.map mirror = mir c := N1_1.map_eq_cmap N1_1.iso_mirror c

theorem val_mir (c : Curve) (t : ℝ) : value ((mir c).run t) = -star (value (c.run t)) := by
  rw [N9_4Fin.mir_run]; exact N43_3Fin.Mir.value_mirror _

theorem sec_mir {α : ℝ → ℝ → ℝ} (h : SecantLift B α) : SecantLift (mir B) fun s t => π - α s t := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨continuousOn_const.sub h1, fun q hq => ?_⟩, fun e t ht => ?_, fun e s hs => ?_⟩
  · have h5 := N27_3Fin.argOf_neg (N27_3Fin.argOf_star (h2 q hq))
    show ArgOf (π - α q.1 q.2) (value ((mir B).run q.2) - value ((mir B).run q.1))
    rw [val_mir, val_mir]
    convert h5 using 1
    · ring
    · simp only [star_sub]; ring
  · have h5 : B.start = pt 0 := by
      have h6 := congrArg mirror ((N9_4Fin.mir_start B).symm.trans e)
      rwa [mirror_mirror, N5_4.mirror_pt_zero] at h6
    obtain ⟨h7, h8⟩ := h3 h5 t ht
    exact ⟨by linarith, by linarith⟩
  · have h5 : B.finish = pole := by
      have h6 : mirror B.finish = pole := (N9_4Fin.mir_run B 1).symm.trans e
      have h7 := congrArg mirror h6
      rwa [mirror_mirror, N1_1.mirror_pole] at h7
    filter_upwards [h4 h5 s hs] with t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem cal_mir {I J : Set ℝ} (h : Calibrated f a (mir B) R I J) : Calibrated (fM f) (aM a) B (mir R) I J := by
  obtain ⟨α, β, hα, hβ, t, ht, v, hv, e, hc⟩ := h
  have h1 := sec_mir hα
  rw [N8_4Fin.mir_mir] at h1
  have key : ∀ o s, fM f ((mir R).run o) = B.run s → f (R.run o) = (mir B).run s := fun o s h => by
    have h2 : mirror (f (mirror ((mir R).run o))) = B.run s := h
    rw [N9_4Fin.mir_run, mirror_mirror] at h2
    rw [N9_4Fin.mir_run, ← h2, mirror_mirror]
  refine ⟨_, _, h1, sec_mir hβ, t, ht, v, hv, ?_, fun ε hε => ?_⟩
  · show mirror (f (mirror ((mir R).run v))) = _
    rw [N9_4Fin.mir_run, mirror_mirror, e, N9_4Fin.mir_run, mirror_mirror]
  · obtain ⟨δ, hδ, h3⟩ := hc ε hε
    refine ⟨δ, hδ, fun s hs s' hs' o ho o' ho' e1 e2 z hz hn => ?_⟩
    have h4 : ‖-star z - value (R.run v)‖ < δ := by
      rw [val_mir] at hn
      rwa [show -star z - value (R.run v) = -star (z - -star (value (R.run v))) by simp; ring, norm_neg, norm_star]
    have h5 := h3 s hs s' hs' o ho o' ho' (key _ _ e1) (key _ _ e2) (-star z) (sigma_H hz) h4
    rw [← abs_neg] at h5
    refine lt_of_eq_of_lt (congrArg abs ?_) h5
    unfold aM
    ring

/-! ### Windows -/

/-- The mirrored window. -/
def rd (V : Window) : Window := ⟨N43_3Fin.sigma ⁻¹' V, V.isOpen.preimage N43_3Fin.sigma.continuous⟩

theorem rd_sphere (V : Window) : onSphere (rd V) = mirror ⁻¹' onSphere V := by
  rw [← img_pre]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt (-star w), ⟨_, hw, rfl⟩, by rw [N1_1.mirror_pt, star2]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨-star w, ?_, (N1_1.mirror_pt w).symm⟩
    show -star (-star w) ∈ V
    rwa [star2]

theorem restr_flip {V : Window} (hV : V ≤ hWin) {G F : HField} (h : restrictField V G = restrictField V F) : restrictField (rd V) (flip G) = restrictField (rd V) (flip F) := by
  have hr : rd V ≤ hWin := fun z hz => by
    have h1 := sigma_H (hV (show -star z ∈ V from hz))
    rwa [star2] at h1
  have key : ∀ φ : Test (rd V), ∃ ψ : Test V, ∀ z, N43_3Fin.mir (asTest hWin φ) z = ψ z := fun φ => by
    refine ⟨⟨fun z => φ (-star z), ?_, ?_, ?_⟩, fun z => ?_⟩
    · exact φ.contDiff.comp N43_3Fin.sigma.contDiff
    · exact φ.hasCompactSupport.comp_homeomorph N43_3Fin.sigma.toHomeomorph
    · have e : tsupport (fun z => φ (-star z)) = N43_3Fin.sigma ⁻¹' tsupport (φ : ℂ → ℝ) := tsupport_comp_eq_preimage φ N43_3Fin.sigma.toHomeomorph
      rw [e]
      intro z hz
      have h1 : -star (-star z) ∈ V := φ.tsupport_subset hz
      rwa [star2] at h1
    · rw [N43_3Fin.mir_apply, N4_7.asTest_apply hr]; rfl
  refine ContinuousLinearMap.ext fun φ => ?_
  obtain ⟨ψ, hψ⟩ := key φ
  refine (N2_3R.restrictField_apply hr _ φ).trans (Eq.trans ?_ (N2_3R.restrictField_apply hr _ φ).symm)
  rw [flip_apply, flip_apply, ← N29_8Prop.restrict_apply hV G hψ, ← N29_8Prop.restrict_apply hV F hψ, h]

end IGBlueprint.Lib.N72_8Fin.Mi
