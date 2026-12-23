import IGBlueprint.Lib.N43_5FinMovC
import IGBlueprint.Lib.N44_2FinVlr
import IGBlueprint.Lib.N62_2FinChr
import IGBlueprint.Lib.N62_3FinDefs
import InteractingSLE.Spec.Restart.FCKerDReflChart

/-!
# Node 62.3: the slit chart of the mirrored curve

`Hp A`: the curve `A` lies in the closed half-plane and has a hydrodynamic chart. `mir_hp`, `mir_chart`, `mir_arg`: the mirrored curve has the
mirrored chart, and the argument of its derivative is the negative of the mirrored one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (sigma sigma_apply sigma_sigma sigma_H)
open IGBlueprint.Lib.N59_2Fin (HydroAt hf Kf_eq continuous_eta f_pt' conf_at bdd_at mem_closure_uh)
open IGBlueprint.Lib.N29_4Fin (Kf)

/-- A curve with a hydrodynamic chart. -/
structure Hp (A : Curve) : Prop where
  sub : A.trace ⊆ closure half \ {pole}
  hy : HydroAt A.halfCut 1

variable {A : Curve}

theorem mirror2 (x : Sph) : mirror (mirror x) = x := N1_1.mirror_mirror x

theorem trace_mir (A : Curve) : (A.map mirror).trace = mirror '' A.trace := N30_2Trace.trace_map A N3_2.continuous_mirror

theorem finite_mir (A : Curve) : (A.map mirror).finiteTrace = InteractingSLE.LP.reflectC '' A.finiteTrace := by
  ext q
  constructor
  · exact fun h => ⟨-star q, (N44_2Fin.mirror_mem (c' := A) rfl q).1 h, sigma_sigma q⟩
  · rintro ⟨w, hw, rfl⟩
    refine (N44_2Fin.mirror_mem (c' := A) rfl _).2 ?_
    rwa [show -star (InteractingSLE.LP.reflectC w) = w from sigma_sigma w]

theorem sub_mir (h : A.trace ⊆ closure half \ {pole}) : (A.map mirror).trace ⊆ closure half \ {pole} := by
  rw [trace_mir]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨N3_2.mapsTo_mirror (h hx).1, fun h1 => (h hx).2 ?_⟩
  have h2 := congrArg mirror (show mirror x = pole from h1)
  rw [mirror2] at h2
  exact h2

/-- **The mirrored chart is hydrodynamic.** -/
theorem hydro_mir (h : Hp A) : (A.map mirror).halfCut.hydro 1 (A.halfCut.cap 1) (mirror ∘ A.hydroChart ∘ mirror) := by
  have h' := sub_mir h.sub
  have hext : (A.map mirror).halfCut.exterior 1 = (fun z => -star z) '' (QuantumZipper.H \ Kf A.halfCut 1) := by
    have h1 : (A.map mirror).halfCut.exterior 1 = QuantumZipper.H \ Kf (A.map mirror).halfCut 1 := by
      unfold HalfPath.exterior HalfPath.track
      exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (continuous_eta h') 1)
    rw [h1, Kf_eq h', Kf_eq h.sub, finite_mir, InteractingSLE.LP.H_diff_fillH_image_reflectC]
    rfl
  obtain ⟨h1, h2, h3⟩ := h.hy.hydro
  refine ⟨?_, ?_, ?_⟩
  · rw [hext]; exact N43_5Fin.ext_mirror h1
  · show mirror (A.halfCut.f 1 (mirror pole)) = pole
    rw [show mirror pole = pole from rfl, h2]; rfl
  · have hs : Tendsto (fun z : ℂ => -star z) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) := by
      refine tendsto_inf.2 ⟨(sigma.toHomeomorph.isClosedEmbedding.tendsto_cocompact).mono_left inf_le_left, tendsto_principal.2 ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw using sigma_H hw
    have h4 := (Complex.continuous_conj.tendsto _).comp (h3.comp hs)
    have e : (starRingEnd ℂ) (2 * ((A.halfCut.cap 1 : ℝ) : ℂ)) = 2 * ((A.halfCut.cap 1 : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal]; congr 1; exact Complex.conj_ofNat 2
    have h5 := h4
    rw [show ((A.halfCut.cap 1 : ℝ≥0) : ℂ) = ((A.halfCut.cap 1 : ℝ) : ℂ) from rfl, e] at h5
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw
    have h6 : localCoord (mirror ∘ A.hydroChart ∘ mirror) w = _ := N43_5Fin.coord_mirror h1 hw
    rw [h6]
    show (starRingEnd ℂ) (-star w * (-star w - localCoord (A.halfCut.f 1) (-star w))) = w * (w - -star (localCoord (A.halfCut.f 1) (-star w)))
    rw [map_mul, map_sub, map_neg, show (starRingEnd ℂ) (star w) = w from Complex.conj_conj w]
    show -w * (-w - star _) = _
    ring

/-- **The mirrored curve.** -/
theorem mir_hp (h : Hp A) : Hp (A.map mirror) := by
  have h' := sub_mir h.sub
  have hext : (A.map mirror).halfCut.exterior 1 = QuantumZipper.H \ Kf (A.map mirror).halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (continuous_eta h') 1)
  have h1 : (A.map mirror).halfCut.hydro 1 ((A.map mirror).halfCut.cap 1) ((A.map mirror).halfCut.f 1) :=
    Classical.epsilon_spec (p := fun p : ℝ≥0 × SphereMap => (A.map mirror).halfCut.hydro 1 p.1 p.2) ⟨(_, _), hydro_mir h⟩
  have h2 : Hydro.IsHydro ((A.map mirror).halfCut.exterior 1) ((A.map mirror).halfCut.cap 1) ((A.map mirror).halfCut.f 1) := h1
  refine ⟨h', ?_, hext, by rwa [hext] at h2⟩
  have h3 := (InteractingSLE.Restart.FCPlumb.FCKerD.isHPHull_image_reflectC h.hy.hull)
  rw [Kf_eq h', finite_mir, InteractingSLE.LP.fillH_image_reflectC, ← Kf_eq h.sub]
  exact h3

theorem mir_coord (h : Hp A) {w : ℂ} (hw : w ∈ H) : hf (A.map mirror) w = -star (hf A (-star w)) := by
  have h' := mir_hp h
  have h2 : Hydro.IsHydro ((A.map mirror).halfCut.exterior 1) (A.halfCut.cap 1) (mirror ∘ A.hydroChart ∘ mirror) := hydro_mir h
  rw [h'.hy.ext] at h2
  exact ((Hydro.isHydro_eq h'.hy.hull rfl h'.hy.hydro h2).2 w hw).trans (N43_5Fin.coord_mirror h.hy.hydro.1 hw)

/-- **The chart on the closed half-plane.** -/
theorem mir_chart (h : Hp A) : EqOn (A.map mirror).hydroChart (mirror ∘ A.hydroChart ∘ mirror) (closure half) := by
  have h' := mir_hp h
  have h1 : EqOn (A.map mirror).hydroChart (mirror ∘ A.hydroChart ∘ mirror) half := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : -star w ∈ H := sigma_H hw
    have e1 : (A.map mirror).hydroChart (pt w) = pt (hf (A.map mirror) w) := f_pt' h'.hy (le_of_lt hw)
    have e2 : A.hydroChart (pt (-star w)) = pt (hf A (-star w)) := f_pt' h.hy (le_of_lt hw')
    rw [e1, mir_coord h hw]
    show _ = mirror (A.hydroChart (mirror (pt w)))
    rw [N1_1.mirror_pt, e2, N1_1.mirror_pt]
  exact h1.of_subset_closure h'.hy.hydro.1.2
    (N3_2.continuous_mirror.comp_continuousOn (h.hy.hydro.1.2.comp N3_2.continuous_mirror.continuousOn fun _ hz => N3_2.mapsTo_mirror hz))
    subset_closure subset_rfl

theorem mir_real (h : Hp A) (v : ℝ) : (A.map mirror).hydroChart (realPt v) = mirror (A.hydroChart (realPt (-v))) := by
  refine (mir_chart h (N59_2Fin.pt_mem_closure (z := (v : ℂ)) (Complex.ofReal_im v).ge)).trans ?_
  show mirror (A.hydroChart (mirror (realPt v))) = _
  rw [N43_3Fin.mirror_realPt]

/-- **The argument of the mirrored chart.** -/
theorem mir_arg (h : Hp A) {w : ℂ} (hw : w ∈ H) : (A.map mirror).hydroArg w = -A.hydroArg (-star w) := by
  have h' := mir_hp h
  have hw' : -star w ∈ H := sigma_H hw
  have e : Kf (A.map mirror).halfCut 1 = InteractingSLE.LP.reflectC '' Kf A.halfCut 1 := by
    rw [Kf_eq h'.sub, finite_mir, InteractingSLE.LP.fillH_image_reflectC, ← Kf_eq h.sub]
  have m1 : hf (A.map mirror) w ∈ QuantumZipper.H \ Kf (A.map mirror).halfCut 1 := (conf_at h'.hy).2.mapsTo hw
  have m2 : hf A (-star w) ∈ QuantumZipper.H \ Kf A.halfCut 1 := (conf_at h.hy).2.mapsTo hw'
  show -(A.map mirror).halfCut.argDeriv 1 (hf (A.map mirror) w) = - -A.halfCut.argDeriv 1 (hf A (-star w))
  rw [N59_2Fin.argDeriv_eq_at h'.hy m1, N59_2Fin.argDeriv_eq_at h.hy m2]
  have h1 : InteractingSLE.Restart.canonDerivLog (InteractingSLE.LP.reflectC '' Kf A.halfCut 1) (hf (A.map mirror) w) = _ :=
    InteractingSLE.Restart.FCPlumb.FCKerD.canonDerivLog_image_reflectC h.hy.hull (z := hf (A.map mirror) w) (by rw [← e]; exact m1)
  show -(InteractingSLE.Restart.canonDerivLog (Kf (A.map mirror).halfCut 1) (hf (A.map mirror) w)).im = _
  rw [e, h1, mir_coord h hw]
  show -((starRingEnd ℂ) (InteractingSLE.Restart.canonDerivLog (Kf A.halfCut 1) (InteractingSLE.LP.reflectC (-star (hf A (-star w)))))).im =
    - -(InteractingSLE.Restart.canonDerivLog (Kf A.halfCut 1) (hf A (-star w))).im
  rw [show InteractingSLE.LP.reflectC (-star (hf A (-star w))) = hf A (-star w) from sigma_sigma _, Complex.conj_im]

end IGBlueprint.Lib.N62_3Fin
