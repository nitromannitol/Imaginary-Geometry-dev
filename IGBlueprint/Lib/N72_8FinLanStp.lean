import IGBlueprint.Lib.N62_8FinInc
import IGBlueprint.Lib.N65_4FinGo
import IGBlueprint.Lib.N29_11FinRule
import IGBlueprint.Lib.N43_1FinRay

/-!
# Node 72.8: on along a ray at a visit of the base

`co_hold`: a path is seen from a held stage which is on the base at the time `T`, and it comes to its point at the time `T` along the ray `y`: then it goes on along `y`, by the
conclusion `continues` of 62.8. This is the clause which `N65_4Fin.ride_on` asks at a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lan

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc neg arc_of_fol)
open IGBlueprint.Lib.N28_4Fin (Germ germ_of_fol)
open IGBlueprint.Lib.N62_8Fin (seen map_part)

/-- On along the ray at a visit of the base, with a followed stretch before it. -/
theorem co_hold_fol {R' : Receiver} {U : Window} {P : Curve} {b : Passage} {y : ℝ → ℂ} {g : ℝ → ℂ} {p T R : ℝ} {ς σ : ℝ → ℝ} (hF : ContinuousOn R'.F R'.rim)
    (hm : MapsTo R'.F R'.rim (onSphere U)) (hpT : p < T) (hTR : T < R) (c1 : ContinuousOn ς (Icc p R)) (c2 : StrictMonoOn ς (Icc p R)) (c3 : MapsTo ς (Icc p R) (Ioo 0 1))
    (hr : ∀ v ∈ Icc p R, P.run (ς v) ∈ R'.rim) (hg : ∀ v ∈ Icc p R, g v = seen R' P (ς v)) (gc : ContinuousOn g (Icc p R)) (gi : InjOn g (Icc p R))
    (hbI : b.I.OrdConnected) (hby : EqOn b.pos y b.I) (hyc : ∀ t ∈ b.I, LocArc y t) (hσ : Fol g y p T σ) (hI : MapsTo σ (Icc p T) b.I)
    (h : R'.continues P b (ς T) (σ T)) : Co g y T (σ T) := by
  have mp : p ∈ Icc p R := ⟨le_rfl, (hpT.trans hTR).le⟩
  have mT : T ∈ Icc p R := ⟨hpT.le, hTR.le⟩
  have hς : ς p < ς T := c2 mp mT hpT
  have hσlt : σ p < σ T := hσ.mono ⟨le_rfl, hpT.le⟩ ⟨hpT.le, le_rfl⟩ hpT
  have FT : Fol g (seen R' P) p T ς := ⟨c1.mono (Icc_subset_Icc_right hTR.le), c2.mono (Icc_subset_Icc_right hTR.le), fun v hv => (hg v ⟨hv.1, hv.2.trans hTR.le⟩).symm⟩
  have im : ∀ s ∈ Icc (ς p) (ς T), P.run s ∈ R'.rim := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hpT.le FT.cont hs
    exact hr u ⟨hu.1, hu.2.trans hTR.le⟩
  have sc : ∀ {a c : ℝ}, (∀ s ∈ Icc a c, P.run s ∈ R'.rim) → ContinuousOn (seen R' P) (Icc a c) := fun h =>
    N62_8Fin.value_cont hm hF (N17_2Window.continuous_run P).continuousOn h
  have hsub : Icc (σ p) (σ T) ⊆ b.I := hbI.out (hI ⟨le_rfl, hpT.le⟩) (hI ⟨hpT.le, le_rfl⟩)
  have yc : ∀ {a c : ℝ}, Icc a c ⊆ b.I → ContinuousOn y (Icc a c) := fun h r hr => (hyc r (h hr)).contAt.continuousWithinAt
  have e1 : (P.part (ς p) (ς T)).map R'.F = b.piece (σ p) (σ T) := by
    rw [map_part hF hm hς.le im, ← arc_of_fol hpT (gc.mono (Icc_subset_Icc_right hTR.le)) (sc im) FT, N28_2Fin.piece_arc, N43_1Fin.arc_congr hσlt.le (hby.mono hsub)]
    exact arc_of_fol hpT (gc.mono (Icc_subset_Icc_right hTR.le)) (yc hsub) hσ
  obtain ⟨r, hr1, w, hw, hTw, htr, e2⟩ := h (ς p) ⟨(c3 mp).1.le, hς⟩ (σ p) (hI ⟨le_rfl, hpT.le⟩) hσlt
    (by rw [N15_1.trace_part P (c3 mp).1.le hς.le (c3 mT).2.le]; rintro _ ⟨s, hs, rfl⟩; exact im s hs) e1
  have im2 : ∀ s ∈ Icc (ς T) r, P.run s ∈ R'.rim := fun s hs => htr (by
    rw [N15_1.trace_part P (c3 mT).1.le hr1.1.le hr1.2.le]; exact ⟨s, hs, rfl⟩)
  have hT' := hI ⟨hpT.le, le_rfl⟩
  have hsub2 : Icc (σ T) w ⊆ b.I := hbI.out hT' hw
  rw [map_part hF hm hr1.1.le im2, N28_2Fin.piece_arc, N43_1Fin.arc_congr hTw.le (hby.mono hsub2)] at e2
  have G : Germ g (seen R' P) T (ς T) := germ_of_fol ⟨c1, c2, fun v hv => (hg v hv).symm⟩ ⟨hpT, hTR⟩
  have lg : LocArc g T := by
    have h3 : 0 < min (T - p) (R - T) := lt_min (by linarith) (by linarith)
    have h4 : Icc (T - min (T - p) (R - T)) (T + min (T - p) (R - T)) ⊆ Icc p R :=
      Icc_subset_Icc (by linarith [min_le_left (T - p) (R - T)]) (by linarith [min_le_right (T - p) (R - T)])
    exact ⟨_, h3, gc.mono h4, gi.mono h4⟩
  exact G.co.trans (Co.of_arc (N65_4Fin.LocArc.of_germ (N29_11Fin.Germ.symm G) lg) (hyc _ hT') hr1.1 hTw (sc im2) (yc hsub2) e2)

/-- **On along the ray at a visit of the base.** -/
theorem co_hold {R' : Receiver} {U : Window} {P : Curve} {b : Passage} {y : ℝ → ℂ} {g : ℝ → ℂ} {p T R τ : ℝ} {ς : ℝ → ℝ} (hF : ContinuousOn R'.F R'.rim)
    (hm : MapsTo R'.F R'.rim (onSphere U)) (hpT : p < T) (hTR : T < R) (c1 : ContinuousOn ς (Icc p R)) (c2 : StrictMonoOn ς (Icc p R)) (c3 : MapsTo ς (Icc p R) (Ioo 0 1))
    (hr : ∀ v ∈ Icc p R, P.run (ς v) ∈ R'.rim) (hg : ∀ v ∈ Icc p R, g v = seen R' P (ς v)) (gc : ContinuousOn g (Icc p R)) (gi : InjOn g (Icc p R))
    (hbI : b.I.OrdConnected) (hlow : ∀ t ∈ b.I, ∀ a ≤ t, a ∈ b.I) (hby : EqOn b.pos y b.I) (hyc : ∀ t ∈ b.I, LocArc y t) (hτ : τ ∈ b.I)
    (hco : Co (neg g) (neg y) (-T) (-τ)) (h : R'.continues P b (ς T) τ) : Co g y T τ := by
  obtain ⟨u, hu, σ, h1, h2⟩ := hco
  have h3 := N28_4Fin.fol_neg h2
  have e : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
  rw [e, e, neg_neg] at h3
  set p' := max p (-u) with hp'
  have hlt : p' < T := max_lt hpT (by linarith)
  have hs : Icc p' R ⊆ Icc p R := Icc_subset_Icc_left (le_max_left _ _)
  have h4 := h3.mono' (s' := p') (u' := T) (le_max_right _ _) le_rfl
  have e2 : -σ (-T) = τ := by rw [h1, neg_neg]
  have h5 := co_hold_fol hF hm hlt hTR (c1.mono hs) (c2.mono hs) (c3.mono_left hs) (fun v hv => hr v (hs hv)) (fun v hv => hg v (hs hv)) (gc.mono hs) (gi.mono hs) hbI hby hyc h4
    (fun v hv => hlow τ hτ _ (e2 ▸ (h4.maps hv).2)) (by show R'.continues P b (ς T) (-σ (-T)); rw [e2]; exact h)
  exact e2 ▸ h5

end IGBlueprint.Lib.N72_8Fin.Lan
