import IGBlueprint.Lib.N27_4_HullDense
import IGBlueprint.Lib.N27_4_ShoreTip
import IGBlueprint.Lib.N27_4_DiskReading

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem disk_origin {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    {h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε)
    (hd : DifferentiableOn ℂ P H) {J : ℂ → ℂ} (hc : ContinuousAt J 0)
    (he : EqOn J (fun z => ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)) (diskCode j (U z)))
      (halfDisk (2*ε))) (hr : (J 0).im = 0) : J 0 = (localRec_xTip Ψ j w : ℂ) := by
  have hcode := disk_code j
  have hA : IsHPHull (fillH (localRec_Kpre Ψ j w)) :=
    (localRec_F_conformal_of_preconnected Ψ j d.pre).1
  set K := localRec_Kpre Ψ j w with hKdef
  set A := fillH K with hAdef
  set E : Set ℂ := H \ A with hEdef
  set g0 : ℂ → ℂ := ConformalImage.mapOut A with hg0
  have hg : DifferentiableOn ℂ g0 E ∧ BijOn g0 E H := (ConformalImage.isMapOut_mapOut hA).1
  have hHo : IsOpen (H : Set ℂ) := isOpen_lt continuous_const Complex.continuous_im
  have hEsub : E ⊆ H := fun z hz => hz.1
  have hEpre : IsPreconnected E := by
    have hbij : BijOn (Function.invFunOn g0 E) H E := by
      have himg : BijOn g0 E H := hg.2
      refine ⟨fun y hy => Function.invFunOn_mem (himg.surjOn hy), ?_, ?_⟩
      · intro y hy y' hy' e
        have h1 := Function.invFunOn_eq (himg.surjOn hy)
        have h2 := Function.invFunOn_eq (himg.surjOn hy')
        rw [← h1, ← h2, e]
      · intro z hz
        refine ⟨g0 z, himg.mapsTo hz, himg.injOn.leftInvOn_invFunOn hz⟩
    have hdiff : DifferentiableOn ℂ (Function.invFunOn g0 E) H := by
      have hL : ∀ z ∈ E, Function.invFunOn g0 E (g0 z) = z := fun z hz =>
        hg.2.injOn.leftInvOn_invFunOn hz
      have hEo : IsOpen E := hA.isOpen
      have := SmallGammaGeodesics.CC.differentiableOn_leftInv hEo hg.1 hg.2.injOn hL
      rwa [hg.2.image_eq] at this
    have hHc : IsPreconnected (H : Set ℂ) := (convex_halfSpace_im_gt 0).isPreconnected
    rw [← hbij.image_eq]
    exact hHc.image _ hdiff.continuousOn
  have hback : MapsTo (diskBack j) H j.D.ball := hcode.2.2.2.1.mapsTo
  set B : ℂ → ℂ := f ∘ diskBack j with hBdef
  have hball : j.D.ball ⊆ j.D.cball := Metric.ball_subset_closedBall
  have hcH : j.D.cball ⊆ H := SepDisk.cball_subset_H j.hDv
  have hBc : ContinuousOn B H :=
    (h.f_cont.mono hcH).comp hcode.2.2.1.continuousOn (hback.mono_right hball)
  have hBi : InjOn B H := by
    intro z hz z' hz' e
    have h1 := h.f_inj (hcH (hball (hback hz))) (hcH (hball (hback hz'))) e
    exact hcode.2.2.2.1.injOn hz hz' h1
  have hBK : MapsTo B E (f '' j.D.cball) := fun z hz =>
    ⟨diskBack j z, hball (hback hz.1), rfl⟩
  set M : ℂ → ℂ := diskCode j ∘ U with hMdef
  have hUm : MapsTo U (shoreDisk (2*ε)) j.D.ball := fun z hz => d.small (d.maps hz)
  have hMc : ContinuousOn M (shoreDisk (2*ε)) := hcode.1.continuousOn.comp d.cont hUm
  have hBM : ∀ z ∈ shoreDisk (2*ε), B (M z) = h.shore z := by
    intro z hz
    change f (diskBack j (diskCode j (U z))) = h.shore z
    rw [hcode.2.2.2.2.1 (hUm hz)]
    exact d.eq z hz
  have h0s : (0:ℂ) ∈ shoreDisk (2*ε) := ⟨by simp, by simpa using by linarith [d.pos]⟩
  have hM0 : M 0 ∈ H := hcode.2.1.mapsTo (hUm h0s)
  have ht : Tendsto B (𝓝[E] (M 0)) (𝓝 (h.shore 0)) := by
    rw [← hBM 0 h0s]
    exact ((hBc.continuousAt (hHo.mem_nhds hM0)).tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨hcl, hlim⟩ := shore_tip h hd (r := 2*ε) (by linarith [d.pos]) hEpre
    (hBc.mono hEsub) hBK (hBi.mono hEsub) d.bank hMc d.live hBM ht hc he
  have hJ : J 0 = (((J 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hr)
  rw [hJ] at hlim
  have htip := hull_tip_limit hA hcl hlim
  have hmapK : localRec_mapK Ψ j w = hullMap K := by
    funext ζ
    have hsafe : localRec_Ksafe Ψ j w = K := if_pos d.pre
    unfold localRec_mapK hullMap
    rw [Set.indicator_apply]
    simp only [Set.mem_setOf_eq, hsafe]
  have hx : localRec_xTip Ψ j w = hullTip K (M 0) := by
    unfold localRec_xTip hullTip
    rw [hmapK]
    have : M 0 = rotMobiusDiskToH j.D (pythUnit j.u)
        (value ((Ψ w).2.run (localRec_tRec Ψ j w))) := by
      change diskCode j (U 0) = _
      rw [d.tip]; rfl
    rw [this]
  rw [hx, htip]; exact hJ

end IGBlueprint.Lib.N27_4
