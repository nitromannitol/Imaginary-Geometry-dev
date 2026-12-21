import IGBlueprint.Lib.N27_5ClippedGreen
import IGBlueprint.Lib.N27_5IndividualTransport
import IGBlueprint.Lib.N27_5IndividualSplit
import IGBlueprint.Lib.N27_5IndividualWindow
import IGBlueprint.S22

/-! The actual single-label split mean on the common physical proper
reference field, from the exact compact marginal of its maximal law.
The record is the original clipped marked ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N27_5IndividualMean
open N22_1 N20_0 N21_3 N27_5ClippedGreen N27_5ProperFieldMove
open N27_5IndividualTransport N27_5IndividualSplit

/-- The actual ordinary sample, through one level's clipped cut,
supplies its individual SplitMean and exact grounded centered mean.
The two are related by the inverse of its original seed translation. -/
theorem individual_mean_of_sample {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {p : Seed} (hb : b.U≠⊤) (hAbs : b.gauge=.absolute)
    (hp : p.good) {P : Measure Ω} [IsProbabilityMeasure P]
    {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hh : AEMeasurable h P) (hSample : RaySample b p P z θ h γ)
    (hPD : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ))
    (q : ℝ) (n : ℕ) :
    let V := around b.U z
    let τ (ω : Ω) := min q (Ray.endTime V (γ ω) n)
    let R (ω : Ω) := (τ ω,(γ ω n).absolute (τ ω))
    let A := N27_5IndividualWindow.read b.U z∘R
    ∃ M₀ : Ω→Fld V,
      let back := pullAdd b.U (invFunOn (fun w=>w+z) (points V)) (fun _=>-(θ*p.σ))
      AEMeasurable R P ∧ SplitMean b P (readSigma P R) h A (back∘M₀) ∧
      ∀ᵐ ω∂P,(γ ω n).grounded p (fun w=>b.m (w+z)+θ*p.σ) (τ ω) (M₀ ω) ∧
        points (A ω)=points b.U\(fun w=>w+z) '' (γ ω n).trace (τ ω) := by
  intro V τ R A
  let c := θ*p.σ
  let m (w : ℂ) := b.m (w+z)+c
  let E := exhauster V n
  let J := exitJoint p m E V
  let Φ (ω : Ω) : MaxPair V := (γ ω,moveField V z c (h ω))
  let F (x : MaxPair V) : ExitPair V := (x.1 n,x.2)
  let I := F∘Φ
  have hΦ : HasLawOn P Φ (maximal p V m) := by
    simpa [RaySample,hb,Φ,V,m,c] using hSample.2.2
  have h22 := n22_1 p V m hp hPD
  have hEx : Exhausts V (exhauster V) := Classical.epsilon_spec h22.2.1
  have hMax : Maximal p V m (exhauster V) (maximal p V m) :=
    Classical.epsilon_spec (h22.2.2.1 _ hEx).exists
  have hJ : ExitPrescription p m E J := Classical.epsilon_spec (h22.1 _ (hEx.1 n).1).1.exists
  have hF : Measurable F := ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hI : AEMeasurable I P := hF.comp_aemeasurable hΦ.1
  have hIeq : P.map I=J := by
    rw [←AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hΦ.1,hΦ.2]
    exact (hMax.2.2 n).2
  let τ₀ (e : PlaneRay) := min q (e.exitTime E)
  let R₀ (x : ExitPair V) := (τ₀ x.1,x.1.absolute (τ₀ x.1))
  obtain ⟨M,hR₀,hLaw,hGround⟩ := clipped_green hJ hPD (hEx.1 n).1 q
  have hR₀' : AEMeasurable R₀ (P.map I) := hIeq.symm ▸ hR₀
  have hLaw' : GreenGiven (P.map I) (readSigma (P.map I) R₀) Prod.snd M
      (fun x=>points V\x.1.trace (τ₀ x.1)) := hIeq.symm ▸ hLaw
  have hRP : AEMeasurable R P := hR₀'.comp_aemeasurable hI
  let M₀ := M∘I
  let A₀ (ω : Ω) := points V\(γ ω n).trace (τ ω)
  have hPull : GreenGiven P (readSigma P R) (fun ω=>moveField V z c (h ω)) M₀ A₀ :=
    greenGiven_pullback hI hR₀' measurable_snd.aemeasurable hLaw'
  have hGr := ae_of_ae_map hI (hIeq.symm ▸ hGround)
  have hc := ae_of_ae_map hI (hIeq.symm ▸ exit_continuous hJ)
  have hGeom := ae_of_ae_map hI (hIeq.symm ▸ hJ.2.1)
  let f (w : ℂ) := w+z
  have hf := around_translate_bij hb z
  let g := invFunOn f (points V)
  have hg := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  have hd₀ : ∀ w∈points V,deriv f w≠0 := by
    intro w hw
    simp [f,deriv_add_const,deriv_id'']
  have hd : ∀ w∈points b.U,deriv g w≠0 :=
    fun w hw=>QuantumZipper.CA.deriv_ne_zero_of_injOn b.U.isOpen hg.1 hg.2.injOn hw
  have hData : ∀ᵐ ω∂P,IsOpen (A₀ ω) ∧
      points (A ω)=points b.U\f '' (γ ω n).trace (τ ω) ∧
      g '' points (A ω)=A₀ ω := by
    filter_upwards [hc,hGeom] with ω hC hG
    have hτ : τ ω≤(γ ω n).exitTime E := min_le_right _ _
    have hgeo := N30_1PastGeometry.geometricTo_mono hG.2.1.1 hτ
    have hClosed := isClosed_trace _ _ hgeo.1 hgeo.2.2.1
    have hread : points (A ω)=points b.U\f '' (γ ω n).trace (τ ω) :=
      N27_5IndividualWindow.points_read_absolute b.U z (τ ω) hC.1.2 hClosed
    have hTrace : (γ ω n).trace (τ ω)⊆points V :=
      (stopped_trace_subset_closure (hEx.1 n).1.1 hG.1 hG.2.1 hτ).trans (hEx.1 n).1.2.2.2
    refine ⟨V.isOpen.sdiff hClosed,hread,?_⟩
    rw [hread]
    ext y
    constructor
    · rintro ⟨x,⟨hx,hxK⟩,rfl⟩
      refine ⟨hg.2.mapsTo hx,?_⟩
      intro hK
      exact hxK ⟨g x,hK,Function.invFunOn_eq (hf.2.image_eq.symm ▸ hx)⟩
    · intro hy
      refine ⟨f y,⟨hf.2.mapsTo hy.1,?_⟩,hf.2.injOn.leftInvOn_invFunOn hy.1⟩
      rintro ⟨w,hw,he⟩
      exact hy.2 (hf.2.injOn (hTrace hw) hy.1 he ▸ hw)
  have hAB : ∀ᵐ ω∂P,IsOpen (points (A ω)) ∧ points (A ω)⊆points b.U ∧ IsOpen (A₀ ω) ∧
      g '' points (A ω)=A₀ ω := hData.mono fun ω hw=>⟨(A ω).isOpen,by rw [hw.2.1];exact sdiff_subset,hw.1,hw.2.2⟩
  let back := pullAdd b.U g (fun _=>-c) : Fld V→Fld b.U
  have hBack : back∘(fun ω=>moveField V z c (h ω))=h := by
    funext ω
    exact pullAdd_constant_inverse hf hd₀ hd c (h ω)
  have hPhysical := greenGiven_pullAdd_const hg hd (-c) hAB hPull
  rw [hBack] at hPhysical
  have hHarm : ∀ᵐ ω∂P,HarmonicDist (back (M₀ ω)) (points (A ω)) := by
    filter_upwards [hAB,hGr] with ω hA hG
    exact harmonicDist_pullAdd_const hg hd (-c) hA.2.2.1 hA.1 hA.2.1 hA.2.2.2 hG.2
  refine ⟨M₀,hRP,splitMean_of_marked_greenGiven (N21_3.readSigma_le P R) hAbs
    (N27_5IndividualWindow.recorded_read hRP) hh hHarm hPhysical,?_⟩
  exact hGr.and hData |>.mono fun _ hw=>⟨hw.1.1,hw.2.2.1⟩

end IGBlueprint.Lib.N27_5IndividualMean

#print axioms IGBlueprint.Lib.N27_5IndividualMean.individual_mean_of_sample
