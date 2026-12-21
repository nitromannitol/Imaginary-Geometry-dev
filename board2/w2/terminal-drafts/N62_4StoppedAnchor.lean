import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N62_4ZipComplex
import IGBlueprint.Lib.N62_4StoppedLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)

/-- On a live real bank, both the reflected centered transition and
its continued angle have the actual boundary values. -/
theorem stopped_bank_anchor {a b : Stage}
    (ha : a.generated) (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) {t u : ℝ≥0}
    (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life)
    {U O : Set ℂ} (hU : IsOpen U) (hO : IsOpen O)
    {T G : ℂ→ℂ} {θ : ℂ→ℝ} (hTd : DifferentiableOn ℂ T O)
    (hθ : ContinuousOn θ O) (hGd : DifferentiableOn ℂ G U)
    (hZm : MapsTo (zipComplex a t) (U∩Hbar) O)
    (hGE : EqOn G (fwdMap b.toDrive.realDriver u ∘ T ∘ a.unzip t) (U∩H))
    (hInv : EqOn (b.unzip u ∘ G) (T ∘ a.unzip t) (U∩H))
    (hGm : MapsTo G (U∩H) H) (hTm : MapsTo T (O∩H) H)
    {p y v : ℝ} (hp : (p:ℂ)∈U)
    (hy : a.zipChart t (realPt p)=realPt y)
    (hTy : T y=(v:ℂ)) (hθy : θ y=0)
    {f g : ℝ→ℂ} (haAlive : IsForwardSol a.toDrive.realDriver (y:ℂ) t f)
    (hbAlive : IsForwardSol b.toDrive.realDriver (v:ℂ) u g) :
    G p=fwdMap b.toDrive.realDriver u (v:ℂ) ∧
    Tendsto (fun z=>-N37_3.logTerm a.toDrive.realDriver t z+
      θ (a.unzip t z)+N37_3.logTerm b.toDrive.realDriver u (G z))
      (𝓝[U∩H] (p:ℂ)) (𝓝 0) := by
  obtain ⟨hZc,hZpt,hZe,hZd,hZi,hZlive,hZ0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  have hpH : (p:ℂ)∈Hbar := by simp [Hbar]
  have hZy : zipComplex a t p=(y:ℂ) :=
    OnePoint.coe_injective ((hZpt _ hpH).trans hy)
  have hyO : (y:ℂ)∈O := hZy ▸ hZm ⟨hp,hpH⟩
  let D := U∩H
  have hpcl : (p:ℂ)∈closure D := hU.inter_closure ⟨hp,by change _∈closure QuantumZipper.H; rw [InteractingSLE.closure_H]; exact hpH⟩
  haveI : (𝓝[D] (p:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hZlim : Tendsto (zipComplex a t) (𝓝[D] (p:ℂ)) (𝓝 (y:ℂ)) := by
    rw [←hZy]
    exact (hZc _ hpH).tendsto.mono_left (nhdsWithin_mono _ (fun z hz=>QuantumZipper.H_subset_Hbar hz.2))
  have hAlim : Tendsto (a.unzip t) (𝓝[D] (p:ℂ)) (𝓝[H] (y:ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hZlim.congr' ?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hZe hz.2
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [←hZe hz.2]
      exact (hZlive hz.2).1
  have hTlim : Tendsto (T ∘ a.unzip t) (𝓝[D] (p:ℂ)) (𝓝[H] (v:ℂ)) := by
    have h := (hTd.continuousOn.continuousAt (hO.mem_nhds hyO)).tendsto.comp
      (hAlim.mono_right nhdsWithin_le_nhds)
    rw [hTy] at h
    refine tendsto_nhdsWithin_iff.2 ⟨h,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change T (a.unzip t z)∈H
    rw [←hZe hz.2]
    exact hTm ⟨hZm ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩,(hZlive hz.2).1⟩
  have hBlim : Tendsto (b.unzip u ∘ G) (𝓝[D] (p:ℂ)) (𝓝[H] (v:ℂ)) := by
    apply hTlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hInv hz).symm
  have hGlim : Tendsto G (𝓝[D] (p:ℂ)) (𝓝 (fwdMap b.toDrive.realDriver u (v:ℂ))) := by
    have h := (RealContact.Term.continuousAt_fwdMap_of_alive
      (hbW.comp continuous_real_toNNReal) u.coe_nonneg hbAlive).tendsto.comp
      (hTlim.mono_right nhdsWithin_le_nhds)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hGE hz).symm
  refine ⟨tendsto_nhds_unique ((hGd.continuousOn.continuousAt (hU.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds) hGlim,?_⟩
  have hlog₁ := logTerm_limit_of_alive haW haAlive (f:=id) hAlim
  have hlog₂ := logTerm_limit_of_alive hbW hbAlive hBlim
  have hθlim : Tendsto (θ ∘ a.unzip t) (𝓝[D] (p:ℂ)) (𝓝 0) := by
    rw [←hθy]
    exact (hθ.continuousAt (hO.mem_nhds hyO)).tendsto.comp
      (hAlim.mono_right nhdsWithin_le_nhds)
  simpa [Function.comp_def] using (hlog₁.neg.add hθlim).add hlog₂

end IGBlueprint.Lib.N62_4
