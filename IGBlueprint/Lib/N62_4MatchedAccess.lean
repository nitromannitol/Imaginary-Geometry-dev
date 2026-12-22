import IGBlueprint.Lib.N62_4ForwardAccess
import IGBlueprint.Lib.N62_4StoppedWindowAssembly
import IGBlueprint.Lib.N4_6LiftLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)

/-- The matched forward bank guarantees a live access in every open
window of the first restarted coordinate at the opening. -/
theorem matched_forward_access {a b : Stage}
    (ha : a.generated) (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W)
    {t u : ℝ≥0} (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life)
    {s : Side} (hrec : N2_8.NewRecord a s t)
    {O : Set ℂ} (hO : IsOpen O) {T : ℂ→ℂ}
    (hTd : DifferentiableOn ℂ T O) (hTH : MapsTo T (O∩H) H)
    (hNear : ∀ᶠ y : ℝ in 𝓝[{y | s.sign*(a.η t).re<s.sign*y}] (a.η t).re,
      (y:ℂ)∈O ∧ ∃ v,IsForwardSol b.toDrive.realDriver (T y) u v) :
    ∀ V : Set ℂ,IsOpen V → 0∈V →
      ∃ z∈V∩H,T (zipComplex a t z)∈H \ fwdHull b.toDrive.realDriver u := by
  obtain ⟨p,hplim,hp⟩ := forward_access ha haW ha0 ht0 ht hrec
  let x := (a.η t).re
  let J := {y : ℝ | s.sign*x<s.sign*y}
  have hcl : x∈closure J := by
    cases s
    · change x∈closure {y : ℝ | Side.left.sign*x<Side.left.sign*y}
      rw [show {y : ℝ | Side.left.sign*x<Side.left.sign*y}=Iio x by ext y; simp [Side.sign],closure_Iio]
      exact (show x≤x from le_rfl)
    · change x∈closure {y : ℝ | Side.right.sign*x<Side.right.sign*y}
      rw [show {y : ℝ | Side.right.sign*x<Side.right.sign*y}=Ioi x by ext y; simp [Side.sign],closure_Ioi]
      exact (show x≤x from le_rfl)
  haveI : (𝓝[J] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  intro V hV hV0
  have hpV : ∀ᶠ y in 𝓝[J] x,(p y:ℂ)∈V :=
    (continuous_ofReal.continuousAt.tendsto.comp hplim) (hV.mem_nhds (by simpa using hV0))
  have hJ : ∀ᶠ y in 𝓝[J] x,y∈J := self_mem_nhdsWithin
  obtain ⟨y,hyJ,⟨hyO,hyAlive⟩,hyV⟩ := (show ∀ᶠ y in 𝓝[J] x,
      y∈J ∧ ((y:ℂ)∈O ∧ ∃ v,IsForwardSol b.toDrive.realDriver (T y) u v) ∧ (p y:ℂ)∈V from
      hJ.and (hNear.and hpV)).exists
  obtain ⟨hZc,hZpt,hZe,hZd,hZi,hZm,hZ0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  have hpH : (p y:ℂ)∈Hbar := by simp [Hbar]
  have hZy : zipComplex a t (p y)=(y:ℂ) :=
    OnePoint.coe_injective ((hZpt _ hpH).trans (hp y hyJ).2.1)
  have hpcl : (p y:ℂ)∈closure H := by change _∈closure QuantumZipper.H; rw [InteractingSLE.closure_H]; exact hpH
  haveI : (𝓝[H] (p y:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hZlim : Tendsto (zipComplex a t) (𝓝[H] (p y:ℂ)) (𝓝 (y:ℂ)) := by
    rw [←hZy]
    exact (hZc _ hpH).tendsto.mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
  have hTlim := (hTd.continuousOn.continuousAt (hO.mem_nhds hyO)).tendsto.comp hZlim
  have hLive := RealContact.Term.notMem_closure_fwdHull_of_alive
    (hbW.comp continuous_real_toNNReal) u.coe_nonneg hyAlive
  have hAvoid : ∀ᶠ z in 𝓝[H] (p y:ℂ),
      T (zipComplex a t z)∈(closure (fwdHull b.toDrive.realDriver u))ᶜ :=
    hTlim (isClosed_closure.isOpen_compl.mem_nhds hLive)
  have hZnear : ∀ᶠ z in 𝓝[H] (p y:ℂ),zipComplex a t z∈O :=
    hZlim (hO.mem_nhds hyO)
  have hvnear : ∀ᶠ z in 𝓝[H] (p y:ℂ),z∈V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)
  have hHnear : ∀ᶠ z in 𝓝[H] (p y:ℂ),z∈H := self_mem_nhdsWithin
  obtain ⟨z,hzH,hzV,hzO,hzAvoid⟩ :=
    (hHnear.and (hvnear.and (hZnear.and hAvoid))).exists
  exact ⟨z,⟨hzV,hzH⟩,hTH ⟨hzO,(hZm hzH).1⟩,
    fun he=>hzAvoid (subset_closure he)⟩

end IGBlueprint.Lib.N62_4
