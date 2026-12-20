import IGBlueprint.Lib.N4_6PhysicalConformal

/-! On the live physical receiving component the forward unzipping coordinate
is a conformal embedding, inverse to the actual post-stop physical map. -/

set_option autoImplicit false
noncomputable section

open Set Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PostForward

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostPhys
open SupercriticalConformalCovariance
open QuantumZipper (fwdMap fwdMapInv fwdHull)

/-- The forward post-stop coordinate on the physical domain. -/
def postForward (A : BankView) (a : Stage) (t : ℝ≥0) := fwdMap a.toDrive.realDriver t ∘ localCoord A.f

/-- The forward coordinate is an injective holomorphic map to the half-plane
wherever the physical component is live in the ambient Loewner domain. -/
theorem postForward_conformal {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0} {U : Set ℂ}
    (hUC : U ⊆ points C.inside)
    (hUlive : MapsTo (localCoord A.f) U (H \ fwdHull a.toDrive.realDriver t)) :
    DifferentiableOn ℂ (postForward A a t) U ∧ InjOn (postForward A a t) U ∧ MapsTo (postForward A a t) U H := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hpt (z : ℂ) (hz : z ∈ U) : pt (localCoord A.f z) = A.f (pt z) :=
    N4_5.pt_value' (fun he => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hUC hz,rfl⟩,he⟩)
  have hfi : InjOn (localCoord A.f) U := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.1 (subset_closure ⟨z,hUC hz,rfl⟩) (subset_closure ⟨w,hUC hw,rfl⟩)
    rw [← hpt z hz,← hpt w hw,he]
  refine ⟨(QuantumZipper.FwdHolo.differentiableOn_fwdMap hW' t.coe_nonneg).comp
    (hA.2.2.2.2.2.1.mono hUC) hUlive,?_,?_⟩
  · intro z hz w hw he
    apply hfi hz hw
    have hh := congrArg (fwdMapInv W t) he
    change fwdMapInv W t (fwdMap W t (localCoord A.f z)) = fwdMapInv W t (fwdMap W t (localCoord A.f w)) at hh
    rwa [QuantumZipper.RS.fwdMapInv_fwdMap hW' h0' t.coe_nonneg (hUlive hz),
      QuantumZipper.RS.fwdMapInv_fwdMap hW' h0' t.coe_nonneg (hUlive hw)] at hh
  · exact (QuantumZipper.FwdHolo.mapsTo_fwdMap hW' t.coe_nonneg).comp hUlive

/-- The forward physical chart composed with the actual inverse Loewner
access recovers the original post-stop coordinate. -/
theorem postForward_postPhys {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {z : ℂ} (hz : z ∈ H) (hP : postPhys C A a t z ∈ points C.inside)
    (he : A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) :
    postForward A a t (postPhys C A a t z) = z := by
  have hZ := zipChart_geom hg hW h0 ht0 ht
  have hpt : pt (localCoord A.f (postPhys C A a t z)) = A.f (pt (postPhys C A a t z)) :=
    N4_5.pt_value' (fun he' => hA.2.2.2.2.1 ⟨_,subset_closure ⟨_,hP,rfl⟩,he'⟩)
  have hcomp : localCoord A.f (postPhys C A a t z) = a.unzip t z :=
    OnePoint.coe_injective (hpt.trans (he.trans (hZ.2.2.1 z hz)))
  change fwdMap a.toDrive.realDriver t (localCoord A.f (postPhys C A a t z)) = z
  rw [hcomp]
  exact QuantumZipper.RS.fwdMap_fwdMapInv (hW.comp continuous_real_toNNReal)
    (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg hz

/-- The inverse identity needed for the exact active-field pullback is valid
throughout the common physical component. -/
theorem unzip_postForward {A : BankView} {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} {z : ℂ} (hz : localCoord A.f z ∈ H \ fwdHull a.toDrive.realDriver t) :
    a.unzip t (postForward A a t z) = localCoord A.f z :=
  QuantumZipper.RS.fwdMapInv_fwdMap (hW.comp continuous_real_toNNReal)
    (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg hz

end IGBlueprint.Lib.N4_6PostForward
