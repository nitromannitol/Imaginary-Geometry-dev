import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_6Zip

/-! The post-stop physical coordinate is conformal wherever the inverse
receiving chart reads the actual unzipped interior domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PhysicalConformal

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostPhys
open SupercriticalConformalCovariance
open QuantumZipper (fwdMap fwdMapInv fwdHull)

/-- On any open part of the upper half-plane where the inverse composition is
inside the receiving cap, the physical chart is holomorphic and injective. -/
theorem postPhys_conformal {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {D : Set ℂ} (hDH : D ⊆ H)
    (hP : MapsTo (postPhys C A a t) D (points C.inside))
    (he : ∀ z ∈ D, A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) :
    DifferentiableOn ℂ (postPhys C A a t) D ∧ InjOn (postPhys C A a t) D := by
  let f := localCoord A.f
  have hfpt (z : ℂ) (hz : z ∈ points C.inside) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (fun he' => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hz,rfl⟩,he'⟩)
  have hfi : InjOn f (points C.inside) := by
    intro z hz w hw he'
    apply OnePoint.coe_injective
    apply hA.2.2.1 (subset_closure ⟨z,hz,rfl⟩) (subset_closure ⟨w,hw,rfl⟩)
    rw [← hfpt z hz,← hfpt w hw,he']
  have hfd := hA.2.2.2.2.2.1
  have hbij : IsConformalBijection f (points C.inside) (f '' points C.inside) := ⟨hfd,hfi.bijOn_image⟩
  have hinv := isConformalBijection_invFunOn C.inside.isOpen hbij
  have hZ := zipChart_geom hg hW h0 ht0 ht
  have hcomp (z : ℂ) (hz : z ∈ D) : f (postPhys C A a t z) = a.unzip t z :=
    OnePoint.coe_injective ((hfpt _ (hP hz)).trans ((he z hz).trans (hZ.2.2.1 z (hDH hz))))
  have hmap : MapsTo (a.unzip t) D (f '' points C.inside) := fun z hz =>
    ⟨_,hP hz,hcomp z hz⟩
  have hEq : EqOn (Function.invFunOn f (points C.inside) ∘ a.unzip t) (postPhys C A a t) D := by
    intro z hz
    change Function.invFunOn f (points C.inside) (a.unzip t z) = _
    rw [← hcomp z hz]
    exact hfi.leftInvOn_invFunOn (hP hz)
  have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hud := QuantumZipper.RS.differentiableOn_fwdMapInv hW' h0' t.coe_nonneg
  refine ⟨(hinv.1.comp (hud.mono hDH) hmap).congr hEq.symm,?_⟩
  intro z hz w hw hh
  have h1 : a.unzip t z = a.unzip t w := (hcomp z hz).symm.trans ((congrArg f hh).trans (hcomp w hw))
  have h2 := congrArg (fwdMap a.toDrive.realDriver t) h1
  change fwdMap a.toDrive.realDriver t (fwdMapInv a.toDrive.realDriver t z) =
    fwdMap a.toDrive.realDriver t (fwdMapInv a.toDrive.realDriver t w) at h2
  rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' t.coe_nonneg (hDH hz),
    QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' t.coe_nonneg (hDH hw)] at h2

end IGBlueprint.Lib.N4_6PhysicalConformal
