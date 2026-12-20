import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6BankNhd

/-! Reading the same local field after unzipping a stopped history. The
continued derivative argument is exactly the chain-rule lift, so the two
chart corrections cancel the Loewner correction in the active field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6FieldRead

open IGBlueprint IGBlueprint.Lib.N4_6FieldCompose IGBlueprint.Lib.N4_1
open QuantumZipper (fwdMap fwdMapInv logDerivFwd)

/-- The frozen distribution pullback depends only on the map and additive
correction on the open observation window. -/
theorem pullAdd_congr_on {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ} (h : Fld U)
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) :
    pullAdd V f a h = pullAdd V g b h := by
  have hde := hfg.deriv V.isOpen
  have him := hfg.image_eq
  have hi (φ : Test V) : (∫ z, a z * φ z) = ∫ z, b z * φ z := by
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · rw [hab hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (φ.tsupport_subset ht)),mul_zero,mul_zero]
  unfold pullAdd
  congr 1
  funext k
  apply propext
  constructor
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him ▸ hψ,fun z hz => ?_,?_⟩
    · rw [← hfg hz,← hde hz]
      exact hj z hz
    · rwa [← hi]
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him.symm ▸ hψ,fun z hz => ?_,?_⟩
    · rw [hfg hz,hde hz]
      exact hj z hz
    · rwa [hi]

/-- The observable field of a launch obtained from a stopped bank chart is the
pullback of the original bank reading by the common physical coordinate.
The argument formula is the continued derivative lift of the composed chart. -/
theorem receiving_read {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {N : Nest} (hN : N.valid) {L : Launch} (hL : L.valid N) {a : Stage} {t : ℝ≥0} {k : ℝ}
    (hW : Continuous a.W) (h0 : a.W 0 = 0) {P : ℂ → ℂ} {θ : ℂ → ℝ}
    (hPd : DifferentiableOn ℂ P (points N.middle.inside))
    (hPi : InjOn P (points N.middle.inside)) (hPm : MapsTo P (points N.middle.inside) (points C.inside))
    (hθ : ContinuousOn θ (points N.middle.inside))
    (hcomp : EqOn (a.unzip t ∘ localCoord L.embed) (localCoord A.f ∘ P) (points N.middle.inside))
    (harg : ∀ z ∈ points N.middle.inside, L.arg z = θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (localCoord L.embed z)) (h : HField) :
    L.localField N k (a.active k h t) = coordField N.middle.inside P θ (chi k) (A.read C k h) := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hud : DifferentiableOn ℂ (a.unzip t) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0 t.coe_nonneg
  have hui : InjOn (a.unzip t) (points hWin) := by
    intro z hz w hw he
    have hh := congrArg (fwdMap W t) he
    change fwdMap W t (fwdMapInv W t z) = fwdMap W t (fwdMapInv W t w) at hh
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hz,
      QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hw] at hh
  have hum : MapsTo (a.unzip t) (points hWin) (points hWin) := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hW' hW0 t.coe_nonneg hz
  have hlc := N37_3.continuousOn_logTerm hW' hW0 t.coe_nonneg
  have hsub := middle_subset_outer hN
  have hLd := hL.2.2.2.2.2.2.1.mono hsub
  have hLi := (injOn_localCoord hL).mono hsub
  have hLm : MapsTo (localCoord L.embed) (points N.middle.inside) (points hWin) := fun z hz =>
    (embed_pt hL (hsub hz)).2
  have hLarg := hL.2.2.2.2.2.2.2.1.1.mono hsub
  let f := localCoord A.f
  have hAd := hA.2.2.2.2.2.1
  have hApt (z : ℂ) (hz : z ∈ points C.inside) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (fun he => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hz,rfl⟩,he⟩)
  have hAi : InjOn f (points C.inside) := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    exact hA.2.2.1 (subset_closure ⟨z,hz,rfl⟩) (subset_closure ⟨w,hw,rfl⟩)
      ((hApt z hz).symm.trans (congrArg pt he |>.trans (hApt w hw)))
  have hAm : MapsTo f (points C.inside) (points hWin) := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hA.2.2.2.1 (show pt z ∈ onSphere C.inside from ⟨z,hz,rfl⟩)
    rw [← OnePoint.coe_injective ((hApt z hz).trans he.symm)] at hw
    exact hw
  have hAarg := hA.2.2.2.2.2.2.1.1
  unfold Launch.localField Stage.active BankView.read coordField
  change pullAdd N.middle.inside (localCoord L.embed) (fun z => -chi k * L.arg z)
      (pullAdd hWin (a.unzip t) (fun z => chi k * N37_3.logTerm W t z) h) = _
  rw [pullAdd_comp hud hui hum (hlc.const_mul _) hLd hLi hLm (hLarg.const_mul _),
    pullAdd_comp hAd hAi hAm (hAarg.const_mul _) hPd hPi hPm (hθ.const_mul _)]
  refine pullAdd_congr_on h hcomp fun z hz => ?_
  change chi k * N37_3.logTerm W t (localCoord L.embed z) + -chi k * L.arg z =
    -chi k * A.a (P z) + -chi k * θ z
  rw [harg z hz]
  ring

end IGBlueprint.Lib.N4_6FieldRead
