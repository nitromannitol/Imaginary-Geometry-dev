import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N4_6BankAccess
import InteractingSLE.Spec.RealContact.TermK2Ends

/-! The continued launch lift has the common bank normalization on the live
forward interval. The Loewner logarithm has imaginary boundary limit zero
there, so both original bank-chart lifts retain their matching boundary
values after the stop. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6LiftLimit

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_1
open QuantumZipper (fwdMapInv fwdHull logDerivFwd)

/-- The local bank coordinate has the actual finite physical boundary limit
at a genuine open-base point. -/
theorem bankCoord_tendsto {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {y : ℝ} (hy : y ∈ Ioo C.l C.r) :
    Tendsto (localCoord A.f) (𝓝[points C.inside] (y : ℂ)) (𝓝 (localCoord A.f (y : ℂ))) := by
  have hyC := realPt_mem_closure hC (Ioo_subset_Icc_self hy)
  have hfinite : A.f (realPt y) ≠ pole := fun he => hA.2.2.2.2.1 ⟨_,hyC,he⟩
  have h1 : ContinuousWithinAt (A.f ∘ pt) (points C.inside) (y : ℂ) :=
    (hA.2.1 (realPt y) hyC).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt
      (fun z hz => subset_closure ⟨z,hz,rfl⟩)
  exact (ContinuousAt.comp_continuousWithinAt (f := A.f ∘ pt) (g := value) (N4_5.continuousAt_value hfinite) h1).tendsto

/-- At a physical forward-bank point the exactly continued launch angle tends
to the sum of the original bank lift and the common coordinate lift. -/
theorem continued_lift_limit {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    {y : ℝ} (hy : y ∈ Ioo C.l C.r)
    (hAlive : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord A.f (y : ℂ)) t u)
    {L : Filter ℂ} {P : ℂ → ℂ} {θ : ℂ → ℝ} {l θ₀ : ℝ}
    (hP : Tendsto P L (𝓝 (y : ℂ))) (hPm : ∀ᶠ z in L, P z ∈ points C.inside)
    (hLive : ∀ᶠ z in L, localCoord A.f (P z) ∈ H \ fwdHull a.toDrive.realDriver t)
    (hAarg : Tendsto A.a (𝓝[points C.inside] (y : ℂ)) (𝓝 l))
    (hθ : Tendsto θ L (𝓝 θ₀)) :
    Tendsto (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))) L (𝓝 (θ₀+l)) := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hP' : Tendsto P L (𝓝[points C.inside] (y : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hP,hPm⟩
  have hF := (bankCoord_tendsto hC hA hy).comp hP'
  have hF' : Tendsto (localCoord A.f ∘ P) L (𝓝[H] (localCoord A.f (y : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hF,hLive.mono fun _ h => h.1⟩
  have hmiss := RealContact.Term.notMem_closure_fwdHull_of_alive hW' t.coe_nonneg hAlive
  obtain ⟨w,hw,he,-⟩ := hA.2.2.2.2.2.2.2.2 y hy
  have hreal : localCoord A.f (y : ℂ) = (w : ℂ) := by
    change value (A.f (realPt y)) = _
    rw [he]
    rfl
  rw [hreal] at hmiss hF'
  have hlog := (Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW' h0' t.coe_nonneg hmiss).comp hF' 
  have hlog' : Tendsto (fun z => N37_3.logTerm W t (postForward A a t (P z))) L (𝓝 0) := by
    refine hlog.congr' ?_
    filter_upwards [hLive] with z hz
    change (logDerivFwd W t (localCoord A.f (P z))).im = N37_3.logTerm W t (postForward A a t (P z))
    unfold N37_3.logTerm
    rw [show fwdMapInv W t (postForward A a t (P z)) = localCoord A.f (P z) from unzip_postForward hW h0 hz]
  have hs := (hθ.add (hAarg.comp hP')).add hlog'
  simpa only [add_zero, Function.comp_apply] using hs

end IGBlueprint.Lib.N4_6LiftLimit
