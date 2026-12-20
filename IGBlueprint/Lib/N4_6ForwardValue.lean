import IGBlueprint.Lib.N4_6LiftLimit
import InteractingSLE.Spec.RealContact.TermEntryChart

/-! A live forward-bank point has a unique real post-stop coordinate. The
actual inverse-zipping boundary value at that point therefore agrees with
the centered forward map, even when the other bank is a slit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardValue

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6LiftLimit IGBlueprint.Lib.N2_8
open QuantumZipper (fwdMap fwdMapInv Hbar)

/-- A finite live real value of the zip chart determines its post-stop real
parameter uniquely. -/
theorem forward_eq_of_zip_live {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {p y : ℝ} (he : a.zipChart t (realPt p) = realPt y)
    (hAlive : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u) :
    fwdMap a.toDrive.realDriver t (y : ℂ) = (p : ℂ) := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  obtain ⟨u,hu⟩ := hAlive
  have hfc := RealContact.Term.continuousAt_fwdMap_of_alive hW' t.coe_nonneg hu
  have hZ := zipChart_geom hg hW h0 ht0 ht
  have hbase : pt (p : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  have hZt := (hZ.1 _ hbase).tendsto
  change Tendsto (a.zipChart t) (𝓝[closure half] (realPt p)) (𝓝 (a.zipChart t (realPt p))) at hZt
  rw [he] at hZt
  have hp : Tendsto pt (𝓝[H] (p : ℂ)) (𝓝[closure half] (realPt p)) :=
    tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z h => IGBlueprint.Lib.N1_1.pt_mem_cl (le_of_lt (show 0 < z.im from h))⟩
  have hv := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp (hZt.comp hp)
  have hInv : Tendsto (a.unzip t) (𝓝[H] (p : ℂ)) (𝓝 (y : ℂ)) := by
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change value (a.zipChart t (pt z)) = a.unzip t z
    rw [hZ.2.2.1 z hz]
    rfl
  have hF := hfc.tendsto.comp hInv
  have hid : Tendsto id (𝓝[H] (p : ℂ)) (𝓝 (fwdMap W t (y : ℂ))) := by
    refine hF.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' t.coe_nonneg hz
  have hcl : (p : ℂ) ∈ closure H := by change (p : ℂ) ∈ closure QuantumZipper.H; rw [InteractingSLE.closure_H]; simp [Hbar]
  haveI : (𝓝[H] (p : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique hid (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- A genuine forward physical point has a live centered coordinate on the
same side of the origin, equal to its actual inverse-access parameter. -/
theorem exists_forward_value {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x)) :
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[forward C s x] x) (𝓝 0) ∧
      ∀ y ∈ forward C s x, p y ∈ s.ray ∧ postForward A a t (y : ℂ) = (p y : ℂ) ∧
        Tendsto (postForward A a t) (𝓝[points C.inside] (y : ℂ)) (𝓝 (p y : ℂ)) := by
  obtain ⟨p,hp,h⟩ := exists_bank_access_live hC hA hx hg hW h0 ht0 ht hrec hcontact
  refine ⟨p,hp,fun y hy => ?_⟩
  obtain ⟨hs,hzip,-,hlive⟩ := h y hy
  obtain ⟨w,hw,hwe,-⟩ := hA.2.2.2.2.2.2.2.2 y hy.1
  have hcoord : localCoord A.f (y : ℂ) = (w : ℂ) := by change value (A.f (realPt y)) = _; rw [hwe]; rfl
  have hval := forward_eq_of_zip_live hg hW h0 ht0 ht (hzip.trans hwe) (hcoord ▸ hlive)
  have hPF : postForward A a t (y : ℂ) = (p y : ℂ) := by unfold postForward; rw [Function.comp_apply,hcoord]; exact hval
  obtain ⟨u,hu⟩ := hlive
  have hcont := RealContact.Term.continuousAt_fwdMap_of_alive (hW.comp continuous_real_toNNReal) t.coe_nonneg hu
  have hlim := hcont.tendsto.comp (bankCoord_tendsto hC hA hy.1)
  change Tendsto (postForward A a t) (𝓝[points C.inside] (y : ℂ)) (𝓝 (postForward A a t (y : ℂ))) at hlim
  rw [hPF] at hlim
  exact ⟨hs,hPF,hlim⟩

end IGBlueprint.Lib.N4_6ForwardValue
