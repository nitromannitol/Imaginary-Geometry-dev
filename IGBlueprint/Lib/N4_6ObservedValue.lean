import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N4_6ComponentLive
import IGBlueprint.Lib.N4_6PhysicalRun
import IGBlueprint.Lib.N4_6PathTip

/-! The actual restarted tip at every observed proper capacity time is
determined by its live physical point, also at a later flat-bank contact. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ObservedValue

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6ForwardValue
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6Zip
open IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N4_6PathTip IGBlueprint.Lib.N4_6ClockAlive
open IGBlueprint.Lib.N4_6PrefixGeom
open QuantumZipper (Hbar fwdHull)

/-- Every preimage of an interior live point under the actual zip chart
is its unique interior centered forward coordinate. -/
theorem zip_live_interior {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) {y : ℂ}
    (hy : y ∈ points C.inside) (hLive : localCoord A.f y ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t)
    {z : ℂ} (hz : z ∈ Hbar) (he : a.zipChart t (pt z) = A.f (pt y)) :
    postForward A a t y = z := by
  have hZ := zipChart_geom ha hW h0 ht0 ht
  have hf : postForward A a t y ∈ QuantumZipper.H := (QuantumZipper.FwdHolo.mapsTo_fwdMap (hW.comp continuous_real_toNNReal) t.coe_nonneg) hLive
  have heq : a.zipChart t (pt (postForward A a t y)) = A.f (pt y) := by
    rw [hZ.2.2.1 _ hf,unzip_postForward hW h0 hLive]
    exact N4_5.pt_value' (fun h => hA.2.2.2.2.1 ⟨_,subset_closure ⟨_,hy,rfl⟩,h⟩)
  obtain ⟨r,V,η,hr,hV,hV0,hη,hVE,-⟩ := exists_global_prefix ha hW h0 ht
  exact (OnePoint.coe_injective (zipChart_unique_interior ht0 hη hV hV0 hr hVE
    (show pt (postForward A a t y) ∈ half from ⟨_,hf,rfl⟩)
    (IGBlueprint.Lib.N1_1.pt_mem_cl hz) (he.trans heq.symm))).symm

/-- Every finite preimage of an untouched real forward-bank point is the
actual real centered forward coordinate. -/
theorem zip_live_forward {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hrec : IGBlueprint.Lib.N2_8.NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x))
    {y : ℝ} (hy : y ∈ forward C s x)
    {z : ℂ} (hz : z ∈ Hbar) (he : a.zipChart t (pt z) = A.f (realPt y)) :
    postForward A a t y = z := by
  obtain ⟨w,hw,hAeq,-⟩ := hA.2.2.2.2.2.2.2.2 y hy.1
  obtain ⟨p,-,hp⟩ := exists_bank_access_live hC hA hx ha hW h0 ht0 ht hrec hcontact
  have hwl : localCoord A.f (y : ℂ) = (w : ℂ) := by change value (A.f (realPt y)) = _; rw [hAeq]; rfl
  have hAlive := (hp y hy).2.2.2
  rw [hwl] at hAlive
  have hZ := zipChart_geom ha hW h0 ht0 ht
  have hzreal : z.im = 0 := by
    rcases (show 0 ≤ z.im from hz).eq_or_lt with h | h
    · exact h.symm
    · have hH := QuantumZipper.RS.fwdMapInv_mem_H (hW.comp continuous_real_toNNReal)
        (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg h
      rw [hZ.2.2.1 _ h,hAeq] at he
      have he' := OnePoint.coe_injective he
      change a.unzip t z ∈ QuantumZipper.H at hH
      rw [he'] at hH
      change 0 < (w : ℂ).im at hH
      simp at hH
  have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzreal])
  rw [hz',hAeq] at he
  rw [hz',postForward,Function.comp_apply,hwl]
  exact forward_eq_of_zip_live ha hW h0 ht0 ht he hAlive

end IGBlueprint.Lib.N4_6ObservedValue
