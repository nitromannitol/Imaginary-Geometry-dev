import IGBlueprint.Lib.N4_6ReflectAccess
import IGBlueprint.Lib.N4_6ForwardClear
import IGBlueprint.Lib.N4_6AccessCollar

/-! Both actual post-stop charts at a common new record give the same
normalized disk boundary value, because they see the same physical forward
bank. Consequently the rotation of the disk at their opening is common. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ActualRotation

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6ForwardClear IGBlueprint.Lib.N4_6AccessCollar
open IGBlueprint.Lib.N4_6CommonRotation IGBlueprint.Lib.N2_8
open SupercriticalConformalCovariance
open QuantumZipper (Hbar)

/-- Actual matched access charts into a single physical component have the
same disk-chart opening values. -/
theorem actual_same_opening {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {O : Set Sph} (hO : IsOpen O) (hxO : realPt x ∈ O)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
    (ht : (t : ℝ≥0∞) < a.life) (hq : (q : ℝ≥0∞) < b.life)
    (hrecA : NewRecord a s t) (hrecB : NewRecord b s q)
    (hAt : pt (a.η t) = A.f (realPt x)) (hBq : pt (b.η q) = B.f (realPt x))
    {p₀ : ℂ} {ψ G G' : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hAc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hBc : ContinuousOn (postPhys C B b q) (ball (0 : ℂ) R ∩ Hbar))
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hGc' : ContinuousOn G' (ball (0 : ℂ) R)) :
    let V := points C.inside ∩ pt ⁻¹' O
    let U := localOff V A (a.segment t)
    let L := connectedComponentIn U p₀
    IsConformalBijection ψ L (ball 0 1) →
    MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) L →
    MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ H) L →
    EqOn G (ψ ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ H) →
    EqOn G' (ψ ∘ postPhys C B b q) (ball (0 : ℂ) R ∩ H) → G 0 = G' 0 := by
  let V := points C.inside ∩ pt ⁻¹' O
  let U := localOff V A (a.segment t)
  let L := connectedComponentIn U p₀
  dsimp only
  intro hψ hAm hBm hEq hEq'
  have hVo : IsOpen V := C.inside.isOpen.inter (hO.preimage OnePoint.continuous_coe)
  have hUo : IsOpen U := localOff_open hA hVo inter_subset_left _
  have hUH : U ⊆ H := fun z hz => IGBlueprint.Lib.N4_1.inside_le_hWin hC hz.1.1
  have hLH : L ⊆ H := (connectedComponentIn_subset _ _).trans hUH
  obtain ⟨p,hplim,hp⟩ := exists_bank_access hC hA hx ha hWa ha0 ht0 ht hrecA hAt
  obtain ⟨p',hp'lim,hp'⟩ := exists_bank_access hC hB hx hb hWb hb0 hq0 hq hrecB hBq
  haveI : (𝓝[forward C s x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (forward_closure hx)
  have hOevent : ∀ᶠ y in 𝓝[forward C s x] x, realPt y ∈ O :=
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (hO.mem_nhds hxO)
  have hpc := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hplim
  rw [ofReal_zero] at hpc
  refine same_opening hUo.connectedComponentIn hLH hψ hr hR hAc hBc hAm hBm hGc hGc' hEq hEq' hplim hp'lim ?_
  filter_upwards [hOevent,(show ∀ᶠ y in 𝓝[forward C s x] x, y ∈ forward C s x from self_mem_nhdsWithin),
    hpc.eventually (ball_mem_nhds (0 : ℂ) hr)] with y hyO hy hpr
  have hpy := (hp y hy).2.2
  obtain ⟨ε,hε,hcol⟩ := forward_bank_collar hC hA hx ha hrecA hAt hO hy hyO
  exact ⟨hpy,(hp' y hy).2.2,ε,hε,collar_of_access hUH hr hAc hAm hpr hpy hε hcol⟩

/-- The unit rotation normalized at a common opening is uniquely determined. -/
theorem rotation_eq {g g' β β' : ℂ} (hg : ‖g‖ = 1) (he : g = g')
    (hβ : β*g = -1) (hβ' : β'*g' = -1) : β = β' := by
  have hn : g ≠ 0 := norm_ne_zero_iff.1 (by rw [hg]; norm_num)
  have hβ'' : β'*g = -1 := by rwa [he]
  exact mul_right_cancel₀ hn (hβ.trans hβ''.symm)

end IGBlueprint.Lib.N4_6ActualRotation
