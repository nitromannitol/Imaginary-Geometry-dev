import IGBlueprint.Lib.N4_6MatchedAccess
import IGBlueprint.Lib.N4_6OpeningExtension
import IGBlueprint.Lib.N4_6ForwardLaunchExt
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6RegularBase
import IGBlueprint.Lib.N4_6ForwardLimit
import IGBlueprint.Lib.N4_6ObservedArc

/-! The actual launch associated with a bank has regular opening and live
forward-bank extensions in the fixed common normalized coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6BankGeometry

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6MatchedAccess IGBlueprint.Lib.N4_6RegularBase
open IGBlueprint.Lib.N4_6OpeningExtension IGBlueprint.Lib.N4_6ForwardLaunchExt
open IGBlueprint.Lib.N4_6ForwardMarks IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6ForwardLimit IGBlueprint.Lib.N4_6LaunchGeometry
open IGBlueprint.Lib.N4_6PhysicalClosed IGBlueprint.Lib.N4_6AdjustedAccess
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6PhysicalConformal
open IGBlueprint.Lib.N4_6ComponentLive IGBlueprint.Lib.N4_6ObservedArc
open IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

/-- Analytic and boundary data of one actual receiving launch. -/
structure BankGeometry (C : Cap) (A : BankView) (a : Stage) (t : ℝ≥0)
    (U : Set ℂ) (J : Set ℝ) (P Q : ℂ → ℂ) where
  openingRadius : ℝ
  openingRadiusPos : 0 < openingRadius
  openingLaunch : ℂ → ℂ
  openingPhysical : ℂ → ℂ
  openingLaunchD : DifferentiableOn ℂ openingLaunch (ball 0 openingRadius)
  openingLaunchZero : openingLaunch 0 = 0
  openingLaunchEq : EqOn openingLaunch (postForward A a t ∘ P) (ball 0 openingRadius ∩ QuantumZipper.H)
  openingReal : ∀ z ∈ ball (0 : ℂ) openingRadius, z.im = 0 → (openingLaunch z).im = 0
  openingPhysicalC : ContinuousOn openingPhysical (ball 0 openingRadius ∩ Hbar)
  openingPhysicalEq : EqOn openingPhysical P (ball 0 openingRadius ∩ QuantumZipper.H)
  normalizedRadius : ℝ
  normalizedRadiusPos : 0 < normalizedRadius
  normalizedOpening : ℂ → ℂ
  normalizedOpeningC : ContinuousOn normalizedOpening (ball 0 normalizedRadius)
  normalizedOpeningZero : normalizedOpening 0 = 0
  normalizedOpeningEq : EqOn normalizedOpening (Q ∘ postPhys C A a t) (ball 0 normalizedRadius ∩ QuantumZipper.H)
  incomingContinuous : ContinuousOn (postPhys C A a t) (ball 0 normalizedRadius ∩ Hbar)
  incomingMaps : MapsTo (postPhys C A a t) (ball 0 normalizedRadius ∩ QuantumZipper.H) U
  incomingBoundary : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) normalizedRadius → postPhys C A a t p ∉ U
  forward : ∀ y ∈ J, RegularAt Q y ∧
    Tendsto Q (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (realValue Q y : ℂ)) ∧
    RegularAt (postForward A a t ∘ P) (realValue Q y) ∧
    PhysicalAt P (realValue Q y) ∧
    Tendsto P (𝓝[QuantumZipper.H] (realValue Q y : ℂ)) (𝓝 (y : ℂ)) ∧
    closedValue (postForward A a t ∘ P) (realValue Q y : ℂ) = postForward A a t y ∧
    realValue (postForward A a t ∘ P) (realValue Q y) ∉ (a.reword A.w t).marks

/-- All the forward collars have small flat diameters inside the genuine
live bank. -/
theorem exists_forward_halfball {C : Cap} {s : Side} {x y : ℝ}
    (hy : y ∈ forward C s x) {U : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hcol : ball (y : ℂ) r ∩ QuantumZipper.H ⊆ U) :
    ∃ δ > 0, (∀ p : ℝ, (p : ℂ) ∈ ball (y : ℂ) δ → p ∈ forward C s x) ∧
      ball (y : ℂ) δ ∩ QuantumZipper.H ⊆ U := by
  have hopen : IsOpen (forward C s x) := isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.1 (hopen.preimage continuous_re) (y : ℂ) (by simpa using hy)
  let δ := min ε r
  have hδ := lt_min hε hr
  refine ⟨δ,hδ,fun p hp => ?_,(inter_subset_inter (ball_subset_ball (min_le_right _ _)) subset_rfl).trans hcol⟩
  simpa using hεsub (ball_subset_ball (min_le_left _ _) hp)

/-- The launch is conformal on the half-plane and has actual analytic
extensions at all forward real coordinates. -/
theorem exists_bank_geometry {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {k : ℝ} {B : ℝ≥0 → ℝ} (hp : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x))
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ Ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    (hΨ : IsConformalBijection Ψ (ball 0 1) U) (hI : ∀ z ∈ U, Ψ (ψ z) = z)
    (A₀ : ReflectedAccess C A a t U ψ)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hβ0 : β*A₀.G 0 = -1) (hγ0 : -γ ≠ 1)
    {J : Set ℝ} (hJ : J ⊆ forward C s x)
    (hcol : ∀ y ∈ J, ∃ r > 0, ball (y : ℂ) r ∩ QuantumZipper.H ⊆ U)
    (hfinite : ∀ y ∈ J, ∀ w : ℂ, Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 w) → γ*(β*w) ≠ 1) :
    Nonempty (BankGeometry C A a t U J (receiveInverse β γ Ψ) (receiveCoord β γ ψ)) := by
  let P := receiveInverse β γ Ψ
  let Q := receiveCoord β γ ψ
  let E := postForward A a t ∘ P
  have hPzip (z : ℂ) (hz : z ∈ ball (0 : ℂ) A₀.r ∩ QuantumZipper.H) :
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z) :=
    (A₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩).2
  obtain ⟨δ,hδ,E₀,P₀,hE₀d,hE₀0,hE₀e,hE₀real,hP₀c,hP₀e,-⟩ :=
    opening_extension hA ha hW h0 ht0 ht hUC hLive hψ hΨ hI A₀.rpos A₀.physicalContinuous
      A₀.physicalMaps hPzip A₀.Gd A₀.Ge A₀.Greal hβ hγ hβ0 hγ0
  obtain ⟨hPd,hPi⟩ := postPhys_conformal hA ha hW h0 ht0 ht inter_subset_right
    (A₀.physicalMaps.mono subset_rfl hUC) hPzip
  have hGm := (hψ.2.mapsTo.comp A₀.physicalMaps).congr A₀.Ge.symm
  have hGi := (hψ.2.injOn.comp hPi A₀.physicalMaps).congr A₀.Ge.symm
  have hn : γ*(β*A₀.G 0) ≠ 1 := by rw [hβ0,mul_neg_one]; exact hγ0
  obtain ⟨ρ,hρ,hρr,hQ₀d,-,-,-⟩ := adjusted_access A₀.rpos A₀.Gd A₀.Greal hGm hGi hβ hγ hn
  let G := receiveCoord β γ A₀.G
  have hsub := inter_subset_inter (ball_subset_ball hρr : ball (0 : ℂ) ρ ⊆ ball 0 A₀.r)
    (subset_rfl : QuantumZipper.H ⊆ QuantumZipper.H)
  have hGe : EqOn G (Q ∘ postPhys C A a t) (ball 0 ρ ∩ QuantumZipper.H) := by
    intro z hz
    unfold G Q receiveCoord
    rw [A₀.Ge (hsub hz)]
    rfl
  have hG0 : G 0 = 0 := by simp [G,receiveCoord,hβ0]
  have hPb (p : ℝ) (hp' : (p : ℂ) ∈ ball (0 : ℂ) ρ) : postPhys C A a t p ∉ U := by
    have hh := A₀.zip p ⟨ball_subset_ball hρr hp',by simp [Hbar]⟩
    exact postPhys_real_outside (v := v) (s := s) ha hW h0 ht0 ht hLive hh.2
      (fun h => hA.2.2.2.2.1 ⟨_,hh.1,h⟩)
  refine ⟨⟨δ,hδ,E₀,P₀,hE₀d,hE₀0,hE₀e,hE₀real,hP₀c,hP₀e,
    ρ,hρ,G,hQ₀d.continuousOn,hG0,hGe,
    A₀.physicalContinuous.mono (inter_subset_inter (ball_subset_ball hρr) subset_rfl),
    A₀.physicalMaps.mono hsub subset_rfl,hPb,?_⟩⟩
  intro y hy
  obtain ⟨r,hr,hcol'⟩ := hcol y hy
  obtain ⟨r',hr',hreal,hcol''⟩ := exists_forward_halfball (hJ hy) hr hcol'
  obtain ⟨d,hd,-,Q₀,hQd,hQe,hQr,hQm,hQi⟩ := receiveCoord_extension hU hUH hψ hβ hγ hr' hcol'' (hfinite y hy)
  obtain ⟨hQl,ε,hε,P₁,E₁,hP₁d,hP₁y,hP₁e,hE₁d,hE₁val,hE₁e,hE₁r,hE₁m,hE₁i⟩ :=
    forward_launch_extension hC hA hx ha hW h0 ht0 ht hrec hcontact hU hUH hUC hLive hψ hΨ hI
      hβ hγ hr' hreal hcol'' (hfinite y hy)
  let w := realValue Q y
  have hEclosed : closedValue E (w : ℂ) = postForward A a t y := by
    rw [closedValue_eq_extension hE₁d.continuousOn hE₁e ⟨mem_ball_self hε,by simp [Hbar]⟩]
    exact hE₁val
  have hPlim := (realValue_eq hP₁d.continuousOn hP₁e (mem_ball_self hε)).1
  rw [hP₁y] at hPlim
  obtain ⟨p,hps,hpv,hpn⟩ := forward_bank_not_mark hC hA hx ha hW h0 hp ht0 ht hrec hcontact y (hJ hy)
  have hm : realValue E w = p := by
    change (limUnder (𝓝[QuantumZipper.H] (w : ℂ)) E).re = p
    haveI : (𝓝[QuantumZipper.H] (w : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot w
    have h := (realValue_eq hE₁d.continuousOn hE₁e (mem_ball_self hε)).1
    rw [hE₁val,hpv] at h
    rw [Tendsto.limUnder_eq h,ofReal_re]
  exact ⟨⟨d,hd,Q₀,hQd,hQe,hQr,hQm,hQi⟩,hQl,⟨ε,hε,E₁,hE₁d,hE₁e,hE₁r,hE₁m,hE₁i⟩,
    ⟨ε,hε,P₁,hP₁d.continuousOn.mono inter_subset_left,hP₁e⟩,hPlim,hEclosed,hm ▸ hpn⟩

end IGBlueprint.Lib.N4_6BankGeometry
