import IGBlueprint.Lib.N72_8FinTtlRun
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N53_1FinGenCap
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 72.8, `TurnPlane` from its two parts

`turnPlane_of_parts : LapStep → SideStep → TurnPlane`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS CapSlit RealRide TurnPlane)

/-- The chart of a tube on the closed half-plane. -/
theorem tube_cont {τ : Tsn.Tube} (hτ : τ.Good) : ContinuousOn τ.ψ {z | 0 ≤ z.im} ∧ InjOn τ.ψ {z | 0 ≤ z.im} := by
  obtain ⟨F, h1, h2, h3, -⟩ := hτ.ext
  have h4 : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => by
    have h5 : z ∈ closure H := by
      rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h5, rfl⟩
  constructor
  · refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (h1.comp (OnePoint.continuous_coe.continuousOn (s := {z : ℂ | 0 ≤ z.im})) h4) fun z hz => (h3 z hz).symm
  · intro z hz z' hz' e
    have h5 : F (pt z) = F (pt z') := by rw [h3 z hz, h3 z' hz', e]
    exact OnePoint.coe_injective (h2 (h4 z hz) (h4 z' hz') h5)

theorem lift_sub {U V : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a) (hV : V ⊆ U) : Lift V f a := ⟨h.1.mono hV, fun z hz => h.2 z (hV hz)⟩

/-- The field of the partner, lowered by `d`, in a small half ball of the window. -/
theorem fld_low {k d : ℝ} {τ : Tsn.Tube} (hτ : τ.Good) {h h' : HField} (hf : restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h) {B : Set ℂ} (hB : IsOpen B)
    (hBV : B ⊆ points τ.V) : restrictField (win B) (shift h' (-d)) = coordField (win B) τ.ψ τ.β (chi k) (shift h (-d)) := by
  have hBH : B ⊆ H := hBV.trans hτ.up
  have hpB : points (win B) = B := hB.interior_eq
  have l1 : win B ≤ τ.V := fun z hz => hBV (by rw [← hpB]; exact hz)
  have l2 : τ.V ≤ hWin := fun z hz => hτ.up hz
  have hinj := (tube_cont hτ).2.mono (fun z (hz : z ∈ H) => (le_of_lt hz : 0 ≤ z.im))
  rw [N29_12Fin.restrict_shift (l1.trans l2), ← N28_2Fin.restrict_restrict l1 l2, hf]
  have e1 : restrictField (win B) (coordField τ.V τ.ψ τ.β (chi k) h) = coordField (win B) τ.ψ τ.β (chi k) h :=
    N21_2.restrictField_pullAdd l1 (hτ.diff.mono hτ.up) (hinj.mono hτ.up) (show MapsTo τ.ψ (points τ.V) (points hWin) from fun z hz => hτ.maps (hτ.up hz)) (continuousOn_const.mul (hτ.lift.1.mono hτ.up)) h
  rw [e1, N53_1Fin.coord_sh (by rw [hpB]; exact hτ.diff.mono hBH) (by rw [hpB]; exact hinj.mono hBH) (by rw [hpB]; exact fun z hz => hτ.maps (hBH hz))
    (by rw [hpB]; exact hτ.lift.1.mono hBH)]

/-- **`TurnPlane` from its two parts.** -/
theorem turnPlane_of_parts (hLap : LapStep) (hSide : SideStep) : TurnPlane := by
  intro hTL hTP hLG hTE k hk E₀ hE₀ ℋ 𝒟 hℋ h𝒟
  obtain ⟨E₁, hE₁, hsub, hrun⟩ := run_of hSide hLG hk hE₀
  obtain ⟨E₂, hE₂, hlap⟩ := hLap hTL hTP hLG hTE k hk E₁ hE₁ ℋ 𝒟 hℋ h𝒟
  obtain ⟨En, hEn, hn⟩ := exists_nice hk
  refine ⟨E₂ ∩ (E₁ ∩ En), ⟨hE₂.1.inter (hE₁.1.inter hEn.1), fun w hw => by
    filter_upwards [hE₂.2 w hw, hE₁.2 w hw, hEn.2 w hw] with z h1 h2 h3 using ⟨h1, h2, h3⟩⟩, fun w₁ X₁ h w Y g hX hY d hd hd0 hd1 Γ a r q T₁ t t₁ y₀ ν hC => ?_⟩
  obtain ⟨τ, hτ, v, XL, XR, h', hv, hlow, hcl, hT, hf, Γ₁, a₁, R, T₂, ν₁, hRr, hC₁, hΓ⟩ := hlap w₁ X₁ h hX.1 w Y g d hd hd0 hd1 Γ a r q T₁ t t₁ y₀ ν hC
  obtain ⟨σ, hσ, hF⟩ := hrun d hd0 hd1 v XL XR h' hv hlow hcl hT w Y g hY.2.1 ℋ Γ₁ a₁ R q T₂ t t₁ y₀ ν₁ hC₁
  have nY := hn _ _ _ hY.2.2
  obtain ⟨ht0, htt, ht1, -⟩ := hC₁.stay
  obtain ⟨hyR, hyt, hyim⟩ := hC₁.land
  have hR := hC₁.rad
  have hyc : (y₀ : ℂ) ∈ cap R := real_sub (J := {y₀}) (by rintro _ rfl; exact ⟨hyR.1, hyR.2.trans hR⟩) ⟨y₀, rfl, rfl⟩
  have h0c : (0 : ℂ) ∈ cap R := ⟨le_rfl, by simpa using hR⟩
  set x₀ := (Γ₁ y₀).re with hx₀
  have hx : Γ₁ y₀ = (x₀ : ℂ) := Complex.ext (by simp [hx₀]) (by simp [hyim])
  have hx0 : x₀ ≠ 0 := fun h => by
    have h1 : (y₀ : ℂ) = 0 := hC₁.inj hyc h0c (by rw [hx, h, hC₁.zero]; simp)
    exact hyR.2.ne (by exact_mod_cast h1)
  obtain ⟨-, hψx, hreal⟩ := hΓ y₀ hyc.1 hyc.2
  obtain ⟨hxJ, r', hr', hV⟩ := hreal x₀ hx
  have hν : ν₁ y₀ ∈ Ioo 0 T₂ := by rw [← hC₁.onto]; exact ⟨y₀, hyR, rfl⟩
  obtain ⟨δ, hδ, η, -, hmk⟩ := hC₁.circ _ hν x₀ (by rw [hC₁.ahead y₀ hyR, hx]; rfl)
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hτ.opn x₀ hxJ
  rw [Real.ball_eq_Ioo] at hεJ
  obtain ⟨ρ, hρ, h1, h2, h3, h4⟩ : ∃ ρ > 0, ρ < r' ∧ ρ < δ ∧ ρ < ε ∧ ρ < |x₀| := by
    have h5 : 0 < min (min r' δ) (min ε |x₀|) := lt_min (lt_min hr' hδ) (lt_min hε (abs_pos.2 hx0))
    obtain ⟨ρ, a1, a2⟩ := exists_between h5
    exact ⟨ρ, a1, a2.trans_le ((min_le_left _ _).trans (min_le_left _ _)), a2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      a2.trans_le ((min_le_right _ _).trans (min_le_left _ _)), a2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hBV : H ∩ ball (x₀ : ℂ) ρ ⊆ points τ.V := (inter_subset_inter_right _ (ball_subset_ball h1.le)).trans hV
  have hBH : H ∩ ball (x₀ : ℂ) ρ ⊆ H := inter_subset_left
  obtain ⟨hψc, hψi⟩ := tube_cont hτ
  -- the times near `t`
  have hstay : ∀ u ∈ Icc 0 t₁, tr Y u ∈ cap R := fun u hu => by
    obtain ⟨z, a1, a2, -⟩ := hF.2.2.2 u hu
    rw [tr_pt a2]; exact a1
  have htI : t ∈ Icc 0 t₁ := ⟨ht0.le, htt.le⟩
  have hc : ContinuousOn (fun u => Γ₁ (tr Y u)) (Icc 0 t₁) := hC₁.cont.comp (nY.tr_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt ht1⟩) hstay
  have htx : Γ₁ (tr Y t) = x₀ := by rw [tr_pt (z := (y₀ : ℂ)) hyt, hx]
  have hnb : {u | Γ₁ (tr Y u) ∈ ball (x₀ : ℂ) ρ} ∈ 𝓝 t := by
    have := (hc t htI).preimage_mem_nhdsWithin (t := ball (x₀ : ℂ) ρ) (by rw [htx]; exact ball_mem_nhds _ hρ)
    rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht0 htt)] at this
  obtain ⟨ε₁, hε₁, h5⟩ := Metric.mem_nhds_iff.1 (inter_mem hnb (Ioo_mem_nhds ht0 htt))
  rw [Real.ball_eq_Ioo] at h5
  have hsm : Icc (t - ε₁ / 2) (t + ε₁ / 2) ⊆ Ioo (t - ε₁) (t + ε₁) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsI : Icc (t - ε₁ / 2) (t + ε₁ / 2) ⊆ Icc 0 t₁ := fun u hu => Ioo_subset_Icc_self (h5 (hsm hu)).2
  have hat : ∀ u ∈ Icc 0 t₁, XR.path.run (σ u) = pt (Γ₁ (tr Y u)) := fun u hu => by
    obtain ⟨z, -, a1, a2⟩ := hF.2.2.2 u hu
    rw [a2, tr_pt a1]
  refine ⟨Tsn.low k d v, XR, shift h' (-d), hsub hT.2.1, τ.ψ, τ.β, x₀, ρ, ε₁ / 2, σ, by rw [← hx]; exact hψx, ?_⟩
  refine ⟨hρ, by linarith, h4, hψc.mono inter_subset_left, hψi.mono inter_subset_left, hτ.diff.mono hBH, fun z hz => hτ.maps hz.1, lift_sub hτ.lift hBH, fun x hxI => ?_,
    fld_low hτ hf (QuantumZipper.isOpen_H.inter isOpen_ball) hBV, hF.1.mono hsI, hF.2.1.mono hsI, fun u hu => ⟨?_, (hF.2.2.1 (hsI hu)).2⟩, ?_, fun u hu => ?_⟩
  · have a1 : x ∈ τ.J := hεJ ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have a2 : x ≠ 0 := by
      rintro rfl
      have : |x₀| < ρ := abs_lt.2 ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
      linarith
    exact ⟨(hτ.real x a1).1, (hτ.real x a1).2, low_marks a2 (hmk x ⟨by linarith [hxI.1], by linarith [hxI.2]⟩).1⟩
  · rw [← hσ]; exact hF.2.1 ⟨le_rfl, (ht0.trans htt).le⟩ (hsI hu) (h5 (hsm hu)).2.1
  · rw [hat t htI, htx]; rfl
  · have a1 := hstay u (hsI hu)
    obtain ⟨a2, a3, -⟩ := hΓ _ a1.1 a1.2
    exact ⟨Γ₁ (tr Y u), ⟨a2, (h5 (hsm hu)).1⟩, hat u (hsI hu), a3.symm⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
