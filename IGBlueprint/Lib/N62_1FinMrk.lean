import IGBlueprint.Lib.N62_1FinOut
import IGBlueprint.Lib.N62_1FinRgt
import IGBlueprint.Lib.N62_1FinLft
import IGBlueprint.Lib.N62_1FinRes

/-!
# Node 62.1: the terminal index is a mark

`markStep`: if a ray lands at a regular real point and its passage has the terminal index `j` there, then the field in the hydrodynamic
chart has the boundary values of the mark `j` on the four flanks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

/-- **The terminal index is a mark.** -/
theorem markStep {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, ∀ j : ℤ,
    let a : Arrival := ⟨k, θ, b, z, h⟩
    a.regularHit → (pas a).terminalIndex a.x j → a.marked j := by
  obtain ⟨M, hg, hMh, hSM, hC⟩ := exists_mean (θ := θ) hk hb hz
  filter_upwards [ae_good hk hb hz hg, hMh, ae_complement (θ := θ) hk hb hz, ae_bnk hk hb hz hMh hC, ae_wlk (θ := θ) hk hb hz,
    ae_line hk hb hz hSM] with h h1 h2 h3 h4 ⟨q, h5⟩ h6 j a hreg hj
  have hq : q = realPt a.x := by rw [← h5.finish]; exact hreg.1.2.2
  subst hq
  have hcor : a.atCorners a.corners.1 a.corners.2 := atCorners_of hz h5
  have hH : Hyd z (halfRay k θ b z h) (halfPath k θ b z h) a.x a.corners.1 a.corners.2 := ⟨hz, h5, hcor.2.1, hcor.1, hcor.2.2.1⟩
  set c := halfPath k θ b z h with hcd
  set l := a.corners.1 with hl
  set r := a.corners.2 with hr
  have hF : IsConformalBijection (hf c) QH (ext c) := ⟨hH.near.diff, hH.bij⟩
  have hsub := N59_2Fin.ext_sub hH.sub
  have hup : MapsTo (hf c) QH QH := fun w hw => (hF.2.mapsTo hw).1
  have hac : ContinuousOn c.hydroArg H := hH.lift.1.1
  have hgc : ContinuousOn (fun w => θ * chi k - chi k * c.hydroArg w) H := continuousOn_const.sub (continuousOn_const.mul hac)
  have hun : pullAdd hWin (hf c) (fun w => θ * chi k - chi k * c.hydroArg w) h = a.unzipped := by
    have h8 := IGBlueprint.Lib.N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := hf c) (b := fun w => -chi k * c.hydroArg w) hF.1 hF.2.injOn
      hup (continuousOn_const.mul hac) h (θ * chi k)
    have h9 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := hf c) (g := fun w => -chi k * c.hydroArg w)
      (g' := fun w => θ * chi k - chi k * c.hydroArg w) hF.1 hF.2.injOn
      hup (continuousOn_const.mul hac) 0 (-(θ * chi k)) (fun w _ => by ring) h
    rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h9
    rw [h9, ← h8]
    rfl
  have hbv : ∀ (I : Set ℝ) (v : ℝ), (∀ t ∈ I, Tendsto (fun w => hvalue (M h) (hf c w) + (θ * chi k - chi k * c.hydroArg w))
      (𝓝[H] (t : ℂ)) (𝓝 v)) → boundaryValue a.unzipped I v := fun I v hI => by
    rw [← hun]
    exact bv_of_lim (A := (run k θ b z).complement h) (N25_1Fin.outside_le _ _ _ _) hF.1 hF.2.injOn
      (fun w hw => by rw [h3]; exact hsub (hF.2.mapsTo hw)) hgc h2 hI (h1 _ _ _ hH)
  obtain ⟨Λ, hΛ⟩ := hH.near.exists_secArg
  have hS : MapsTo (hf c) QH (H \ c.finiteTrace) := fun y hy => hsub (hF.2.mapsTo hy)
  have hdiag : ∀ {t v : ℝ}, Tendsto (fun y => hvalue (M h) (hf c y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 v) →
      Tendsto (fun w => hvalue (M h) (hf c w) + (θ * chi k - chi k * c.hydroArg w)) (𝓝[H] (t : ℂ)) (𝓝 v) := fun ht => by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [N43_3Fin.Rst.diag_eq hΛ hH.lift.1 hH.lift.2 y hy]; ring
  obtain ⟨a', ha', hR⟩ := value_right hk hH.lnd h4 hH.crn hS hΛ hj
  obtain ⟨b', hb', hL⟩ := value_left hk hH.lnd h4 hH.crn ((hH.tip_iff l).2 (Or.inl rfl)) hS hΛ hj
  obtain ⟨δ, hδ, hO⟩ := out_lim hH hb hreg.2 k θ h6
  have hlr : l < r := hH.lt
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < min (min (r - l) δ) (min (r - a') (b' - l)) from
    lt_min (lt_min (sub_pos.2 hlr) hδ) (lt_min (sub_pos.2 ha') (sub_pos.2 hb')))
  have hε1 := hε'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 := hε'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 := hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hreg, hcor, ε, hε, hε1, fun s => ?_⟩
  have eR : arriveHeight k j .right = -lam k + j * (2 * π * chi k) := by
    show -lam k + (j : ℝ) * period k = _
    rw [show period k = 2 * π * chi k from rfl]
  have eL : arriveHeight k j .left = lam k - 2 * π * chi k + j * (2 * π * chi k) := by
    show lam k - period k + (j : ℝ) * period k = _
    rw [show period k = 2 * π * chi k from rfl]
  cases s with
  | left =>
    refine ⟨hbv _ _ fun t ht => hO t (Or.inl ?_), hbv _ _ fun t ht => ?_⟩
    · have h7 : (-1 : ℝ) * (t - l) ∈ Ioo 0 ε := ht
      constructor <;> linarith [h7.1, h7.2]
    · have h7 : (-1 : ℝ) * (l - t) ∈ Ioo 0 ε := ht
      rw [show arriveHeight a.k j .left = _ from eL]
      exact hdiag (hL t (by constructor <;> linarith [h7.1, h7.2]))
  | right =>
    refine ⟨hbv _ _ fun t ht => hO t (Or.inr ?_), hbv _ _ fun t ht => ?_⟩
    · have h7 : (1 : ℝ) * (t - r) ∈ Ioo 0 ε := ht
      constructor <;> linarith [h7.1, h7.2]
    · have h7 : (1 : ℝ) * (r - t) ∈ Ioo 0 ε := ht
      rw [show arriveHeight a.k j .right = _ from eR]
      exact hdiag (hR t (by constructor <;> linarith [h7.1, h7.2]))

end IGBlueprint.Lib.N62_1Fin
