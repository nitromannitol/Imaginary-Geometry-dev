import IGBlueprint.Lib.N62_5FinSep
import IGBlueprint.Lib.N62_5FinAsm

/-!
# Node 62.5: what holds at almost every regular landing

`Core a m`: the chart, the slit, the mean `m` of the field given the ray in the slit, and the boundary values of the unzipped field on the
two banks. `ae_core`: it holds at almost every regular landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_1Fin (ae_good bv_of_lim)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

/-- The unzipped field is one pull-back. -/
theorem unz_eq {a : Arrival} {l r : ℝ} (hH : Hyd a.z a.ray a.stem a.x l r) :
    a.unzipped = pullAdd hWin (hf a.stem) (fun w => a.θ * chi a.k - chi a.k * a.stem.hydroArg w) a.h := by
  have hF : IsConformalBijection (hf a.stem) QH (ext a.stem) := ⟨hH.near.diff, hH.bij⟩
  have hup : MapsTo (hf a.stem) QH QH := fun w hw => (hF.2.mapsTo hw).1
  have hac : ContinuousOn a.stem.hydroArg H := hH.lift.1.1
  have h8 := IGBlueprint.Lib.N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := hf a.stem) (b := fun w => -chi a.k * a.stem.hydroArg w)
    hF.1 hF.2.injOn hup (continuousOn_const.mul hac) a.h (a.θ * chi a.k)
  have h9 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := hf a.stem) (g := fun w => -chi a.k * a.stem.hydroArg w)
    (g' := fun w => a.θ * chi a.k - chi a.k * a.stem.hydroArg w) hF.1 hF.2.injOn
    hup (continuousOn_const.mul hac) 0 (-(a.θ * chi a.k)) (fun w _ => by ring) a.h
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h9
  rw [h9, ← h8]
  rfl

/-- What holds at a regular landing. -/
structure Core (a : Arrival) (m : ℂ → ℝ) : Prop where
  hyd : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2
  slit : Slit a.stem a.z a.x a.port a.seam
  term : (pas a).terminalIndex a.x a.index
  mean : ∀ v ∈ H, m (hf a.stem v) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg v) = a.slitData.mean v
  west : boundaryValue a.unzipped (Ioo a.corners.1 a.seam) (arriveHeight a.k a.index .left)
  east : boundaryValue a.unzipped (Ioo a.seam a.corners.2) (arriveHeight a.k a.index .right)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- Almost surely a regular landing point has a terminal index. -/
theorem ae_term (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, let a : Arrival := ⟨k, θ, b, z, h⟩
    a.regularHit → (pas a).terminalIndex a.x a.index := by
  filter_upwards [N62_1Fin.markStep (θ := θ) hk hb hz, indexStep k θ b z hk hb hz,
    N43_3Fin.ae_gap (θ := θ) N27_6Fin.geometry N27_6Fin.overshoot hk hb hz,
    landStep N31_2Fin.n31_2 k θ b z hk hb hz, ae_fine_half (θ := θ) hk hb hz] with h h1 h2 h3 ⟨q, hq, hl⟩ hf a hreg
  have hqx : q = realPt a.x := by
    have h4 : (Ray.limitPath hWin z (halfRay k θ b z h)).finish = q := (closeStep z _ q hz hf hq hl).2.1
    exact h4.symm.trans hreg.1.2.2
  have h5 := h3 a.x (by simpa using hreg.2) (hqx ▸ hl)
  obtain ⟨d, ⟨j, hj, hd⟩, hw⟩ := h5 .left
  have hm : a.marked j := h1 j hreg hj
  have hex : a.marked a.index := Classical.epsilon_spec ⟨j, hm⟩
  have hi : a.index = j := h2 a.index j hex hj
  rw [hi]; exact hj

/-- **The core.** -/
theorem ae_core (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∃ M : HField → HField,
    GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (fun h => H \ (halfPath k θ b z h).finiteTrace) ∧
    (∀ᵐ h ∂b.law, HarmonicDist (M h) (H \ (halfPath k θ b z h).finiteTrace)) ∧
    ∀ᵐ h ∂b.law, (⟨k, θ, b, z, h⟩ : Arrival).regularHit → Core ⟨k, θ, b, z, h⟩ (hvalue (M h)) := by
  obtain ⟨M, hg, hMh, hSM, hC⟩ := exists_mean (θ := θ) hk hb hz
  have hco := ae_complement (θ := θ) hk hb hz
  have hh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (H \ (halfPath k θ b z h).finiteTrace) := by
    filter_upwards [hMh, hco] with h h1 h2 using h2 ▸ h1
  refine ⟨M, N26_1Fin.greenGiven_congr hg (ae_of_all _ fun _ => rfl) hco, hh, ?_⟩
  filter_upwards [ae_good hk hb hz hg, hMh, hh, hco, ae_bnk hk hb hz hMh hC, ae_wlk (θ := θ) hk hb hz, ae_line hk hb hz hSM,
    ae_grow hk hb hz hg hMh, ae_term (θ := θ) hk hb hz, N62_1Fin.jumps (θ := θ) hk hb hz, ae_pl (θ := θ) hk hb hz]
    with h h1 h2 h2' h3 h4 ⟨q, h5⟩ h6 h7 h8 h9 h10 hreg
  set a : Arrival := ⟨k, θ, b, z, h⟩ with ha
  have hj := h9 hreg
  have hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2 := hyd_of hz h5 hreg hj.1.2.1
  obtain ⟨p, hp, hB, huq⟩ := seamStep _ _ _ _ _ _ hH h10
  have hs : a.atSeam a.seam := Classical.epsilon_spec ⟨p, hp⟩
  have hpe : a.seam = p := huq _ hs
  rw [← hpe] at hB
  have S : Slit a.stem a.z a.x a.port a.seam := N62_7Fin.slitStep _ hz hreg hj hs
  have hterm := h8 hreg
  have hharm : Harmonic (H \ a.stem.finiteTrace) (hvalue (M h)) :=
    (N30_2Fin.HD.value (U := hWin) (N1_1.isOpen_H.sdiff (N9_8.isClosed_finiteTrace _)) sdiff_subset h2').1
  have hF : IsConformalBijection (hf a.stem) QH (ext a.stem) := ⟨hH.near.diff, hH.bij⟩
  have hsub := N59_2Fin.ext_sub hH.sub
  have hgc : ContinuousOn (fun w => a.θ * chi a.k - chi a.k * a.stem.hydroArg w) H :=
    continuousOn_const.sub (continuousOn_const.mul hH.lift.1.1)
  have hbv : ∀ s, boundaryValue a.unzipped (bankOf a.corners.1 a.corners.2 a.seam s) (arriveHeight a.k a.index s) := fun s => by
    rw [unz_eq hH]
    exact bv_of_lim (A := (run k θ b z).complement h) (N25_1Fin.outside_le _ _ _ _) hF.1 hF.2.injOn
      (fun w hw => by rw [h3]; exact hsub (hF.2.mapsTo hw)) hgc h2 (fun t ht => bank_lim hk S hH hB h4 hterm s ht) (h1 _ _ _ hH)
  exact ⟨hH, S, hterm, mean_slit hk hb S hH hB h4 hterm h6 h7 hharm, hbv .left, hbv .right⟩

end IGBlueprint.Lib.N62_5Fin
