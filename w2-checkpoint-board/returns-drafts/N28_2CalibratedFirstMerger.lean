import IGBlueprint.Lib.N28_2WallSectorTurn
import IGBlueprint.Lib.N28_2WallGapCalibration
import IGBlueprint.Lib.N28_2TrialMerger

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The exact constant-wall terminal integer and the actual
receiver's real forward bank calibration give zero signed gap
through the common physical flattening. The upper-half-plane
trial approaches the same receiver access from its chosen side. -/
theorem signed_zero_of_wall_calibration {a b : Passage} {s t k r : ℝ} (hr : 0<r)
    (hPair : a.pairedAt b s t) (hOffset : a.offset=b.offset)
    {F : Flattening} (hF : F.straight a s) {f : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hc : ContinuousOn f (closure (halfDisk r))) (hi : InjOn f (closure (halfDisk r)))
    (hL : PairLift (closure (halfDisk r)) f L) (hMeet : f 0=a.pos s)
    (e : Side)
    (hSide : ∀ z∈halfDisk r,0< -e.sign*(F.F (f z)).im)
    (hClosedSide : ∀ z∈closure (halfDisk r),0≤ -e.sign*(F.F (f z)).im)
    (w : ℝ→ℝ) (v : ℝ→ℂ)
    (hForward : ∀ᶠ u in 𝓝[>] s,
      (w u:ℂ)∈closure (halfDisk r) ∧ w u∈e.opp.ray ∧ f (w u)=a.pos u ∧
      a.arg s u-L 0 (w u)=e.select 0 π)
    (hIncoming : ∀ᶠ u in 𝓝[<] t,
      v u∈halfDisk r ∧ f (v u)=b.pos u ∧
      b.arg u t-L (v u) 0=(-v u).arg+(e.select (0:ℤ) 1:ℝ)*fullTurn) :
    a.signed b k s t e 0 := by
  have hIn : ∀ᶠ u in 𝓝[<] t,0<F.height e b u := by
    filter_upwards [hIncoming] with u hu
    unfold Flattening.height
    rw [←hu.2.1]
    exact hSide _ hu.1
  obtain ⟨m,n,hBranch⟩ := strict_contact_branches hPair hF hIn
  obtain ⟨hPL,h0,N,hN,hMono,hReal⟩ := hF
  have hF0 : F.F (f 0)=0 := by rw [hMeet];exact h0
  have hsN : s∈N := mem_of_mem_nhds hN
  obtain ⟨u,hu,hU,hUn,hUm⟩ :=
    (hForward.and ((mem_nhdsWithin_of_mem_nhds hN).and (self_mem_nhdsWithin.and hBranch.1))).exists
  obtain ⟨q,hq,hQ⟩ := (hIncoming.and hBranch.2).exists
  have hEast : 0<(F.F (f (w u))).re := by
    rw [hu.2.2.1]
    simpa [h0] using hMono hsN hU hUn
  have hWest : (F.F (f (w u))).im=0 := by
    rw [hu.2.2.1]
    exact hReal u hU
  have hTurn := wall_sector_turn hr hc hi hL hPL hF0 e hSide hClosedSide
    hu.1 hu.2.1 hEast hWest (v q) hq.1
  have hContact : f 0=b.pos t := hMeet.trans hPair.2.2
  have hA : F.angle a s u=L 0 (w u)+F.L (f 0) (f (w u))+e.select 0 π := by
    unfold Flattening.angle
    rw [←hMeet,←hu.2.2.1]
    linarith [hu.2.2.2]
  have hB : F.angle b q t-Flattening.halfArg e (-F.F (b.pos q))=
      L 0 (w u)+F.L (f 0) (f (w u))-e.select 0 π+(e.select (0:ℤ) 1:ℝ)*fullTurn := by
    unfold Flattening.angle
    rw [←hq.2.1,←hContact]
    linarith [hTurn,hq.2.2]
  have hEqual : F.angle b q t-Flattening.halfArg e (-F.F (b.pos q))=F.angle a s u := by
    rw [hA,hB]
    cases e <;> simp [Side.select,fullTurn] <;> ring
  rw [hUm,hQ] at hEqual
  have hTurnNe : fullTurn≠0 := by unfold fullTurn;positivity
  have hmn : n=m := by
    exact_mod_cast (mul_left_cancel₀ hTurnNe (by linarith : fullTurn*(n:ℝ)=fullTurn*(m:ℝ)))
  refine ⟨hPair,F,⟨hPL,h0,N,hN,hMono,hReal⟩,
    ⟨hIn.mono fun _ hu=>hu.le,hIn.frequently⟩,m,n,hBranch,?_⟩
  simp [hmn,hOffset]

/-- A first contact with the common two-visit LocalRule therefore
merges at zero gap. -/
theorem first_contact_merges_of_wall_calibration {a b : Passage} {s t T k : ℝ} {e : Side}
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hFirst : a.firstAt b T s t) (hZero : a.signed b k s t e 0)
    {O : Window} {h : Fld O} {A : GatePair→Set HField}
    (hRule : a.freshAt b s t → LocalRule k A h a b s t) :
    a.matchedOut b k s t :=
  trial_contact_merges ha hb hia hib hFirst hZero hRule

end IGBlueprint.Lib.N28_2
