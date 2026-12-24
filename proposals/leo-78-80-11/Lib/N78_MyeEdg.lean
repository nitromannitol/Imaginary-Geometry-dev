import IGBlueprint.Lib.N78_MyeWrd
import IGBlueprint.Lib.N78_MyeExt
import IGBlueprint.Lib.N78_MuaExt
import IGBlueprint.Lib.N78_MxsEnd
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MxmTop
import IGBlueprint.Lib.N78_MuaCtt

/-!
# Node 78.1, the means: the boundary values of the held mean on the outer edge

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 2371 to 2435). The open leaf `edge_chamber` is read from `Leaves`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

include H in
/-- The held mean takes the heights of the outer edge. -/
theorem held_takesRight (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) :
    I.takesRight p {w | I.logPoint w ∈ I.region \ F.trace}
      (fun w => heldValue p I A (!j) (value (I.logPoint w)) - AnnularCut.γ p * (I.diskLift w).im -
        chi p.q * I.diskTurn w) := by
  intro y hy hnear
  obtain ⟨n, D, hD, hE, g, hg⟩ := H.edge I hI j F A hA y hnear
  have hT : fullTurn ≠ 0 := by
    have := Real.pi_pos
    unfold fullTurn; positivity
  set y' : ℝ := y - fullTurn * n with hy'
  have hfl : ⌊y' / fullTurn⌋ = ⌊y / fullTurn⌋ - n := by
    rw [show y' / fullTurn = y / fullTurn - n by rw [hy']; field_simp, Int.floor_sub_intCast]
  have hmod : y' - fullTurn * (⌊y' / fullTurn⌋ : ℤ) = y - fullTurn * (⌊y / fullTurn⌋ : ℤ) := by
    rw [hfl, hy']; push_cast; ring
  have hrh : I.rightHeight p y' = I.rightHeight p y + n * p.r := by
    unfold AnnularCut.rightHeight
    simp only [hmod]
    rw [hfl]; push_cast; ring
  obtain ⟨v, hv, hvt⟩ := terminalWord_exists p hp I hI A (!j) hA.1 D hD hE
  obtain ⟨τ, hτ⟩ := chartTurn_terminal I hI A (!j) hA.1 D hD hE
  have lim := terminal_limit p hp I hI A (!j) hA.1 D hD hE v hv τ hτ y' (hmod ▸ hy) g hg
  have hshift : Tendsto (deck (-n)) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
    have e : deck (-n) ((I.modulus : ℂ) + y * Complex.I) = (I.modulus : ℂ) + y' * Complex.I := by
      rw [deck, hy']; push_cast; ring
    rw [← e]
    refine ContinuousWithinAt.tendsto_nhdsWithin ?_ fun w hw => ?_
    · exact (continuous_id.add continuous_const).continuousWithinAt
    · simpa [AnnularCut.openStrip, deck] using hw
  have h := (lim.comp hshift).sub_const ((n : ℝ) * p.r)
  rw [show I.rightHeight p y' - n * p.r = I.rightHeight p y by rw [hrh]; ring] at h
  have hext : Tendsto (fun w => AnnularCut.γ p * (I.edgeExt w - (I.diskLift w).im) - chi p.q * I.diskTurn w)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
    have he := edgeExt_outer I hI y
    have := ((he.1.sub he.2).const_mul (AnnularCut.γ p)).sub
      ((diskTurn_outer I hI y).const_mul (chi p.q))
    simpa using this
  have h' := h.add hext
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hshift.eventually hg, self_mem_nhdsWithin] with w hw hwS
  set w' := deck (-n) w with hw'
  have hw'S : w' ∈ I.openStrip := by simpa [hw', AnnularCut.openStrip, deck] using hwS
  have hww : w = deck n w' := by rw [hw', deck, deck]; push_cast; ring
  have hlp : I.logPoint w' = I.logPoint w := by
    have : Complex.exp (w' - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w' - (I.modulus : ℂ) = (w - I.modulus) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
        rw [hw', deck, fullTurn]; push_cast; ring]
      exact Complex.exp_periodic.int_mul (-n) _
    unfold AnnularCut.logPoint
    rw [this]
  have hval : HeldValueAt p I A (!j) (value (I.logPoint w))
      (v.mean p.q (g w') + chi p.q * τ (g w') - (if (!j) = true then p.d else 0) +
        AnnularCut.γ p * I.edgeExt w') :=
    Or.inl ⟨D, hD, v, Or.inr ⟨hE, hv, hvt⟩, τ, Or.inl hτ, g w', hw.1, w', hw.2.symm, by rw [hlp], rfl⟩
  have hhv : heldValue p I A (!j) (value (I.logPoint w)) = _ :=
    heldValue_unique p hp I hI A (!j) hA.1 _ _ _ (Classical.epsilon_spec ⟨_, hval⟩) hval
  have hdk : I.edgeExt w = I.edgeExt w' + fullTurn * n := by
    conv_lhs => rw [hww]
    exact N78_Mua.ext_deck n hI w'
  have hγ : AnnularCut.γ p * (fullTurn * n) = n * p.r := by
    unfold AnnularCut.γ; field_simp
  simp only [Function.comp, ← hw']
  rw [hhv, hdk, mul_sub, mul_add, hγ]
  ring

end IGBlueprint.Lib.N78_Mye
