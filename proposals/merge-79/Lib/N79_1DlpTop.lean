import IGBlueprint.Lib.N79_1DlpHit
import IGBlueprint.Lib.N79_1DlpPkt

/-!
# Node 79.1, second line: the change of coordinates in a pocket

`pocketTransfer`, `pocketTransferLow`: the statements `Root79Line2.PocketTransfer`, `Root79Line2.PocketTransferLow` in their words. The given half-plane
field `g` is not used: for almost every field of `I` there is one for the same datum whose second line also follows the pocket (`ae_pokUp`, `ae_pokLow`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail IGBlueprint.Root79Line2 IGBlueprint.Root79Transport
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1RingEdge

variable {p : PairParameters}

theorem arcs_ae (hp : p.good) {I : AnnularCut} (hI : Good p I) : ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A → Arcs p I A :=
  Line2Contacts.lineOneArcT p hp I hI

/-- The grown cut has the outer datum of `I`. -/
theorem outer_ae (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) {I : AnnularCut} (good : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus)
    {K : AnnularCut → Measure (Fld I.window)} (hK : Given (I.gaussian p) (I.unselectedGrowth p s) id K) :
    ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.outer = I.outer := by
  have grows : I.grows p s (I.unselectedGrowth p s) := (hL I good.1 good.2.1).2.2.2.2.2 s hs
  have : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1] with J hprob feq fgrow
  have := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  obtain ⟨h, A, -, hc⟩ := fib.exists
  exact hc.1

/-- The cut is grown (`Grown`). -/
theorem grown_of {I J : AnnularCut} {h : Fld I.window} {A : Curve} {T : ℝ} {Φ : ℂ → ℂ} (hI : Good p I) (hm : J.marked) (hs : J.separated)
    (hA : I.lineBefore p h false A) (hG : GrownAt I A T J) (hR : Reads I (A.part 0 T) J Φ) (ho : J.outer = I.outer) : Grown I J A T Φ :=
  ⟨hI.1, hI.2.1, hm, hs, ho, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hG.1, hG.2.1, hR⟩

theorem pocketTransfer (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : PocketTransfer p := by
  intro U hUm hFull I good s hs K hKg
  filter_upwards [outer_ae hL good hs hKg, ae_ae_of_given hKg (ae_pokUp p hp I good.1 U hUm hFull), ae_ae_of_given hKg (arcs_ae hp good)] with J e0 e1 e2
  intro hm hs' hlaw hsep
  have houter := e0
  filter_upwards [e1, e2] with h f1 f2
  intro A T hA hG Φ hΦ _ _ Φc hc hne hre hfirst _ B hB C hC c ε ok c' ε' x tp hat _ _ _ _
  obtain ⟨hX, hΦt, hx, htp, one, ⟨q₀, hq₀, free⟩, ⟨t, ht, et, Es, a, b, ha, hat', htb, hb, sub⟩, two⟩ := hat
  obtain ⟨g, hres, lines, g₂, g₁, past, pock⟩ := f1 c' ε' x hX
  have l1 := lines false
  have l2 := lines true
  rw [line_edge, field_zero hp] at l1
  rw [line_edge] at l2
  rw [l1] at one free Es sub
  rw [l2] at two
  have k := f2 A hA
  have G := grown_of good hm hsep hA hG hΦ houter
  have him : tp ∈ Ioo I.driver (I.driver + fullTurn) := by
    have h1 : (Φc ((J.force:ℂ)*Complex.I)).im = tp := by rw [hΦt]; simp
    exact h1 ▸ hfirst
  obtain ⟨hF, H⟩ := hit_up good hm hsep G.line k hG hΦ hc hne hΦt him ht et
  obtain ⟨θ, θc, θm, θI, θr⟩ := clock_of_subarc hA.1 Es ha (hat'.trans htb) hb sub
  obtain ⟨hε0, hε2, hxc, -, -⟩ := id hX.1
  refine finish (σ := .left) G hc h ok hε2 hxc htp hΦt hres g₁ g₂ past (by simp only [Side.sign]; linarith) H one
    ⟨q₀, by simp only [Side.sign]; linarith, fun u h1 h2 => free u ?_⟩ ⟨a, b, θ, hat', htb, θc, θm, θI, fun u hu => ?_⟩ two hB.1 hC
    (fun q hq => pock q (by simp only [Side.sign] at hq; linarith)) (fun P v E hs hread => open_up hp good.2.1 hsep ok hε0 hF him.2 hx htp E hs hread)
  · simp only [Side.sign] at h1 h2; exact ⟨by linarith, by linarith⟩
  · refine (θr u hu).trans ?_
    rw [Int.cast_zero, zero_mul, add_zero]
    exact (line_val good.1 G.line.2.2.2).1 u ⟨ha.trans hu.1, hu.2.trans hb⟩

theorem pocketTransferLow (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : PocketTransferLow p := by
  intro U hUm hFull I good s hs K hKg
  filter_upwards [outer_ae hL good hs hKg, ae_ae_of_given hKg (ae_pokLow p hp I good.1 U hUm hFull), ae_ae_of_given hKg (arcs_ae hp good)] with J e0 e1 e2
  intro hm hs' hlaw hsep
  have houter := e0
  filter_upwards [e1, e2] with h f1 f2
  intro A T hA hG Φ hΦ _ _ Φc hc hne hre hfirst _ B hB C hC c ε ok c' ε' x tp hat _ _ _ _
  obtain ⟨hX, hΦt, hx, htp, one, ⟨q₀, hq₀, free⟩, ⟨t, ht, et, Es, a, b, ha, hat', htb, hb, θ, θc, θm, θI, θr⟩, two⟩ := hat
  obtain ⟨g, hres, ⟨l1, l2⟩, g₁, g₂, past, pock⟩ := f1 c' ε' x hX
  rw [line_edge] at l1 l2
  rw [field_low hp] at g₂ past
  rw [l1] at one free θr
  rw [l2] at two
  have k := f2 A hA
  have G := grown_of good hm hsep hA hG hΦ houter
  have him : tp ∈ Ioo I.driver (I.driver + fullTurn) := by
    have h1 : (Φc ((J.force:ℂ)*Complex.I)).im = tp := by rw [hΦt]; simp
    exact h1 ▸ hfirst
  obtain ⟨hF, H⟩ := hit_low good hm hsep G.line k hG hΦ hc hne hΦt him ht et
  obtain ⟨hε0, hε2, hxc, -, -⟩ := id hX.1
  refine finish (σ := .right) G hc h ok hε2 hxc htp hΦt hres g₁ g₂ past (by simp only [Side.sign]; linarith) H one
    ⟨q₀, by simp only [Side.sign]; linarith, fun u h1 h2 => free u ?_⟩ ⟨a, b, θ, hat', htb, θc, θm, θI, fun u hu => ?_⟩ two hB.1 hC
    (fun q hq => ?_) (fun P v E hs hread => open_low hp good.2.1 hsep ok hε0 him.1 hF hx htp E hs hread)
  · simp only [Side.sign] at h1 h2; exact ⟨by linarith, by linarith⟩
  · refine (θr u hu).trans ?_
    refine (congrArg (atInfinity (deck 1)) ((line_val good.1 G.line.2.2.2).1 u ⟨ha.trans hu.1, hu.2.trans hb⟩)).trans ?_
    show pt (deck 1 (value (A.run u))) = pt (value (A.run u) + _)
    congr 1
    unfold deck τ fullTurn; push_cast; ring
  · have := pock q (by simp only [Side.sign] at hq; linarith)
    rwa [field_low hp] at this

end IGBlueprint.Lib.N79_1Dlp
