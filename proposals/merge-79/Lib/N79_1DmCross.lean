import IGBlueprint.Lib.N79_1DkfCrs

/-!
# Node 79.1, `CrossCarries` from three statements

`crossCarries_of` of `N79_1DkfCrs` uses `RemainderFull p true` only where line 1 of both cuts lands in its receiver.
`SecondRemainder` asks only that.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Lib

/-- Line `b` of the field lands in its receiver. -/
def Lands (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (b : Bool) : Prop :=
  ∃ G, I.graphAt p h b G ∧ G.finish ∈ I.receive b

/-- (a) for line 2, asked only where line 1 of both cuts lands in its receiver. -/
def SecondRemainder (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J →
          ∀ Φ, Reads I (A.part 0 T) J Φ →
            Lands p I h false → Lands p J (restrictField J.window h) false →
            (∀ G, I.graphAt p h true G →
              ∃ H, J.graphAt p (restrictField J.window h) true H ∧ Continues I J Φ G H) ∧
            (∀ H, J.graphAt p (restrictField J.window h) true H →
              ∃ G, I.graphAt p h true G ∧ Continues I J Φ G H)

/-- `CrossCarries` from `RemainderFull` for line 1 and `SecondRemainder`. -/
theorem crossCarries_of_three (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (ho : N79_1Ord.OrderedReceived p) (hr0 : RemainderFull p false) (hr1 : SecondRemainder p) : CrossCarries p := by
  have hl : LandingAngle := landingAngle
  intro I good s hsI K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hsI
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK (ae_lineFacts p I lI (ho I good)),
    hr0 I good s hsI K hK, hr1 I good s hsI K hK] with J hprob feq fgrow fI rem0 rem1
  intro hJm hJs hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have goodJ : Good p J := ⟨hJm, hsep, by rw [houter]; exact good.2.2⟩
  have fJ : ∀ᵐ h ∂K J, LineFacts p J (restrictField J.window h) := by
    have base := ae_lineFacts p J (hL J hJm hsep) (ho J goodJ)
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [fib, fI, fJ, rem0 hJm hJs hlaw hsep, rem1 hJm hJs hlaw hsep] with h grown hI hJ hrem0 hrem1
  obtain ⟨A, hA, -, -, -, -, -, T, hT, hstub, halong⟩ := grown
  obtain ⟨Φ, hΦ⟩ := (grownAlong_iff _ _ _).1 halong
  have side0 : Lands p I h false ↔ Lands p J (restrictField J.window h) false := by
    have rem := hrem0 A T hA ⟨hT, hstub, halong⟩ Φ hΦ
    constructor
    · rintro ⟨G, hG, r⟩
      obtain ⟨H, hH, hc⟩ := rem.1 G hG
      exact ⟨H, hH, (receive_iff hl good.1 hJm houter hΦ hG hH hc).2 r⟩
    · rintro ⟨H, hH, r⟩
      obtain ⟨G, hG, hc⟩ := rem.2 H hH
      exact ⟨G, hG, (receive_iff hl good.1 hJm houter hΦ hG hH hc).1 r⟩
  have side1 : Lands p I h false → (Lands p I h true ↔ Lands p J (restrictField J.window h) true) := by
    intro l0
    have rem := hrem1 A T hA ⟨hT, hstub, halong⟩ Φ hΦ l0 (side0.1 l0)
    constructor
    · rintro ⟨G, hG, r⟩
      obtain ⟨H, hH, hc⟩ := rem.1 G hG
      exact ⟨H, hH, (receive_iff hl good.1 hJm houter hΦ hG hH hc).2 r⟩
    · rintro ⟨H, hH, r⟩
      obtain ⟨G, hG, hc⟩ := rem.2 H hH
      exact ⟨G, hG, (receive_iff hl good.1 hJm houter hΦ hG hH hc).1 r⟩
  have mI : 0 < I.modulus := good.1.2.2.2.1
  have mJ : 0 < J.modulus := hJm.2.2.2.1
  rw [crossing_iff p I mI h hI, crossing_iff p J mJ (restrictField J.window h) hJ]
  exact ⟨fun ⟨a, b⟩ => ⟨side0.1 a, (side1 a).1 b⟩, fun ⟨a, b⟩ => ⟨side0.2 a, (side1 (side0.2 a)).2 b⟩⟩

end IGBlueprint.Root79Transport
