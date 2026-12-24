import IGBlueprint.Lib.N79_1DlnGlu
import IGBlueprint.Lib.N79_1DlnReg
import IGBlueprint.Lib.N79_1SndEnd
import IGBlueprint.Lib.N79_1DkfLin
import IGBlueprint.Lib.N79_1HitStepRoot

/-!
# 79.1, step L3: `TailNest` for a separated cut

`TailNestSep` has the words of `Root79Line2.TailNest` with `J₁.separated →` added: for a cut of a fixed level nothing is
known here without it. `tailNestSep` proves it. `tailNest_of_separated` gives the words without it from the statement
that the cut of each fixed level is separated for almost every field.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dln

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
  IGBlueprint.Root79XCover IGBlueprint.Root79TailDeep
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- `Root79Line2.TailNest`, for a separated earlier cut. -/
def TailNestSep (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p univ I h x₁ J₁ Φ₁ → CutOf p univ I h x J Φc →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ → J₁.separated →
      ∀ B C₁ B' C, I.lineBefore p h true B → IsStoppedTail I J₁ Φ₁ B C₁ → I.lineBefore p h true B' →
        IsStoppedTail I J Φc B' C →
        ∃ C₂, IsStoppedTail I J₁ Φ₁ B' C₂ ∧ ∀ E : Curve, (∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₁.part 0 b).subarc E) →
          ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₂.part 0 b).subarc E

/-- The time at which a stopped line ends on a longer curve is positive. -/
theorem stop_pos {G A : Curve} (hA : A.Simple) (h : A.Prefix G) : ∃ σ ∈ Ioc (0 : ℝ) 1, G.part 0 σ = A := by
  obtain ⟨σ, hσ, e⟩ := h
  refine ⟨σ, ⟨hσ.1.lt_of_ne fun h0 => ?_, hσ.2⟩, e⟩
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine zero_ne_one (hA z o ?_)
  rw [← e, N1_1.part_run G hσ z, N1_1.part_run G hσ o, ← h0, zero_mul, zero_mul]

theorem tailNestSep (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : TailNestSep p := by
  have hO : IGBlueprint.Root79Transport.OrderedReceived p := IGBlueprint.Lib.N79_1.orderedReceived p hp hL
  have hS : StoppedContinues p := IGBlueprint.Root79StoppedParts.stoppedContinues_of_four p hp hL
    (IGBlueprint.Lib.N79_1RulWtr.thinStep_of_near IGBlueprint.Lib.N79_1RulCal.calNear)
    (IGBlueprint.Lib.N79_1RulNul.copyStep_of_meet IGBlueprint.Lib.N79_1.copyMeetStep)
    IGBlueprint.Lib.N79_1RulMrk.markStep
    (fun _ _ hp' hI s _ hQ => IGBlueprint.Lib.N79_1RulSty.line_off hp' hI s hQ)
  have hX : XCoverFin := xcoverFin_of IGBlueprint.Root79Pass.passForce IGBlueprint.Root79Stays.staysImage
    IGBlueprint.Root79XCover.forceOnPiece
  have hP : PocketBefore := pocketBefore_of IGBlueprint.Root79Pass.passForce
  intro I good x x₁ hx0 hxx hx1
  have lI := hL I good.1 good.2.1
  have g1 : I.grows p x₁ (I.unselectedGrowth p x₁) := lI.2.2.2.2.2 x₁ ⟨hx0.trans hxx, hx1⟩
  have g0 : I.grows p x (I.unselectedGrowth p x) := lI.2.2.2.2.2 x ⟨hx0, hxx.trans hx1⟩
  filter_upwards [lI.2.2.1, hO I good, hS I good, g1.2.1, g0.2.1, IGBlueprint.Lib.N79_1Dkf.nested p hp I good.1 good.2.1,
    IGBlueprint.Lib.N79_1Dkf.linesNested p I hp good.1 good.2.1 true] with h pre ord con in1 in0 nest1 nest2
  intro l0 J₁ Φ₁ J Φc Ψ c₁ c _ _ hsep B C₁ B' C hB hC₁ hB' hC
  obtain ⟨e₁, -, o₁, m₁, A₁, T₁, Φ, hA₁, hg₁, hΦ, hc₁⟩ := c₁
  obtain ⟨e, -, o, m, A, T, Φ', hA, hg, hΦ', hc⟩ := c
  have hm₁ : J₁.marked := by
    obtain ⟨_, -, hh⟩ := in1
    rw [e₁]; exact hh.2.1
  have hm : J.marked := by
    obtain ⟨_, -, hh⟩ := in0
    rw [e]; exact hh.2.1
  have ld : ∀ X, I.lineBefore p h false X → LineData I X := fun X hX => ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1⟩
  have grown : Grown I J₁ A₁ T₁ Φ := ⟨good.1, good.2.1, hm₁, hsep, o₁, ld _ hA₁, hg₁.1, hg₁.2.1, hΦ⟩
  have sub : J.region ⊆ J₁.region := region_sub good.1 hm₁ hm o₁ o (ld _ hA₁) (ld _ hA) hg₁.1 hg.1 hg₁.2.1 hg.2.1
    (nest1 A₁ A hA₁ hA) (by rw [m, m₁]; exact hxx)
  obtain ⟨G0, hG0, hrec⟩ := l0
  have A10 : A₁.Prefix G0 := pre false A₁ G0 hA₁ hG0
  -- the longer one of the two stopped lines, continued to the outer edge
  have full : ∀ L, I.lineBefore p h true L → ∃ G : Curve, L.Prefix G ∧ G.Simple ∧ G.start = I.start true ∧
      G.finish ∈ I.oneEdge ∧ G.firstTime I.oneEdge = 1 ∧ G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ I.ordered (G0, G) := by
    intro L hL'
    by_cases hC : ∃ C, I.graphAt p h true C
    · obtain ⟨C, hC⟩ := hC
      exact ⟨C, pre true L C hL' hC, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1,
        ord G0 C hG0 hC (Or.inl hrec)⟩
    · exact con G0 L hG0 hrec hL' (not_exists.1 hC)
  have both : ∃ G : Curve, B.Prefix G ∧ B'.Prefix G ∧ G.Simple ∧ G.start = I.start true ∧
      G.finish ∈ I.oneEdge ∧ G.firstTime I.oneEdge = 1 ∧ G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ I.ordered (G0, G) := by
    rcases nest2 B B' hB hB' with n | n
    · obtain ⟨G, q, r⟩ := full B' hB'
      exact ⟨G, IGBlueprint.Lib.StrongMarkov.prefix_trans n q, q, r⟩
    · obtain ⟨G, q, r⟩ := full B hB
      exact ⟨G, q, IGBlueprint.Lib.StrongMarkov.prefix_trans n q, r⟩
  obtain ⟨G, BG, BG', Gs, Gst, Gf, Gfirst, Gtr, hord⟩ := both
  have second : Second I A₁ G := ⟨Gs, Gst, Gf, Gfirst, Gtr, G0, A10, hord⟩
  obtain ⟨T₀, hT₀, eT, l, lc, -, hl⟩ := tail_at_fin IGBlueprint.Root79XCover.xsideFin hX grown second hc₁ A10 hord
    (lineFinite_of hG0.2.2.2.2.1)
  obtain ⟨σ, hσ, rfl⟩ := stop_pos hB.1 BG
  obtain ⟨σ', hσ', rfl⟩ := stop_pos hB'.1 BG'
  have mJ : 0 < J.modulus := hm.2.2.2.1
  -- the end of the second line is in the region of the later cut
  have inR : I.logPoint (value (G.run σ')) ∈ J₁.region := by
    obtain ⟨⟨τ, hτ, eC⟩, -, -, ⟨w, hw, ew⟩, Ct⟩ := hC
    obtain ⟨θ, hθ, eθ⟩ := clock_of_tail Gs hσ' hτ ((cont_read hc).mono (Ct.trans (strip_base_closed J mJ))) eC
    have h1 := eθ 1 (right_mem_Icc.2 zero_le_one)
    rw [hθ.one (by nlinarith [hσ'.1, hτ.2])] at h1
    have ew' : C.run 1 = pt w := ew.symm
    rw [ew'] at h1
    have h2 : G.run σ' = pt (Φc w) := h1.symm
    rw [h2]
    show I.logPoint (Φc w) ∈ _
    rw [hc.comm w ⟨hw.1.le, hw.2.le⟩]
    exact sub ((strip_facts J hm).mem w hw)
  have past : T₀ < σ' := by
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h1 | h1
    · exact hP I J₁ A₁ G0 G T₁ Φ Φ₁ grown hc₁ second A10 hord hG0.1 hG0.2.1 hG0.2.2.1 hG0.2.2.2.2.1 T₀ hT₀ eT σ'
        ⟨hσ'.1.le, h1⟩ inR
    · rw [h1, eT] at inR
      have r0 : ((J₁.force : ℂ) * Complex.I).re = 0 := by simp
      have cl : (J₁.force : ℂ) * Complex.I ∈ closedStrip J₁.modulus := by
        show ((J₁.force : ℂ) * Complex.I).re ∈ Icc 0 J₁.modulus
        rw [r0]; exact ⟨le_rfl, hm₁.2.2.2.1.le⟩
      have inR' : I.logPoint (Φ₁ (J₁.force * Complex.I)) ∈ J₁.region := inR
      rw [hc₁.comm _ cl] at inR'
      exact inR'.2 fun h2 => connectedComponentIn_subset _ _ h2 ((strip_facts J₁ hm₁).edge _ r0)
  have low : ∀ t ∈ Icc (0 : ℝ) σ', (value (G.run t)).re ≠ I.modulus := by
    intro t ht
    have tv : t / σ' ∈ unitInterval := ⟨div_nonneg ht.1 hσ'.1.le, (div_le_one hσ'.1).2 ht.2⟩
    have mem : (G.part 0 σ').run (t / σ') ∈ (G.part 0 σ').trace := mem_image_of_mem _ tv
    rw [N1_1.part_run G ⟨hσ'.1.le, hσ'.2⟩ tv, mul_div_cancel₀ _ hσ'.1.ne'] at mem
    rcases hB'.2.2.2.1 mem with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · rw [← ev]; exact hv.2.ne
    · rw [← ev]
      show v.re ≠ _
      rw [show v.re = 0 from hv]; exact good.1.2.2.2.1.ne
  exact glue good.1 hm₁ o₁ ⟨hΦ.1, hΦ.2.1⟩ hc₁ Gs hT₀.1 eT lc hl hσ hσ' past low inR hC₁

/-- The words of the other group, if the cut of a fixed level is separated for almost every field. -/
theorem tailNest_of_separated (p : PairParameters) (hN : TailNestSep p)
    (hs : ∀ I : AnnularCut, Good p I → ∀ x ∈ Ioo 0 I.modulus, ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p x h).separated) :
    TailNest p := by
  intro I good x x₁ hx0 hxx hx1
  filter_upwards [hN I good x x₁ hx0 hxx hx1, hs I good x₁ ⟨hx0.trans hxx, hx1⟩] with h a b
  intro l J₁ Φ₁ J Φc Ψ c₁ c bt ez
  exact a l J₁ Φ₁ J Φc Ψ c₁ c bt ez (by rw [c₁.1]; exact b)

end IGBlueprint.Lib.N79_1Dln
