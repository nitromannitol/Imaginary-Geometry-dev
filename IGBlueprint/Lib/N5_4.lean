import IGBlueprint.Boundary

/-!
# Node 5.4: a landing in a fixed corridor, the measure-theoretic glue

The printed proof (IG.tex 2177-2218) combines positive probability through four operations:
shrinking the event, transfer through equivalent laws on a success event, a countable exhaustion
of the corridor, and integration over a prefix. This file gives these four steps for `Positive`,
the monotonicity of `ConfinedLanding`, and the final assembly of node 5.4 from the right side and
the reflection step (`n5_4_of_sides`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint

section Positive

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Shrinking the event. -/
theorem positive_mono {μ : Measure Ω} {A A' : Set Ω} (hAA : A ⊆ A') (h : Positive μ A) :
    Positive μ A' := by
  obtain ⟨B, hBm, hBA, hpos⟩ := h
  exact ⟨B, hBm, hBA.trans hAA, hpos⟩

/-- Transfer through absolute continuity (equivalent laws on a success event). -/
theorem positive_of_ac {μ ν : Measure Ω} {A : Set Ω} (h : ν ≪ μ) (hν : Positive ν A) :
    Positive μ A := by
  obtain ⟨B, hBm, hBA, hpos⟩ := hν
  exact ⟨B, hBm, hBA, pos_iff_ne_zero.2 fun h0 => hpos.ne' (h h0)⟩

/-- A positive event of a restriction is positive. -/
theorem positive_of_restrict {μ : Measure Ω} {S A : Set Ω} (h : Positive (μ.restrict S) A) :
    Positive μ A :=
  positive_of_ac Measure.restrict_le_self.absolutelyContinuous h

/-- Countable exhaustion: some member already carries positive probability. -/
theorem positive_of_iUnion {μ : Measure Ω} {C : ℕ → Set Ω} (hC : ∀ n, MeasurableSet (C n))
    (h : Positive μ (⋃ n, C n)) : ∃ n, Positive μ (C n) := by
  obtain ⟨B, -, hB, hpos⟩ := h
  by_contra hn
  push_neg at hn
  have h0 : ∀ n, μ (C n) = 0 := fun n => by
    by_contra hne
    exact hn n ⟨C n, hC n, subset_rfl, pos_iff_ne_zero.2 hne⟩
  have hle := measure_mono (μ := μ) hB
  rw [measure_iUnion_null h0] at hle
  exact lt_irrefl _ (hpos.trans_le hle)

/-- Integration over a prefix: if the conditional probability of a measurable event is
positive on a set of positive mass, the integrated law charges the event. -/
theorem bind_pos {ν : Measure Ω} {κ : Ω → Measure Ω'} {A : Set Ω'} (hA : MeasurableSet A)
    (hκ : Measurable κ) (hpos : ν {ω | 0 < κ ω A} ≠ 0) : 0 < ν.bind κ A := by
  rw [Measure.bind_apply hA hκ.aemeasurable]
  have hf : Measurable fun ω => κ ω A := (Measure.measurable_coe hA).comp hκ
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hf] at h0
  have h1 : ∀ᵐ ω ∂ν, κ ω A = 0 := h0
  apply hpos
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h1)
  have hω' : 0 < κ ω A := hω
  exact hω'.ne'

/-- `Positive` for an integrated law. -/
theorem positive_bind {ν : Measure Ω} {κ : Ω → Measure Ω'} {A : Set Ω'} (hκ : Measurable κ)
    (B : Set Ω') (hB : MeasurableSet B) (hBA : B ⊆ A) (hpos : ν {ω | 0 < κ ω B} ≠ 0) :
    Positive (ν.bind κ) A :=
  ⟨B, hB, hBA, bind_pos hB hκ hpos⟩

end Positive

/-- `ConfinedLanding` is monotone in the receiving set, the tube and the launch neighborhood,
and antitone in the extra requirement. -/
theorem confinedLanding_mono {c : Curve} {J J' : Set ℝ} {T T' U U' : Region} {d d' : Prop}
    (hJ : J ⊆ J') (hT : T ⊆ T') (hU : U ⊆ U') (hd : d' → d)
    (h : ConfinedLanding c J T U d) : ConfinedLanding c J' T' U' d' := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := h
  exact ⟨t, ht, Set.image_mono hJ h1, h2.trans hT, fun a ha hn => hU (h3 a ha hn),
    fun hd' => h4 (hd hd')⟩

/-- The conclusion of node 5.4 for one word and one side, for all corridors. -/
def FixedCorridor (k : ℝ) (w : Word) (s : Side) : Prop :=
  ∀ (J : Set ℝ) (r : ℝ), OpenReading w s J r → Disjoint J w.marks →
    r ∈ Ioo (crit k) (avoid k) →
    ∀ a : Curve, Crosscut half a → a.start = pt 0 → a.finish ∈ realPt '' J →
      ∀ T U : Region, IsOpen T → a.trace ⊆ T → U ∈ 𝓝 (pt 0) →
        Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)}

/-- A larger tube and launch neighborhood only help: it suffices to treat small ones. -/
theorem fixedCorridor_of_small {k : ℝ} {w : Word} {s : Side}
    (h : ∀ (J : Set ℝ) (r : ℝ), OpenReading w s J r → Disjoint J w.marks →
      r ∈ Ioo (crit k) (avoid k) →
      ∀ a : Curve, Crosscut half a → a.start = pt 0 → a.finish ∈ realPt '' J →
        ∀ T U : Region, IsOpen T → a.trace ⊆ T → U ∈ 𝓝 (pt 0) → IsOpen U →
          Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)}) :
    FixedCorridor k w s := by
  intro J r hJ hj hr a ha h0 h1 T U hT ht hU
  obtain ⟨U', hU'U, hU'o, hU'0⟩ := mem_nhds_iff.1 hU
  refine positive_mono (fun c hc => ?_)
    (h J r hJ hj hr a ha h0 h1 T U' hT ht (hU'o.mem_nhds hU'0) hU'o)
  exact confinedLanding_mono subset_rfl subset_rfl hU'U id hc

/-- **Assembly of node 5.4** from the right side and the reflection step. -/
theorem n5_4_of_sides
    (hright : ∀ k w, flowing k → w.ready → FixedCorridor k w .right)
    (hswap : ∀ w : Word, w.ready → w.swap.ready)
    (hmirror : ∀ k w, flowing k → w.ready → FixedCorridor k w.swap .right →
      FixedCorridor k w .left)
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready) (s : Side) : FixedCorridor k w s := by
  cases s with
  | left => exact hmirror k w hk hw (hright k w.swap hk (hswap w hw))
  | right => exact hright k w hk hw

end IGBlueprint.Lib.N5_4
