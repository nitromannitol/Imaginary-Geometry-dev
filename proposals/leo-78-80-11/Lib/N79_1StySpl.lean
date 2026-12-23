import IGBlueprint.Lib.N79_1StyRot
import IGBlueprint.Lib.N79_1TrwBas

/-!
# Second line of node 79.1: `HostStepAt s₀` from `JoinRootAt s₀` and `CopyRootAt s₀`

The texts and the proof of `N79_1FedRtdSpl` for the line `s₀`; `TowardAt` looks from the start `N79_1Trw.strt I s₀` of this line (first line: `I.driver`, second line: `I.force`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRtd
open IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine)
open IGBlueprint.Lib.N79_1RulBas (lowAngle Fits Along near_sides back)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N24_2Fin (pd measurable_pd)
open InteractingSLE (seedRayClosure)
open InteractingSLE.Supp9B (leftSide rightSide compl_seedRayClosure_eq)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- The height `y` is on the side of the start of the line `s₀`, seen from the height `q`. The second line starts at `I.force`, not at `I.driver`. -/
def TowardAt (s₀ : Bool) (I : AnnularCut) (q y : ℝ) : Prop := (strt I s₀ < q ∧ y < q) ∨ (q < strt I s₀ ∧ q < y)

/-- For almost every point of the common space, `T` holds at each repeated contact in the half disc `c ε`. The contact is at the height `q`. -/
def AtRootsAt (s₀ : Bool) (T : (p : PairParameters) → (I : AnnularCut) → (c ε : ℚ) → HField → (A E : Curve) → (t τ q : ℝ) → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), CoupledAt s₀ p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLineAt I x (pd ω.1).1 s₀ A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeatAt s₀ p I x h A c ε y a t τ → ∀ q : ℝ, value (A.run t) = q * Complex.I → T p I c ε ω.2 A (I.edgeLine p s₀ c ε y h) t τ q

/-- **Part (two lines of one field with the same angle): the lines from near roots join the line of the edge before the contact.** The line of the edge does not end there. -/
def JoinRootAt (s₀ : Bool) : Prop := AtRootsAt s₀ fun p I c ε g A E t τ q => τ < 1 ∧ ∃ δ > 0, ∀ y : ℚ, |(y : ℝ) - q| < δ →
  ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) 0).ready ∧ (TowardAt s₀ I q y →
    ∃ τ' ∈ Ioo (0:ℝ) 1, A.run t = rot (((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).run τ') ∧
      (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace) ∧
      ∃ O ∈ 𝓝 (A.run t), rot '' ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace ∩ O ⊆ E.trace)

/-- **Part (lines of one field with the angles of the turns): the outermost earlier turn.** `k` is the number of turns of the outermost earlier contact. -/
def CopyRootAt (s₀ : Bool) : Prop := AtRootsAt s₀ fun p I c ε g A _ t _ q => ∀ δ > 0, ∃ (y : ℚ) (k : ℤ), |(y : ℝ) - q| < δ ∧ TowardAt s₀ I q y ∧
  ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) (lowAngle p false k)).ready ∧
  (∀ᶠ ζ in 𝓝 (((-q : ℝ)) : ℂ), pt ζ ∈ ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t) ∧
  ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k ((-q : ℝ) : ℂ) ∧
    ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (S : Set ℂ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).run τ = pt ((-q : ℝ) : ℂ) ∧
      ((strt I s₀ < q ∧ k < 0 ∧ S = rightSide γ) ∨ (q < strt I s₀ ∧ 0 < k ∧ S = leftSide γ)) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) 0).ready → (∃ τ' ∈ Ioo (0:ℝ) 1, ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).run τ' = pt ((-q : ℝ) : ℂ)) →
        ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), pt ζ ∈ ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace → ζ ∈ S ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ S

/-- **`HostStep` from two parts.** -/
theorem hostStepAt_of {s₀ : Bool} (g1 : JoinRootAt s₀) (g2 : CopyRootAt s₀) : HostStepAt s₀ := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  filter_upwards [g1 p I hp hI hs ht x hx L hL c ε P hP, g2 p I hp hI hs ht x hx L hL c ε P hP] with ω w1 w2 A hA h hh y a t τ hR
  obtain ⟨z, hz, ez⟩ := hR.base
  have hv : value (A.run t) = z := by rw [← ez]; rfl
  have hz0 : z.re = 0 := hz
  set q := z.im with hq
  have hvq : value (A.run t) = q * Complex.I := by rw [hv]; exact Complex.ext (by simp [hz0]) (by simp [hq])
  have hqc : |q - c| < ε := by
    obtain ⟨w, hw, e⟩ := hR.near
    have h1 : value (A.run t) = w := by rw [← e]; rfl
    rw [mem_ball_iff_norm, ← h1, hvq, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw
  obtain ⟨hτ, δ, hδ, hJ⟩ := w1 A hA h hh y a t τ hR q hvq
  obtain ⟨y', k, n1, n2, n3, n4, t', ht', e1, γ, b, τM, S, ν, m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
    w2 A hA h hh y a t τ hR q hvq (min δ (ε - |q - c|)) (lt_min hδ (by linarith))
  obtain ⟨r1, r2⟩ := hJ y' (n1.trans_le (min_le_left _ _))
  have r3 := r2 n2
  have hsp : spot A t = ((-q : ℝ) : ℂ) := by
    unfold spot; rw [hvq]; push_cast; linear_combination (q : ℂ) * Complex.I_mul_I
  refine ⟨hτ, y', k, -q, hsp, ?_, r1, n3, ⟨t', ht', e1, γ, b, τM, S, ν, m1, m2, m3, m4, ?_, m5.imp (fun h => h.2) (fun h => h.2), m6, m7 r1 ?_, m8⟩, n4, r3⟩
  · have h1 := n1.trans_le (min_le_right _ _)
    have h2 := abs_sub_le (y' : ℝ) q c
    linarith
  · rcases m5 with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · rcases n2 with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact .inl ⟨by linarith, h2⟩
      · exact absurd h1 (not_lt.2 h3.le)
    · rcases n2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact absurd h1 (not_lt.2 h3.le)
      · exact .inr ⟨by linarith, h2⟩
  · obtain ⟨τ', hτ', e2, -⟩ := r3
    refine ⟨τ', hτ', N79_1Edge.injective_rot (e2.symm.trans ?_)⟩
    rw [← hsp]
    exact (rot_spot (by rw [hv]; exact ez.symm)).symm

end IGBlueprint.Lib.N79_1Sty
