import IGBlueprint.Lib.N79_1FedRtdAsm

/-!
# `RootDoor` of node 79.1: `HostStep` from two independent parts

`Toward I q y`: the root at the height `y` is on the side of the start of the path, seen from the contact at the height `q`.

* `JoinRoot`: from each rational root near the contact on this side, the line of angle 0 joins the line of the edge before the contact.
* `CopyRoot`: there are such roots, as near as one likes, for which the line with the angle of the turn runs along the outermost earlier turn.

`hostStep_of : JoinRoot → CopyRoot → HostStep`, `rootDoor_of_four : JoinRoot → CopyRoot → LiftOrder → SideDoor → RootDoor`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulBas (lowAngle Fits Along)
open IGBlueprint.Lib.N24_2Fin (pd)
open InteractingSLE.Supp9B (leftSide rightSide)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- The height `y` is on the side of the start of the path, seen from the height `q`. -/
def Toward (I : AnnularCut) (q y : ℝ) : Prop := (I.driver < q ∧ y < q) ∨ (q < I.driver ∧ q < y)

/-- For almost every point of the common space, `T` holds at each repeated contact in the half disc `c ε`. The contact is at the height `q`. -/
def AtRoots (T : (p : PairParameters) → (I : AnnularCut) → (c ε : ℚ) → HField → (A E : Curve) → (t τ q : ℝ) → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLine I x (pd ω.1).1 A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → ∀ q : ℝ, value (A.run t) = q * Complex.I → T p I c ε ω.2 A (I.edgeLine p false c ε y h) t τ q

/-- **Part (two lines of one field with the same angle): the lines from near roots join the line of the edge before the contact.** The line of the edge does not end there. -/
def JoinRoot : Prop := AtRoots fun p I c ε g A E t τ q => τ < 1 ∧ ∃ δ > 0, ∀ y : ℚ, |(y : ℝ) - q| < δ →
  ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) 0).ready ∧ (Toward I q y →
    ∃ τ' ∈ Ioo (0:ℝ) 1, A.run t = rot (((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).run τ') ∧
      (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace) ∧
      ∃ O ∈ 𝓝 (A.run t), rot '' ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace ∩ O ⊆ E.trace)

/-- **Part (lines of one field with the angles of the turns): the outermost earlier turn.** `k` is the number of turns of the outermost earlier contact. -/
def CopyRoot : Prop := AtRoots fun p I c ε g A _ t _ q => ∀ δ > 0, ∃ (y : ℚ) (k : ℤ), |(y : ℝ) - q| < δ ∧ Toward I q y ∧
  ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (lowAngle p false k)).ready ∧
  (∀ᶠ ζ in 𝓝 (((-q : ℝ)) : ℂ), pt ζ ∈ ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t) ∧
  ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k ((-q : ℝ) : ℂ) ∧
    ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (S : Set ℂ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).run τ = pt ((-q : ℝ) : ℂ) ∧
      ((I.driver < q ∧ k < 0 ∧ S = rightSide γ) ∨ (q < I.driver ∧ 0 < k ∧ S = leftSide γ)) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (((I.edgeSteps p c ε).word p.q (-(y : ℝ)) 0).ready → (∃ τ' ∈ Ioo (0:ℝ) 1, ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).run τ' = pt ((-q : ℝ) : ℂ)) →
        ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), pt ζ ∈ ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace → ζ ∈ S ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ S

/-- **`HostStep` from two parts.** -/
theorem hostStep_of (g1 : JoinRoot) (g2 : CopyRoot) : HostStep := by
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

/-- **`RootDoor` from four independent parts.** -/
theorem rootDoor_of_four (g1 : JoinRoot) (g2 : CopyRoot) (g3 : LiftOrder) (g4 : SideDoor) : RootDoor := rootDoor_of (hostStep_of g1 g2) g3 g4

end IGBlueprint.Lib.N79_1FedRtd
