import IGBlueprint.Lib.N79_1DkfLin
import IGBlueprint.Lib.N79_1TwoGraphs

/-!
# Node 79.1: the two whole lines

`followsIff`: the clause `follows` in the form of `N79_1TwoGraphs`. `graphsExist`: both lines exist up to every level and are nested, so `I.experiment p` is a
version of the two graphs. `graphsUniqueAe`: two versions agree almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Graphs (Follows Geom Before)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool}

/-- The data of a ray in the strip. -/
def RayData (I : AnnularCut) : Type := {d : (ℂ × ℂ) × ℚ × ℚ × ℚ // ratPoint d.1.1 ∧ ratPoint d.1.2 ∧ d.2.1 < d.2.2.1 ∧ d.2.2.1 < d.2.2.2 ∧ 2 * (d.2.2.2 : ℝ) < π ∧
  d.1.2 ∈ points (win (Metric.ball d.1.1 d.2.1)) ∧ onSphere (win (Metric.ball d.1.1 d.2.2.2)) ⊆ I.strip}

/-- The data of a line on the left edge. -/
def EdgeData (p : PairParameters) (I : AnnularCut) (s : Bool) : Type := {d : (ℚ × ℚ) × ℝ // 0 < d.1.2 ∧ 2 * (d.1.2 : ℝ) < min π I.modulus ∧ |d.2 - d.1.1| < d.1.2 ∧
  ((I.edgeSteps p d.1.1 d.1.2).word p.q (-d.2) (pathAngle p s)).ready}

def rayOf (p : PairParameters) (I : AnnularCut) (s : Bool) (h : Fld I.window) (d : RayData I) : Curve :=
  I.localRay p s (win (Metric.ball d.1.1.1 d.1.2.1)) (win (Metric.ball d.1.1.1 d.1.2.2.1)) (win (Metric.ball d.1.1.1 d.1.2.2.2)) d.1.1.2 h

def edgeOf (h : Fld I.window) (d : EdgeData p I s) : Curve := I.edgeLine p s d.1.1.1 d.1.1.2 d.1.2 h

theorem followsIff (A : Curve) : I.follows p h s A ↔ Follows I.strip I.base (rayOf p I s h) (edgeOf (p := p) (s := s) h)
    (fun d => d.1.2 = if s then I.force else I.driver) (fun d => ∃ x : ℚ, d.1.2 = x) A := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht hU => ?_, fun t ht hB => ?_⟩
    · obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h1 t ht hU
      exact ⟨⟨((c, z), δ, η, ε), hc, hz, h3, h4, h5, h6, h7⟩, a, b, h8, h9, h10, h11, h12⟩
    · obtain ⟨c, ε, y, a, b, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h2 t ht hB
      exact ⟨⟨((c, ε), y), h3, h4, h5, h7⟩, a, b, h6, h8, h9, h10⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht hU => ?_, fun t ht hB => ?_⟩
    · obtain ⟨⟨⟨⟨c, z⟩, δ, η, ε⟩, hc, hz, h3, h4, h5, h6, h7⟩, a, b, h8, h9, h10, h11, h12⟩ := h1 t ht hU
      exact ⟨c, z, δ, η, ε, a, b, hc, hz, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · obtain ⟨⟨⟨⟨c, ε⟩, y⟩, h3, h4, h5, h7⟩, a, b, h6, h8, h9, h10⟩ := h2 t ht hB
      exact ⟨c, ε, y, a, b, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem before_iff {A : Curve} : I.lineBefore p h s A ↔ Before I.modulus ((if s then I.force else I.driver) * Complex.I) A ∧ I.follows p h s A :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩

theorem graph_iff {A : Curve} : I.graphAt p h s A ↔ Geom I.modulus ((if s then I.force else I.driver) * Complex.I) A ∧ I.follows p h s A :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩⟩

/-- Both lines exist up to every level (clause 2 of `linesGiven`, with measurable lines). -/
def LevelLines (p : PairParameters) (I : AnnularCut) : Prop := ∀ (s : Bool) (n : ℕ), 1 / ((n : ℝ) + 1) < I.modulus →
  ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧
    (∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
    (F h).firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1

/-- One whole line, or the constant curve. -/
theorem one_line (hp : p.good) (hI : I.marked) (hs : I.separated) (hl : LevelLines p I) (s : Bool) :
    ∃ G : Fld I.window → Curve, AEMeasurable G (I.gaussian p) ∧ ∀ᵐ h ∂I.gaussian p, I.lineOrConst p h s (G h) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hm
  have hk : ∀ n : ℕ, 1 / (((N + n : ℕ) : ℝ) + 1) < I.modulus := fun n => by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN
    push_cast; linarith [n.cast_nonneg (α := ℝ)]
  choose L hL hae using fun n => hl s (N + n) (hk n)
  have hlim : Tendsto (fun n : ℕ => I.modulus - 1 / (((N + n : ℕ) : ℝ) + 1)) atTop (𝓝 I.modulus) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
    have h2 := (tendsto_const_nhds (x := I.modulus)).sub h1
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Nat.add_comm]
  obtain ⟨G, hG, h⟩ := N79_1Graphs.graph_member (I.gaussian p) hm (z0 := (if s then I.force else I.driver) * Complex.I) (by simp)
    (fun h A => I.follows p h s A)
    (fun h A hA hF τ h0 h1 => (followsIff _).2 (N79_1Graphs.follows_prefix hA ((followsIff _).1 hF) h0 h1))
    (fun h A hF => (followsIff _).2 (N79_1Graphs.follows_exhaust fun t ht => by
      obtain ⟨τ, h1, h2, h3, h4⟩ := hF t ht
      exact ⟨τ, h1, h2, h3, (followsIff _).1 h4⟩))
    (fun n => I.modulus - 1 / (((N + n : ℕ) : ℝ) + 1)) (fun n => ⟨by linarith [hk n], sub_lt_self _ (by positivity)⟩) hlim L (fun n => (hL n).aemeasurable)
    (by
      filter_upwards [ae_all_iff.2 hae] with h hh n
      obtain ⟨w, hw, he⟩ := (hh n).2.1
      exact ⟨(before_iff.1 (hh n).1).1, (before_iff.1 (hh n).1).2, ⟨w, he, hw.symm⟩, (hh n).2.2⟩)
    (by
      filter_upwards [linesNested p I hp hI hs s] with h hn A B hA hFA hB hFB
      exact hn A B (before_iff.2 ⟨hA, hFA⟩) (before_iff.2 ⟨hB, hFB⟩))
  refine ⟨G, hG, h.mono fun ω hω => ?_⟩
  rcases hω with h1 | ⟨h1, h2⟩
  · exact Or.inl (graph_iff.2 h1)
  · exact Or.inr ⟨h1, fun C hC => h2 C (graph_iff.1 hC)⟩

/-- **The first clause of 79.1**, for every marked and separated cut. -/
theorem graphsExist (hp : p.good) (hI : I.marked) (hs : I.separated) (hl : LevelLines p I) : I.twoGraphs p (I.experiment p) := by
  obtain ⟨A, hA, h1⟩ := one_line hp hI hs hl false
  obtain ⟨B, hB, h2⟩ := one_line hp hI hs hl true
  exact Classical.epsilon_spec (p := I.twoGraphs p) ⟨fun h => (A h, B h), hA.prodMk hB, h1.and h2⟩

/-- **The second clause of 79.1.** -/
theorem graphsUniqueAe (hp : p.good) (hI : I.marked) (hs : I.separated) {A B : Fld I.window → DirectedPair} (hA : I.twoGraphs p A) (hB : I.twoGraphs p B) :
    A =ᵐ[I.gaussian p] B := by
  have one : ∀ (h : Fld I.window) (s : Bool) (C D : Curve), (∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A') →
      I.lineOrConst p h s C → I.lineOrConst p h s D → C = D := by
    intro h s C D hu hC hD
    rcases hC with hC | ⟨hC, hC0⟩ <;> rcases hD with hD | ⟨hD, hD0⟩
    · exact hu s C D hC hD
    · exact absurd hC (hD0 C)
    · exact absurd hD (hC0 D)
    · exact hC.trans hD.symm
  filter_upwards [hA.2, hB.2, graphsUnique p I hp hI] with h h1 h2 hu
  exact Prod.ext (one h false _ _ hu h1.1 h2.1) (one h true _ _ hu h1.2 h2.2)

theorem levelLines (h1 : Lines true) (hp : p.good) (hI : I.marked) (hs : I.separated) : LevelLines p I := fun s _ hn =>
  match s with
  | false => level_line lines_false hp hI hs hn
  | true => level_line h1 hp hI hs hn

end IGBlueprint.Lib.N79_1Dkf
