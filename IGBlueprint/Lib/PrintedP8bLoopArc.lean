import IGBlueprint.Lib.PrintedP8bChartSide
import IGBlueprint.Lib.N28_2FinPerDef

/-!
# Simple arcs at a corner, with their turns

A simple arc comes with a continuous logarithm of its secants. A chart makes one line through the corner straight.
`XOut`, `XIn`: the arc is the straight line, and an integer counts its turns; `YOut`, `YIn`: the arc lies on one
closed side. `out_eq_in_of_cross`: an arc which crosses the straight line keeps its count.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedP8bLoopTwo

open IGBlueprint
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N27_1Fin (argOf_im)
open IGBlueprint.Lib.PrintedP8bLoopGap

/-- The pairs of times of an arc, in their order. -/
def Tri (a b : ℝ) : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b}

/-- A simple arc with a continuous logarithm of its secants. -/
structure Arc (x : ℝ → ℂ) (a b : ℝ) (ℓ : ℝ × ℝ → ℂ) : Prop where
  lt : a < b
  cont : ContinuousOn x (Icc a b)
  inj : InjOn x (Icc a b)
  lift : ContinuousOn ℓ (Tri a b)
  exp : ∀ q ∈ Tri a b, Complex.exp (ℓ q) = x q.2 - x q.1

/-- The arc `x` leaves the corner on the positive half line of the chart, with `m` turns. -/
def XOut (x : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (a : ℝ) (G : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) (m : ℤ) : Prop :=
  ∀ᶠ u in 𝓝[>] a, (G (x u)).im = 0 ∧ 0 < (G (x u)).re ∧ (ℓ (a, u)).im + Λ (x a) (x u) = fullTurn * m

/-- The arc `x` comes to the corner on the negative half line of the chart, with `m` turns. -/
def XIn (x : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (b : ℝ) (G : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) (m : ℤ) : Prop :=
  ∀ᶠ u in 𝓝[<] b, (G (x u)).im = 0 ∧ (G (x u)).re < 0 ∧ (ℓ (u, b)).im + Λ (x u) (x b) = fullTurn * m

/-- The arc `y` leaves the corner on the closed side `e`, with `n` turns. -/
def YOut (e : Side) (y : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (c : ℝ) (G : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) (n : ℤ) : Prop :=
  ∀ᶠ u in 𝓝[>] c, 0 ≤ -e.sign * (G (y u)).im ∧ (ℓ (c, u)).im + Λ (y c) (y u) = hf e (G (y u)) + fullTurn * n

/-- The arc `y` comes to the corner from the closed side `e`, with `n` turns, as in `Flattening.branches`. -/
def YIn (e : Side) (y : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (d : ℝ) (G : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) (n : ℤ) : Prop :=
  ∀ᶠ u in 𝓝[<] d, 0 ≤ -e.sign * (G (y u)).im ∧
    (ℓ (u, d)).im + Λ (y u) (y d) = Flattening.halfArg e (-G (y u)) + fullTurn * n

/-- Behind the corner `p` the line of `x` has points outside of the loop `K`, as near as one likes. -/
def Behind (K : Set ℂ) (p : ℂ) (G : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ q ∈ ball p ε, q ∈ outer K ∧ (G q).im = 0 ∧ (G q).re < 0

/-- Beyond the corner `p` the line of `x` has points outside of the loop `K`, as near as one likes. -/
def Beyond (K : Set ℂ) (p : ℂ) (G : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ q ∈ ball p ε, q ∈ outer K ∧ (G q).im = 0 ∧ 0 < (G q).re

variable {x y : ℝ → ℂ} {a b c d ρ ρ' : ℝ} {ℓ ℓ' : ℝ × ℝ → ℂ} {G G' : ℂ → ℂ} {Λ Λ' : ℂ → ℂ → ℝ} {e e' : Side}
  {m m' n n' : ℤ}

theorem opp_opp (e : Side) : e.opp.opp = e := by cases e <;> rfl

theorem Arc.ne (h : Arc x a b ℓ) {q : ℝ × ℝ} (hq : q ∈ Tri a b) : x q.1 ≠ x q.2 := fun h' =>
  hq.2.1.ne (h.inj ⟨hq.1, hq.2.1.le.trans hq.2.2⟩ ⟨hq.1.trans hq.2.1.le, hq.2.2⟩ h')

theorem convex_tri (a b : ℝ) : Convex ℝ (Tri a b) := by
  have h : Tri a b = (Ici a ×ˢ Iic b) ∩ {q : ℝ × ℝ | 0 < q.2 - q.1} := by
    ext q
    simp only [Tri, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Ici, mem_Iic, sub_pos]
    tauto
  rw [h]
  exact ((convex_Ici a).prod (convex_Iic b)).inter (convex_halfSpace_gt
    (⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1) _)

/-- Two lifts of the secants of an arc differ by a number of turns. -/
theorem Arc.turns (h : Arc x a b ℓ) {L : ℝ × ℝ → ℂ} (hL : ContinuousOn L (Tri a b))
    (heL : ∀ q ∈ Tri a b, Complex.exp (L q) = x q.2 - x q.1) :
    ∃ j : ℤ, ∀ q ∈ Tri a b, (ℓ q).im = (L q).im + fullTurn * j :=
  lift_const (B := fun q => x q.2 - x q.1) (convex_tri a b).isPreconnected ⟨(a, b), le_rfl, h.lt, le_rfl⟩
    (Complex.continuous_im.comp_continuousOn h.lift) (Complex.continuous_im.comp_continuousOn hL)
    (fun q hq => argOf_im (h.exp q hq)) (fun q hq => argOf_im (heL q hq))

/-- **A crossing does not change the count**: `y` comes from the side opposite to `e` and leaves on the side `e`. -/
theorem out_eq_in_of_cross {t : ℝ} (hy : Arc y c d ℓ') (ht : t ∈ Ioo c d) (hG : Chart (y t) ρ G Λ)
    (h1 : YIn e.opp y ℓ' t G Λ n) (h2 : YOut e y ℓ' t G Λ n') : n' = n := by
  have hb : ∀ᶠ u in 𝓝 t, y u ∈ ball (y t) ρ :=
    (hy.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually (ball_mem_nhds _ hG.pos)
  obtain ⟨r₁, hc1, h1t, H1⟩ := left_run ht.1 (h1.and (hb.filter_mono nhdsWithin_le_nhds))
  obtain ⟨r₂, ht2, h2d, H2⟩ := right_run ht.2 (h2.and (hb.filter_mono nhdsWithin_le_nhds))
  have hyb : y t ∈ ball (y t) ρ := mem_ball_self hG.pos
  have A1 : ∀ u ∈ Icc r₁ t, y u ∈ ball (y t) ρ ∧ 0 ≤ e.sign * (G (y u)).im := fun u hu => by
    rcases hu.2.eq_or_lt with h | h
    · rw [h, hG.zero]; exact ⟨hyb, by simp⟩
    · have h3 := (H1 u ⟨hu.1, h⟩).1.1
      rw [sign_opp, neg_neg] at h3
      exact ⟨(H1 u ⟨hu.1, h⟩).2, h3⟩
  have A2 : ∀ u ∈ Icc t r₂, y u ∈ ball (y t) ρ ∧ 0 ≤ -e.sign * (G (y u)).im := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hG.zero]; exact ⟨hyb, by simp⟩
    · exact ⟨(H2 u ⟨h, hu.2⟩).2, (H2 u ⟨h, hu.2⟩).1.1⟩
  let R : Set (ℝ × ℝ) := (Icc r₁ t ×ˢ Icc t r₂) ∩ Tri c d
  have hR : Convex ℝ R := ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_tri c d)
  have m1 : (t, r₂) ∈ R := ⟨⟨⟨h1t.le, le_rfl⟩, ⟨ht2.le, le_rfl⟩⟩, ⟨ht.1.le, ht2, h2d.le⟩⟩
  have m2 : (r₁, t) ∈ R := ⟨⟨⟨le_rfl, h1t.le⟩, ⟨le_rfl, ht2.le⟩⟩, ⟨hc1.le, h1t, ht.2.le⟩⟩
  have hR1 : ContinuousOn (fun q : ℝ × ℝ => y q.1) R := hy.cont.comp continuousOn_fst fun q hq =>
    ⟨hq.2.1, hq.2.2.1.le.trans hq.2.2.2⟩
  have hR2 : ContinuousOn (fun q : ℝ × ℝ => y q.2) R := hy.cont.comp continuousOn_snd fun q hq =>
    ⟨hq.2.1.trans hq.2.2.1.le, hq.2.2.2⟩
  have Bcl : ∀ q ∈ R, G (y q.2) - G (y q.1) ∈ Cl e := fun q hq =>
    cl_mem hG (A1 _ hq.1.1).1 (A2 _ hq.1.2).1 (hy.ne hq.2).symm (by
      linarith [(A1 _ hq.1.1).2, (A2 _ hq.1.2).2])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ q ∈ R,
      (ℓ' q).im + Λ (y q.1) (y q.2) = hf e (G (y q.2) - G (y q.1)) + fullTurn * k :=
    lift_const (B := fun q => G (y q.2) - G (y q.1)) hR.isPreconnected ⟨_, m1⟩
      ((Complex.continuous_im.comp_continuousOn (hy.lift.mono inter_subset_right)).add
        (hG.lift.comp (hR1.prodMk hR2) fun q hq => ⟨(A1 _ hq.1.1).1, (A2 _ hq.1.2).1, hy.ne hq.2⟩))
      ((hf_cont e).comp ((hG.cont.comp hR2 fun q hq => (A2 _ hq.1.2).1).sub
        (hG.cont.comp hR1 fun q hq => (A1 _ hq.1.1).1)) Bcl)
      (fun q hq => hG.add (A1 _ hq.1.1).1 (A2 _ hq.1.2).1 (hy.ne hq.2) (hy.exp q hq.2))
      (fun q hq => hf_arg e (Bcl q hq).2)
  have k1 := hk _ m1
  have k2 := hk _ m2
  simp only [hG.zero, sub_zero, zero_sub] at k1 k2
  have k3 := (H2 r₂ ⟨ht2, le_rfl⟩).1.2
  have k4 := (H1 r₁ ⟨le_rfl, h1t⟩).1.2
  change _ = hf e (-G (y r₁)) + _ at k4
  have k5 : fullTurn * (n' : ℝ) = fullTurn * n := by linarith
  exact_mod_cast mul_left_cancel₀ turn_pos.ne' k5

end IGBlueprint.Lib.PrintedP8bLoopTwo
