import IGBlueprint.Lib.N39_2FinDefs
import IGBlueprint.Lib.N39_2FinFork
import IGBlueprint.Lib.N39_2FinBarr

/-!
# Node 39.2: a path which obeys the contact rule does not enter a walled pocket

`wall_det`: the deterministic part of `WallStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (Dir)

/-- A boundary point of a component of an open set is not in the open set. -/
theorem not_mem_of_boundary {O : Set ℂ} (hO : IsOpen O) {c p : ℂ} (h1 : p ∈ closure (connectedComponentIn O c))
    (h2 : p ∉ connectedComponentIn O c) : p ∉ O := by
  intro hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO p hp
  obtain ⟨q, hq, hqp⟩ := Metric.mem_closure_iff.1 h1 ε hε
  have h3 : q ∈ ball p ε := by rw [mem_ball, dist_comm]; exact hqp
  have h4 := (convex_ball p ε).isPreconnected.subset_connectedComponentIn h3 hb (mem_ball_self hε)
  rw [connectedComponentIn_eq hq] at h2
  exact h2 h4

/-- The side of the pocket. -/
def sd' (i : Fin 2) : Side := if i = 0 then .left else .right

theorem sgn_height (f : Flattening) (i : Fin 2) (y : ℝ → ℂ) (u : ℝ) :
    f.height (sd' i) (pass y) u = sgn i * (f.F (y u)).im := by
  fin_cases i <;> simp [Flattening.height, sd', sgn, Side.sign] <;> rfl

/-- **A path which obeys the contact rule does not enter.** -/
theorem wall_det {k T : ℝ} {D : Fin 2 → ℝ} {x : Fin 2 → ℝ → ℂ} {z w : ℂ} {Y : Fork}
    (hx : ∀ i, Continuous (x i)) (hY : IsClosed Y.union)
    (hYx : ∀ v ∈ Y.union, v = z ∨ ∃ i, ∃ s ≤ T, v = x i s) (hW : Walled x z T Y.pocket)
    {A : Set ℝ} (hA : IsOpen A) (hAl : ∀ t ∈ A, Iic t ⊆ A) {y : ℝ → ℂ} (hy : ∀ t ∈ A, LocArc y t)
    (hy0 : Tendsto y atBot (𝓝 w)) (hw : w ∉ closure Y.pocket) (hD : ∀ i, Dir k (D i) (sd' i))
    (hT : ∀ i, ∀ s < T, ∀ t ∈ A, x i s = y t → Tn k (D i) (x i) y s t) :
    ∀ t ∈ A, y t ∉ Y.pocket := by
  intro t₁ ht₁ hQ
  have hQo : IsOpen Y.pocket := hY.isOpen_compl.connectedComponentIn
  let S := {u ∈ Iic t₁ | y u ∉ Y.pocket}
  have hyc : ContinuousOn y (Iic t₁) := fun u hu => (hy u (hAl t₁ ht₁ hu)).contAt.continuousWithinAt
  have hSc : IsClosed S := hyc.preimage_isClosed_of_isClosed isClosed_Iic hQo.isClosed_compl
  have hSn : S.Nonempty := by
    have h1 : ∀ᶠ u in atBot, y u ∈ (closure Y.pocket)ᶜ := hy0 (isClosed_closure.isOpen_compl.mem_nhds hw)
    obtain ⟨u, hu, hu'⟩ := (h1.and (eventually_le_atBot t₁)).exists
    exact ⟨u, hu', fun h => hu (subset_closure h)⟩
  have hSb : BddAbove S := ⟨t₁, fun u hu => hu.1⟩
  set τ := sSup S
  have hτ : τ ∈ S := hSc.csSup_mem hSn hSb
  have hlt : τ < t₁ := lt_of_le_of_ne hτ.1 fun h => hτ.2 (by rw [h]; exact hQ)
  have hafter : ∀ᶠ u in 𝓝[>] τ, y u ∈ Y.pocket := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    by_contra h
    exact absurd (le_csSup hSb (show u ∈ S from ⟨hu.2.le, h⟩)) (not_le.2 hu.1)
  have hτA : τ ∈ A := hAl t₁ ht₁ hτ.1
  have hcτ : ContinuousAt y τ := (hy τ hτA).contAt
  have hcl : y τ ∈ closure Y.pocket :=
    mem_closure_of_tendsto (hcτ.mono_left nhdsWithin_le_nhds : Tendsto y (𝓝[>] τ) (𝓝 (y τ))) hafter
  have hYτ : y τ ∈ Y.union := not_not.1 (not_mem_of_boundary hY.isOpen_compl hcl hτ.2)
  rcases hYx _ hYτ with h | ⟨i, s, hs, h⟩
  · exact hW.seed (h ▸ hcl)
  rcases hs.eq_or_lt with rfl | hs
  · exact hW.tip i (h ▸ hcl)
  obtain ⟨f, hf, h1⟩ := no_return (N := Iio T) (M := A) (hD i) h.symm (Eventually.of_forall fun r => (hx i).continuousAt)
    (eventually_of_mem (hA.mem_nhds hτA) hy) (Iio_mem_nhds hs) (hA.mem_nhds hτA) fun r hr u hu he => hT i r hr u hu he
  have h2 := hW.side i s hs (h ▸ hcl) f hf
  rw [← h] at h2
  refine h1 (Eventually.frequently ?_)
  filter_upwards [hafter, nhdsWithin_le_nhds (hcτ.eventually h2)] with u h3 h4
  rw [sgn_height]; exact h4 h3

end IGBlueprint.Lib.N39_2Fin
