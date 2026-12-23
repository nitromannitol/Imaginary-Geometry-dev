import IGBlueprint.Lib.N50_2FinZPrp
import IGBlueprint.Lib.N50_2FinZSep
import IGBlueprint.Lib.N77_2FinGlu

/-!
# Node 50.2, step `LastStep`: the canonical ray from `p`

`exists_canonical`: a path from `p` whose logarithm has `Cuts` is, up to its time, the path of a canonical generated ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N77_2Fin (Cuts Fut)

variable {f : ℝ → ℂ} {p : ℂ} {𝒱 : Ultrafilter ℂ} {e : ℂ → PlaneRay} {A : ℝ → ℂ}

/-- What is constructed for the ray from `p`. -/
structure Rp (x : PlaneRay) : Prop where
  can : x.canonical
  gen : x.generated
  st : x ∈ N22_1Fin.Starts
  top : Tendsto x.η atTop (Bornology.cobounded ℂ)
  ne : ∀ t, x.η t ≠ 0

theorem exists_canonical (hC : Cuts f) : ∃ (x : PlaneRay) (c : ℝ ≃o ℝ), Rp x ∧ ∀ t, x.η t = Complex.exp (f (c t)) := by
  have hF : Fut (Complex.exp ∘ f) := hC.fut
  obtain ⟨U, c, hU, hg⟩ := hF.exists_ray
  obtain ⟨X, hX, hXc, hp⟩ := exists_passive hU fun t => (Complex.exp ∘ f) (c t)
  have hg := hg X hX
  set x : PlaneRay := ⟨U, X, fun t => (Complex.exp ∘ f) (c t)⟩ with hx
  obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (U 0)
  have hη : Continuous x.η := hF.cont.comp c.continuous
  have hbot : Tendsto x.η atBot (𝓝 0) := hF.zero.comp c.tendsto_atBot
  refine ⟨x.addIndex (-n), c, ⟨⟨?_, fun T => ⟨?_, ?_⟩⟩, fun T => N26_1Fin.geometricTo_addIndex x _ (hg T), ?_, hF.inf.comp c.tendsto_atTop,
    fun t => hF.ne _⟩, fun t => rfl⟩
  · show U 0 + ((-n : ℤ) : ℝ) * fullTurn = fracTurn (U 0 + ((-n : ℤ) : ℝ) * fullTurn)
    rw [N26_1Fin.fracTurn_add_turns]; push_cast; linarith
  · exact N26_1Fin.geometricTo_addIndex x _ (hg T)
  · exact N26_1Fin.passiveTo_addIndex x _ (hp T)
  · exact N22_1Fin.starts_of ⟨hU.add continuous_const, hη, hXc⟩ hbot

theorem mat_reparam (c : ℝ ≃o ℝ) (A : ℝ → ℂ) (s : ℝ) : Mat (A ∘ c) A s (c s) :=
  ⟨⟨⟨fun r => ⟨c r, mem_Ici.2 (c.monotone r.2)⟩, fun r => ⟨c.symm r, mem_Ici.2 (by rw [c.le_symm_apply]; exact r.2)⟩,
    fun r => Subtype.ext (c.symm_apply_apply _), fun r => Subtype.ext (c.apply_symm_apply _)⟩, fun {a b} => by
      show c a ≤ c b ↔ (a : ℝ) ≤ b; exact c.le_iff_le⟩, fun r => rfl⟩

/-- A change of the time. -/
theorem Nb.comp (N : Nb 𝒱 e p A) (c : ℝ ≃o ℝ) : Nb 𝒱 e p (A ∘ c) where
  cont := N.cont.comp c.continuous
  bot := N.bot.comp c.tendsto_atBot
  top := N.top.comp c.tendsto_atTop
  ne := fun t => N.ne _
  lim := N.lim
  nice := N.nice
  join := fun ε hε => by
    filter_upwards [N.join ε hε] with w ⟨s, t, h1, h2, h3⟩
    have h4 := mat_reparam c A (c.symm s)
    rw [c.apply_symm_apply] at h4
    exact ⟨c.symm s, t, h4.trans h1, fun r hr => h2 _ (by rwa [c.le_symm_apply] at hr), h3⟩

/-- The lines of the constructed ray. -/
theorem Rp.lg {x : PlaneRay} (hx : Rp x) (N : Nb 𝒱 e p (pos x p)) (i : ℤ) : Lg 𝒱 e p (pos x p) (N29_11Fin.line x i) := by
  refine N.lift_of ?_ fun t => ?_
  · have h := N29_1.continuous_tipLog hx.gen hx.ne
    exact (show Continuous fun z : ℂ => deck i z by unfold deck; fun_prop).comp h
  · show Complex.exp (deck i (x.tipLog t)) = x.η t + p - p
    rw [N29_5Fin.exp_deck, N29_1.exp_tipLog (N24_5Ray.atTip_of_generated hx.gen t) (hx.ne t)]; ring

end IGBlueprint.Lib.N50_2Fin.LastZ
