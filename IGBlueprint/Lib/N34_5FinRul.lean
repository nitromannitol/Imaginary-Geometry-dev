import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N28_4FinContact

/-!
# Node 34.5, step `RuleStep`: the rules of the two families of rays

A common arc of two rays of one family continues for ever (`mat_of_rule`), and a ray does not follow a ray of the other family backwards
(`NR.rev`). Both hold at each contact in a `World`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {p q u : ℂ} {a b : ℝ} {φ : ℝ → ℝ}

theorem World.follow (W : World k e e' S) (hp : p ∈ S) (hq : q ∈ S) (hab : a < b) (hc : ContinuousOn φ (Icc a b))
    (hm : StrictMonoOn φ (Icc a b)) (h : ∀ t ∈ Icc a b, pth e q t - u = pth e p (φ t) - u) {t : ℝ} (ht : a ≤ t) :
    pth e q t - u ∈ range fun t => pth e p t - u := by
  obtain ⟨E, hE⟩ := mat_of_rule (W.ridge hq) (W.ridge hp) (W.cL q hq p hp)
    ⟨b, hab, φ, rfl, hc, hm, fun t ht => (sub_left_injective (h t ht)).symm⟩
  exact ⟨E ⟨t, ht⟩, congrArg (· - u) (hE ⟨t, ht⟩)⟩

theorem World.noBack (W : World k e e' S) (hp : p ∈ S) (hq : q ∈ S) (hab : a < b) (hc : ContinuousOn φ (Icc a b))
    (hm : StrictAntiOn φ (Icc a b)) : ¬ ∀ t ∈ Icc a b, pth e q t - u = pth e' p (φ t) - u := fun h => by
  have h1 : ∀ t ∈ Icc a b, pth e q t = pth e' p (φ t) := fun t ht => sub_left_injective (h t ht)
  refine (W.oL q hq p hp a (φ a) (h1 a ⟨le_rfl, hab.le⟩)).rev ⟨b, hab, fun t => -φ t, rfl, hc.neg, hm.neg, fun t ht => ?_⟩
  show pth e' p (- -φ t) = _
  rw [neg_neg, h1 t ht]

/-- **The rays of the points of the list obey the rules.** -/
theorem ruleStep : RuleStep := by
  intro k e e' S W ι q hq u
  refine ⟨fun i a b hab => ⟨?_, ?_⟩, fun i j a b φ hab hc hm h t ht => World.follow W (hq i) (hq j) hab hc hm h ht,
    fun i j a b φ hab hc hm h t ht => World.follow W.sw (hq i) (hq j) hab hc hm h ht,
    fun i j a b φ hab hc hm => World.noBack W (hq i) (hq j) hab hc hm,
    fun i j a b φ hab hc hm => World.noBack W.sw (hq i) (hq j) hab hc hm⟩
  · obtain ⟨r, hr, h⟩ := (W.ridge (hq i)).moves hab
    exact ⟨r, hr, fun h1 => h (sub_left_injective h1)⟩
  · obtain ⟨r, hr, h⟩ := (W.sw.ridge (hq i)).moves hab
    exact ⟨r, hr, fun h1 => h (sub_left_injective h1)⟩

end IGBlueprint.Lib.N34_5Fin
