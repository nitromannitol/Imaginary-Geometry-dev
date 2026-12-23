import IGBlueprint.Lib.N43_1FinGb

/-!
# Node 43.1: the chosen universal code of a stopped ray

`brc`: the code of the stopped ray without lift, as one function of the local field modulo its period
(`brc_spec`, `brc_exit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
open IGBlueprint.Lib.N26_1Fin (bare)

variable {p : Seed} {U V O : Window} {m : ℂ → ℝ}

/-- The code of the stopped ray without lift, read from the field in `O` modulo its period. -/
def brc (p : Seed) (V O : Window) : ModField O p.r → RayPath :=
  open Classical in
  if h : ∃ k : ModField O p.r → RayPath, Measurable k ∧
    ∀ᵐ x ∂entrance p, k (x.2.part O) = rayCode (bare V x.1) then h.choose else fun _ => default

theorem brc_spec (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    (hF : ∃ F, PlaneVersion p F) : Measurable (brc p V O) ∧
      ∀ᵐ x ∂entrance p, brc p V O (x.2.part O) = rayCode (bare V x.1) := by
  have h := bareLocal hp h0 hVO hF
  unfold brc
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **The stopped ray of a proper domain, without its lift, is the same function of the field.** -/
theorem brc_exit (hp : p.good) (hF : ∃ F, PlaneVersion p F) (hU : properData U m)
    (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O) :
    ∀ᵐ x ∂exitJoint p m V U,
      brc p V O (reduceField p.r (restrictField O x.2)) = rayCode (bare V x.1) := by
  obtain ⟨hkm, hke⟩ := brc_spec hp hV.1 hVO hF
  obtain ⟨J, hJ, hac⟩ := existsExit p hp U m hU V O hV hO hVO
  have hQ : UniqueExit p U m V := by
    intro J₁ J₂ h1 h2
    exact ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.unique h1 h2
  rw [← eq_exitJoint hQ hJ]
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hA : MeasurableSet {z : ModField O p.r × PlaneRay | brc p V O z.1 = rayCode z.2} :=
    measurableSet_eq_fun (hkm.comp measurable_fst) (measurable_rayCode.comp measurable_snd)
  have h1 : ∀ᵐ z ∂(entrance p).map (planeRead p V O), brc p V O z.1 = rayCode z.2 :=
    (ae_map_iff (aemeasurable_planeRead hp (entrance_fst hp)) hA).2 hke
  exact ae_of_ae_map (aemeasurable_localRead hOU (ae_good hJ)) (hac.ae_le h1)

end IGBlueprint.Lib.N43_1Fin
