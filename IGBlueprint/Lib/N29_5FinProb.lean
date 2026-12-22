import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_2NormalizePair
import IGBlueprint.Lib.N29_1ContactBase
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N29_5FinPart

/-! # Node 29.5: the almost sure part

The ordering of node 29.2 holds for all angles, but node 29.1 is stated only for angles in the basic
interval. The lines and the absence of common arcs are carried to all angles by reindexing the decks.
For this the ray of the entrance has to be generated, which follows from the existence of the entrance
(node 21.2). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

/-- If an entrance exists, the chosen entrance is one. -/
theorem entrance_generated {p : Seed} (hp : p.good) (hJ : ∃ J, IsEntrance p J) :
    ∀ᵐ y ∂entrance p, y.1.generated := by
  have he : IsEntrance p (entrance p) := Classical.epsilon_spec hJ
  have h1 : ∀ᵐ e ∂(entrance p).map Prod.fst, e.generated := by
    rw [he.1.1]
    exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- What is needed of node 29.1: proper lines, and no common arcs. -/
def Lines (p : Seed) (θ : Fin 2 → ℝ) (γ : Fin 2 → Ray) : Prop :=
  (∀ i, IsLine (sheets p (θ 0) (γ 0) i)) ∧ (∀ j, IsLine (sheets p (θ 1) (γ 1) j)) ∧
    ∀ (i j : ℤ) (s t : ℝ), s < t →
      ¬ (sheets p (θ 0) (γ 0) i).pos '' Icc s t ⊆ range (sheets p (θ 1) (γ 1) j).pos

theorem lines_of {p : Seed} {φ ψ : ℝ} {δ ε : Ray} (ha : ∀ i, IsLine (sheets p φ δ i))
    (hb : ∀ j, IsLine (sheets p ψ ε j))
    (h : ¬ ((sheets p φ δ 0).project 0).sharedAny ((sheets p ψ ε 0).project 0)) (i j : ℤ) {s t : ℝ} (hst : s < t) :
    (¬ (sheets p φ δ i).pos '' Icc s t ⊆ range (sheets p ψ ε j).pos) ∧
      ¬ (sheets p ψ ε j).pos '' Icc s t ⊆ range (sheets p φ δ i).pos := by
  have h' : ¬ ((sheets p φ δ i).project 0).sharedAny ((sheets p ψ ε j).project 0) :=
    fun hs => h ((sharedAny_project_decks i j).1 hs)
  exact ⟨no_runAlong_of_no_sharedAny (properLine_of_isLine (ha i)) (properLine_of_isLine (hb j)) (ha i).1 (hb j).1 h' hst,
    no_runAlong_reverse_of_no_sharedAny (properLine_of_isLine (ha i)) (properLine_of_isLine (hb j)) (ha i).1 (hb j).1
      h' hst⟩

/-- **Lines without common arcs, for every pair of angles which differ by less than one period.** -/
theorem ae_lines
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hJ : ∃ J, IsEntrance p J) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) : ∀ᵐ x ∂P, Lines p θ (γ x) := by
  let T := p.r / p.σ
  have hσ := seed_sigma_pos hp hk
  have hT : 0 < T := div_pos (N21_2.seed_r_pos hp) hσ
  let n := fun i : Fin 2 => -⌊θ i / T⌋
  let φ := fun i : Fin 2 => θ i + (n i : ℝ) * T
  let δ := fun ω i => Ray.addIndex (γ ω i) (n i)
  have hδ : RayFamily (.plane p.r) p P (fun _ => 0) φ h δ :=
    rayFamily_reindex hp hσ.ne' hg (entrance_generated hp hJ) n
  have hφ (i : Fin 2) : φ i ∈ Ico 0 T := angle_normalized_mem hT (θ i)
  have hne : φ 0 ≠ φ 1 := angle_normalized_ne hT hd
  have heq (ω : Ω) (i : Fin 2) (j : ℤ) : sheets p (φ i) (δ ω i) (j - n i) = sheets p (θ i) (γ ω i) j := by
    change Passage.logLine ⊤ (Ray.addIndex (γ ω i) (n i)) p
      (θ i + (n i : ℝ) * (p.r / p.σ)) (j - n i) = Passage.logLine ⊤ (γ ω i) p (θ i) j
    rw [logLine_reindex hσ.ne', show n i + (j - n i) = j by omega]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [h29_1 p P φ h δ hp hk hδ (hφ 0).1 hlt (hφ 1).2] with ω hc
    obtain ⟨-, hs, hl, -⟩ := hc
    have ha : ∀ i, IsLine (sheets p (φ 0) (δ ω 0) i) := fun i => (hl i 0).1
    have hb : ∀ j, IsLine (sheets p (φ 1) (δ ω 1) j) := fun j => (hl 0 j).2.1
    refine ⟨fun i => heq ω 0 i ▸ ha _, fun j => heq ω 1 j ▸ hb _, fun i j s t hst => ?_⟩
    rw [← heq ω 0 i, ← heq ω 1 j]
    exact (lines_of ha hb hs _ _ hst).1
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hsw0 : sw 0 = 1 := by simp [sw]
    have hsw1 : sw 1 = 0 := by simp [sw]
    have hpδ : RayFamily (.plane p.r) p P (fun _ => 0) (φ ∘ sw) h (fun ω i => δ ω (sw i)) :=
      rayFamily_precomp hδ sw sw.injective
    have hpos : 0 ≤ (φ ∘ sw) 0 := by simpa only [Function.comp_apply, hsw0] using (hφ 1).1
    have hangle : (φ ∘ sw) 0 < (φ ∘ sw) 1 := by simpa only [Function.comp_apply, hsw0, hsw1] using hgt
    have hlast : (φ ∘ sw) 1 < T := by simpa only [Function.comp_apply, hsw1] using (hφ 0).2
    filter_upwards [h29_1 p P (φ ∘ sw) h (fun ω i => δ ω (sw i)) hp hk hpδ hpos hangle hlast] with ω hc
    simp only [Function.comp_apply, hsw0, hsw1] at hc
    obtain ⟨-, hs, hl, -⟩ := hc
    have ha : ∀ i, IsLine (sheets p (φ 1) (δ ω 1) i) := fun i => (hl i 0).1
    have hb : ∀ j, IsLine (sheets p (φ 0) (δ ω 0) j) := fun j => (hl 0 j).2.1
    refine ⟨fun i => heq ω 0 i ▸ hb _, fun j => heq ω 1 j ▸ ha _, fun i j s t hst => ?_⟩
    rw [← heq ω 0 i, ← heq ω 1 j]
    exact (lines_of ha hb hs _ _ hst).2

/-- One deck is the next one after a translation by a full turn. -/
theorem sheets_one (p : Seed) (θ : ℝ) (γ : Ray) : (sheets p θ γ 1).pos = deck 1 ∘ (sheets p θ γ 0).pos := by
  have h0 : (sheets p θ γ 0).pos = Ray.logPath ⊤ γ := deck_zero_comp _
  rw [h0]
  rfl

/-- **The partition for one realization.** -/
theorem logPartition_of_lines {p : Seed} {θ : Fin 2 → ℝ} {γ : Fin 2 → Ray} (hl : Lines p θ γ)
    (hb : (sheets p (θ 0) (γ 0) 0).between (sheets p (θ 1) (γ 1) 0) (sheets p (θ 0) (γ 0) 1)) :
    logPartition (sheets p (θ 0) (γ 0) 0) (sheets p (θ 1) (γ 1) 0) (sheets p (θ 0) (γ 0) 1) := by
  have a0 := properLine_of_isLine (hl.1 0)
  have a1 := properLine_of_isLine (hl.1 1)
  have b0 := properLine_of_isLine (hl.2.1 0)
  have ns : ∀ i, NoShare (sheets p (θ 0) (γ 0) i).pos (sheets p (θ 1) (γ 1) 0).pos := fun i x y x' y' hxy _ he =>
    hl.2.2 i 0 x y hxy (he ▸ image_subset_range _ _)
  exact logPartition_of a0 b0 (sheets_one p _ _) (below_of_up a0 b0 fun z hz => (hb hz).1)
    (below_of_down b0 a1 fun z hz => (hb hz).2) (ns 0) (ns 1)

end IGBlueprint.Lib.N29_5Fin
