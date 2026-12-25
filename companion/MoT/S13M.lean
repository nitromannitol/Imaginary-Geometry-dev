import MoT.S13MK

/-!
# 13.M1 and 13.M2: the length on a ray does not depend on the cut in which it is read (`17-splits.tex` 100 to 125, 188 to 204; `18-cyclic.tex` 86 to 108)

* Clause 1 (`S13MF.seam_iff`): the pieces of the middle sector `B` give a part of the reading of `V` along the first ray, with the same values (`S13ME.outer_pos`: what is lost
  are contacts with the second ray, which are null by 13.O in `V`). This part is dense, so `A` matches `B` if and only if it matches `V`.
* Clause 2 (`S13MG.inner_iff`): the banks of `A` and `B` on the first ray are the same in the cut of `U` and in the chain; charts are injective, and two pieces have only
  their marks in common.
* The other ray in the pieces of `V` (`U`) is an independent chord in each of them (`S13MH.inner_law`).
All lemmas are written for a side, so the second ray needs no new proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0
open MoT.S13S2 (measurable_keep)

variable {γ x y z : ℝ}

theorem of_keep0 {r : RawChain (Dec hWin 2)} {d : CutData} : d.Of γ half (walls 0) (keep 0 r) ↔ d.Of γ half (walls 0) r :=
  S13S2.of_map (fun c _ => c 0) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d

theorem of_keep1 {r : RawChain (Dec hWin 2)} {d : CutData} : d.Of γ half (walls 1) (keep 1 r) ↔ d.Of γ half (walls 2) r :=
  S13S2.of_map (fun c _ => c 1) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d

theorem Seam.symm {a e : CutData} {s t : Side} (h : Seam γ a s e t) : Seam γ e t a s := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := matched_iff.1 h1
  exact ⟨matched_iff.2 ⟨h5, h4, h6.symm⟩, h3, h2⟩

/-- What holds for the cut at one ray of almost every chain with two rays holds for almost every cut. -/
theorem push_keep {P : Measure (RawChain (Dec hWin 2))} [IsProbabilityMeasure P] (j : _root_.Fin 2) {T : RawChain (Dec hWin 1) → Prop}
    (h : ∀ᵐ r ∂P, T (keep j r)) : ∀ᵐ p ∂P.map (keep j), T p := by
  have := std_raw 1
  have := std_raw 2
  filter_upwards [ae_map_exists (measurable_keep j) h] with p ⟨r, hr, e⟩
  exact e ▸ hr

section Main

variable (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
  (hρ : ∀ᵐ r ∂ρ, RegChain γ r)
include hγ hx hy hz hρ

/-- The hypotheses for the first ray, with the side `V`. -/
theorem cfgV {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r)
    (hV : HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ))) : ∀ᵐ r ∂fan3 γ x y z ρ, Cfg γ r 0 1 .left := by
  have hB := ae_base hγ hx hy hz hρ
  obtain ⟨ρ', _, h1, -, h3⟩ := lawV hγ hx hy hz hρ hreg hV
  rw [← keep0 hγ hx hy hz] at hV
  refine ae_cfg hγ hy hz hB h1 h3 (ae_reg_lists (s := .right) hB hreg (S13S2.law_map (measurable_keep 0) hV)) fun r B e he d hd => ?_
  obtain ⟨b, hb⟩ := B.lists 2
  obtain ⟨F, hF, h4, -⟩ := B.nestsV he d b hd hb
  exact ⟨F, hF, h4⟩

/-- The hypotheses for the second ray, with the side `U`. -/
theorem cfgU {ρU : Measure (RawChain HField)} [IsProbabilityMeasure ρU] (hreg : ∀ᵐ r ∂ρU, RegChain γ r)
    (hU : HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ))) : ∀ᵐ r ∂fan3 γ x y z ρ, Cfg γ r 1 0 .right := by
  have hB := ae_base hγ hx hy hz hρ
  obtain ⟨ρ', _, h1, -, h3⟩ := lawU hγ hx hy hz hρ hreg hU
  rw [← keep1 hγ hx hy hz] at hU
  refine ae_cfg hγ hx hy hB h1 h3 (ae_reg_lists (s := .left) hB hreg (S13S2.law_map (measurable_keep 1) hU)) fun r B e he d hd => ?_
  obtain ⟨b, hb⟩ := B.lists 0
  obtain ⟨F, hF, -, h4⟩ := B.nestsU he b d hb hd
  exact ⟨F, hF, h4⟩

end Main

open scoped Topology NNReal Real in
/-- **13.M1, the first ray**. -/
theorem length_first_ray : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r),
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      ((∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) → CutMatches γ (cutAux γ x (y + z) ρ)) ∧
      ∀ (ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρB], (∀ᵐ r ∂ρB, RegChain γ r) →
        HasLawOn (fan3 γ x y z ρ) (sector γ 1) (ρB.map (plainBeads γ)) →
        CutMatches γ (cutAux γ x (y + z) ρ) → ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      (CutMatches γ (cutAux γ x y ρU) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) := by
  intro γ x y z hγ hx hy hz ρ _ hρ
  have hB := ae_base hγ hx hy hz hρ
  have := prob_fan3 hγ hx hy hz
  have hP : IsProbabilityMeasure (fan3 γ x y z ρ) := S13S2.prob_decorate _ _
  refine ⟨fun ρV _ hreg hV => ⟨fun H => ?_, fun ρB _ hrB hlB H => ?_⟩, fun ρU _ hreg hU => ?_⟩
  · have h1 : ∀ᵐ r ∂fan3 γ x y z ρ, (∃ d, IsCut γ (keep 0 r) d) ∧ ∀ d, IsCut γ (keep 0 r) d → Matches γ (keep 0 r) d := by
      filter_upwards [hB, cfgV hγ hx hy hz hρ hreg hV, H] with r B C S
      refine ⟨B.cut 0, fun g hg => (B.reads 0 g hg).matches (C.back wall_left (hg .left) (hg .right) fun d hd => ?_)⟩
      obtain ⟨b, hb⟩ := B.lists 2
      exact S _ (three (of_keep0.1 (hg .left)) hd hb)
    have h2 := push_keep 0 (T := fun p => (∃ d, IsCut γ p d) ∧ ∀ d, IsCut γ p d → Matches γ p d) h1
    rwa [keep0 hγ hx hy hz] at h2
  · rw [← keep0 hγ hx hy hz] at H
    filter_upwards [hB, cfgV hγ hx hy hz hρ hreg hV, ae_reg_mid hB hrB hlB, ae_of_ae_map (measurable_keep 0).aemeasurable H] with r B C hm h1 d hd
    refine C.forth wall_left (of_keep0.2 (hd 0)) (hd 1) (hm _ (hd 1)) fun e he => ?_
    have hg : IsCut γ (keep 0 r) (fun s => s.select (d 0) e) := fun s => by
      cases s
      exacts [of_keep0.2 (hd 0), he]
    exact Sk13.Matches.seamOK (h1.2 _ hg)
  · obtain ⟨ρ', _, h1, h2, h3⟩ := lawU hγ hx hy hz hρ hreg hU
    rw [clause2 (i₀ := 0) (i₁ := 1) hγ hx hy hB h1 hreg h2 h3 (fun c => by simp [walls, Side.select]) wall_left fun r B e he => B.nestsU he]
    refine eventually_congr (hB.mono fun r B => ⟨fun h d hd => h _ _ (hd 0) (hd 1), fun h d₀ d₁ h0 h1 => ?_⟩)
    obtain ⟨b, hb⟩ := B.lists 2
    exact h _ (three h0 h1 hb)

open scoped Topology NNReal Real in
/-- **13.M2, the second ray**. -/
theorem length_second_ray : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r),
    (∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      ((∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) → CutMatches γ (cutAux γ (x + y) z ρ)) ∧
      ∀ (ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρB], (∀ᵐ r ∂ρB, RegChain γ r) →
        HasLawOn (fan3 γ x y z ρ) (sector γ 1) (ρB.map (plainBeads γ)) →
        CutMatches γ (cutAux γ (x + y) z ρ) → ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) ∧
    ∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      (CutMatches γ (cutAux γ y z ρV) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) := by
  intro γ x y z hγ hx hy hz ρ _ hρ
  have hB := ae_base hγ hx hy hz hρ
  have := prob_fan3 hγ hx hy hz
  have hP : IsProbabilityMeasure (fan3 γ x y z ρ) := S13S2.prob_decorate _ _
  refine ⟨fun ρU _ hreg hU => ⟨fun H => ?_, fun ρB _ hrB hlB H => ?_⟩, fun ρV _ hreg hV => ?_⟩
  · have h1 : ∀ᵐ r ∂fan3 γ x y z ρ, (∃ d, IsCut γ (keep 1 r) d) ∧ ∀ d, IsCut γ (keep 1 r) d → Matches γ (keep 1 r) d := by
      filter_upwards [hB, cfgU hγ hx hy hz hρ hreg hU, H] with r B C S
      refine ⟨B.cut 1, fun g hg => (B.reads 1 g hg).matches (Seam.symm (C.back wall_right (hg .right) (hg .left) fun d hd => ?_))⟩
      obtain ⟨b, hb⟩ := B.lists 0
      exact Seam.symm (S _ (three hb hd (of_keep1.1 (hg .right))))
    have h2 := push_keep 1 (T := fun p => (∃ d, IsCut γ p d) ∧ ∀ d, IsCut γ p d → Matches γ p d) h1
    rwa [keep1 hγ hx hy hz] at h2
  · rw [← keep1 hγ hx hy hz] at H
    filter_upwards [hB, cfgU hγ hx hy hz hρ hreg hU, ae_reg_mid hB hrB hlB, ae_of_ae_map (measurable_keep 1).aemeasurable H] with r B C hm h1 d hd
    refine Seam.symm (C.forth wall_right (of_keep1.2 (hd 2)) (hd 1) (hm _ (hd 1)) fun e he => ?_)
    have hg : IsCut γ (keep 1 r) (fun s => s.select e (d 2)) := fun s => by
      cases s
      exacts [he, of_keep1.2 (hd 2)]
    exact Seam.symm (Sk13.Matches.seamOK (h1.2 _ hg))
  · obtain ⟨ρ', _, h1, h2, h3⟩ := lawV hγ hx hy hz hρ hreg hV
    rw [clause2 (i₀ := 1) (i₁ := 2) hγ hy hz hB h1 hreg h2 h3 wall_right (fun c => by simp [walls, Side.select]) fun r B e he => B.nestsV he]
    refine eventually_congr (hB.mono fun r B => ⟨fun h d hd => h _ _ (hd 1) (hd 2), fun h d₀ d₁ h0 h1 => ?_⟩)
    obtain ⟨b, hb⟩ := B.lists 0
    exact h _ (three hb h0 h1)

end MoT.S13M
