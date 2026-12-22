import IGBlueprint.Lib.N8_3_n8_3_strict
import IGBlueprint.Lib.N8_3Steps
import IGBlueprint.Lib.N8_3UniformRestart
import IGBlueprint.Lib.N8_3S58
import IGBlueprint.Lib.N8_3Slices
import IGBlueprint.Lib.N8_3FarEnd
import IGBlueprint.Lib.N8_3Exact
import IGBlueprint.Lib.N8_3Glue
import IGBlueprint.Lib.N8_3FarAgree
import IGBlueprint.Lib.N8_3FarReady

/-!
# Node 8.4: the three-walk coupling

The coupling of node 8.3 also carries the walk of the near word `v n`; this module keeps it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3.Root

open IGBlueprint IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_2Up

/-- The 8.3 coupling together with the near stage: a triple (stage of `w`, stage of `v n`,
stage of the far word of `v n`). Same proof as node 8.3. -/
theorem farTriple (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (T : ℕ → Measure (Stage × Stage × Stage)) (ε : ℕ → ℝ),
      (∀ n, (T n).map (fun x => x.1) = stageLaw k w ∧ (T n).map (fun x => x.2.1) = stageLaw k (v n) ∧
        (T n).map (fun x => x.2.2) = stageLaw k ((v n).lastLeft (L n))) ∧
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => T n {x | ¬ ((AlignAt w (v n) (ε n) x.1 x.2.1 ∧
          (x.1.life = ⊤ → x.2.1.η = x.1.η ∧ x.2.1.W = x.1.W)) ∧
          AgreeWithin (v n) (2 * Real.sqrt (L n)) x.2.1 x.2.2)}) atTop (𝓝 0) ∧
      ∀ B, Beyond w B → Tendsto (fun n => T n
        {x | ¬ (x.1.life = ⊤ → CommonCut B (L n) x.1 x.2.2)}) atTop (𝓝 0) := by
  obtain ⟨J₁, ε, hJ₁, hε, hP₁⟩ := exact81 k hk w v hw hd
  obtain ⟨J₂, hJ₂, hP₂⟩ := farAgree k hk w v L hw hL hb
  have hfar := farWord_ready w v L hw hb
  have hT := fun n => glueStage k hk.1 w (v n) ((v n).lastLeft (L n)) hw.1.1 (hw.2.1 n).1 (hfar n).1
    (J₁ n) (J₂ n) (hJ₁ n) (hJ₂ n)
  choose T hT12 hT23 using hT
  have m12 : Measurable fun x : Stage × Stage × Stage => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m23 : Measurable fun x : Stage × Stage × Stage => (x.2.1, x.2.2) := measurable_snd
  have m13 : Measurable fun x : Stage × Stage × Stage => (x.1, x.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have m3 : Measurable fun x : Stage × Stage × Stage => x.2.2 := measurable_snd.comp measurable_snd
  set J : ℕ → Measure (Stage × Stage) := fun n => (T n).map fun x => (x.1, x.2.2) with hJdef
  have hfst : ∀ n, (T n).map (fun x => x.1) = stageLaw k w := by
    intro n
    have h : ((T n).map fun x => (x.1, x.2.1)).map Prod.fst = stageLaw k w := by
      rw [hT12 n]; exact (hJ₁ n).1
    rwa [Measure.map_map measurable_fst m12] at h
  have hthd : ∀ n, (T n).map (fun x => x.2.2) = stageLaw k ((v n).lastLeft (L n)) := by
    intro n
    have h : ((T n).map fun x => (x.2.1, x.2.2)).map Prod.snd = stageLaw k ((v n).lastLeft (L n)) := by
      rw [hT23 n]; exact (hJ₂ n).2
    rwa [Measure.map_map measurable_snd m23] at h
  have hJS : JoinedStages k w (fun n => (v n).lastLeft (L n)) J := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [hJdef]; dsimp only
      rw [Measure.map_map measurable_fst m13]; exact hfst n
    · rw [hJdef]; dsimp only
      rw [Measure.map_map measurable_snd m13]; exact hthd n
  have le12 : ∀ n (S : Set (Stage × Stage)), T n ((fun x => (x.1, x.2.1)) ⁻¹' S) ≤ J₁ n S := by
    intro n S
    rw [← hT12 n]; exact Measure.le_map_apply m12.aemeasurable S
  have le23 : ∀ n (S : Set (Stage × Stage)), T n ((fun x => (x.2.1, x.2.2)) ⁻¹' S) ≤ J₂ n S := by
    intro n S
    rw [← hT23 n]; exact Measure.le_map_apply m23.aemeasurable S
  have le1 : ∀ n (S : Set Stage), T n ((fun x => x.1) ⁻¹' S) ≤ stageLaw k w S := by
    intro n S
    rw [← hfst n]; exact Measure.le_map_apply measurable_fst.aemeasurable S
  have le3 : ∀ n (S : Set Stage),
      T n ((fun x => x.2.2) ⁻¹' S) ≤ stageLaw k ((v n).lastLeft (L n)) S := by
    intro n S
    rw [← hthd n]; exact Measure.le_map_apply m3.aemeasurable S
  have hprob := prob_stage hk.1 hw.1.1
  have hGw : ∀ᵐ a ∂stageLaw k w, a ∈ IGBlueprint.Lib.N4_6Gen.Gen :=
    IGBlueprint.Lib.N8_2Arc.ae_gen_stageLaw hk.1 hw.1.1
  have hGc : ∀ n, ∀ᵐ c ∂stageLaw k ((v n).lastLeft (L n)), c ∈ IGBlueprint.Lib.N4_6Gen.Gen :=
    fun n => IGBlueprint.Lib.N8_2Arc.ae_gen_stageLaw hk.1 (hfar n).1
  have nul1 : ∀ n, T n ((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) = 0 := fun n =>
    le_antisymm ((le1 n _).trans (ae_iff.1 hGw).le) (zero_le)
  have nul3 : ∀ n, T n ((fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) = 0 := fun n =>
    le_antisymm ((le3 n _).trans (ae_iff.1 (hGc n)).le) (zero_le)
  have hε1 : ∀ᶠ n in atTop, ε n ≤ 1 := hε.eventually (Iic_mem_nhds one_pos)
  have third : ∀ δ : ℝ≥0∞, 0 < δ → 0 < δ / 3 := fun δ hδ =>
    ENNReal.div_pos hδ.ne' (by simp)
  have half : ∀ δ : ℝ≥0∞, 0 < δ → 0 < δ / 4 := fun δ hδ =>
    ENNReal.div_pos hδ.ne' (by simp)
  have hsq : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hsnd : ∀ n, (T n).map (fun x => x.2.1) = stageLaw k (v n) := by
    intro n
    have h : ((T n).map fun x => (x.1, x.2.1)).map Prod.snd = stageLaw k (v n) := by
      rw [hT12 n]; exact (hJ₁ n).2
    rwa [Measure.map_map measurable_snd m12] at h
  refine ⟨T, ε, fun n => ⟨hfst n, hsnd n, hthd n⟩, hε, ?_, fun B hB => ?_⟩
  · have hsum : Tendsto (fun n => J₁ n {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
          (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} +
        J₂ n {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) atTop (𝓝 0) := by
      simpa using hP₁.add hP₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun n => ?_)
    have hcov : {x : Stage × Stage × Stage | ¬ ((AlignAt w (v n) (ε n) x.1 x.2.1 ∧
          (x.1.life = ⊤ → x.2.1.η = x.1.η ∧ x.2.1.W = x.1.W)) ∧
          AgreeWithin (v n) (2 * Real.sqrt (L n)) x.2.1 x.2.2)} ⊆
        ((fun x => (x.1, x.2.1)) ⁻¹' {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
            (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} ∪
          (fun x => (x.2.1, x.2.2)) ⁻¹' {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) := by
      intro x hx
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_setOf_eq, not_or, not_not] at hcon
      exact hx hcon
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add (le12 n _) (le23 n _)))
  · -- surviving walks
    have hB0 : 0 < B := by
      have h0 : (0 : ℝ) ∈ w.marks := by
        simp [Word.marks, InteractingSLE.forceJumpSet]
      simpa using hB 0 h0
    have hB1 : Beyond w (B + 1) := fun x hx => (hB x hx).trans (lt_add_one B)
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := ((tail_small hGw (meas_lateReturn (B + 2)) (anti_lateReturn (B + 2))
      (exists_not_lateReturn (B + 2))).eventually (Iic_mem_nhds (half δ hδ))).exists
    have h3 := ENNReal.tendsto_nhds_zero.1 (noReturn k hk w v L hw hd ht hL hb (B + 1) hB1)
      (δ / 4) (half δ hδ)
    have hE := farEndpoint k hk w v L hw ht hL hb (B + 1) hB1
    set R : ℝ := max ((N : ℝ) + 1) (B + 3) with hRdef
    have h1 := ENNReal.tendsto_nhds_zero.1 hP₁ (δ / 4) (half δ hδ)
    have h2 := ENNReal.tendsto_nhds_zero.1 hP₂ (δ / 4) (half δ hδ)
    filter_upwards [h1, h2, h3, hE, hsq.eventually_ge_atTop (R + 1)] with n h1 h2 h3 h4 h5
    set M : Set (Stage × Stage) := cutSet B (L n) ∪ {p | p.1.life < ⊤} with hM
    have hMm : MeasurableSet M :=
      (meas_cutSet _ _).union (measurableSet_lt (meas_life.comp measurable_fst) measurable_const)
    have hsub : {p : Stage × Stage | ¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)} ⊆ Mᶜ := by
      intro p hp hpM
      apply hp
      intro hl
      rcases hpM with h | h
      · exact commonCut_of_mem h
      · exact absurd hl (ne_of_lt h)
    refine (measure_mono (show {x : Stage × Stage × Stage |
        ¬ (x.1.life = ⊤ → CommonCut B (L n) x.1 x.2.2)} ⊆
        (fun x : Stage × Stage × Stage => (x.1, x.2.2)) ⁻¹' Mᶜ from
      fun x hx => hsub (a := (x.1, x.2.2)) hx)).trans ?_
    set U : Set Stage := returnSet (B + 1) (Real.sqrt (L n)) with hUdef
    set E : Set Stage := {c | c.life < ⊤ → B + 1 < ‖c.η c.life.toNNReal‖ →
      ∃ x : ℝ, c.endPoint = realPt x ∧ x ≤ -(L n)} with hEdef
    have hU : stageLaw k ((v n).lastLeft (L n)) U ≤ δ / 4 := h3
    have nulE : T n ((fun x => x.2.2) ⁻¹' Eᶜ) = 0 :=
      le_antisymm ((le3 n _).trans (ae_iff.1 h4).le) (zero_le)
    have hcov : (fun x : Stage × Stage × Stage => (x.1, x.2.2)) ⁻¹' Mᶜ ⊆
        ((fun x => (x.1, x.2.1)) ⁻¹' {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
            (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} ∪
          (fun x => (x.2.1, x.2.2)) ⁻¹' {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) ∪
        (((fun x => x.1) ⁻¹' lateReturn (B + 2) N ∪ (fun x => x.2.2) ⁻¹' U) ∪
          (((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
            (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) ∪ (fun x => x.2.2) ⁻¹' Eᶜ)) := by
      rintro ⟨a, b, c⟩ hx
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_setOf_eq, mem_compl_iff, not_or, not_not] at hcon
      obtain ⟨⟨hab, hbc⟩, ⟨hlr, hcU⟩, ⟨ha, hc⟩, hcE⟩ := hcon
      apply hx
      rcases eq_or_ne a.life ⊤ with htop | htop
      swap
      · exact Or.inr (lt_top_iff_ne_top.2 htop)
      obtain ⟨hη, hW⟩ := hab.2 htop
      have hbl : b.life = ⊤ := by
        obtain ⟨e, he, -, -, hlife, -, -⟩ := hab.1
        rw [hlife, htop]
        exact ENNReal.mul_top (pow_ne_zero _ (by exact_mod_cast he.ne'))
      exact Or.inl (cut_step ha hc htop hbl hη hW hbc hB0.le
        (le_max_left _ _) (le_max_right _ _) h5 hlr hcU hcE)
    refine (measure_mono hcov).trans ?_
    refine (measure_union_le _ _).trans ?_
    have hA := (measure_union_le (μ := T n) _ _).trans
      (add_le_add ((le12 n _).trans h1) ((le23 n _).trans h2))
    have hBb : T n (((fun x => x.1) ⁻¹' lateReturn (B + 2) N ∪ (fun x => x.2.2) ⁻¹' U) ∪
        (((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
          (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) ∪ (fun x => x.2.2) ⁻¹' Eᶜ)) ≤
        δ / 4 + δ / 4 := by
      refine (measure_union_le _ _).trans ?_
      rw [measure_union_null (measure_union_null (nul1 n) (nul3 n)) nulE, add_zero]
      exact (measure_union_le _ _).trans (add_le_add ((le1 n _).trans hN) ((le3 n _).trans hU))
    refine (add_le_add hA hBb).trans (le_of_eq ?_)
    rw [show δ / 4 + δ / 4 + (δ / 4 + δ / 4) = 4 * (δ / 4) by ring]
    exact ENNReal.mul_div_cancel (by simp) (by simp)

end IGBlueprint.Lib.N8_3.Root
