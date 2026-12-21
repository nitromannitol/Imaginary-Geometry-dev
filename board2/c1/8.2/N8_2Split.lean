import IGBlueprint.Lib.N8_2Down

/-!
# Node 8.2: matched records and the downward comparison (C1 board draft, not compiled)

`N8_2Down.RecordNear k` couples the upward end data of the changed and original walls and asks for
near downward kernels on a matched set. IG.tex 3263-3298 obtains it in two steps:

* matching the records ("bounded Girsanov ... match the records with probability tending to one";
  "the extra arc shrinks to the top in probability");
* comparing the downward laws "first for fixed common record and then by bounded convergence".

Here both steps are stated for an arbitrary family `M ρ` of measurable matched sets, indexed by a
tolerance `ρ > 0`:

* `UpMatch k M`: for every tolerance the end data couple with unmatched mass tending to zero.
* `DownMatch k M`: for every `ε` some tolerance makes matched kernels `ε`-near, for original records
  in a measurable set of mass `≥ 1 - ε`. This set lets the bound be uniform.
* `recordNear_of_match`: `UpMatch` and `DownMatch` give `RecordNearK` (for any kernel `K` of the
  downward arc given the end data: the literal `downKernel k` or a measurable reading
  `readKernel k Φ`).
* `downMatch_of_levels`: `DownMatch` from measurable increasing levels covering almost every
  original record. This is the "for fixed common record, then bounded convergence" step, which uses
  continuity of the (probability) record law from above.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Split

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down

/-- The law of the upward end data along a wall. -/
def upLaw (k : ℝ) (u : Wall) : Measure UpData :=
  ((passWord k .left u).field k).map (upData k u)

/-- **Matched records (C1, C2).** For every tolerance `ρ`, the end data of the changed and the
original wall couple with unmatched mass eventually below any `ε`. -/
def UpMatch (k : ℝ) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ J : Measure (UpData × UpData), IsProbabilityMeasure J ∧
        J.map Prod.fst = upLaw k (w.changeTop (c n)) ∧ J.map Prod.snd = upLaw k w ∧
        J (M ρ)ᶜ ≤ ENNReal.ofReal ε

/-- **The downward comparison at matched records (C3-C6).** For every `ε`, some tolerance makes the
downward kernels of matched pairs `ε`-near, for original records in a measurable set whose
complement has mass at most `ε`. -/
def DownMatch (k : ℝ) (K : UpData → Measure Curve) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A →
        N8_2Prox.Near ε (ENNReal.ofReal ε) (K l.1) (K l.2)

theorem ofReal_quarter {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
  have h4 : 0 ≤ ε / 4 := by linarith
  rw [← ENNReal.ofReal_add h4 h4]
  congr 1
  ring

/-- **RecordNear from matched records and the matched downward comparison.** -/
theorem recordNear_of_match {k : ℝ} {K : UpData → Measure Curve} {M : ℝ → Set (UpData × UpData)}
    (hM : ∀ ρ, MeasurableSet (M ρ)) (hup : UpMatch k M) (hdown : DownMatch k K M) :
    RecordNearK k K := by
  intro w c hw ht hc hcl ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨ρ, hρ, A, hA, hAc, hnear⟩ := hdown w hw ht (ε / 4) hε4
  filter_upwards [hup w c hw ht hc hcl ρ hρ (ε / 4) hε4] with n hn
  obtain ⟨J, hJ, hJ1, hJ2, hJM⟩ := hn
  have hsnd : J (Prod.snd ⁻¹' Aᶜ) = upLaw k w Aᶜ := by
    rw [← hJ2, Measure.map_apply measurable_snd hA.compl]
  refine ⟨J, M ρ ∩ Prod.snd ⁻¹' A, hJ, (hM ρ).inter (measurable_snd hA), hJ1, hJ2, ?_, ?_⟩
  · have e : (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = (M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ := by
      rw [Set.compl_inter, Set.preimage_compl]
    calc J (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = J ((M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ) := by rw [e]
      _ ≤ J (M ρ)ᶜ + J (Prod.snd ⁻¹' Aᶜ) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add hJM (hsnd.le.trans hAc)
      _ = ENNReal.ofReal (ε / 2) := ofReal_quarter hε
  · rintro l ⟨hlM, hlA⟩
    exact N8_2Prox.near_mono (by linarith)
      (ENNReal.ofReal_le_ofReal (by linarith)) (hnear l hlM hlA)

/-- The record law along a valid wall is finite (7.3: the pass field is a probability). -/
theorem isFinite_upLaw (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {w : Wall}
    (hw : w.valid) : IsFiniteMeasure (upLaw k w) := by
  haveI : IsProbabilityMeasure ((passWord k .left w).field k) := (h73 k .left w hk hw).2.1
  exact Measure.isFiniteMeasure_map _ _

/-- **The downward comparison from levels (for fixed common record, then bounded convergence).**
For each `ε`, measurable increasing levels `A m` of original records cover almost every record,
and at level `m` the tolerance `1/(m+1)` makes matched kernels `ε`-near. Continuity of the finite
record law from above then gives `DownMatch`. -/
theorem downMatch_of_levels (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {K : UpData → Measure Curve} {M : ℝ → Set (UpData × UpData)}
    (hlev : ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
      ∃ A : ℕ → Set UpData, (∀ m, MeasurableSet (A m)) ∧ Monotone A ∧
        (∀ᵐ l ∂upLaw k w, ∃ m, l ∈ A m) ∧
        ∀ m, ∀ l ∈ M (1 / ((m : ℝ) + 1)), l.2 ∈ A m →
          N8_2Prox.Near ε (ENNReal.ofReal ε) (K l.1) (K l.2)) :
    DownMatch k K M := by
  intro w hw ht ε hε
  obtain ⟨A, hAm, hAmono, hAae, hAnear⟩ := hlev w hw ht ε hε
  haveI := isFinite_upLaw h73 hk hw
  have hanti : Antitone fun m => (A m)ᶜ := fun i j hij => compl_subset_compl.2 (hAmono hij)
  have hlim : Tendsto (fun m => upLaw k w (A m)ᶜ) atTop (𝓝 (upLaw k w (⋂ m, (A m)ᶜ))) :=
    tendsto_measure_iInter_atTop (μ := upLaw k w) (s := fun m => (A m)ᶜ)
      (fun m => (hAm m).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : upLaw k w (⋂ m, (A m)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hAae)
    intro l hl
    simp only [Set.mem_iInter, Set.mem_compl_iff] at hl
    simp only [Set.mem_setOf_eq, not_exists]
    exact hl
  rw [h0] at hlim
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, A m, hAm m, hm.le, ?_⟩
  exact hAnear m

end IGBlueprint.Lib.N8_2Split
