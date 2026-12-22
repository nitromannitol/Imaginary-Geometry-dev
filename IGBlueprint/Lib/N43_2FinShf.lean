import IGBlueprint.Lib.N43_2FinDsc
import IGBlueprint.Lib.N43_2FinNull

/-!
# Node 43.2: null sets near an interval without changes

`shiftStep`: `ShiftStep` from the frozen statement of node 31.2. On the half-disc the event is read from the field (`Bad`); by
`disc_ac` it is enough to treat the field of a constant height, and there `flat_null` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The sequence of exit positions goes to the real axis, with real part in `A`. -/
def Bad (A : Set ℝ) (e : ℕ → ℂ) : Prop :=
  limsup (fun n => (e n).re) atTop ∈ A ∧ Tendsto (fun n => (e n).im) atTop (𝓝 0)

theorem measurableSet_bad {X : Type} [MeasurableSpace X] {A : Set ℝ} (hA : MeasurableSet A) {e : ℕ → X → ℂ}
    (he : ∀ n, Measurable (e n)) : MeasurableSet {g | Bad A fun n => e n g} := by
  have h1 : Measurable fun g => limsup (fun n => (e n g).re) atTop :=
    Measurable.limsup fun n => Complex.measurable_re.comp (he n)
  exact (h1 hA).inter (measurableSet_tendsto (𝓝 0) fun n => Complex.measurable_im.comp (he n))

/-- A ray which lands at a point of `A` inside the levels has bad exit positions. -/
theorem bad_of_lands {D : ℕ → Window} {x : ℝ → ℂ} {I : Set ℝ} {e : ℕ → ℂ} {T : ℕ → ℝ} (hD : Levels D z) (hP : Path z x I)
    (h : Exits D x I e T) (hs : ∀ t ∈ I, x t ∈ ⋃ n, points (D n)) {A : Set ℝ} {y : ℝ} (hy : y ∈ A)
    (hl : Tendsto (fun t => pt (x t)) (late I) (𝓝 (realPt y))) : Bad A e := by
  have h1 := hl.comp (exits_late hD hP h fun t ht _ => hs t ht)
  have h2 : Tendsto (fun n => pt (e n)) atTop (𝓝 (realPt y)) := h1.congr fun n => by rw [h.eq n]; rfl
  have h3 : Tendsto e atTop (𝓝 (y : ℂ)) := (OnePoint.isOpenEmbedding_coe (X := ℂ)).toIsEmbedding.tendsto_nhds_iff.2 h2
  refine ⟨by rw [(tendsto_re h2).limsup_eq]; exact hy, ?_⟩
  have h4 := (Complex.continuous_im.tendsto (y : ℂ)).comp h3
  rw [Complex.ofReal_im] at h4
  exact h4

/-- A ray with bad exit positions in a bounded set lands at a point of `A`. -/
theorem lands_of_bad {D : ℕ → Window} {x : ℝ → ℂ} {I : Set ℝ} {e : ℕ → ℂ} {T : ℕ → ℝ} (hD : Levels D z) (hP : Path z x I)
    (h : Exits D x I e T) {K : Set ℂ} (hK : IsCompact K) (heK : ∀ n, e n ∈ K) {A : Set ℝ} (hB : Bad A e) {q : Sph}
    (hq : q ∈ frontier half) (hl : Tendsto (fun t => pt (x t)) (late I) (𝓝 q)) : ∃ y ∈ A, q = realPt y := by
  have h1 := hl.comp (exits_late hD hP h fun t ht h2 => by
    have h3 := tendsto_nhds_unique ((Complex.continuous_im.tendsto (x t)).comp h2) hB.2
    exact absurd h3 (hP.maps ht).ne')
  have h2 : Tendsto (fun n => pt (e n)) atTop (𝓝 q) := h1.congr fun n => by rw [h.eq n]; rfl
  have h3 : q ∈ pt '' K :=
    (hK.image OnePoint.continuous_coe).isClosed.mem_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ (heK n))
  rcases frontier_cases hq with rfl | ⟨y, rfl⟩
  · obtain ⟨w, -, hw⟩ := h3
    exact absurd hw (OnePoint.coe_ne_infty w)
  · refine ⟨y, ?_, rfl⟩
    rw [← (tendsto_re h2).limsup_eq]
    exact hB.1

/-- **Almost every seed on a horizontal line misses the null set.** -/
theorem shiftStep (hE : Frozen31_2) : ShiftStep := by
  intro k θ b x₀ r r' hk hv hr hrr hd A hA0 w hw
  set ρ := (r + r') / 2
  have hρ1 : r < ρ := by simp only [ρ]; linarith
  have hρ2 : ρ < r' := by simp only [ρ]; linarith
  set c := b.value x₀
  set A' := toMeasurable volume A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hF : ∃ F, PlaneVersion (sd k) F := N43_1Fin.version_of frozen28_3 hk
  filter_upwards [flat_null hk θ c hw hA' ((measure_toMeasurable A).trans hA0)] with t ht hz
  set z := w + t
  have hzH : z ∈ H := hz.1
  obtain ⟨m, hm⟩ := exists_dl hρ1 hz
  let D : ℕ → Window := fun n => dl x₀ r ρ (n + m)
  have hD : Levels D z := levels_dl hρ1 hm
  have hDs : ∀ n, D n ≤ hb x₀ ρ := fun n => dl_sub hρ1 _
  have hbs : hb x₀ ρ ≤ hWin := fun u hu => hu.1
  let e : ℕ → Fld (hb x₀ ρ) → ℂ := fun n g => ev k θ z (D n) (D (n + 1)) (restrictField (D (n + 1)) g)
  have he : ∀ n, Measurable (e n) := fun n =>
    (measurable_ev hk hF (hD.mem n) (hD.step n)).comp (N25_2.measurable_restrictField (hDs _))
  have hee : ∀ n (h : HField), e n (restrictField (hb x₀ ρ) h) = ev k θ z (D n) (D (n + 1)) (restrictField (D (n + 1)) h) :=
    fun n h => by
      show ev k θ z (D n) (D (n + 1)) (restrictField (D (n + 1)) (restrictField (hb x₀ ρ) h)) = _
      rw [N43_1Fin.restrict_restrict (hDs _) hbs]
  have hres : Measurable (restrictField (hb x₀ ρ) : HField → Fld (hb x₀ ρ)) := N25_2.measurable_restrictField hbs
  -- the field of a constant height
  have h1 : ∀ᵐ h ∂(flat c).law, ¬ Bad A' fun n => e n (restrictField (hb x₀ ρ) h) := by
    filter_upwards [ht, exit_codes (θ := θ) hk hF (flat_valid c) hD, ae_fine_half (θ := θ) hk (flat_valid c) hzH,
      landStep hE k θ (flat c) z hk (flat_valid c) hzH] with h a1 ⟨T, a2⟩ a3 ⟨q, hq, a4⟩ hB
    simp only [hee] at hB
    have hP := path_of_fine a3
    have hcl : ∀ n, ev k θ z (D n) (D (n + 1)) (restrictField (D (n + 1)) h) ∈ closedBall (x₀ : ℂ) ρ := fun n => by
      have h5 : points (D n) ⊆ closedBall (x₀ : ℂ) ρ := fun u hu => ball_subset_closedBall (hDs n hu).2
      exact closure_minimal h5 isClosed_closedBall (a2.closure hP n)
    obtain ⟨y, hy, rfl⟩ := lands_of_bad hD hP a2 (isCompact_closedBall (x₀ : ℂ) ρ) hcl hB hq (lands_iff.1 a4)
    exact a1 y hy a4
  -- transfer
  have h2 : ∀ᵐ g ∂(flat c).law.map (restrictField (hb x₀ ρ)), ¬ Bad A' fun n => e n g :=
    (ae_map_iff hres.aemeasurable (measurableSet_bad hA' he).compl).2 h1
  have h3 := ae_of_ae_map hres.aemeasurable ((disc_ac k hv (hr.trans hρ1) hρ2 hd).ae_le h2)
  filter_upwards [h3, exit_codes (θ := θ) hk hF hv hD, ae_fine_half (θ := θ) hk hv hzH] with h a1 ⟨T, a2⟩ a3 x hx ⟨a4, a5⟩
  simp only [hee] at a1
  refine a1 (bad_of_lands hD (path_of_fine a3) a2 (fun s hs => ?_) (subset_toMeasurable _ _ hx) (lands_iff.1 a4))
  obtain ⟨n, hn⟩ := exists_dl hρ1 (a5 s hs)
  exact mem_iUnion.2 ⟨n, dl_mono hρ1 (Nat.le_add_right n m) hn⟩

end IGBlueprint.Lib.N43_2Fin
