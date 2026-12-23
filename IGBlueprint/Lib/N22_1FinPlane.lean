import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N22_1FinCGB
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N21_3FinNoise
import IGBlueprint.Lib.N21_3FinQuad

/-!
# Node 22.1: the integer of the plane field does not depend on the stop

For a plane prescription and a stop `τ` bounded above, `idx` is the integer which matches the
canonical lift of the field with the mean of the lifted ray at the time `τ`: near the origin
`rep h - r · idx - mean` vanishes. `idx_const`: this integer is almost surely the same at all
stops. The proof compares the centre of the mean, which is continuous in time, with conditionally
Gaussian increments of small variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {p : Seed}

theorem trace_isConnected {e : PlaneRay} (h0 : Tendsto e.η atBot (𝓝 0)) {t : ℝ}
    (hc : ContinuousOn e.η (Iic t)) : IsConnected (e.trace t) := by
  have h1 : IsConnected (e.η '' Iic t) := isConnected_Iic.image _ hc
  refine h1.subset_closure (subset_insert _ _) ?_
  rintro z (rfl | hz)
  · exact mem_closure_of_tendsto h0 ((eventually_le_atBot t).mono fun s hs => mem_image_of_mem _ hs)
  · exact subset_closure hz

theorem exists_ne_zero {e : PlaneRay} (he : e.admissible) (t : ℝ) : ∃ z ∈ e.trace t, z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hf := reciprocalDisk_inv he t
  have hg := (he.2 t).1
  have h0 := zero_mem_trace e t
  have htr : ∀ s, s ≤ t → e.trace s = e.trace t := fun s hs =>
    Subset.antisymm (trace_mono e hs) fun z hz => by rw [hcon z hz]; exact zero_mem_trace e s
  have hall : ∀ z : ℂ, z ∈ recipChart (e.inv t) '' Metric.ball 0 1 := fun z => by
    by_cases hz : z = 0
    · exact ⟨0, Metric.mem_ball_self one_pos, by rw [recipChart_zero hf, hz]⟩
    · obtain ⟨u, hu⟩ := starts_exterior hg.1 (inv_ne_zero hz)
      have h1 : z⁻¹ ∈ e.exterior t := by
        have h2 := hu (min u t) (min_le_left _ _)
        have h3 := htr (min u t) (min_le_right _ _)
        simp only [PlaneRay.exterior, PlaneRay.domain] at h2 ⊢
        rwa [h3] at h2
      have h4 : z⁻¹ ∈ (planePart (unboundedComp (e.trace t)) hf.1.1.2.1.1 : Set ℂ) := h1
      rw [← image_inv_recip hf] at h4
      obtain ⟨w, hw, hwz⟩ := h4
      rw [← inv_injective hwz]; exact hw.1
  have hconf := isConformalBijection_cInv hf
  have huniv : recipChart (e.inv t) '' Metric.ball 0 1 = univ := eq_univ_of_forall hall
  rw [huniv] at hconf
  have hd : Differentiable ℂ (cInv e t) := fun z => (hconf.1 z trivial).differentiableAt univ_mem
  have hb : Bornology.IsBounded (range (cInv e t)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    exact hconf.2.mapsTo trivial
  have h5 := hd.apply_eq_apply_of_bounded hb 0 1
  exact zero_ne_one (hconf.2.injOn trivial trivial h5)

theorem pit_outside {e : PlaneRay} (he : e.admissible) (t : ℝ) : Pit (e.outside t) := by
  have hg := (he.2 t).1
  have e1 : (e.outside t)ᶜ = e.trace t := compl_compl _
  have hK := isCompact_trace_of_admissible he t
  refine ⟨by rw [e1]; exact hK.isClosed, by rw [e1]; exact trace_isConnected hg.1 hg.2.2.1,
    by rw [e1]; exact zero_mem_trace e t, by rw [e1]; exact exists_ne_zero he t, ?_⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have : e.trace t = univ := by rw [← e1, h, compl_empty]
  exact noncompact_univ ℂ (this ▸ hK)

/-! ### Stops -/

section Stops

variable {ν : Measure (PlanePair p)} [IsProbabilityMeasure ν]

/-- the record at a stop -/
def hist (τ : PlaneRay → ℝ) (x : PlanePair p) := x.1.record p.ρ (τ x.1)

/-- the completed past at a stop -/
@[instance_reducible] def Fst (ν : Measure (PlanePair p)) (τ : PlaneRay → ℝ) :
    MeasurableSpace (PlanePair p) := readSigma ν (hist τ)

theorem fst_le (τ : PlaneRay → ℝ) :
    Fst ν τ ≤ (inferInstance : MeasurableSpace (PlanePair p)) := readSigma_le ν _

theorem stop_time {τ : PlaneRay → ℝ} (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) :
    AEStronglyMeasurable[Fst ν τ] (fun x => τ x.1) ν := by
  have h1 : AEMeasurable (fun x : PlanePair p => τ x.1) ν :=
    hτ.1.comp_aemeasurable measurable_fst.aemeasurable
  refine aesm_of_known h1 fun B hB => ?_
  refine ⟨{x | h1.mk _ x ∈ B}, mem_readSigma.2 ⟨h1.measurable_mk hB, {y | y.1 ∈ B},
    measurable_fst hB, ?_⟩, ?_⟩
  · filter_upwards [h1.ae_eq_mk] with x hx
    show h1.mk _ x ∈ B ↔ τ x.1 ∈ B
    rw [← hx]
  · filter_upwards [h1.ae_eq_mk] with x hx
    show τ x.1 ∈ B ↔ h1.mk _ x ∈ B
    rw [← hx]

theorem known_fst {τ : PlaneRay → ℝ} (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) (t : ℝ) :
    ∃ C : Set (ℝ → ℂ × ℝ × ℂ), MeasurableSet C ∧ ∀ᵐ x ∂ν, τ x.1 ≤ t ↔ x.1.past t ∈ C := by
  obtain ⟨B, ⟨C, hC, rfl⟩, h⟩ := hτ.2 t
  exact ⟨C, hC, ae_of_ae_map measurable_fst.aemeasurable h⟩

theorem meas_Iic {Ω' : Type*} {m : MeasurableSpace Ω'} {f : Ω' → ℝ}
    (h : ∀ t, MeasurableSet[m] (f ⁻¹' Iic t)) : Measurable[m] f := measurable_of_Iic h

theorem meas_prod {Ω' E E' : Type*} {m : MeasurableSpace Ω'} [MeasurableSpace E]
    [MeasurableSpace E'] {f : Ω' → E} {g : Ω' → E'} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun x => (f x, g x) := hf.prodMk hg

theorem meas_pi {Ω' I E : Type*} {m : MeasurableSpace Ω'} [MeasurableSpace E]
    {f : Ω' → I → E} (hf : ∀ i, Measurable[m] fun x => f x i) : Measurable[m] f :=
  measurable_pi_iff.2 hf

/-- the events read from the record at `τ` -/
@[instance_reducible] def kSig (ν : Measure (PlanePair p)) (τ : PlaneRay → ℝ) :
    MeasurableSpace (PlanePair p) where
  MeasurableSet' A := ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂ν, x ∈ A ↔ hist τ x ∈ C
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl s h := by
    obtain ⟨C, hC, h1⟩ := h
    exact ⟨Cᶜ, hC.compl, h1.mono fun x hx => not_congr hx⟩
  measurableSet_iUnion s h := by
    choose C hC h1 using h
    refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
    filter_upwards [ae_all_iff.2 h1] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

theorem kSig_of_eq {τ : PlaneRay → ℝ} {E : Type} [MeasurableSpace E] {X : PlanePair p → E}
    {g : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → E} (hg : Measurable g)
    (h : ∀ᵐ x ∂ν, X x = g (hist τ x)) : Measurable[kSig ν τ] X := fun B hB =>
  ⟨g ⁻¹' B, hg hB, h.mono fun x hx => by simp only [mem_preimage, hx]⟩

/-- dyadic times from above -/
def dyUp (n : ℕ) (s : ℝ) : ℝ := (⌈(2 : ℝ) ^ n * s⌉ : ℝ) / 2 ^ n

theorem tendsto_dyUp (s : ℝ) : Tendsto (fun n => dyUp n s) atTop (𝓝 s) := by
  have h1 : Tendsto (fun n : ℕ => s + ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 (s + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_) fun n => ?_
  · unfold dyUp
    rw [le_div_iff₀ (by positivity), mul_comm]; exact Int.le_ceil _
  · unfold dyUp
    show (⌈(2 : ℝ) ^ n * s⌉ : ℝ) / 2 ^ n ≤ s + (2 : ℝ)⁻¹ ^ n
    rw [div_le_iff₀ (by positivity), add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
    linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ n * s)]

/-- the record of the path read at a measurable time -/
theorem kSig_eval (hc : ∀ᵐ x ∂ν, x.1.admissible) {τ : PlaneRay → ℝ}
    (hh : AEMeasurable (hist (p := p) τ) ν)
    {g : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℝ} (hg : Measurable g) :
    Measurable[kSig ν τ] fun x => x.1.past (τ x.1) (g (hist τ x)) := by
  let f : ℕ → (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℂ × ℝ × ℂ := fun n y => y.2.1 (dyUp n (g y))
  have hf : ∀ n, Measurable (f n) := fun n => by
    have h1 : Measurable fun z : (ℝ → ℂ × ℝ × ℂ) × ℤ => z.1 ((z.2 : ℝ) / 2 ^ n) :=
      measurable_from_prod_countable_left fun k => by
        exact measurable_pi_apply ((k : ℝ) / 2 ^ n)
    exact h1.comp (measurable_snd.fst.prodMk ((hg.const_mul ((2 : ℝ) ^ n)).ceil))
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => f n (hist τ x)) atTop
      (𝓝 (x.1.past (τ x.1) (g (hist τ x)))) := by
    filter_upwards [hc] with x hx
    have h1 := N21_3Fin.admissible_cont hx
    have h2 : Continuous fun u => x.1.past (τ x.1) u := by
      have := h1.1.1; have := h1.1.2; have := h1.2; have := continuous_cis'
      unfold PlaneRay.past
      fun_prop
    exact (h2.tendsto _).comp (tendsto_dyUp _)
  have hc' : ∀ᵐ y ∂ν.map (hist τ), ∃ l, Tendsto (fun n => f n y) atTop (𝓝 l) := by
    rw [ae_map_iff hh (measurableSet_exists_tendsto hf)]
    exact hlim.mono fun x hx => ⟨_, hx⟩
  obtain ⟨G, hG, hGl⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hf n).aemeasurable) hc'
  refine kSig_of_eq hG ?_
  filter_upwards [hlim, ae_of_ae_map hh hGl] with x h1 h2 using tendsto_nhds_unique h1 h2

theorem fst_mono (hc : ∀ᵐ x ∂ν, x.1.admissible) {σ τ : PlaneRay → ℝ}
    (hσ : RecordStop (ν.map Prod.fst) PlaneRay.past σ)
    (hh : AEMeasurable (hist (p := p) τ) ν) (h : ∀ᵐ x ∂ν, σ x.1 ≤ τ x.1) :
    Fst ν σ ≤ Fst ν τ := by
  have hpm : ∀ t : ℝ, Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
      fun u => y.2.1 (min u t) := fun t =>
    measurable_pi_iff.2 fun u => (measurable_pi_apply _).comp measurable_snd.fst
  -- the earlier time is read from the later record
  have hs : Measurable[kSig ν τ] fun x : PlanePair p => σ x.1 := by
    refine meas_Iic fun t => ?_
    obtain ⟨C, hC, hCt⟩ := known_fst hσ t
    refine ⟨{y | y.1 ≤ t} ∪ {y | (fun u => y.2.1 (min u t)) ∈ C},
      (measurableSet_le measurable_fst measurable_const).union (hpm t hC), ?_⟩
    filter_upwards [h, hCt] with x hx hxC
    show σ x.1 ≤ t ↔ (τ x.1 ≤ t ∨ (fun u => x.1.past (τ x.1) (min u t)) ∈ C)
    by_cases ht : τ x.1 ≤ t
    · simp only [ht, true_or, iff_true]; exact hx.trans ht
    · simp only [ht, false_or]
      have : (fun u => x.1.past (τ x.1) (min u t)) = x.1.past t := by
        funext u
        simp only [PlaneRay.past]
        rw [min_eq_left ((min_le_right u t).trans (not_le.1 ht).le)]
      rw [this]; exact hxC
  obtain ⟨g, hg, hge⟩ : ∃ g : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℝ, Measurable g ∧
      ∀ᵐ x ∂ν, σ x.1 = g (hist τ x) :=
    known_factor (Z := ℝ) fun B hB => hs hB
  have key : ∀ g' : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℝ, Measurable g' →
      ∀ v : PlanePair p → ℝ, (∀ᵐ x ∂ν, v x = g' (hist τ x) ∧ v x ≤ σ x.1) →
      Measurable[kSig ν τ] fun x => (cis (x.1.U (v x)), x.1.X (v x), x.1.η (v x)) := by
    intro g' hg' v hv
    have h1 := kSig_eval hc hh hg'
    obtain ⟨G, hG, hGe⟩ : ∃ G : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℂ × ℝ × ℂ, Measurable G ∧
        ∀ᵐ x ∂ν, x.1.past (τ x.1) (g' (hist τ x)) = G (hist τ x) :=
      known_factor (Z := ℂ × ℝ × ℂ) fun B hB => h1 hB
    refine kSig_of_eq hG ?_
    filter_upwards [hGe, hv, h] with x h2 h3 h4
    rw [← h2, ← h3.1]
    simp only [PlaneRay.past]
    rw [min_eq_left (h3.2.trans h4)]
  have hall : Measurable[kSig ν τ] (hist (p := p) σ) := by
    refine meas_prod hs (meas_prod ?_ ?_)
    · refine meas_pi fun u => ?_
      refine key (fun y => min u (g y)) (measurable_const.min hg) (fun x => min u (σ x.1)) ?_
      filter_upwards [hge] with x hx
      exact ⟨by rw [← hx], min_le_right _ _⟩
    · have h1 := key g hg (fun x => σ x.1) (hge.mono fun x hx => ⟨hx, le_rfl⟩)
      have h2 : Measurable fun y : ℂ × ℝ × ℂ =>
          CircleWord.reciprocal (-y.1.arg) (-y.1.arg - y.2.1) p.ρ := by
        have ha : Measurable fun y : ℂ × ℝ × ℂ => -y.1.arg :=
          (Complex.measurable_arg.comp measurable_fst).neg
        exact (measurable_reciprocal p.ρ).comp (ha.prodMk (ha.sub measurable_snd.fst))
      exact h2.comp h1
  intro S hS
  obtain ⟨hSm, C, hC, h1⟩ := mem_readSigma.1 hS
  obtain ⟨C', hC', h2⟩ := hall hC
  exact mem_readSigma.2 ⟨hSm, C', hC', by filter_upwards [h1, h2] with x h3 h4; rw [h3]; exact h4⟩

end Stops

end IGBlueprint.Lib.N22_1Fin
