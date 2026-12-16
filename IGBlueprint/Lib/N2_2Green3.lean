import IGBlueprint.Lib.N2_2Green2

/-!
# Node 2.2, item 3: joint measurability of the Poisson factor

The Poisson factor `pk W s z` is right continuous in the time `s` (continuous before the swallowing
time, zero from it on) and Borel in `z` for each time, hence jointly Borel (`measurable_pkP`), through
right dyadic approximations (`measurable_uncurry_of_rightCont`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

/-- **Joint measurability from right continuity in time.** -/
theorem measurable_uncurry_of_rightCont {β : Type*} [MeasurableSpace β] {f : ℝ → β → ℝ}
    (hf : ∀ s, Measurable (f s)) (hrc : ∀ z s, ContinuousWithinAt (fun u => f u z) (Ici s) s) :
    Measurable (fun p : ℝ × β => f p.1 p.2) := by
  set g : ℕ → ℝ × β → ℝ := fun n p => f ((⌈p.1 * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1)) p.2 with hgdef
  have hg : ∀ n, Measurable (g n) := by
    intro n
    have h1 : Measurable (fun q : β × ℤ => f ((q.2 : ℝ) / ((n : ℝ) + 1)) q.1) :=
      measurable_from_prod_countable_left fun k => by simpa using hf ((k : ℝ) / ((n : ℝ) + 1))
    have h2 : Measurable (fun p : ℝ × β => (p.2, ⌈p.1 * ((n : ℝ) + 1)⌉)) :=
      measurable_snd.prodMk (Int.measurable_ceil.comp (measurable_fst.mul_const _))
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun p => ?_)
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hle : ∀ n : ℕ, p.1 ≤ (⌈p.1 * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1) := fun n => by
    rw [le_div_iff₀ (hpos n)]; exact Int.le_ceil _
  have hup : ∀ n : ℕ, (⌈p.1 * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1) ≤ p.1 + 1 / ((n : ℝ) + 1) :=
    fun n => by
      rw [div_le_iff₀ (hpos n), add_mul, one_div_mul_cancel (hpos n).ne']
      exact (Int.ceil_lt_add_one _).le
  have hu : Tendsto (fun n : ℕ => (⌈p.1 * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≥] p.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hle⟩
    have h0 : Tendsto (fun n : ℕ => p.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 p.1) := by
      simpa using (tendsto_const_nhds (x := p.1)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hle hup
  exact (hrc p.2 p.1).tendsto.comp hu

variable {W : ℝ → ℝ}

/-- The Poisson factor at nonnegative times, on `ℍ`. -/
def pkP (W : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ := H.indicator (fun z => pk W (max s 0) z) z

theorem pkP_eq {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ H) : pkP W s z = pk W s z := by
  rw [pkP, indicator_of_mem hz, max_eq_left hs]

theorem pkP_of_notMem {s : ℝ} {z : ℂ} (hz : z ∉ H) : pkP W s z = 0 := by
  rw [pkP, indicator_of_notMem hz]

theorem measurable_pkP_left (hW : Continuous W) (s : ℝ) : Measurable (pkP W s) := by
  classical
  set s' := max s 0 with hs'
  have hs0 : 0 ≤ s' := le_max_right _ _
  set O := H \ fwdHull W s' with hO
  have hOo : IsOpen O := FwdHolo.isOpen_compl_fwdHull hW hs0
  have heq : pkP W s = O.piecewise (fun z => (2 / fwdMap W s' z).im) 0 := by
    funext z
    by_cases hz : z ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hz, pkP, indicator_of_mem hz.1, pk_eq_of_lt]
      exact not_le.1 fun h => hz.2 ⟨hz.1, h⟩
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      by_cases hzH : z ∈ H
      · rw [pkP, indicator_of_mem hzH]
        exact pk_eq_zero_of_le (by_contra fun h => hz ⟨hzH, fun hK => h hK.2⟩)
      · exact pkP_of_notMem hzH
  rw [heq]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hOo.measurableSet
  refine Complex.continuous_im.comp_continuousOn (continuousOn_const.div
    (FwdHolo.differentiableOn_fwdMap hW hs0).continuousOn fun z hz => ?_)
  exact InteractingSLE.Ito.fwdMap_ne_zero hW hs0 hz ⟨hs0, le_rfl⟩

theorem exists_time_between {s : ℝ} (hs : 0 ≤ s) {τ : ℝ≥0∞} (h : ENNReal.ofReal s < τ) :
    ∃ t', s < t' ∧ ENNReal.ofReal t' < τ := by
  by_cases hτ : τ = ⊤
  · exact ⟨s + 1, by linarith, by rw [hτ]; exact ENNReal.ofReal_lt_top⟩
  · have hτr : τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hτ).symm
    have hlt : s < τ.toReal := by
      rw [hτr] at h
      by_contra hc
      exact not_le.2 h (ENNReal.ofReal_le_ofReal (not_lt.1 hc))
    refine ⟨(s + τ.toReal) / 2, by linarith, ?_⟩
    exact lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)) hτr.symm

theorem rightCont_pkP (hW : Continuous W) (z : ℂ) (s : ℝ) :
    ContinuousWithinAt (fun u => pkP W u z) (Ici s) s := by
  by_cases hz : z ∈ H
  swap
  · simp only [pkP_of_notMem hz]; exact continuousWithinAt_const
  rcases lt_or_ge s 0 with hs | hs
  · -- before time `0` the factor is frozen at its time-`0` value
    have hev : (fun u => pkP W u z) =ᶠ[𝓝[Ici s] s] fun _ => pkP W s z := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with u hu
      rw [pkP, pkP, max_eq_right hu.le, max_eq_right hs.le]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  by_cases hlt : ENNReal.ofReal s < swallowTime W z
  · obtain ⟨t', hst', ht'⟩ := exists_time_between hs hlt
    have ht'0 : 0 ≤ t' := hs.trans hst'.le
    have hmem := mem_compl_hull hz ht'
    have hc0 : ContinuousOn (fun u => (2 / fwdMap W u z).im) (Icc 0 t') :=
      Complex.continuous_im.comp_continuousOn ((continuousOn_const (c := (2 : ℂ))).div
        (InteractingSLE.Ito.continuousOn_fwdMap_time' hW ht'0 hmem) fun u hu =>
          InteractingSLE.Ito.fwdMap_ne_zero hW ht'0 hmem hu)
    have hcont : ContinuousOn (fun u => pkP W u z) (Icc 0 t') := by
      refine hc0.congr fun u hu => ?_
      rw [pkP_eq hu.1 hz, pk_eq_of_lt ((ENNReal.ofReal_le_ofReal hu.2).trans_lt ht')]
    have hnhds : Icc 0 t' ∈ 𝓝[Ici s] s :=
      mem_of_superset (Ico_mem_nhdsGE hst') fun u hu => ⟨hs.trans hu.1, hu.2.le⟩
    exact (hcont.continuousWithinAt ⟨hs, hst'.le⟩).mono_of_mem_nhdsWithin hnhds
  · have hzero : ∀ u ∈ Ici s, pkP W u z = 0 := fun u hu => by
      rw [pkP_eq (hs.trans hu) hz]
      exact pk_eq_zero_of_le ((not_lt.1 hlt).trans (ENNReal.ofReal_le_ofReal hu))
    exact continuousWithinAt_const.congr (fun u hu => hzero u hu) (hzero s (mem_Ici.2 le_rfl))

/-- **The Poisson factor is jointly Borel.** -/
theorem measurable_pkP (hW : Continuous W) : Measurable (fun p : ℝ × ℂ => pkP W p.1 p.2) :=
  measurable_uncurry_of_rightCont (measurable_pkP_left hW) (rightCont_pkP hW)

end IGBlueprint.Lib.N2_2Green
