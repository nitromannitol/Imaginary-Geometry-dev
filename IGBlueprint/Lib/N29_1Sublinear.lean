import IGBlueprint.Lib.N29_1StationaryCount

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N29_1

/-- A sequence of real observations grows sublinearly in probability. -/
def SublinearInProbability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => P {x | ε*n ≤ |X n x|}) atTop (𝓝 0)

namespace SublinearInProbability
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}

theorem congr (h : SublinearInProbability P X) (he : ∀ n, X n =ᵐ[P] Y n) :
    SublinearInProbability P Y := by
  intro ε hε
  refine (h ε hε).congr ?_
  intro n
  apply measure_congr
  filter_upwards [he n] with ω hw
  simp only [mem_setOf_eq,hw]

theorem add (hX : SublinearInProbability P X) (hY : SublinearInProbability P Y) :
    SublinearInProbability P (fun n x => X n x+Y n x) := by
  intro ε hε
  have h1 := hX (ε/2) (by positivity)
  have h2 := hY (ε/2) (by positivity)
  have hh := h1.add h2
  simp only [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh (Eventually.of_forall fun _ => zero_le) ?_
  exact Eventually.of_forall fun n => (measure_mono (show {x | ε*n ≤ |X n x+Y n x|} ⊆
    {x | ε/2*n ≤ |X n x|} ∪ {x | ε/2*n ≤ |Y n x|} from by
      intro x hx
      by_contra hn
      have h1 : |X n x| < ε/2*n := lt_of_not_ge fun h => hn (Or.inl h)
      have h2 : |Y n x| < ε/2*n := lt_of_not_ge fun h => hn (Or.inr h)
      change ε*n ≤ |X n x+Y n x| at hx
      have hs : |X n x|+|Y n x| < ε*n := by linarith
      exact (not_lt_of_ge hx) ((abs_add_le _ _).trans_lt hs))).trans (measure_union_le _ _)

theorem neg (hX : SublinearInProbability P X) :
    SublinearInProbability P (fun n x => -X n x) := by
  intro ε hε
  simpa only [abs_neg] using hX ε hε

theorem sub (hX : SublinearInProbability P X) (hY : SublinearInProbability P Y) :
    SublinearInProbability P (fun n x => X n x-Y n x) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

theorem const_mul (hX : SublinearInProbability P X) (a : ℝ) :
    SublinearInProbability P (fun n x => a*X n x) := by
  intro ε hε
  by_cases ha : a = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hn
    have he : {x : Ω | ε*n ≤ |a*X n x|} = ∅ := by ext x; simp [ha,not_le_of_gt (mul_pos hε hn0)]
    change 0 = P {x | ε*n ≤ |a*X n x|}
    rw [he,measure_empty]
  · have hpos : 0 < |a| := abs_pos.2 ha
    have h := hX (ε/|a|) (div_pos hε hpos)
    refine h.congr ?_
    intro n
    congr 1
    ext x
    simp only [mem_setOf_eq,abs_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos,mul_comm |a|]

theorem stationary [IsProbabilityMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {f : Ω → ℝ} (hf : Measurable f) :
    SublinearInProbability P (fun n x => f ((T^[n]) x)) := by
  intro ε hε
  let K := fun x => ⌈|f x|⌉₊
  have hK : Measurable K := (continuous_abs.measurable.comp hf).nat_ceil
  have ht := nat_observation_tail hK (P := P)
  have hlim : Tendsto (fun n : ℕ => ⌊ε*n/2⌋₊) atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).atTop_div_const (by norm_num)
  have htail := ht.comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hn
  have hmeas : MeasurableSet {x | ε*n ≤ |f x|} := measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  change P ((T^[n]) ⁻¹' {x | ε*n ≤ |f x|}) ≤ _
  rw [(hT.iterate n).measure_preimage hmeas.nullMeasurableSet]
  apply measure_mono
  intro x hx
  have hfloor := Nat.floor_le (show 0 ≤ ε*n/2 by positivity)
  have hceil := Nat.le_ceil |f x|
  change ε*n ≤ |f x| at hx
  change |f x| ≤ (K x : ℝ) at hceil
  have hh : (⌊ε*n/2⌋₊ : ℝ) < (K x : ℝ) := by linarith [mul_pos hε hn0]
  exact_mod_cast hh

theorem fixed [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    SublinearInProbability P (fun _ x => f x) := by
  simpa using stationary (P := P) (T := id) (MeasurePreserving.id P) hf

theorem bounded [IsProbabilityMeasure P] {M : ℝ} (h : ∀ n, ∀ᵐ x ∂P, |X n x| ≤ M) :
    SublinearInProbability P X := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hlim : Tendsto (fun n : ℕ => ε*n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [hlim.eventually (eventually_gt_atTop M)] with n hn
  have h' : ∀ᵐ x ∂P, ¬ ε*n ≤ |X n x| := (h n).mono fun x hx => not_le.2 (hx.trans_lt hn)
  have hzero : P {x | ε*n ≤ |X n x|} = 0 := by simpa only [ae_iff,not_not] using h'
  exact hzero.symm

end SublinearInProbability
end IGBlueprint.Lib.N29_1
