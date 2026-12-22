import IGBlueprint.Lib.N27_1RefNear

/-! Node 27.1 (board draft, igc-c2): **Part B, the local equivalence clause from record-conditional
laws (better/27.1 step 4, "given the marked record, the field on a small isolated side collar …
is equivalent to the half-plane field there with that constant mean").**

* `null_of_condLaw`: if the law of a map on `E` is a mixture of laws `L x` that all vanish on the
  `Q`-null sets of a sub-σ-algebra, so does the mixture.
* `BankMean O Ob mb s`: the mean `s` is continuous on the observation window `Ob`, and `s − mb` is
  harmonic on the comparison window `O` and tends to zero at the bank near `closure Ob`.
* **`null_near_of_condRef`**: if, given the record, the collar field observed in `Ob` has the law
  `N4_1.ref O Ob (mrec x)` (zero-boundary field of `O` plus the record mean) with `BankMean`
  means, then the collar field on `E` is absolutely continuous with respect to
  `gffLaw hWin (fun _ => mb)` on the field near any `R` with `closure R ∩ H ⊆ Ob`: the local
  equivalence clause of `CollarLaw`/`CollarScaled`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace CollarNear

open LQGMetric RefLaw RefNear

/-- **Mixtures of laws with common null sets.** -/
theorem null_of_condLaw {Ω Y : Type} [MeasurableSpace Ω] [mY : MeasurableSpace Y]
    {P : Measure Ω} {E : Set Ω} (hE : MeasurableSet E) {c : Ω → Y} {L : Ω → Measure Y}
    (hL : ∀ B, MeasurableSet B → P (E ∩ c ⁻¹' B) = ∫⁻ x in E, L x B ∂P)
    {Q : Measure Y} (hnull : ∀ᵐ x ∂P, x ∈ E → ∀ B, MeasurableSet B → Q B = 0 → L x B = 0) :
    ∀ B, MeasurableSet B → Q B = 0 → P (E ∩ c ⁻¹' B) = 0 := by
  intro B hB hQ
  rw [hL B hB]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  rw [EventuallyEq, ae_restrict_iff' hE]
  filter_upwards [hnull] with x hx hxE
  exact hx hxE B hB hQ

/-- the mean `s` reads the constant `mb` at the bank near the collar, up to a harmonic correction
that vanishes there -/
def BankMean (O Ob : Window) (mb : ℝ) (s : ℂ → ℝ) : Prop :=
  ContinuousOn s (points Ob) ∧
  InnerProductSpace.HarmonicOnNhd (fun z => s z - mb) (points O) ∧
  ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
    ball (x : ℂ) r ∩ H ⊆ points O ∧
    ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => s z - mb) (𝓝[H] (t : ℂ)) (𝓝 0)

/-- **The local equivalence clause from record-conditional laws.** -/
theorem null_near_of_condRef {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) {col : Ω → Fld hWin} {O Ob : Window}
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O)
    {mb : ℝ} {mrec : Ω → ℂ → ℝ}
    (hL : ∀ B, MeasurableSet B →
      P (E ∩ (fun x => restrictField Ob (col x)) ⁻¹' B) = ∫⁻ x in E, N4_1.ref O Ob (mrec x) B ∂P)
    (hmean : ∀ᵐ x ∂P, x ∈ E → BankMean O Ob mb (mrec x))
    {R : Set ℂ} (hR : ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points Ob) :
    ∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => mb) B = 0 →
      P (E ∩ col ⁻¹' B) = 0 := by
  have hOb : Ob ≤ hWin := fun z hz => hOH (hObO hz)
  have hm := N2_3R.measurable_restrictField (U := hWin) hOb
  have hc : ContinuousOn (fun _ : ℂ => mb) (points Ob) := continuousOn_const
  have h3 := N4_1.equivalent_restrict_half (M := fun _ => mb) (locallyIntegrableOn_const mb)
    hOH hObO hObc hclO hne hcon
  have hnull : ∀ᵐ x ∂P, x ∈ E → ∀ B, MeasurableSet B →
      ((gffLaw hWin fun _ => mb).map (restrictField Ob)) B = 0 →
        N4_1.ref O Ob (mrec x) B = 0 := by
    filter_upwards [hmean] with x hx hxE B hB h0
    obtain ⟨hs, hd, hloc⟩ := hx hxE
    have h2 := N4_1.equivalent_ref_shift (s₂ := fun _ => mb) hOH hObO hObc hclO (hne.mono hObO)
      hs hc hd hloc
    exact h2.1.trans h3.2 h0
  intro B hB h0
  obtain ⟨B', hB', rfl⟩ := nearFld_le_comap_restrict hOb hR B hB
  have h0' : ((gffLaw hWin fun _ => mb).map (restrictField Ob)) B' = 0 := by
    rw [Measure.map_apply hm hB']
    exact h0
  exact null_of_condLaw hE hL hnull B' hB' h0'

end CollarNear

end IGBlueprint.Lib.N27_1
