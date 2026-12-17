import IGBlueprint.Lib.N4_5L
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import InteractingSLE.GFF.LocalSets.HittingSigma
import InteractingSLE.GFF.LocalSets.SubdomainCov
import InteractingSLE.Spec.Coupling.MartMeansCond
import IGBlueprint.Lib.N2_2Cond

/-!
# Node 4.5, (CF): measurability in the chord

* `measurable_finiteTrace`: the finite trace of a chord is measurable for the hitting σ-algebra.
* `measurable_cov_offTr`: the covariance of the zero-boundary GFF off the trace of a chord is a
  measurable function of the chord (Leo's `measurable_zeroGFFTestCov_compl`).
* `hmeas_of`: the measurability clause of `CharGiven` from the measurability of the mean pairing.
* `condExp_of_greenGiven`: the mean of `GreenGiven` is the conditional mean of the field.
* `offAt_open`: the domain off the trace up to a time before the lifetime is open.
* `LimitData2`, **`limitData_of_two`**: the means of node 2.2 along the announcing sequence converge
  by Lévy's upward theorem, so the mean part of `LimitData` is the identity
  `E[h(Φ) | ⨆ₙ 𝓕_{Sₙ}] = ∫ M(chord) Φ`.
* **`C2_of_limit2`**: (C2) of node 4.5 from a measurable mean pairing, `LimitData2` and the pocket
  means.
* `TraceCov`, `LimitData3`, **`C2_of_limit3`**: the covariance clause split off as a deterministic
  statement on generated stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

namespace IGBlueprint.Lib.N4_5M

attribute [local instance] PathMeasurable.sph_borel

theorem finiteTrace_inter_nonempty_iff (c : Curve) {U : Set ℂ} (hU : IsOpen U) :
    (c.finiteTrace ∩ U).Nonempty ↔ ∃ q : ℚ, c.run q ∈ pt '' U := by
  constructor
  · rintro ⟨z, hz, hzU⟩
    obtain ⟨u, -, hu⟩ := hz
    have ho : IsOpen (c.run ⁻¹' (pt '' U)) :=
      (OnePoint.isOpenMap_coe U hU).preimage (N17_2Window.continuous_run c)
    have hmem : u ∈ c.run ⁻¹' (pt '' U) := by
      show c.run u ∈ pt '' U
      rw [hu]
      exact ⟨z, hzU, rfl⟩
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨u, hmem⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, z, hzU, hz⟩
    refine ⟨z, ?_, hzU⟩
    show pt z ∈ c.trace
    rw [hz]
    exact N9_8.run_mem_trace c q

/-- **The finite trace is measurable for the hitting σ-algebra.** -/
theorem measurable_finiteTrace :
    Measurable[_, InteractingSLE.hittingSigma] fun c : Curve => c.finiteTrace := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, -, rfl⟩
  have e : (fun c : Curve => c.finiteTrace) ⁻¹' {S : Set ℂ | (S ∩ U).Nonempty} =
      ⋃ q : ℚ, (fun c : Curve => c.run q) ⁻¹' (pt '' U) := by
    ext c
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
    exact finiteTrace_inter_nonempty_iff c hU
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    N1_1.measurable_run (q : ℝ) (OnePoint.isOpenMap_coe U hU).measurableSet

theorem diff_relClosureH (c : Curve) :
    QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH c.finiteTrace =
      QuantumZipper.H \ c.finiteTrace := by
  have hc := isClosed_finiteTrace c
  ext z
  simp only [InteractingSLE.LocalSets.relClosureH, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz, h2⟩
    exact ⟨hz, fun h => h2 ⟨hz, subset_closure ⟨h, hz⟩⟩⟩
  · rintro ⟨hz, h2⟩
    exact ⟨hz, fun h => h2 ((closure_minimal inter_subset_left hc) h.2)⟩

/-- **The covariance off the trace is measurable in the chord.** -/
theorem measurable_cov_offTr (Φ Ψ : HTest) :
    Measurable fun c : Curve => QuantumZipper.zeroGFFTestCov (offTr c) Φ Ψ := by
  have h := Measurable.comp (InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl Φ Ψ)
    measurable_finiteTrace
  have e : (fun c : Curve => QuantumZipper.zeroGFFTestCov (offTr c) Φ Ψ) =
      (fun S : Set ℂ => QuantumZipper.zeroGFFTestCov
        (QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH S) Φ Ψ) ∘
        fun c : Curve => c.finiteTrace := by
    funext c
    simp only [Function.comp_apply, diff_relClosureH]
    rfl
  rw [e]
  exact h

/-- **The measurability clause of `CharGiven`** from that of the mean pairing. -/
theorem hmeas_of {k : ℝ} {w : Word} {M : Curve → ℂ → ℝ}
    (hM : ∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z) (Φ : HTest) :
    AEStronglyMeasurable (fun c => gCF (offTr c) (M c) Φ) ((paired k w).map Prod.fst) := by
  have hc : Continuous fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (p.1 : ℂ) - (((1 / 2 : ℝ) * p.2 : ℝ) : ℂ)) := by
    fun_prop
  exact (hc.measurable.comp ((hM Φ).prodMk (measurable_cov_offTr Φ Φ))).aestronglyMeasurable

/-! ### The conditional mean of `GreenGiven` -/

section Mean

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The mean of `GreenGiven` is the conditional mean** (Leo's `condExp_ae_eq_of_condCharFun`,
through the multiples of the test). -/
theorem condExp_of_greenGiven [IsProbabilityMeasure P] {h M : Ω → HField}
    {A : Ω → Set ℂ} (hG : GreenGiven P G h M A)
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ QuantumZipper.H) (Φ : HTest)
    (hint : Integrable (fun ω => h ω Φ) P) :
    P[fun ω => h ω Φ | G] =ᵐ[P] fun ω => M ω Φ := by
  refine InteractingSLE.Coupling.MartMeans.condExp_ae_eq_of_condCharFun (𝒢 := G)
    (v := fun ω => greenCov (A ω) Φ Φ) hint fun c => ?_
  have e : (fun ω => Complex.exp (Complex.I * ((c * h ω Φ : ℝ) : ℂ))) =
      fun ω => cis (h ω (c • Φ)) := by
    funext ω
    rw [map_smul, smul_eq_mul]
    unfold cis
    rw [mul_comm]
  rw [e]
  filter_upwards [hG.2.2 (c • Φ), hA] with ω h1 h2
  rw [h1]
  unfold charGaussian
  rw [map_smul, smul_eq_mul]
  have hv : greenCov (A ω) ⇑(c • Φ) ⇑(c • Φ) = c ^ 2 * greenCov (A ω) Φ Φ :=
    InteractingSLE.LocalSets.zeroGFFTestCov_smul_self h2.1 h2.2 c Φ
  rw [hv]
  congr 1
  push_cast
  ring

end Mean

/-! ### The limit data with the conditional mean given the end -/

open scoped ENNReal NNReal
open IGBlueprint.Lib.N4_5L

/-- **The limit data, with the mean limit as a conditional expectation.** The means of node 2.2 at
the stopping times converge on their own (Lévy); what remains is that the conditional mean of the
field given the σ-algebra at the end is the pairing with `M(chord)`. -/
def LimitData2 (k : ℝ) (w : Word) (M : Curve → ℂ → ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField), SignedCoupling k w P F X B h → Measurable X →
    (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) →
    ∀ (r : RecordedDrive w X) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)), (∀ n, S n ≤ S (n + 1)) →
    (∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) →
    (∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) →
    (∃ Z : Ω → Curve, Measurable[⨆ n, (hS n).measurableSpace] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path) ∧
    ∀ Φ : HTest,
      (P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] =ᵐ[P]
        fun ω => ∫ z, M (X ω).path z * Φ z) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => greenCov (offAt (X ω) (S n ω)) Φ Φ) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (offTr (X ω).path) Φ Φ))

theorem offAt_open {a : Stage} {t : ℝ≥0∞}
    (hη : InteractingSLE.IsGeneratingTrace a.W a.life a.η) (ht : t < a.life) :
    IsOpen (offAt a t) ∧ offAt a t ⊆ QuantumZipper.H := by
  refine ⟨?_, sdiff_subset⟩
  have hK : IsCompact (a.track t.toNNReal) := by
    refine isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun s hs => ?_)
    have h1 : (s : ℝ≥0∞) ≤ t.toNNReal := by exact_mod_cast hs.2
    exact h1.trans (ENNReal.coe_toNNReal_le_self.trans ht.le)
  have e : offAt a t = QuantumZipper.H \ a.track t.toNNReal := by
    unfold offAt
    ext z
    simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h.1 h'⟩, fun h => ⟨h.1, fun _ h' => h.2 h'⟩⟩
  rw [e]
  exact QuantumZipper.isOpen_H.sdiff hK.isClosed

theorem limitData_of_two {k : ℝ} {w : Word} {M : Curve → ℂ → ℝ}
    (h2 : LimitData2 k w M) : LimitData k w M := by
  intro Ω mΩ P F X B h hC hXm hfg r S hS hmono hSl hSt Mn hG
  obtain ⟨hZ, hmc⟩ := h2 P F X B h hC hXm hfg r S hS hmono hSl hSt
  refine ⟨hZ, fun Φ => ?_⟩
  obtain ⟨hmean, hcov⟩ := hmc Φ
  have : IsProbabilityMeasure P := hC.1
  have hcent := IGBlueprint.Lib.N2_2Integrand.gff_centred (q := k) (w := w) hC
  have hint : Integrable (fun ω => h ω Φ) P := by
    have h1 : Integrable (fun ω => (h ω - IGBlueprint.Lib.N2_2Integrand.meanD w k) Φ) P :=
      (hcent.process.gaussian.hasGaussianLaw_eval Φ).memLp_two.integrable one_le_two
    refine (h1.add (integrable_const (IGBlueprint.Lib.N2_2Integrand.meanD w k Φ))).congr
      (Eventually.of_forall fun ω => ?_)
    simp
  have hA : ∀ n, ∀ᵐ ω ∂P, IsOpen (offAt (X ω) (S n ω)) ∧ offAt (X ω) (S n ω) ⊆ QuantumZipper.H :=
    fun n => by
      filter_upwards [hC.2.2, hSl n] with ω h1 h2
      exact offAt_open h1 h2
  have hc : ∀ n, (fun ω => Mn n ω Φ) =ᵐ[P] P[fun ω => h ω Φ | (hS n).measurableSpace] :=
    fun n => (condExp_of_greenGiven (hG n) (hA n) Φ hint).symm
  have hL := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hS hmono) (fun ω => h ω Φ)
  filter_upwards [hL, ae_all_iff.2 hc, hmean, hcov] with ω h1 h2 h3 h4
  refine ⟨?_, h4⟩
  have e3 : (P[fun ω => h ω Φ | ⨆ n, stopFilt hS hmono n]) ω = ∫ z, M (X ω).path z * Φ z := h3
  rw [← e3]
  exact h1.congr fun n => (h2 n).symm

/-- **(C2) of node 4.5** from a measurable mean pairing, `LimitData2` and the pocket means. -/
theorem C2_of_limit2 {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (h : ∃ M : Curve → ℂ → ℝ,
      (∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z) ∧ LimitData2 k w M ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨M, hmeas, hL, hM⟩ := h
  exact C2_of_limit hk hw ⟨M, hmeas_of hmeas, limitData_of_two hL, hM⟩

/-! ### The covariance clause as a deterministic statement on generated stages -/

/-- **Green covariance along the growing trace** of one generated stage: along times increasing to
the lifetime, the covariance off the trace up to the time tends to the covariance off the whole
trace of the chord. -/
def TraceCov : Prop :=
  ∀ a : Stage, a.generated → ∀ t : ℕ → ℝ≥0∞, Monotone t → (∀ n, t n < a.life) →
    Tendsto t atTop (𝓝 a.life) → ∀ Φ : HTest,
      Tendsto (fun n => greenCov (offAt a (t n)) Φ Φ) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (offTr a.path) Φ Φ))

/-- **The limit data without the covariance clause**: the chord is measurable at the end, and the
conditional mean of the field given the end is the pairing with `M(chord)`. -/
def LimitData3 (k : ℝ) (w : Word) (M : Curve → ℂ → ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField), SignedCoupling k w P F X B h → Measurable X →
    (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) →
    ∀ (r : RecordedDrive w X) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)), (∀ n, S n ≤ S (n + 1)) →
    (∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) →
    (∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) →
    (∃ Z : Ω → Curve, Measurable[⨆ n, (hS n).measurableSpace] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path) ∧
    ∀ Φ : HTest, P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] =ᵐ[P]
      fun ω => ∫ z, M (X ω).path z * Φ z

theorem limitData2_of_three {k : ℝ} {w : Word} {M : Curve → ℂ → ℝ} (hT : TraceCov)
    (h3 : LimitData3 k w M) : LimitData2 k w M := by
  intro Ω mΩ P F X B h hC hXm hfg r S hS hmono hSl hSt
  obtain ⟨hZ, hmean⟩ := h3 P F X B h hC hXm hfg r S hS hmono hSl hSt
  refine ⟨hZ, fun Φ => ⟨hmean Φ, ?_⟩⟩
  filter_upwards [hfg, ae_all_iff.2 hSl, hSt] with ω h1 h2 h3
  exact hT (X ω) h1.2 (fun n => S n ω) (monotone_nat_of_le_succ fun n => hmono n ω) h2 h3 Φ

/-- **(C2) of node 4.5** from a measurable mean pairing, `TraceCov`, `LimitData3` and the pocket
means. -/
theorem C2_of_limit3 {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (hT : TraceCov)
    (h : ∃ M : Curve → ℂ → ℝ,
      (∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z) ∧ LimitData3 k w M ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨M, hmeas, hL, hM⟩ := h
  exact C2_of_limit2 hk hw ⟨M, hmeas, limitData2_of_three hT hL, hM⟩

end IGBlueprint.Lib.N4_5M
