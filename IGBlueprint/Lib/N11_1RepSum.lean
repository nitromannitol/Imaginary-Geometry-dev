import IGBlueprint.Lib.N11_1RepBall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Node 11.1 with bank means: the conditional mean of every test off the record -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint IGBlueprint.Lib.N11_1FinHit IGBlueprint.Lib.N11_1FinRec IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe)
open IGBlueprint.Lib.N2_2Integrand (filt meanD)
open IGBlueprint.Lib.N4_1Kernel (ev_of_good)
open InteractingSLE.LocalSets (smulTest smulTest_apply)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem meanAt_add [StandardBorelSpace Ω] {hG : Good k w P F X β} {ρ : Measure (Ω × HField)}
    (hρ : Cpl hG ρ) (hk : 0 < k) (hw : w.ordered) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞))
    (hσl : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) {φ ψ : HTest} {m₁ m₂ m₃ : Ω → ℝ}
    (h₁ : MeanAt (ev_of_good hG) σ hσ φ m₁) (h₂ : MeanAt (ev_of_good hG) σ hσ ψ m₂)
    (h₃ : MeanAt (ev_of_good hG) σ hσ (φ + ψ) m₃) : ∀ᵐ ω ∂P, m₃ ω = m₁ ω + m₂ ω := by
  have hρp := hρ.prob
  have hle : hσ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hσ
  have e1 := hρ.mean hk hw hσ hσl h₁
  have e2 := hρ.mean hk hw hσ hσl h₂
  have e3 := hρ.mean hk hw hσ hσl h₃
  have e4 := condExp_add (hρ.integrable hk hw φ) (hρ.integrable hk hw ψ)
    (MeasurableSpace.comap Prod.fst hσ.measurableSpace)
  have e5 : ((fun p : Ω × HField => p.2 φ) + fun p : Ω × HField => p.2 ψ) = fun p => p.2 (φ + ψ) :=
    funext fun p => (map_add p.2 φ ψ).symm
  rw [e5] at e4
  have h : ∀ᵐ p ∂ρ, m₃ p.1 = m₁ p.1 + m₂ p.1 := by
    filter_upwards [e1, e2, e3, e4] with p a1 a2 a3 a4
    rw [← a3, a4, Pi.add_apply, a1, a2]
  rw [← hρ.fst]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun (h₃.meas.mono hle le_rfl)
    ((h₁.meas.mono hle le_rfl).add (h₂.meas.mono hle le_rfl)))).2 h

variable (hk : 0 < k) (hw : w.ready) (hG : Good k w P F X β) {G : Set Curve} (hup : Upward G)

theorem stops_le (n : ℕ) : ∀ᵐ ω ∂P, ((stopN G n (X ω) : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life :=
  Eventually.of_forall fun ω => (stopN_le G n (X ω)).trans (stop_le_life G _)

theorem exists_lim [StandardBorelSpace Ω] {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ) (φ : HTest) :
    ∃ A, Lim hk hw hG hup φ A := by
  obtain ⟨M, A, h1, -, h2, -⟩ := hρ.limit hk hw hup φ
  exact ⟨A, M, h1, h2⟩

theorem lim_add [StandardBorelSpace Ω] {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ) {φ ψ : HTest}
    {A₁ A₂ A₃ : Ω → ℝ} (h₁ : Lim hk hw hG hup φ A₁) (h₂ : Lim hk hw hG hup ψ A₂)
    (h₃ : Lim hk hw hG hup (φ + ψ) A₃) : ∀ᵐ ω ∂P, A₃ ω = A₁ ω + A₂ ω := by
  obtain ⟨M₁, a₁, b₁⟩ := h₁
  obtain ⟨M₂, a₂, b₂⟩ := h₂
  obtain ⟨M₃, a₃, b₃⟩ := h₃
  have h := ae_all_iff.2 fun n =>
    meanAt_add hρ hk hw.1 (stops hk hw hG hup n) (stops_le n) (a₁ n) (a₂ n) (a₃ n)
  filter_upwards [b₁, b₂, b₃, h] with ω c1 c2 c3 c4
  exact tendsto_nhds_unique c3 ((c1.add c2).congr fun n => (c4 n).symm)

theorem lim_zero {φ : HTest} (hφ : tsupport φ = ∅) {A : Ω → ℝ} (h : Lim hk hw hG hup φ A) :
    ∀ᵐ ω ∂P, A ω = 0 := by
  obtain ⟨M, a, b⟩ := h
  have e : φ = (0 : ℝ) • φ := by
    ext z
    have : φ z = 0 := image_eq_zero_of_notMem_tsupport (by rw [hφ]; exact notMem_empty z)
    show φ z = 0 * φ z
    rw [this, mul_zero]
  have h1 : ∀ n, ∀ᵐ ω ∂P, M n ω = 0 := fun n => by
    have h2 := meanAt_smul (a n) 0
    rw [← e] at h2
    filter_upwards [(a n).eq, h2.eq] with ω c1 c2
    rw [c1, ← c2, zero_mul]
  filter_upwards [b, ae_all_iff.2 h1] with ω c1 c2
  exact tendsto_nhds_unique c1 (tendsto_const_nhds.congr fun n => (c2 n).symm)

/-- A test is split at a ball. -/
theorem split_test (φ : HTest) (c : ℂ) {r : ℝ} (hr : 0 < r) : ∃ φ₁ φ₂ : HTest, φ = φ₁ + φ₂ ∧
    tsupport φ₁ ⊆ Metric.closedBall c (2 * r) ∧ tsupport φ₂ ⊆ tsupport φ \ Metric.ball c r := by
  let b : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => b z) := b.contDiff
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 1 - b z) := contDiff_const.sub h1
  refine ⟨smulTest _ h1 φ, smulTest _ h2 φ, ?_, ?_, ?_⟩
  · ext z
    show φ z = b z * φ z + (1 - b z) * φ z
    ring
  · refine (tsupport_mul_subset_left (f := fun z => b z) (g := fun z => φ z)).trans ?_
    exact b.tsupport_eq.subset
  · refine subset_inter (tsupport_mul_subset_right (f := fun z => 1 - b z) (g := fun z => φ z)) ?_
    refine closure_minimal ?_ Metric.isOpen_ball.isClosed_compl
    intro z hz hzb
    refine hz ?_
    show (1 - b z) * φ z = 0
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb), sub_self, zero_mul]

theorem int_mean {m : ℂ → ℝ} {U : Set ℂ} (hm : Harmonic U m) {φ : HTest} (hφ : tsupport φ ⊆ U) :
    Integrable fun z => m z * φ z := by
  have h1 : IntegrableOn (fun z => m z * φ z) (tsupport φ) :=
    ((hm.continuousOn.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  · exact h1
  · intro z hz
    refine subset_tsupport _ fun h => hz ?_
    show m z * φ z = 0
    rw [h, mul_zero]

/-- **The conditional mean of a test covered by balls off the record.** -/
theorem cover_val [StandardBorelSpace Ω] {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ)
    (hf : ∀ᵐ ω ∂P, Fine w (X ω)) {r : ℝ} (hr : 0 < r) (s : Finset ℂ) :
    (∀ c ∈ s, Metric.closedBall c (3 * r) ⊆ IGBlueprint.H) → ∀ φ : HTest,
    tsupport φ ⊆ ⋃ c ∈ s, Metric.ball c r → ∀ A : Ω → ℝ, Lim hk hw hG hup φ A →
    ∀ᵐ ω ∂P, (∀ c ∈ s, Disjoint (cutE (X ω) (stop G (X ω))).trace (pt '' Metric.closedBall c (3 * r))) →
      ∀ m, Mean k w (X ω) (stop G (X ω)) m → A ω = ∫ z, m z * φ z := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ φ hφ A hA
    have h0 : tsupport φ = ∅ := by simpa using hφ
    filter_upwards [lim_zero hk hw hG hup h0 hA] with ω h _ m _
    rw [h]
    refine (integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)).symm
    show m z * φ z = 0
    have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty z)
    rw [h1, mul_zero]
  | insert c s hc ih =>
    intro hH φ hφ A hA
    obtain ⟨φ₁, φ₂, rfl, h1, h2⟩ := split_test φ c hr
    obtain ⟨A₁, hA₁⟩ := exists_lim hk hw hG hup hρ φ₁
    obtain ⟨A₂, hA₂⟩ := exists_lim hk hw hG hup hρ φ₂
    have hHc := hH c (Finset.mem_insert_self c s)
    have i1 := ball_val hk hw hG hup hρ hf (by linarith : 0 ≤ 2 * r) (by linarith : 2 * r < 3 * r)
      hHc h1 hA₁
    have i2 := ih (fun c' hc' => hH c' (Finset.mem_insert_of_mem hc')) φ₂ (fun z hz => by
      obtain ⟨h3, h4⟩ := h2 hz
      have h5 := hφ h3
      rw [Finset.set_biUnion_insert] at h5
      exact h5.resolve_left h4) A₂ hA₂
    filter_upwards [i1, i2, lim_add hk hw hG hup hρ hA₁ hA₂ hA] with ω j1 j2 j3 hd m hm
    have hdc := hd c (Finset.mem_insert_self c s)
    have k1 := j1 hdc m hm
    have k2 := j2 (fun c' hc' => hd c' (Finset.mem_insert_of_mem hc')) m hm
    have hoff : ∀ c' ∈ insert c s, Metric.closedBall c' (3 * r) ⊆ off (cutE (X ω) (stop G (X ω))) :=
      fun c' hc' z hz => ⟨hH c' hc' hz, fun h => disjoint_left.1 (hd c' hc') h ⟨z, hz, rfl⟩⟩
    have l1 : tsupport φ₁ ⊆ off (cutE (X ω) (stop G (X ω))) := h1.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans (hoff c (Finset.mem_insert_self c s)))
    have l2 : tsupport φ₂ ⊆ off (cutE (X ω) (stop G (X ω))) := fun z hz => by
      obtain ⟨c', hc', hz'⟩ := mem_iUnion₂.1 (hφ (h2 hz).1)
      exact hoff c' hc' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz'))
    rw [j3, k1, k2, ← integral_add (int_mean hm.harm l1) (int_mean hm.harm l2)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show m z * φ₁ z + m z * φ₂ z = m z * (φ₁ z + φ₂ z)
    ring

/-- **The conditional mean of a test off the record.** -/
theorem end_val [StandardBorelSpace Ω] {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ)
    (hf : ∀ᵐ ω ∂P, Fine w (X ω)) {φ : HTest} {A : Ω → ℝ} (hA : Lim hk hw hG hup φ A) :
    ∀ᵐ ω ∂P, tsupport φ ⊆ off (cutE (X ω) (stop G (X ω))) →
      ∀ m, Mean k w (X ω) (stop G (X ω)) m → A ω = ∫ z, m z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hr : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose s hs hsc using fun n : ℕ => hK.elim_nhds_subcover (fun c => Metric.ball c (1 / ((n : ℝ) + 1)))
    fun c _ => Metric.ball_mem_nhds c (hr n)
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, (∀ c ∈ s n, Metric.closedBall c (3 * (1 / ((n : ℝ) + 1))) ⊆
      off (cutE (X ω) (stop G (X ω)))) → ∀ m, Mean k w (X ω) (stop G (X ω)) m → A ω = ∫ z, m z * φ z := by
    intro n
    by_cases hH : ∀ c ∈ s n, Metric.closedBall c (3 * (1 / ((n : ℝ) + 1))) ⊆ IGBlueprint.H
    · filter_upwards [cover_val hk hw hG hup hρ hf (hr n) (s n) hH φ (hsc n) A hA] with ω h1 h2
      refine h1 fun c hc => disjoint_right.2 ?_
      rintro _ ⟨z, hz, rfl⟩ h3
      exact (h2 c hc hz).2 h3
    · exact Eventually.of_forall fun ω h2 => absurd (fun c hc => (h2 c hc).trans sdiff_subset) hH
  filter_upwards [ae_all_iff.2 h] with ω h1 h2
  obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open (isOpen_offc _) h2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < d / 3 by positivity)
  refine h1 n fun c hc => (Metric.closedBall_subset_closedBall (by linarith)).trans
    ((Metric.closedBall_subset_cthickening (hs n c hc) d).trans hdU)

end IGBlueprint.Lib.N11_1Rep
