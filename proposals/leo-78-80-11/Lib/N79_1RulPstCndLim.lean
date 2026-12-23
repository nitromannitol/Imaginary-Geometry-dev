import IGBlueprint.Lib.N79_1RulPstCndFrm

/-!
# `CondStep`: from the countable family to all tests

`up_id`: an identity for the countable family of tests holds for all pushed tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric
open IGBlueprint.Lib.N4_7Inv (fam)
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.Lib.N48_2Fin (psh incl_apply psh_cov psh_supp)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {γ : ℂ → ℂ} {U V : Window}

variable {I : AnnularCut}

section
variable (hI : I.marked) (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (hV : V ≤ I.window)

theorem cis_lim (x : Fld I.window) {ρ : HTest} {ρ' : ℕ → HTest} (hρ : Tendsto ρ' atTop (𝓝 ρ)) :
    Tendsto (fun n => cis (x (up hγ I.window (ρ' n)))) atTop (𝓝 (cis (x (up hγ I.window ρ)))) :=
  (N22_1Fin.continuous_cis.tendsto _).comp (((x.continuous.comp (up hγ I.window).continuous).tendsto ρ).comp hρ)

theorem bd_seq {ψ : HTest} {ψ' : ℕ → HTest} (h : Tendsto ψ' atTop (𝓝 ψ)) : ∃ c, ∀ n, Real.exp (greenCov H (ψ' n) (ψ' n) / 2) ≤ c := by
  have h1 := (N42_1Fin.cov_tendsto QuantumZipper.isOpen_H subset_rfl (N42_1Fin.tendsto_cov_gen h QuantumZipper.isOpen_H subset_rfl) ψ).1
  obtain ⟨c, hc⟩ := ((Real.continuous_exp.tendsto _).comp (h1.div_const 2)).bddAbove_range
  exact ⟨c, fun n => hc ⟨n, rfl⟩⟩

theorem left_lim {κ : Measure (Fld I.window)} [IsFiniteMeasure κ] {φ : HTest} {φ' : ℕ → HTest} (h : Tendsto φ' atTop (𝓝 φ)) :
    Tendsto (fun n => ∫ x, cis (x (up hγ I.window (φ' n))) ∂κ) atTop (𝓝 (∫ x, cis (x (up hγ I.window φ)) ∂κ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun _ => (meas_cis _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (norm_cis1 _).le) (ae_of_all _ fun x => cis_lim hγ x h)

include hI in
theorem adm_two (A C : Curve) : ZBAdmissible (offTwo I A C) := by
  have h1 : offTwo I A C ≤ I.window := offTwo_le A C
  have h2 : ZBAdmissible I.window := (N79_1PosSta.greenian_window hI).2
  exact InteractingSLE.GFF.zbAdmissible_mono h1 h2

include hI in
theorem rhs_aem {κ : Measure (Fld I.window)} {T : Fld I.window → Curve} (hT : Measurable T) (A : Curve) {m : Fld I.window → Fld I.window}
    (hm : AEMeasurable m κ) (χ ψ : Test I.window) : AEStronglyMeasurable (fun x => rhs (offTwo I A (T x)) (m x) x χ ψ) κ := by
  obtain ⟨m', h1, h2⟩ := hm
  have h3 : Measurable fun x => rhs (offTwo I A (T x)) (m' x) x χ ψ :=
    meas_rhs ((measurable_offTwo hI).comp ((measurable_const (a := A)).prodMk hT)) h1 measurable_id χ ψ
  refine h3.aestronglyMeasurable.congr (h2.mono fun x hx => ?_)
  show rhs _ (m' x) x χ ψ = rhs _ (m x) x χ ψ
  rw [hx]

include hI hV in
theorem right_lim {κ : Measure (Fld I.window)} [IsFiniteMeasure κ] {T : Fld I.window → Curve} (hT : Measurable T) {A : Curve}
    (hcl : ∀ C, ∀ p ∈ points (offTwo I A C), p ∈ closure (points V) → p ∈ points V) {m : Fld I.window → Fld I.window} (hm : AEMeasurable m κ)
    {χ ψ : HTest} {χ' ψ' : ℕ → HTest} (h1 : Tendsto χ' atTop (𝓝 χ)) (h2 : Tendsto ψ' atTop (𝓝 ψ)) :
    Tendsto (fun n => ∫ x, rhs (offTwo I A (T x)) (m x) x (up hγ I.window (χ' n)) (up hγ I.window (ψ' n)) ∂κ) atTop
      (𝓝 (∫ x, rhs (offTwo I A (T x)) (m x) x (up hγ I.window χ) (up hγ I.window ψ) ∂κ)) := by
  obtain ⟨c, hc⟩ := bd_seq h2
  refine tendsto_integral_of_dominated_convergence (fun _ => c) (fun n => rhs_aem hI hT A hm _ _) (integrable_const _)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · unfold rhs
    rw [norm_mul, norm_mul, norm_cis1, norm_cis1, one_mul, mul_one]
    exact (ev2_bd hγ hV (adm_two hI _ _) (hcl _) _ _).trans (hc n)
  · exact ((cis_lim hγ (m x) h1).mul (ev2_lim hγ hV (adm_two hI _ _) (hcl _) h1 h2)).mul (cis_lim hγ x h2)

/-- **The identity for all pushed tests.** -/
theorem up_id (hI : I.marked) (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (hV : V ≤ I.window) {κ : Measure (Fld I.window)} [IsFiniteMeasure κ]
    {T : Fld I.window → Curve} (hT : Measurable T) {A : Curve} (hcl : ∀ C, ∀ p ∈ points (offTwo I A C), p ∈ closure (points V) → p ∈ points V)
    {m : Fld I.window → Fld I.window} (hm : AEMeasurable m κ) {N : Window} (hN : N ≤ V)
    (h : ∀ i j, tsupport (tfam I.window i : ℂ → ℝ) ⊆ points N → ∫ x, cis (x (tfam I.window i + tfam I.window j)) ∂κ =
      ∫ x, rhs (offTwo I A (T x)) (m x) x (tfam I.window i) (tfam I.window j) ∂κ)
    {χ : HTest} (hχ : tsupport (χ : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points N}) (ψ : HTest) :
    ∫ x, cis (x (up hγ I.window (χ + ψ))) ∂κ = ∫ x, rhs (offTwo I A (T x)) (m x) x (up hγ I.window χ) (up hγ I.window ψ) ∂κ := by
  obtain ⟨i, χ', a1, a2⟩ := up_seq hγ hV hN hχ
  obtain ⟨j, ψ', b1, b2⟩ := up_all hγ hV ψ
  refine tendsto_nhds_unique (left_lim hγ (κ := κ) (a1.add b1)) ((right_lim hI hγ hV hT hcl hm a1 b1).congr fun n => ?_)
  rw [map_add, (a2 n).1, b2 n]
  exact (h _ _ (a2 n).2).symm

end

end IGBlueprint.Lib.N79_1RulPst
