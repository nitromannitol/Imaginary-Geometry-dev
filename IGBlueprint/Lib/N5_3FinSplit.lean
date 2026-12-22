import IGBlueprint.Lib.N5_3FinMeanEx
import IGBlueprint.Lib.N5_3FinRecon
import IGBlueprint.Lib.N14_1PocketGFF
import InteractingSLE.Spec.Restart.RetAux79
import InteractingSLE.Spec.Restart.MarkovChart
import InteractingSLE.Spec.Sec7.LocalExtDCov
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

/-! Gaussian characters split over disjoint pieces and are transported by the chart of a pocket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e : ℝ} {w : Word}

theorem pointMean_unique {m₁ m₂ : ℂ → ℝ} (hp : p.ofChord c) (h₁ : PointMean k w p m₁)
    (h₂ : PointMean k w p m₂) : EqOn m₁ m₂ (points p.dom) := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨u₂, hu₂, e₂⟩ := h₂
  have h := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (changes_finite hp w) hu₂ hu₁
  intro z hz
  rw [← (pocket_facts hp).2.2.2.1] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  rw [e₁ ζ hζ, e₂ ζ hζ, h hζ]

theorem integrable_mean_test {U : Set ℂ} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m U)
    (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ U) : Integrable fun z => m z * Φ z := by
  have hK := Φ.hasCompactSupport.isCompact
  have h1 : IntegrableOn (fun z => m z * Φ z) (tsupport (Φ : ℂ → ℝ)) :=
    (hm.integrableOn_compact_subset hΦ hK).mul_continuousOn Φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  exact subset_tsupport _ (right_ne_zero_of_mul hz)

theorem gCF_zero (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ QuantumZipper.H) (m : ℂ → ℝ) :
    gCF U m 0 = 1 := by
  have h : QuantumZipper.zeroGFFTestCov U (0 : HTest) (0 : HTest) = 0 := by
    have := InteractingSLE.LocalExt.zeroGFFTestCov_smul_left U.isOpen hU 0 (0 : HTest) (0 : HTest)
    simpa using this
  simp only [gCF]
  rw [h]
  simp

/-- Two pieces separated in the domain. -/
theorem gCF_add {U : TopologicalSpace.Opens ℂ} (hU : (U : Set ℂ) ⊆ QuantumZipper.H) {D : Set ℂ}
    (hD : IsOpen D) (hDU : D ⊆ U) (hUD : IsOpen ((U : Set ℂ) \ D)) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m U) {Φ Ψ : HTest} (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ D)
    (hΨ : tsupport (Ψ : ℂ → ℝ) ⊆ (U : Set ℂ) \ D) :
    gCF U m (Φ + Ψ) = gCF U m Φ * gCF U m Ψ := by
  have h0 : QuantumZipper.zeroGFFTestCov U Φ Ψ = 0 :=
    InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_zero_of_split U.isOpen hU hD hUD hDU Φ.continuous
      Φ.hasCompactSupport hΦ Ψ.continuous Ψ.hasCompactSupport hΨ
  have h0' : QuantumZipper.zeroGFFTestCov U Ψ Φ = 0 := by
    rw [InteractingSLE.LocalExt.zeroGFFTestCov_comm U.isOpen hU]; exact h0
  have h1 : QuantumZipper.zeroGFFTestCov U (Φ + Ψ : HTest) (Φ + Ψ : HTest) =
      QuantumZipper.zeroGFFTestCov U Φ Φ + QuantumZipper.zeroGFFTestCov U Ψ Ψ := by
    rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left U.isOpen hU,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right U.isOpen hU,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right U.isOpen hU, h0, h0', add_zero, zero_add]
  have h2 : ∫ z, m z * (Φ + Ψ : HTest) z = (∫ z, m z * Φ z) + ∫ z, m z * Ψ z := by
    rw [← integral_add (integrable_mean_test hm Φ (hΦ.trans hDU))
      (integrable_mean_test hm Ψ (hΨ.trans sdiff_subset))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show m z * (Φ z + Ψ z) = _
    ring
  unfold gCF
  rw [← Complex.exp_add, h1, h2]
  congr 1
  push_cast
  ring

theorem tsupport_sum_subset {τ : Type} (T : Finset τ) (Φ : τ → HTest) {A : Set ℂ}
    (hA : ∀ i ∈ T, tsupport (Φ i : ℂ → ℝ) ⊆ A) (hA0 : IsClosed (⋃ i ∈ T, tsupport (Φ i : ℂ → ℝ)))
    : tsupport ((∑ i ∈ T, Φ i : HTest) : ℂ → ℝ) ⊆ A := by
  refine (closure_minimal (fun z hz => ?_) hA0).trans (iUnion₂_subset hA)
  by_contra hn
  refine hz ?_
  have h1 : ∀ i ∈ T, Φ i z = 0 := fun i hi => image_eq_zero_of_notMem_tsupport fun h =>
    hn (mem_iUnion₂.2 ⟨i, hi, h⟩)
  have h2 : (∑ i ∈ T, Φ i : HTest) z = ∑ i ∈ T, Φ i z := by
    classical
    clear hn hz h1 hA hA0
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [h2]
  exact Finset.sum_eq_zero h1

/-- **The character splits over pairwise disjoint clopen pieces.** -/
theorem gCF_sum {U : TopologicalSpace.Opens ℂ} (hU : (U : Set ℂ) ⊆ QuantumZipper.H) {τ : Type}
    (T : Finset τ) {D : τ → Set ℂ} (hD : ∀ i ∈ T, IsOpen (D i)) (hDU : ∀ i ∈ T, D i ⊆ U)
    (hUD : ∀ i ∈ T, IsOpen ((U : Set ℂ) \ D i))
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j)) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m U) {Φ : τ → HTest}
    (hΦ : ∀ i ∈ T, tsupport (Φ i : ℂ → ℝ) ⊆ D i) :
    gCF U m (∑ i ∈ T, Φ i) = ∏ i ∈ T, gCF U m (Φ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact gCF_zero U hU m
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
      (fun i hi => hDU i (Finset.mem_insert_of_mem hi)) (fun i hi => hUD i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hdis i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hΦ i (Finset.mem_insert_of_mem hi))]
    have ha' := Finset.mem_insert_self a T
    refine gCF_add hU (hD a ha') (hDU a ha') (hUD a ha') hm (hΦ a ha') ?_
    refine tsupport_sum_subset T Φ (fun i hi z hz => ?_)
      (isClosed_biUnion_finset fun i _ => isClosed_tsupport _)
    have hi' : i ∈ insert a T := Finset.mem_insert_of_mem hi
    have h1 := hΦ i hi' hz
    exact ⟨hDU i hi' h1, fun h2 => Set.disjoint_left.1
      (hdis a ha' i hi' fun h => ha (h ▸ hi)) h2 h1⟩

/-! ### One pocket -/

/-- The constant that a pocket coordinate adds to the pairing with a test. -/
def pocketConst (k e : ℝ) (p : Pocket) (φ : HTest) : ℝ :=
  chi k * (∫ w, p.arg w * φ w) - e * ∫ w, φ w

/-- **Pairing with a test inside a pocket**, read from the pocket field. -/
theorem pocket_pairing (hp : p.ofChord c) (k e : ℝ) (φ : HTest) (h : HField) :
    h (InteractingSLE.Chart.pushTest (pc_conformal hp) φ) =
      p.inPocket k (shift h e) φ + pocketConst k e p φ := by
  have hc := pc_conformal hp
  have h1 := pull_apply (U := (pc p).dom) hc (pocket_facts hp).2.2.1 (pocket_facts hp).2.2.2.2 le_rfl
    hc.dom_le (chi k) (fun _ => 0) h φ
  have h2 : p.inPocket k h φ = h (InteractingSLE.Chart.pushTest hc φ) -
      chi k * ∫ w, p.arg w * φ w := by
    rw [inPocket_eq, h1, offProc, incl_ztest hc le_rfl hc.dom_le, pmean]
    simp only [zero_mul, integral_zero]
    ring
  rw [N14_1.inPocket_shift hp, N25_2Pin.shift_apply, h2]
  unfold pocketConst mass
  ring

/-- The preimage of the complement of both curves is the complement of the branch. -/
theorem chartPre_off (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ) :
    InteractingSLE.Restart.MarkovChart.chartPre (pc p) (off2 (c, y)) = offTr (p.branch y) := by
  have hf := h.2.2.2.1 p hp hs
  ext z
  constructor
  · rintro ⟨hz, h1⟩
    refine ⟨hz, fun hb => h1.2 (Or.inr ?_)⟩
    show pt (localCoord p.chart z) ∈ y.trace
    rw [(dom_pt hp hz).1]
    exact N6_6Compose.map_branch hp h.2.1 hf hb
  · rintro ⟨hz, h1⟩
    have h2 := dom_pt hp hz
    have h3 := dom_in hp h2.2
    refine ⟨hz, (pocket_facts hp).2.1 hz, fun h4 => h4.elim h3.2 fun h5 => ?_⟩
    refine avoid_closed hc h hp hs (N6_1.pt_mem_closure_half' (le_of_lt hz)) h1 ?_
    rw [← h2.1]; exact h5

theorem isOpen_off2_diff (hp : p.ofChord c) : IsOpen ((off2 (c, y) : Set ℂ) \ points p.dom) := by
  have e : (off2 (c, y) : Set ℂ) \ points p.dom =
      (off2 (c, y) : Set ℂ) ∩ ((H \ c.finiteTrace) \ points p.dom) := by
    ext z
    exact ⟨fun h => ⟨h.1, ⟨h.1.1, fun a => h.1.2 (Or.inl a)⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (off2 (c, y)).isOpen.inter (isOpen_diff_comp (offTr c).isOpen hp.2.2.2.1)

/-- **The character off both curves inside a pocket of the first** is the character off the branch
of the second, up to the constant of the pocket coordinate. -/
theorem gCF_pocket (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    {m M : ℂ → ℝ} (hM : LocallyIntegrableOn M (offTr (p.branch y)))
    (hmM : ∀ z ∈ (offTr (p.branch y) : Set ℂ),
      M z = m (localCoord p.chart z) + e - chi k * p.arg z)
    (φ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ offTr (p.branch y)) :
    gCF (off2 (c, y)) m (InteractingSLE.Chart.pushTest (pc_conformal hp) φ) =
      gCF (offTr (p.branch y)) M φ * Complex.exp (Complex.I * (pocketConst k e p φ : ℂ)) := by
  have hcf := pc_conformal hp
  have hop : IsOpen ((off2 (c, y) : Set ℂ) \ (pc p).dom) := by
    rw [coe_pc_dom hp]; exact isOpen_off2_diff hp
  have h1 := InteractingSLE.Restart.MarkovChart.zeroGFFTestCov_pushTest_chartPre hcf (off2 (c, y)).isOpen hop φ φ
  rw [chartPre_off hc h hp hs] at h1
  have h2 := InteractingSLE.Chart.integral_mul_pushTest hcf φ m
  have i1 : Integrable fun z => M z * φ z := integrable_mean_test hM φ hφ
  have i2 : Integrable fun z => p.arg z * φ z :=
    integrable_mul_test (pocket_facts hp).2.2.2.2 φ
  have i3 : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h3 : ∫ w, m (localCoord p.chart w) * φ w = (∫ z, M z * φ z) + pocketConst k e p φ := by
    have e1 : (fun w => m (localCoord p.chart w) * φ w) =
        fun w => (M w * φ w + chi k * (p.arg w * φ w)) - e * φ w := by
      funext w
      by_cases hw : w ∈ tsupport (φ : ℂ → ℝ)
      · rw [hmM w (hφ hw)]; ring
      · simp [image_eq_zero_of_notMem_tsupport hw]
    have i4 : Integrable fun z => chi k * (p.arg z * φ z) := i2.const_mul _
    have i5 : Integrable fun z => M z * φ z + chi k * (p.arg z * φ z) := i1.add i4
    have i6 : Integrable fun z => e * φ z := i3.const_mul _
    rw [e1, integral_sub i5 i6, integral_add i1 i4, integral_const_mul, integral_const_mul]
    unfold pocketConst
    ring
  unfold gCF
  rw [← Complex.exp_add, h1, h2]
  change Complex.exp (Complex.I * ((∫ w, m (localCoord p.chart w) * φ w : ℝ) : ℂ) - _) = _
  rw [h3]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N5_3Fin
