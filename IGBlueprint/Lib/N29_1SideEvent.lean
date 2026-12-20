import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.RationalBallCover

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_1

open IGBlueprint.Lib.N14_1

private theorem connectedComponent_ball_iff {U : Set ℂ} (hU : IsOpen U) {z w : ℂ} :
    z ∈ connectedComponentIn U w ↔
      ∃ S : Finset (ℚ × ℚ × ℚ), z ∈ ballsU S ∧ w ∈ ballsU S ∧ IsPreconnected (ballsU S) ∧
        ∀ b ∈ S, ball (ctr b) (b.2.2 : ℝ) ⊆ U := by
  constructor
  · intro hz
    have hw : w ∈ U := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
    have hC := isConnected_connectedComponentIn_iff.2 hw
    have hCo := hU.connectedComponentIn (x := w)
    obtain ⟨γ, hγ⟩ := (hCo.isConnected_iff_isPathConnected.1 hC).joinedIn w
      (mem_connectedComponentIn hw) z hz
    obtain ⟨S, hcover, hconn, hvalid⟩ := exists_ballsU_cover (isCompact_range γ.continuous)
      (isPreconnected_range γ.continuous) (range_nonempty γ) hCo (range_subset_iff.2 hγ)
    exact ⟨S, hcover ⟨1, γ.target⟩, hcover ⟨0, γ.source⟩, hconn,
      fun b hb => ball_subset_closedBall.trans ((hvalid b hb).trans (connectedComponentIn_subset _ _))⟩
  · rintro ⟨S, hz, hw, hc, hsub⟩
    apply hc.subset_connectedComponentIn hw _ hz
    simpa only [ballsU, iUnion_subset_iff] using hsub

private theorem ball_compl_range_iff {f : ℝ → ℂ} (hf : Continuous f) {c : ℂ} {r : ℝ} :
    ball c r ⊆ (range f)ᶜ ↔ ∀ q : ℚ, r ≤ dist (f (q : ℝ)) c := by
  constructor
  · intro h q
    exact le_of_not_gt fun hq => h (mem_ball.2 hq) (mem_range_self _)
  · intro h z hz hzran
    obtain ⟨t, rfl⟩ := hzran
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_ball.preimage hf) ⟨t, hz⟩
    exact (not_lt_of_ge (h q)) (mem_ball.1 hq)

/-- A countable Borel test agrees with component membership wherever the line is proper. -/
theorem exists_measurableSet_connectedComponent_compl {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} (hm : ∀ q : ℚ, Measurable (fun ω => f ω q))
    {z w : Ω → ℂ} (hz : Measurable z) (hw : Measurable w) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) →
      (ω ∈ E ↔ z ω ∈ connectedComponentIn (range (f ω))ᶜ (w ω)) := by
  let cover : Finset (ℚ × ℚ × ℚ) → Set Ω := fun S =>
    (z ⁻¹' ballsU S) ∩ (w ⁻¹' ballsU S) ∩ {ω | IsPreconnected (ballsU S)} ∩
      ⋂ b ∈ S, ⋂ q : ℚ, {ω | (b.2.2 : ℝ) ≤ dist (f ω q) (ctr b)}
  have hcover : ∀ S, MeasurableSet (cover S) := by
    intro S
    have ho : IsOpen (ballsU S) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    exact (((ho.measurableSet.preimage hz).inter (ho.measurableSet.preimage hw)).inter
      (MeasurableSet.const _)).inter (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun q => measurableSet_le measurable_const ((hm q).dist measurable_const))
  refine ⟨⋃ S, cover S, MeasurableSet.iUnion hcover, fun ω hf => ?_⟩
  obtain ⟨hUp, hDn, -, hcov, -⟩ := hf.sides
  have ho : IsOpen (range (f ω))ᶜ := by rw [← hcov]; exact hUp.union hDn
  simp only [mem_ofPred_eq, connectedComponent_ball_iff ho, mem_iUnion, cover, mem_inter_iff,
    mem_preimage, mem_iInter, ball_compl_range_iff hf.cont, and_assoc]

/-- Component membership in the complement of a random proper line can be tested using only
countably many evaluations of the line, at rational times. -/
theorem measurableSet_connectedComponent_compl {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} (hf : ∀ ω, ProperLine (f ω)) (hm : ∀ q : ℚ, Measurable (fun ω => f ω q))
    {z w : Ω → ℂ} (hz : Measurable z) (hw : Measurable w) :
    MeasurableSet {ω | z ω ∈ connectedComponentIn (range (f ω))ᶜ (w ω)} := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_connectedComponent_compl hm hz hw
  have heq : {ω | z ω ∈ connectedComponentIn (range (f ω))ᶜ (w ω)} = E :=
    Set.ext fun ω => (he ω (hf ω)).symm
  rwa [heq]

private theorem mem_upSet_iff_nat {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    z ∈ upSet f ↔ ∀ᶠ n : ℕ in atTop, z ∈ connectedComponentIn (range f)ᶜ ((n : ℂ) * Complex.I) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · intro h
    have h' := hnat.eventually h
    simpa using h'
  · intro h
    obtain ⟨hUp, hDn, hdisj, hcov, hc, -, ⟨Y, hY⟩, -⟩ := hf.sides
    obtain ⟨n, hn, hYn⟩ := (h.and (hnat.eventually (eventually_ge_atTop Y))).exists
    have hanchor : (n : ℂ) * Complex.I ∈ upSet f := by simpa using hY n hYn
    rwa [cc_eq_of_split hUp hDn hdisj hcov hc hanchor] at hn

private theorem mem_downSet_iff_nat {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    z ∈ downSet f ↔ ∀ᶠ n : ℕ in atTop, z ∈ connectedComponentIn (range f)ᶜ (-(n : ℂ) * Complex.I) := by
  have hnat : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · intro h
    have h' := hnat.eventually h
    simpa using h'
  · intro h
    obtain ⟨hUp, hDn, hdisj, hcov, -, hc, -, ⟨Y, hY⟩⟩ := hf.sides
    obtain ⟨n, hn, hYn⟩ := (h.and (hnat.eventually (eventually_le_atBot Y))).exists
    have hanchor : -(n : ℂ) * Complex.I ∈ downSet f := by simpa using hY (-(n : ℝ)) hYn
    rwa [cc_eq_of_split hDn hUp hdisj.symm (by rw [union_comm]; exact hcov) hc hanchor] at hn

private theorem measurableSet_eventually_nat {Ω : Type} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) : MeasurableSet {ω | ∀ᶠ n in atTop, ω ∈ E n} := by
  have heq : {ω | ∀ᶠ n in atTop, ω ∈ E n} = ⋃ m : ℕ, ⋂ n ≥ m, E n := by
    ext ω
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [heq]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hE n

/-- The upper side of a random proper log line is a measurable test. -/
theorem measurableSet_mem_upSet {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} (hf : ∀ ω, ProperLine (f ω)) (hm : ∀ q : ℚ, Measurable (fun ω => f ω q))
    {z : Ω → ℂ} (hz : Measurable z) : MeasurableSet {ω | z ω ∈ upSet (f ω)} := by
  simp only [mem_upSet_iff_nat (hf _)]
  exact measurableSet_eventually_nat fun n => measurableSet_connectedComponent_compl hf hm hz
    (measurable_const (a := (n : ℂ) * Complex.I))

/-- The lower side of a random proper log line is a measurable test. -/
theorem measurableSet_mem_downSet {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} (hf : ∀ ω, ProperLine (f ω)) (hm : ∀ q : ℚ, Measurable (fun ω => f ω q))
    {z : Ω → ℂ} (hz : Measurable z) : MeasurableSet {ω | z ω ∈ downSet (f ω)} := by
  simp only [mem_downSet_iff_nat (hf _)]
  exact measurableSet_eventually_nat fun n => measurableSet_connectedComponent_compl hf hm hz
    (measurable_const (a := -(n : ℂ) * Complex.I))

/-- A jointly Borel lower-side event, correct at every proper line. The event remains usable
for parameterized laws where properness holds separately almost surely at each parameter. -/
theorem exists_measurableSet_mem_downSet {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} (hm : ∀ q : ℚ, Measurable (fun ω => f ω q))
    {z : Ω → ℂ} (hz : Measurable z) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → (ω ∈ E ↔ z ω ∈ downSet (f ω)) := by
  choose E hE he using fun n : ℕ => exists_measurableSet_connectedComponent_compl hm hz
    (measurable_const (a := -(n : ℂ) * Complex.I))
  refine ⟨{ω | ∀ᶠ n in atTop, ω ∈ E n}, measurableSet_eventually_nat hE, fun ω hf => ?_⟩
  simp only [mem_ofPred_eq, mem_downSet_iff_nat hf]
  exact Filter.eventually_congr (Eventually.of_forall fun n => he n ω hf)

end IGBlueprint.Lib.N29_1
