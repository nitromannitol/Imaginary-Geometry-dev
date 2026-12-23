import IGBlueprint.Lib.N65_4FinT8
import IGBlueprint.Lib.N65_4FinISpl
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N67_1FinLap

/-!
# Node 65.4: the real points of a bank

`realStep'_of`: `RealStep` with `RealAt'`, from the lap rule `N67_1Fin.LapRule'`. The number of turns and the side are read off the lap of the lift, and the lap is continuous
along the lift, so they are the same at all real points close to a given one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N67_1Fin (LapRule' RealTurn)

/-- **At real points the bank is a piece of a walk**, with the turns at the real points just before. -/
def RealStep' : Prop := ∀ (K : ℝ), narrow K → ∀ C : Set Sample, Carrier (dual K) C → ∀ w : Word, w.branching K → ∃ b : Steps, ∀ u ∈ H,
  ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (parentArm (fusedAt K w g u) s).run t = realPt y →
    RealAt' C K b s g (parentArm (fusedAt K w g u) s) t y

/-- The lap is continuous at points where it is not zero. -/
theorem lap_cont {x : Sph} (h : lapOf x ≠ 0) : ContinuousAt lapOf x := by
  have h1 : (value x).re ≠ 0 := fun e => h (by unfold lapOf coverLap; rw [e, mul_zero, div_zero])
  have h2 : x ≠ pole := fun e => h1 (by rw [e]; show ((0 : ℂ)).re = 0; exact Complex.zero_re)
  have h3 : ContinuousAt (fun x => (value x).re) x := Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value h2)
  have h4 : fullTurn * (value x).re ≠ 0 := mul_ne_zero (by unfold fullTurn; positivity) h1
  exact continuousAt_const.div (continuousAt_const.mul h3) h4

/-- The turns and the side are determined by the lap. -/
theorem lap_turns {σ σ' : Side} {m m' : ℕ} {l : ℝ} (h : σ.sign * l ∈ Ioo (-(m + 1 : ℝ)) (-m)) (h' : σ'.sign * l ∈ Ioo (-(m' + 1 : ℝ)) (-m')) :
    σ' = σ ∧ m' = m := by
  have a1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a2 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
  have key : ∀ x : ℝ, x ∈ Ioo (-(m + 1 : ℝ)) (-m) → x ∈ Ioo (-(m' + 1 : ℝ)) (-m') → m' = m := fun x h1 h2 => by
    have h3 : (m : ℝ) < m' + 1 := by linarith [h1.2, h2.1]
    have h4 : (m' : ℝ) < m + 1 := by linarith [h2.2, h1.1]
    have h5 : m < m' + 1 := by exact_mod_cast h3
    have h6 : m' < m + 1 := by exact_mod_cast h4
    omega
  cases σ <;> cases σ' <;> simp only [Side.sign] at h h'
  · exact ⟨rfl, key _ h h'⟩
  · linarith [h.2, h'.2]
  · linarith [h.2, h'.2]
  · exact ⟨rfl, key _ h h'⟩

/-- **`RealStep'` from the lap rule.** -/
theorem realStep'_of (hL : LapRule') (h64 : Open64_5)
    (hr : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u)) : RealStep' := by
  intro K hK C hC w hw
  refine ⟨N59_1Fin.clean (w.outerSteps K), fun u hu => ?_⟩
  filter_upwards [hL K hK C hC w hw u hu, h64 K w u hK hw hu, hr K w u hK hw hu] with g h1 h2 h3 s t' ht' y hy
  set J := joined (fusedAt K w g u) s with hJdef
  obtain ⟨hJ, -, -, -, -⟩ := joined_bank (d := fusedAt K w g u) hu h2 h3 s
  have hJc : ContinuousOn (coverOut u) J.trace := out_joined (d := fusedAt K w g u) hu h2 h3 s
  obtain ⟨φ, hφ, hφs⟩ := cover_pic hu hJ (bank_ne (d := fusedAt K w g u) hu h2 h3 s) hJc
  have hX : parentArm (fusedAt K w g u) s = J.map (coverOut u) := rfl
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, φ t = r := fun r hr => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hφ.cts (show r ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact Ioo_subset_Icc_self hr)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hr.1.ne ?_, lt_of_le_of_ne ht.2 fun h => hr.2.ne ?_⟩, e⟩
    · rw [← e, ← h, hφ.zero]
    · rw [← e, h, hφ.one]
  -- the rule at each time of the lift
  have rule : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, (parentArm (fusedAt K w g u) s).run (φ t) = realPt x → ∃ (m : ℕ) (σ : Side),
      RealTurn C K (N59_1Fin.clean (w.outerSteps K)) s g (parentArm (fusedAt K w g u) s) (φ t) x m σ ∧ σ.sign * lapOf (J.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m) :=
    fun t ht x hx => by
      have htI := Ioo_subset_Icc_self ht
      have h4 : φ t ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · rw [← hφ.zero]; exact hφs I0 htI ht.1
        · rw [← hφ.one]; exact hφs htI I1 ht.2
      refine (h1 s t ht).2 (φ t) h4 ?_ x ((hφ.run t htI).symm.trans hx)
      have := hφ.part 0 t le_rfl ht.1.le ht.2.le
      rwa [hφ.zero] at this
  obtain ⟨t, ht, rfl⟩ := hsurj t' ht'
  obtain ⟨m, σ, h4, h5⟩ := rule t ht y hy
  refine ⟨m, σ, h4, ?_⟩
  have hne : lapOf (J.run t) ≠ 0 := fun e => by
    rw [e, mul_zero] at h5; have := h5.2; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h6 : ∀ᶠ r in 𝓝 t, σ.sign * lapOf (J.run r) ∈ Ioo (-(m + 1 : ℝ)) (-m) :=
    (continuousAt_const.mul (ContinuousAt.comp (g := lapOf) (lap_cont hne) (N17_2Window.continuous_run J).continuousAt)).eventually (isOpen_Ioo.mem_nhds h5)
  obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff.1 h6
  have h8 : max 0 (t - δ / 2) < t := max_lt ht.1 (by linarith)
  have h8I : max 0 (t - δ / 2) ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, h8.le.trans ht.2.le⟩
  refine ⟨φ (max 0 (t - δ / 2)), hφs h8I (Ioo_subset_Icc_self ht) h8, fun r hr hr0 x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hsurj r ⟨hr0, hr.2.trans ht'.2⟩
  have hpI := Ioo_subset_Icc_self hp
  have h9 := (hφs.lt_iff_lt h8I hpI).1 hr.1
  have h10 := (hφs.lt_iff_lt hpI (Ioo_subset_Icc_self ht)).1 hr.2
  obtain ⟨m₁, σ₁, h11, h12⟩ := rule p hp x hx
  obtain ⟨rfl, rfl⟩ := lap_turns (h7 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t - δ / 2)])) h12
  exact h11

/-- **Node 65.4 from the steps**, 64.5, 65.2 and 65.3. The two deterministic parts `EndStep` and `TwinStep'`, and `RayStep`, are proved. -/
theorem statement'_of (h64 : Open64_5) (h2 : N65_2Fin.Statement) (h3 : N65_3Fin.Statement)
    (hr : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u))
    (s2 : StemStep) (s3 : RideStep) (s4 : RealStep') (s7 : MeasStep) : Statement := by
  intro K w u hK hw hu
  obtain ⟨C, hC, hT⟩ := twinStep K hK
  obtain ⟨b, hb⟩ := s4 K hK C hC w hw
  obtain ⟨z, hz, hz0⟩ := list_with hu
  have key : ∀ᵐ g ∂w.field K, RayGood K w z g ∧ ∀ s, ArmGood' C K w u b z s g (parentArm (fusedAt K w g u) s) := by
    filter_upwards [h64 K w u hK hw hu, hr K w u hK hw hu, s2 K w u hK hw hu, s3 K w u hK hw hu z hz, hb u hu, rayStep K w hK hw z hz]
      with g h1 h2 h3 h4 h5 h6
    exact ⟨h6, fun s => ⟨(endStep _ hu h1 h2 s).1, (endStep _ hu h1 h2 s).2.1, (endStep _ hu h1 h2 s).2.2, h3 s, h4 s, h5 s⟩⟩
  set G : Set HField := {g | RayGood K w z g ∧ ∀ s, ArmGood' C K w u b z s g (parentArm (fusedAt K w g u) s)}
  have hG : ∀ (U : Window) (s : Side), pt (-u⁻¹) ∈ onSphere U → ∀ g ∈ G, ∀ h ∈ G, outIn K U g = outIn K U h →
      parentExitCode K w u s U g = parentExitCode K w u s U h := fun U s hU g hg h hh e =>
    hT w u b z s g h _ _ hu hz ⟨0, hz0⟩ hg.1 hh.1 (hg.2 s) (hh.2 s) U (by
      obtain ⟨x, hx, e'⟩ := hU
      exact (OnePoint.coe_injective e') ▸ hx) e
  refine ⟨⟨G ∩ {g | actualParentBanks (fusedAt K w g u)}, ?_, fun g hg => hg.2, fun U s hU g hg h hh e => hG U s hU g hg.1 h hh.1 e⟩,
    fun U s hU => ?_⟩
  · filter_upwards [key, h64 K w u hK hw hu, h2 K w u hK hw hu, h3 K w u hK hw hu] with g h1 h4 h5 h6
    exact ⟨h1, fun s => ⟨(h1.2 s).start, (h1.2 s).finish, (h1.2 s).stem⟩, h5, h6, h4.2.2.2.1⟩
  · have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have : StandardBorelSpace (Fld (win (H ∩ points U))) := LQGMetric.standardBorelSpace_distOn (win (H ∩ points U))
    exact recovers_of (meas_outIn K U) ((N6_1C.measurable_through (not_closed U)).comp_aemeasurable (s7 K w u hK hw hu s)) key (hG U s hU)

end IGBlueprint.Lib.N65_4Fin
