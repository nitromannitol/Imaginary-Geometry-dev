import IGBlueprint.Lib.N19_4FinFrame
import IGBlueprint.Lib.N17_3FinGen
import IGBlueprint.Lib.N19_1CorLine

/-!
# Node 19.4: the walks of a counterflow with two constant data

For every `K > 4`: `first_line'`, the first line of a walk whose first word is legal; `line_law'`, its law;
`duo_legal`, the first words for the data of the word `(l; r)`; `dead_right`, the right walk when its first line dies
at once: it is the positive ray, and `0` is its only ordinary point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N5_3Fin (Good)
open QuantumZipper (chiC)
open InteractingSLE.Sec7.StripSysField PiecewiseConstantBoundaryData

variable {K l r : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The first line of a walk.** -/
theorem first_line' (hK : 4 < K) (F : N17_1Fin.Frame K b w P h X E) (s : Side)
    (hl : (b.word (dual K) 0 (ang s)).legal) :
    ∃ (Γ : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      IsFlowLine (dual K) b.value b.changes 0 (ang s) P h Γ ζ ∧
      ∀ᵐ ω ∂P, Good (lineOf Γ ζ ω) ∧ (lineOf Γ ζ ω).finiteTrace ⊆ ordOf (dual K) b E s ω ∧
        (lineOf Γ ζ ω).finiteTrace ⊆ boundaryWalkSet (dual K) b E s ω := by
  have hk := N19_1Cor.dual_flow hK
  set spec := boundaryWalkSpec b.value b.changes (ang s) (decide (s = .right)) with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 := by
    refine Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ?_ _
    unfold ang
    constructor <;> cases s <;> simp [Side.sign] <;> linarith [Real.pi_pos]
  have hF : IsFlowLineDriver (dual K) b.value b.changes (ang s) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hk.1 hF
  set Γ := Theorem14.GW2aSingle.chosenTrace (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) with hΓ
  have hline : IsFlowLine (dual K) b.value b.changes 0 (ang s) P h Γ (fun ω => (E spec 0 ω).2) := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, _, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  refine ⟨Γ, _, hline, ?_⟩
  filter_upwards [hγ, N27_4Fin.ae_full hk F.valid F.gff hl hline, Supp8.GB6.ae_driver_zero_continuousOn hF,
    N5_2.ae_continuousOn hline, N5_2.ae_transient hk.1 hl.1 hline] with ω h1 ⟨h2, _, h3⟩ h4 h5 h6
  have hWc : ContinuousOn (E spec 0 ω).1 {t | (t : ℝ≥0∞) ≤ (E spec 0 ω).2} := by
    have hc := h4.2
    rw [h2] at hc ⊢
    simp only [ENNReal.coe_lt_top, ofPred_true] at hc
    exact hc.mono (subset_univ _)
  have hsub : (lineOf Γ (fun ω => (E spec 0 ω).2) ω).finiteTrace ⊆
      Γ ω '' {t | (t : ℝ≥0∞) ≤ (E spec 0 ω).2} := by
    intro z hz
    have hr : N5_2.Regular (fun t => Γ ω t - ((0 : ℝ) : ℂ)) ⊤ := by
      refine ⟨?_, fun h => ?_⟩
      · have := h5
        rw [h2] at this
        exact this.sub continuousOn_const
      · have := h6 h2
        refine this.congr fun t => ?_
        simp
    obtain ⟨u, hu, he⟩ := (show pt z ∈ (lineOf Γ (fun ω => (E spec 0 ω).2) ω).trace from hz)
    unfold lineOf at he
    simp only [h2] at he ⊢
    rcases hu.2.lt_or_eq with h7 | rfl
    · obtain ⟨v, -, -, e⟩ := N5_2.ct_run_lt hr hu.1 h7
      rw [e] at he
      have h8 := OnePoint.coe_injective he
      exact ⟨_, show _ ≤ (⊤ : ℝ≥0∞) from le_top, by simpa using h8⟩
    · rw [N5_2.ct_run_one hr] at he
      exact absurd he.symm (OnePoint.coe_ne_infty _)
  exact ⟨h3, hsub.trans (first_ord (D := fun j => E spec j ω) h4.1 hWc h1.1),
    hsub.trans (first_tips (D := fun j => E spec j ω) h4.1 hWc h1.1)⟩

omit [StandardBorelSpace Ω] in
/-- The law of a line of the field. -/
theorem line_law' (hK : 4 < K) {s : Side} {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {ρ σ : ℝ} (hρ : -2 < ρ) (hσ : -2 < σ)
    (hw : (duo K l r).word (dual K) 0 (ang s) = .adjacent ρ σ)
    (hF : IsFlowLine (dual K) (duo K l r).value (duo K l r).changes 0 (ang s) P h Γ ζ) :
    HasLawOn P (lineOf Γ ζ) (adjLaw (dual K) ρ σ) := by
  have hk := N19_1Cor.dual_flow hK
  have hr := N5_2.ready_of_legal (hw ▸ N7_1.legal_adj hρ hσ)
  have hP := (N27_4Fin.path_line hk hr hF).1
  refine ⟨measurable_fst.comp_aemeasurable hP.1, ?_⟩
  rw [adjLaw, ← hw, ← N15_6.paired_fst hk.1 hr.1, ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP.1]
  rfl


theorem half_pos_chi (hK : 4 < K) : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 ∧
    0 < Real.pi / 2 * chiC (dual K) := by
  have hK0 : 0 < K := by linarith
  have h0 := lam_pos hK0
  have h2 := chi_crit hK0
  have e : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 := by rw [← h2]; ring
  have : 0 < crit K + 2 := by unfold crit; linarith
  exact ⟨e, by rw [e]; positivity⟩

/-- The weights of the first words of the two walks. -/
theorem duo_legal (hK : 4 < K) (s : Side) (hl : -2 < l) (hr : -2 < r) (hl' : s = .right → crit K < l)
    (hr' : s = .left → crit K < r) :
    -2 < -(sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K)) / sleLambda (dual K) - 1 ∧
      -2 < (sleLambda K * (l - crit K - 1) + ang s * chiC (dual K)) / sleLambda (dual K) - 1 := by
  have hK0 : 0 < K := by linarith
  have h0 := lam_pos hK0
  have hk := lam_pos (dual_pos' hK0)
  have h1 := half_chi hK0
  obtain ⟨e, hχ⟩ := half_pos_chi hK
  have h6 : sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K) < sleLambda (dual K) := by
    cases s
    · have : sleLambda K * (crit K + 1 - r) < sleLambda K := by nlinarith [hr' rfl]
      have e : ang .left * chiC (dual K) = Real.pi / 2 * chiC (dual K) := by simp [ang, Side.sign]
      rw [e]; linarith
    · have e' : ang .right * chiC (dual K) = -(Real.pi / 2 * chiC (dual K)) := by simp [ang, Side.sign]; ring
      rw [e', ← h1, e]; nlinarith
  have h7 : -sleLambda (dual K) < sleLambda K * (l - crit K - 1) + ang s * chiC (dual K) := by
    cases s
    · have e' : ang .left * chiC (dual K) = Real.pi / 2 * chiC (dual K) := by simp [ang, Side.sign]
      rw [e', ← h1, e]; nlinarith
    · have : -sleLambda K < sleLambda K * (l - crit K - 1) := by nlinarith [hl' rfl]
      have e : ang .right * chiC (dual K) = -(Real.pi / 2 * chiC (dual K)) := by simp [ang, Side.sign]; ring
      rw [e]; linarith
  constructor
  · have : -1 < -(sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K)) / sleLambda (dual K) := by
      rw [lt_div_iff₀ hk]; linarith
    linarith
  · have : -1 < (sleLambda K * (l - crit K - 1) + ang s * chiC (dual K)) / sleLambda (dual K) := by
      rw [lt_div_iff₀ hk]; linarith
    linarith

/-! ### A right walk whose first line dies at once -/

/-- The ordinary points of the right walk are those of its first piece. -/
theorem right_ord {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} (h0 : (D 0).2 = 0)
    (h1 : rightLim b 0 + θ * chiC κ ≤ -sleLambda κ) (h2 : leftLim b 0 + θ * chiC κ < sleLambda κ)
    (h3 : ∀ x ∈ jumpSet b J, x ≤ 0) :
    ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ true) D = (Chart.id.recenter 0).tipSet (still (D 0)) 0 := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ true
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ true) D 2 =
      ExplState.moveToEnd (stateOne (D 0) θ rR rL) true := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num),
      Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, N17_1Fin.step_right h1 h2 h3]
  have r3 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ true) D
    (n := 2) (by rw [r2]; rfl) (boundaryWalkSpec b J θ true).2.2.length (by omega)
  unfold ExplState.ordinarySet
  rw [r3, r2]
  simp [ExplState.moveToEnd, stateOne]

/-- **The right walk is the positive ray** when the data on the right are at most `-λ'`. -/
theorem dead_right (hK : 4 < K) (F : N17_1Fin.Frame K b w P h X E) (hR : rightLim b.value 0 ≤ -sleLambda K)
    (hL : leftLim b.value 0 ≤ sleLambda K) (hJ : ∀ x ∈ jumpSet b.value b.changes, x ≤ 0) :
    ∀ᵐ ω ∂P, ((↑) : ℝ → ℂ) '' Ici 0 ⊆ boundaryWalkSet (dual K) b E .right ω ∧
      ∀ p ∈ ordOf (dual K) b E .right ω, p = 0 := by
  have hK0 : 0 < K := by linarith
  have hk0 := dual_pos' hK0
  have hl := lam_pos hK0
  have hk := lam_pos hk0
  have h1 := half_chi hK0
  obtain ⟨-, hχ⟩ := half_pos_chi hK
  have a1 : rightLim b.value 0 + (-(Real.pi / 2)) * chiC (dual K) ≤ -sleLambda (dual K) := by linarith
  have a2 : leftLim b.value 0 + (-(Real.pi / 2)) * chiC (dual K) < sleLambda (dual K) := by linarith
  set spec := boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec b.value b.changes
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ true
  have hspec0 : spec.2.2[0]? = some (Sum.inl (-(Real.pi / 2), ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have e : (-(Side.right.sign) * Real.pi / 2) = -(Real.pi / 2) := by simp [Side.sign]; ring
  filter_upwards [first_dead hk0 F.valid F.gff (F.hist spec hprog).1
    fun h => absurd h.2 (not_lt.2 a1), (F.hist spec hprog).2] with ω h0 h4
  constructor
  · have := right_sub (D := fun j => E spec j ω) h0.1 a1 a2 hJ
    unfold boundaryWalkSet
    simpa only [e, decide_true] using this
  · intro p hp
    have h5 := right_ord (D := fun j => E spec j ω) h0.1 a1 a2 hJ
    have h6 : p ∈ ExplState.ordinarySet (dual K) b.value b.changes spec fun j => E spec j ω := by
      rw [ordOf] at hp
      simpa only [e, decide_true] using hp
    rw [h5] at h6
    obtain ⟨h7, hW, η, hη, -⟩ := h4 0 (-(Real.pi / 2)) ⊤ (Chart.id.recenter 0) hspec0 (by
      rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
      rfl)
    rw [top_inf_eq] at hW hη
    have h8 := N19_1Cor.tips_eq h7 hW hη
    simp only [h0.1] at h8
    have h9 : p ∈ (Chart.id.recenter 0).tipSet (fun r : ℝ≥0 => (E spec 0 ω).1 (min (r : ℝ≥0∞) 0).toNNReal) 0 := h6
    rw [h8] at h9
    obtain ⟨t, ht, rfl⟩ := h9
    have ht0 : t = 0 := by
      have : (t : ℝ≥0∞) ≤ 0 := ht
      exact_mod_cast le_antisymm this bot_le
    rw [ht0]; exact hη.1

end IGBlueprint.Lib.N19_4Fin
