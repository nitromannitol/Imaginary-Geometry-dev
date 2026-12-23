import IGBlueprint.Lib.N65_3FinHgt
import IGBlueprint.Lib.N65_3FinLef
import IGBlueprint.Lib.N65_3FinArr

/-!
# Node 65.3: the arrival at the joint, from a held stage

At the joint the new matching part comes to the old matching bank, which runs towards the root of the stage and has the weight `k - 4` there.
`Backed`: a held stage comes along a listed ray `b` to a wall of the weight `k - 4`, the listed ray `a`, which runs towards the root.
`back_ae`: then `a` and `b` meet with the height gap zero (`back_zero`). `FootStep`: such a stage exists at the joint. `arriveStep_of_foot`:
this gives the arrival. No height is left in `FootStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin (Carried)

/-- **A held stage comes along `b` to the backward wall `a`** of the weight `k - 4`, at the times `β` of `b` and `τ` of `a`. -/
def Backed (k θ : ℝ) {U : Window} (h : Fld U) (Y : HeldStage) (a b : Passage) (R : Receiver) (τ β : ℝ) : Prop :=
  0 < R.radius ∧ OpenReading Y.w R.s R.base (k - 4) ∧ ContinuousOn R.F R.rim ∧ InjOn R.F R.rim ∧
  DifferentiableOn ℂ (localCoord R.F) (points R.cap) ∧ Lift (points R.cap) (localCoord R.F) R.arg ∧ R.transports k θ h Y ∧
  ∃ x₀ ∈ R.base, ∃ ρ : ℝ → ℝ, ρ x₀ = τ ∧ ContinuousOn ρ R.base ∧ StrictMonoOn (fun x => R.s.opp.sign * ρ x) R.base ∧
    (∀ x ∈ R.base, ρ x ∈ a.I ∧ R.F (realPt x) = pt (a.pos (ρ x))) ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, Y.X.path.run t = realPt x₀ ∧ ∃ s ∈ Ico 0 t, ∃ σ, σ t = β ∧ Carried R Y.X.path b s t σ

/-- **At a backward wall of the weight `k - 4` the height gap is zero**, for all listed rays and all receivers at once. -/
theorem back_ray {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage) (hf : SameField B k P z θ h γ) (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, ∀ i j, let a := Passage.ray B.U (z i) (γ x i) k (θ i); let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      ∀ (R : Receiver) (τ β : ℝ), Backed k (θ j) (h x) (Y x) a b R τ β → a.signed b k τ β R.s 0 := by
  have hk := hf.1
  have := hf.2.2.1
  obtain ⟨S, hS, hR, hRd⟩ := N62_8Fin.rigidStep hk
  filter_upwards [N62_8Fin.stage_aeD (N62_8Fin.stageStepD hk) hS hy,
    N62_8Fin.pairStepE hk B P z θ h γ hf (N62_8Fin.testOf S) (N62_8Fin.testStep hk S hS)] with x hGC hP
  have hG := hGC.toStageGood
  intro i j a b R τ β ⟨m0, m1, m2, m3, m4, m5, ⟨hF, hfd⟩, x₀, hx₀, ρ, hρ, r1, r2, r3, t, ht, hxt, s, hs, σ, hσt, hσ⟩
  subst hρ hσt
  obtain ⟨pa, pb, hP⟩ := hP i j
  let R' : Receiver := { R with s := R.s.opp }
  have hσ' : Carried R' (Y x).X.path b s t σ := ⟨hσ.cont, hσ.mono, hσ.mem⟩
  have hns := N62_8Fin.not_sameIn (d := R') m2 m0 m3 hG.leaves pa pb ht hx₀ r1 r2 r3 hs hσ'
  have hct := hσ.mem t ⟨hs.2.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := N62_8Fin.pt_inj (by rw [← (r3 x₀ hx₀).2, ← hxt, hct.2.2])
  obtain ⟨A, C, s', t', O, -, -, tA, tC, hfr, hrl, bA, bC, -⟩ := hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hct.2.1 hab hns
  have hpic : Pic k (θ j) (h x) (Y x).w (Y x).X (Y x).h R (k - 4) A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := hF, field := hfd,
      time := ht, base := hx₀, at_ := hxt, wall := N62_8Fin.wall_push (d := R') hx₀ r1 r2 r3 tA,
      incoming := N62_8Fin.in_push hs hσ tC, arcA := hfr.1.1, pathC := tC.pb, fresh := hfr.2.1, meet := hfr.2.2
      offset := by
        rw [← tC.fwd.1]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  exact N28_2Fin.signed_tr tA.symm tC.symm (back_zero hk hG hpic hrl bA bC)

/-- **The same for the listed rays of the half-plane.** -/
theorem back_ae {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) {Y : HField → HeldStage} (hY : heldLaw (dual K) (w.outerSteps K).law Y) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ (i : ℕ) (s : Side) (j : ℕ) (s' : Side), planeList i ∈ H → planeList j ∈ H → ∀ (R : Receiver) (τ β : ℝ),
        Backed (dual K) s'.θ (originalField d) (Y (originalField d)) (lray d s i) (lray d s' j) R τ β →
          (lray d s i).signed (lray d s' j) (dual K) τ β R.s 0 := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hS : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => planeList (n i.1)) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (planeList (n i.1)) h :=
    ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hn).2.2.2.2 i.1⟩
  have h4 := back_ray _ _ _ _ _ _ _ _ hS hY
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g hg
  intro d i s j s' hi hj R τ β hB
  have h5 := hg (i, s) (j, s') R τ β
  simp only [hn' i hi, hn' j hj] at h5
  exact h5 hB

/-- **The held stage at the joint.** For each listed ray `i` along the old bank through the joint, a listed ray `j` follows the new part into the
joint, and the stage comes along `j` to `i`. -/
def Footed (d : Fusion) (Y : ℕ → HeldStage) : Prop := ∀ i, planeList i ∈ H → ∀ x ∈ Ioo (0 : ℝ) 1, (oldBanks d (col d .right)).run x = joint d →
  ∀ τ, (lray d (col d .right) i).localArc τ → Runs (lray d (col d .right) i) (coverOut d.u ∘ (oldBanks d (col d .right)).run) x τ →
    ∃ j, planeList j ∈ H ∧ ∃ β : ℝ, Comes (lray d (col d .right) j) (coverOut d.u ∘ (newPart d .right).run) β ∧
      ∃ n R, Backed (dual d.K) (col d .right).θ (originalField d) (Y n) (lray d (col d .right) i) (lray d (col d .right) j) R τ β

/-- **A held stage comes to the joint**, almost surely. The stages are chosen before the sample. -/
def FootStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∃ Y : ℕ → HField → HeldStage, (∀ n, heldLaw (dual K) (w.outerSteps K).law (Y n)) ∧ ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → Footed d fun n => Y n (originalField d)

/-- **The arrival at the joint, from the held stage.** -/
theorem arriveStep_of_foot (hF : FootStep) : ArriveStep := by
  intro K w u hK hw hu
  obtain ⟨Y, hY, hF⟩ := hF K w u hK hw hu
  filter_upwards [hF, ae_all_iff.2 fun n => back_ae u hK (hY n)] with g h1 h2
  intro d h hf hin i hi x hx e1 τ hτ hR
  obtain ⟨j, hj, β, hC, n, R, hB⟩ := h1 h hf hin i hi x hx e1 τ hτ hR
  exact ⟨j, hj, β, R.s, hC, h2 n i _ j _ hi hj R τ β hB⟩

end IGBlueprint.Lib.N65_3Fin
