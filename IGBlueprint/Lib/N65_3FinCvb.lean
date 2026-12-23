import IGBlueprint.Lib.N65_3FinCvg
import IGBlueprint.Lib.N65_3FinFot
import IGBlueprint.Lib.N64_4FinCrv

/-!
# Node 65.3: the backward wall for one good stage

`far_corner`: the chords do not visit the far corner. `rules_ae`, `back_det`: as `back_ray`, for one given good stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin)
open IGBlueprint.Lib.N62_8Fin (Carried StageGood Sample Carrier Banked)
open IGBlueprint.Lib.N64_4Fin (arr chd)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun)

/-- The rays of the list at a contact without a common incoming arc. -/
def Rules (d : Fusion) : Prop := ∀ (i : ℕ) (s : Side) (j : ℕ) (s' : Side), planeList i ∈ H → planeList j ∈ H →
  IsPath (lray d s i) ∧ IsPath (lray d s' j) ∧ ∀ τ ∈ (lray d s i).I, ∀ β ∈ (lray d s' j).I, (lray d s i).pos τ = (lray d s' j).pos β →
    ¬ (lray d s i).sameIn (lray d s' j) τ β → ∃ (A C : Passage) (τ' β' : ℝ), Twin (lray d s i) A τ τ' ∧ Twin (lray d s' j) C β β' ∧
      A.freshAt C τ' β' ∧ A.rule C (dual d.K) τ' β' ∧ Banked (dual d.K) (originalField d) A τ' ∧ ∀ᶠ r in 𝓝 β', Banked (dual d.K) (originalField d) C r

theorem rules_ae {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) : ∀ᵐ g ∂w.field K, Rules (fusedAt K w g u) := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hS : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => planeList (n i.1)) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (planeList (n i.1)) h :=
    ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hn).2.2.2.2 i.1⟩
  obtain ⟨S, hS', -, -⟩ := N62_8Fin.rigidStep hk
  have h4 := N62_8Fin.pairStepE hk _ _ _ _ _ _ hS (N62_8Fin.testOf S) (N62_8Fin.testStep hk S hS')
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g hg
  intro i s j s' hi hj
  have h5 := hg (i, s) (j, s')
  simp only [hn' i hi, hn' j hj] at h5
  obtain ⟨p1, p2, h6⟩ := h5
  refine ⟨p1, p2, fun τ hτ β hβ e hns => ?_⟩
  obtain ⟨A, C, s₁, t₁, O, -, -, tA, tC, hfr, hrl, bA, bC, -⟩ := h6 τ hτ β hβ e hns
  exact ⟨A, C, s₁, t₁, tA, tC, hfr, hrl, bA, bC⟩

/-- **At a backward wall of the weight `k - 4` the height gap is zero**, for one good stage. -/
theorem back_det {d : Fusion} (hk : flowing (dual d.K)) (hr : Rules d) {S : Set Sample} {Y : HeldStage} (hG : StageGood (dual d.K) S Y.w Y.X Y.h) {i j : ℕ} {s s' : Side}
    (hi : planeList i ∈ H) (hj : planeList j ∈ H) {R : Receiver} {τ β : ℝ}
    (hB : Backed (dual d.K) s'.θ (originalField d) Y (lray d s i) (lray d s' j) R τ β) : (lray d s i).signed (lray d s' j) (dual d.K) τ β R.s 0 := by
  obtain ⟨m0, m1, m2, m3, m4, m5, ⟨hF, hfd⟩, x₀, hx₀, ρ, hρ, r1, r2, r3, t, ht, hxt, q, hq, σ, hσt, hσ⟩ := hB
  subst hρ hσt
  obtain ⟨pa, pb, hP⟩ := hr i s j s' hi hj
  set a := lray d s i with ha
  set b := lray d s' j with hb
  let R' : Receiver := { R with s := R.s.opp }
  have hσ' : Carried R' Y.X.path b q t σ := ⟨hσ.cont, hσ.mono, hσ.mem⟩
  have hns := N62_8Fin.not_sameIn (d := R') m2 m0 m3 hG.leaves pa pb ht hx₀ r1 r2 r3 hq hσ'
  have hct := hσ.mem t ⟨hq.2.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := N62_8Fin.pt_inj (by rw [← (r3 x₀ hx₀).2, ← hxt, hct.2.2])
  obtain ⟨A, C, s₁, t₁, tA, tC, hfr, hrl, bA, bC⟩ := hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hct.2.1 hab hns
  have hpic : Pic (dual d.K) s'.θ (originalField d) Y.w Y.X Y.h R (dual d.K - 4) A C t x₀ s₁ t₁ :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := hF, field := hfd,
      time := ht, base := hx₀, at_ := hxt, wall := N62_8Fin.wall_push (d := R') hx₀ r1 r2 r3 tA,
      incoming := N62_8Fin.in_push hq hσ tC, arcA := hfr.1.1, pathC := tC.pb, fresh := hfr.2.1, meet := hfr.2.2
      offset := by
        rw [← tC.fwd.1]
        show -s'.θ * chi (dual d.K) - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  exact N28_2Fin.signed_tr tA.symm tC.symm (back_zero hk hG hpic hrl bA bC)

/-- **The chords do not visit the far corner.** -/
theorem far_corner (h63 : N63_7Fin.Goal) {K : ℝ} (hK : narrow K) (s e : Side) :
    ∀ᵐ g ∂JR K s, ∀ j ≤ (arr K s e g).turns, realPt (-(arr K s e g).width) ∉ (chd (arr K s e g) j).trace := by
  have hk := N56_9Fin.flowing_dual hK.1
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨hrm, -, hidx⟩ := arr_meas h63 hK s e
  have hW : AEMeasurable (fun g => (arr K s e g).width) (JR K s) :=
    (N62_5Fin.place_meas (h := centeredOut (dual K)) hrm (N64_4Fin.slit_ae h63 hK s e)).1
  have hc : AEMeasurable (fun g => (arr K s e g).chosen.sign) (JR K s) :=
    (measurable_from_top (f := fun m : ℤ => (if m ≤ 0 then Side.right else Side.left).sign)).comp_aemeasurable hidx
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hE : NullMeasurableSet {g | realPt ((arr K s e g).chosen.sign * -(arr K s e g).width) ∈ (nrun (arr K s e g) j).trace} (JR K s) :=
    ((hreal.comp_aemeasurable (hc.mul hW.neg)).prodMk (nrun_meas h63 hK s e j)).nullMeasurableSet_preimage N43_4Fin.measurableSet_mem_trace
  have key : ∀ c : Curve, ∀ (t : Side) (y : ℝ), realPt (t.sign * y) ∈ (c.map t.toRight).trace ↔ realPt y ∈ c.trace := fun c t y => by
    constructor
    · rintro ⟨r, hr, e⟩
      rw [N64_4Fin.run_toRight] at e
      refine ⟨r, hr, ?_⟩
      rw [← N1_1.toRight_invol t (c.run r), e, N64_4Fin.toRight_real, N64_4Fin.sign_mul]
    · rintro ⟨r, hr, e⟩
      exact ⟨r, hr, by rw [N64_4Fin.run_toRight, e, N64_4Fin.toRight_real]⟩
  have h1 := N64_4Fin.cond_ae h63 hK s e j hE.compl (C := fun _ => True) (R := fun a c => realPt (-a.width) ∉ c.trace) (fun _ _ _ _ => trivial)
    (fun a a' c h hh => by show realPt (-a.width) ∉ _; rw [SameRecord.width_eq h]; exact hh)
    (ae_of_all _ fun g _ _ hR => fun h => hR ((key _ _ _).1 h)) fun g => by
      intro a S _ _ hleg
      exact N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ hleg (neg_ne_zero.2 (N62_7Fin.width_pos S).ne')
  filter_upwards [h1] with g hg hj h
  exact hg hj trivial ((key _ _ _).2 h)

end IGBlueprint.Lib.N65_3Fin
