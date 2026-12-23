import IGBlueprint.Lib.N72_4FinTrn
import IGBlueprint.Lib.N72_7FinFmk
import IGBlueprint.Lib.N36_2FinRadRd

/-!
# Node 72.8, `LandStage`: from the law `one p 0` to the pair after the collision

The conclusion of `Merge` holds for almost every sample of each law `one p w`; null sets for each `w` give no null set for the random driver. But the law `one p w` is
the law `one p 0` turned by `w` (`one_turn`), and the turn `nrm` back to the driver `0` is measurable. `cur_of_inv`: a property which does not see a turn and holds almost
surely for `one p 0` holds almost surely for the pair after the collision.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T used72 markedLaw markedWord)
open IGBlueprint.Lib.N35_2Fin (Cls)
open IGBlueprint.Lib.N72_4Fin (one fut rcd Sees)
open IGBlueprint.Lib.N36_2Fin.Rad (rot bij_turn kernel_image)
open IGBlueprint.Lib.N40_2Rep (tw turnA)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The constant of the field for one unit of the turn. -/
def cst (p : ConeProfile) : ℝ := (1 + p.c / 2) / Real.sqrt p.K

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Two turns. -/
theorem rot_comp (a b c d : ℝ) (h : DiskField) : rot a c (rot b d h) = rot (a + b) (c + d) h := by
  unfold rot
  have b1 : ∀ θ : ℝ, DifferentiableOn ℂ (fun z : ℂ => cis θ * z) (points dWin) := fun θ => by fun_prop
  rw [N4_6FieldCompose.pullAdd_comp (b1 b) (bij_turn b).2.injOn (bij_turn b).2.mapsTo continuousOn_const (b1 a) (bij_turn a).2.injOn (bij_turn a).2.mapsTo continuousOn_const]
  refine N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => add_comm _ _) _
  show cis b * (cis a * z) = _
  rw [cis_add]; ring

theorem rot_zero (h : DiskField) : rot 0 0 h = h := by
  have := N36_2Fin.Rad.rot_rot 0 0 h
  rw [neg_zero, rot_comp] at this
  simpa using this

/-- **The law with the driver `w` is a turn of the law with the driver `0`.** -/
theorem one_turn {p : ConeProfile} (hp : Fit p) (w : ℝ) : one p w = (one p 0).map fun x => (turnA 1 w x.1, rot (-w) (-(cst p * w)) x.2) := by
  have hK := hK0 hp
  have hc := N72_3Fin.low hp
  have ha := N72_4Fin.one_legal' hc 0
  have hb := N72_4Fin.one_legal' hc w
  have ht := N61_3Fin.turns_turnA (β := -p.b) hK ha.1 w
  have e : tw w (CircleWord.one 0 0 p.c) = CircleWord.one w w p.c := by
    show (⟨0 + w, [(0 + w, p.c, 0)]⟩ : CircleWord) = ⟨w, [(w, p.c, 0)]⟩
    rw [zero_add]
  rw [e] at ht
  refine kernel_image hK ha.1 (N24_2Fin.not_killed_of_legal ha) hb.1 (N24_2Fin.not_killed_of_legal hb) ht fun z _ => ?_
  have h1 : ∀ w' z, (CircleWord.one w' w' p.c).harmonic p.K p.C z =
      p.C - (w' + p.c * w' / 2) / Real.sqrt p.K - 2 / Real.sqrt p.K * (1 - z * cis (-w')).arg - p.c / Real.sqrt p.K * (1 - z * cis (-w')).arg := fun w' z =>
    N34_5FinDsk.harm_rec p.K p.C w' w' p.c z
  have e3 : cis (-w) * z * cis (-0) = z * cis (-w) := by rw [neg_zero, show cis 0 = 1 by simp [cis], mul_one, mul_comm]
  rw [h1, h1, e3]; unfold cst; ring

/-- The pair turned to the driver `0`. -/
def nrm (p : ConeProfile) (u : DiskPair) : DiskPair := (turnA 1 (-u.1.W 0) u.1, rot (u.1.W 0) (cst p * u.1.W 0) u.2)

theorem meas_W : Measurable fun r : Radial => r.W := measurable_fst.comp (comap_measurable _)

theorem meas_turn : Measurable fun r : Radial => turnA 1 (-r.W 0) r := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun r : Radial => ((turnA 1 (-r.W 0) r).W, (turnA 1 (-r.W 0) r).V, (turnA 1 (-r.W 0) r).life,
      decide (Continuous (turnA 1 (-r.W 0) r).W ∧ ∀ i, Continuous ((turnA 1 (-r.W 0) r).V i))) := by
    have e : (fun r : Radial => ((turnA 1 (-r.W 0) r).W, (turnA 1 (-r.W 0) r).V, (turnA 1 (-r.W 0) r).life,
        decide (Continuous (turnA 1 (-r.W 0) r).W ∧ ∀ i, Continuous ((turnA 1 (-r.W 0) r).V i)))) =
        (fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((fun s => z.1 s + -z.1 0, fun i s => if i < 1 then z.2.1 i s + -z.1 0 else z.2.1 i s, z.2.2.1, z.2.2.2) :
            (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_decide.2 N40_2Rep.continuous_turnA_iff⟩
    rw [e]
    refine Measurable.comp ?_ hobs
    refine (Measurable.of_eval fun s => by fun_prop).prodMk (Measurable.prodMk ?_ measurable_snd.snd)
    refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    have h1 : Measurable fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool => z.2.1 i s := (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd.fst)
    by_cases hi : i < 1
    · simp only [hi, ite_true]; exact h1.add (by fun_prop)
    · simp only [hi, ite_false]; exact h1
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

/-- The turn of the field, in the field and the angle. -/
def rrp (p : ConeProfile) (q : DiskField × ℝ) : DiskField := rot q.2 (cst p * q.2) q.1

theorem meas_rr (p : ConeProfile) : Measurable (rrp p) := by
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := dWin) (fun c w => cis c * w) (fun c _ => cst p * c)
    (fun c => (bij_turn c).1) (fun c => (bij_turn c).2.injOn) (fun c => (bij_turn c).2.mapsTo)
    (fun w _ => by unfold cis; fun_prop) (fun c => continuousOn_const) (fun w _ => by fun_prop)

theorem meas_nrm₁ : Measurable fun u : DiskPair => turnA 1 (-u.1.W 0) u.1 := meas_turn.comp measurable_fst

theorem meas_W0 : Measurable fun u : DiskPair => u.1.W 0 := (measurable_pi_apply 0).comp (meas_W.comp measurable_fst)

theorem meas_nrm₂ (p : ConeProfile) : Measurable fun u : DiskPair => rrp p (u.2, u.1.W 0) := by
  have h5 : Measurable fun u : DiskPair => ((u.2, u.1.W 0) : DiskField × ℝ) := Measurable.prodMk measurable_snd meas_W0
  exact Measurable.comp (g := rrp p) (f := fun u : DiskPair => ((u.2, u.1.W 0) : DiskField × ℝ)) (meas_rr p) h5

theorem meas_nrm (p : ConeProfile) : Measurable (nrm p) := Measurable.prodMk meas_nrm₁ (meas_nrm₂ p)

theorem nrm_turn (p : ConeProfile) (w : ℝ) (u : DiskPair) : nrm p (turnA 1 w u.1, rot (-w) (-(cst p * w)) u.2) = nrm p u := by
  refine Prod.ext ?_ ?_
  · show turnA 1 (-(u.1.W 0 + w)) (turnA 1 w u.1) = turnA 1 (-u.1.W 0) u.1
    rw [N40_2Rep.turnA_turnA]; congr 1; ring
  · show rot (u.1.W 0 + w) (cst p * (u.1.W 0 + w)) (rot (-w) (-(cst p * w)) u.2) = rot (u.1.W 0) (cst p * u.1.W 0) u.2
    rw [rot_comp, show u.1.W 0 + w + -w = u.1.W 0 by ring, show cst p * (u.1.W 0 + w) + -(cst p * w) = cst p * u.1.W 0 by ring]

/-- **A property which does not see a turn goes over to the pair after the collision.** -/
theorem cur_of_inv {p : ConeProfile} (hp : Fit p) {Q : (ℝ≥0 → ℝ) → DiskField → Prop} (hQ : ∀ (θ : ℝ) W g, Q W g → Q (fun t => W t + θ) (rot (-θ) (-(cst p * θ)) g))
    (h : ∀ᵐ u ∂one p 0, Q u.1.W u.2) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Q (fut p x).1.W (fut p x).2 := by
  have := N72_4Fin.prob_marked hp
  have : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨ε, hε, -, hgood⟩ := N72_4Fin.ae_goodW hp
  have h1 := N72_3Fin.pairStep p hp _ hgood
  have hl : -2 < (markedWord p).total := by rw [N72_3Fin.total_marked]; exact N72_3Fin.low hp
  obtain ⟨F, hF, hFf, hFr⟩ := N35_2Fin.exists_retr (a := markedWord p) (hK0 hp) (-p.b / Real.sqrt p.K) hl
  obtain ⟨B, hBQ, mB, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mn := meas_nrm p
  -- the bad set is a null set for all drivers
  have h2 : ∀ᵐ u ∂one p 0, nrm p u ∉ B := by
    have h3 : ∀ᵐ u ∂one p 0, u.1.W 0 = 0 := N72_4Fin.one_ae_path hp (A := fun r => r.W 0 = 0) (by
      have h4 := N56_1Fin.ae_W_zero (q := p.K) (ρ := p.c) (μ := -p.b / Real.sqrt p.K) (w := 0) (x := 0) (hK0 hp) (N72_3Fin.low hp) ⟨le_rfl, by positivity⟩
      exact h4)
    filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 hB0] with u a b
    have : nrm p u = u := by
      unfold nrm; rw [a, neg_zero, N40_2Rep.turnA_zero, mul_zero, rot_zero]
    rwa [this]
  have h3 : ∀ w, ∀ᵐ u ∂one p w, nrm p u ∉ B := fun w => by
    have m1 : Measurable fun x : DiskPair => (turnA 1 w x.1, rot (-w) (-(cst p * w)) x.2) :=
      ((N40_2Rep.measurable_turnA 1 w).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    rw [one_turn hp w]
    refine (ae_map_iff m1.aemeasurable (mn mB).compl).2 (h2.mono fun u hu => ?_)
    show nrm p _ ∉ B
    rwa [nrm_turn]
  have mf : Measurable fun u : DiskPair => (F u.1, u.2) := (hF.comp measurable_fst).prodMk measurable_snd
  have key := N72_3Fin.giv_out (N72_4Fin.given_fut used72 hp) (N := {z | nrm p (F z.2.1, z.2.2) ∈ B}) (measurable_snd (mf (mn mB)))
    (R := {z : N72_3Fin.Rec | N72_7Fin.Fmk.At z.2.2 ε 0 ∧ Cls (markedWord p) ε z.2.2}) fun z hz => by
      have h4 := N35_2Fin.kernel_retr (C := p.C) (b := -p.b) (hK0 hp) hl hz.2 hz.1.gap hF hFf
      rw [N72_4Fin.const_eq, N72_3Fin.total_marked] at h4
      have h5 := h3 z.2.2.w
      unfold one at h5
      rw [h4] at h5
      exact ae_of_ae_map mf.aemeasurable h5
  filter_upwards [h1, key] with x hg hk hf
  have h4 := hk ⟨(N72_7Fin.Fmk.at_fut hε hg hf).1, hg.cut _⟩
  obtain ⟨a1, -, -⟩ := hFr _ (N72_4Fin.good_cset hg (T p x.1))
  have h5 : Q (nrm p (F (fut p x).1, (fut p x).2)).1.W (nrm p (F (fut p x).1, (fut p x).2)).2 := by
    by_contra h6; exact h4 (hBQ h6)
  have h7 := hQ ((F (fut p x).1).W 0) _ _ h5
  have a2 : (F (fut p x).1).W = (fut p x).1.W := a1
  have e1 : (fun t => (nrm p (F (fut p x).1, (fut p x).2)).1.W t + (F (fut p x).1).W 0) = (fut p x).1.W := funext fun t => by
    show (F (fut p x).1).W t + -(F (fut p x).1).W 0 + _ = _; rw [a2]; ring
  have e2 : rot (-(F (fut p x).1).W 0) (-(cst p * (F (fut p x).1).W 0)) (nrm p (F (fut p x).1, (fut p x).2)).2 = (fut p x).2 := by
    show rot _ _ (rot ((F (fut p x).1).W 0) (cst p * (F (fut p x).1).W 0) (fut p x).2) = _
    rw [rot_comp, neg_add_cancel, neg_add_cancel, rot_zero]
  rwa [e1, e2] at h7

end IGBlueprint.Lib.N72_8Fin.Lst
