import IGBlueprint.Lib.N27_6FinMea
import IGBlueprint.Lib.N27_5FinHRJoint

/-!
# Node 27.6: the bounds of the gaps

`ae_no_ix`: almost surely no cut has indices whose gap is outside the range. `overshoot_of`: hence the bounds of the gaps
hold at each landing at a finite point; `NoPole` is the statement that the others do not occur.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N25_6Land (recM)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {p : Seed} {m : ℂ → ℝ}

theorem max_std (hp : p.good) (hq : p.q < 4) (hU : properData U m) : StdAe (maximal p U m) ∧
    StdAe ((maximal p U m).map Prod.fst) ∧ ∀ᵐ γ ∂(maximal p U m).map Prod.fst, Nice U γ := by
  obtain ⟨hprob, hfine, -⟩ := rec_lawG hp hq hU 0 0
  have hstd : StdAe (maximal p U m) := N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)
  have hms : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
    rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by ext; simp]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) N22_1Fin.measurableSet_good
  have hstdQ : StdAe ((maximal p U m).map Prod.fst) := stdAe_nice ((ae_map_iff measurable_fst.aemeasurable hms).2
    (hfine.mono fun x hx => hx.2))
  exact ⟨hstd, hstdQ, N22_1Fin.ae_map_of_ae' measurable_fst hstd hstdQ (hfine.mono fun x hx => ⟨hx.1, hx.2⟩)⟩

/-- An event of the ray which has probability zero given the past before the end of the level `n₀`. -/
theorem ae_of_past (hp : p.good) (hq : p.q < 4) (hU : properData U m) (n₀ : ℕ) (s : ℝ) {B : Ray → Prop}
    (hB : ∀ Q : Measure Ray, IsFiniteMeasure Q → StdAe Q → (∀ᵐ γ ∂Q, Nice U γ) → NullMeasurableSet {γ | B γ} Q)
    (h : ∀ (κ : Measure (MaxPair U)) (e : PlaneRay), RLawG p U m κ n₀ s e → ∀ᵐ y ∂κ, ¬ B y.1) :
    ∀ᵐ x ∂maximal p U m, s < Ray.endTime U x.1 n₀ → ¬ B x.1 := by
  classical
  obtain ⟨hprob, hfine, hF, κ, hκ, hg, hR⟩ := rec_lawG hp hq hU n₀ s
  set P := maximal p U m with hP
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  have hrec : ∀ᵐ x ∂P, ∀ᵐ x' ∂κ (recM n₀ s x), recM n₀ s x' = recM n₀ s x := fibre_record hF hg (stdAe_rec (by
    refine (ae_map_iff hF (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hfine] with x hx
    exact N22_1Fin.good_absolute (hx.2 n₀) _))
  have hfm : IsFiniteMeasure (P.map Prod.fst) := inferInstance
  -- null-measurability on the pairs
  have hnm : NullMeasurableSet {x : MaxPair U | B x.1} P := by
    have h1 := hB _ hfm hstdQ hnice
    exact h1.preimage ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩
  have hE : AEMeasurable (fun x : MaxPair U => ({x : MaxPair U | B x.1}).indicator (fun _ => (1 : ℝ)) x) P :=
    aemeasurable_const.indicator₀ hnm
  have hjoint := N27_5FinHR.joint_ae hstd hF (measurableSet_singleton (0 : ℝ)) hE hg.given
    (.of_forall fun x => inferInstance) hrec
  filter_upwards [hjoint, hR] with x h1 h2 h3 h4
  have h5 := h1 (by
    filter_upwards [h _ _ (h2 h3)] with y hy
    exact indicator_of_notMem (s := {x : MaxPair U | B x.1}) hy _)
  have h6 : ({x : MaxPair U | B x.1}).indicator (fun _ => (1 : ℝ)) x = 1 := indicator_of_mem (by exact h4) _
  rw [h6] at h5
  exact one_ne_zero (mem_singleton_iff.1 h5)

/-- **Almost surely no cut has a gap outside the range.** -/
theorem ae_no_ix (hp : p.good) (hq : p.q < 4) (hU : properData U m) (hW : W.good p U m) :
    ∀ᵐ x ∂maximal p U m, ∀ (s : ℚ) (j j' : ℤ) (ε : Side),
      ε.sign * gapOf p W.value j j' ε ∉ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ) →
        (s : ℝ) ∈ Alive U x.1 → ∀ y, ¬ IxCut W U p x.1 s j j' y := by
  have h1 : ∀ᵐ x ∂maximal p U m, ∀ (n₀ : ℕ) (s : ℚ) (j j' : ℤ) (ε : Side),
      ε.sign * gapOf p W.value j j' ε ∉ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ) →
        (s : ℝ) < Ray.endTime U x.1 n₀ → ¬ ∃ y, IxCut W U p x.1 s j j' y := by
    refine ae_all_iff.2 fun n₀ => ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun j' => ?_
    have h2 : ∀ ε : Side, ∀ᵐ x ∂maximal p U m, ε.sign * gapOf p W.value j j' ε ∉ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ) →
        (s : ℝ) < Ray.endTime U x.1 n₀ → ¬ ∃ y, IxCut W U p x.1 s j j' y := fun ε => by
      by_cases hb : ε.sign * gapOf p W.value j j' ε ∈ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ)
      · exact .of_forall fun x h => absurd hb h
      · refine (ae_of_past hp hq hU n₀ s (B := fun γ => ∃ y, IxCut W U p γ s j j' y)
          (fun Q _ hQ hn => ixCut_null hW hQ hn s j j') fun κ e R => ?_).mono fun x hx _ => hx
        exact (fibre_index hp hq hU hW R hb).mono fun y hy ⟨x, hx⟩ => hy x hx
    filter_upwards [h2 .left, h2 .right] with x a1 a2 ε
    cases ε
    · exact a1
    · exact a2
  filter_upwards [h1, (rec_lawG hp hq hU 0 0).2.1] with x hx hF s j j' ε hb hs y hC
  obtain ⟨n₀, hn⟩ := hF.1.walks.level hs
  exact hx n₀ s j j' ε hb hn ⟨y, hC⟩

/-- Step 0. The ray does not land at infinity in the collar. -/
def NoPole : Prop := ForRays fun p U _ W γ => ∀ j x, W.lands U p γ j x → ¬ Ray.lands U 0 γ pole

/-- A landing at a finite point has a rational cut. -/
theorem lands_cut {γ : Ray} (h : Nice U γ) (hU : properData U m) (hW : W.good p U m) {j : ℤ} {x : ℝ}
    (hl : W.lands U p γ j x) (hnp : ¬ Ray.lands U 0 γ pole) : ∃ s : ℚ, Cut W U γ s x ∧
      (∀ t ∈ Alive U γ, (s : ℝ) ≤ t → (deck j (Ray.logPath U γ t)).im = W.branch (W.inv (posAt U γ t))) ∧
      ∀ t ∈ Alive U γ, ∀ u ∈ Alive U γ, (s : ℝ) ≤ t → (s : ℝ) ≤ u →
        |(Ray.logPath U γ u - Ray.logPath U γ t).im| < π := by
  obtain ⟨hWb, -, -, -, hbc, hba, -⟩ := hW
  obtain ⟨hx, ⟨w, hw, hwl⟩, h1, h2⟩ := hl
  have hF := h.fine
  have hne : (Alive U γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  rw [arm_I] at h1 h2
  -- the end is a point of the plane
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℂ, a ≠ 0 ∧ Tendsto (posAt U γ) (late (Alive U γ)) (𝓝 a) := by
    have h3 := N25_6Fin.tendsto_of_lands hwl
    rw [N25_6Fin.around_zero] at h3
    induction w using OnePoint.rec with
    | infty => exact absurd hwl hnp
    | coe a =>
      refine ⟨a, fun h0 => ?_, ?_⟩
      · have h4 := (N4_1.isOpen_onSphere U).frontier_eq ▸ hw
        exact h4.2 ⟨0, hU.2.2.1, by rw [h0]; rfl⟩
      · have h4 := (N29_1.tendsto_value_pt a).comp h3
        refine h4.congr fun t => ?_
        show value (pt (posAt U γ t + 0)) = _
        rw [add_zero]; rfl
  obtain ⟨c, hc, h5⟩ := log_cauchy h ha0 ha Real.pi_pos
  have h6 : ∀ᶠ t in late (Alive U γ), t ∈ Alive U γ ∧ c < t := N25_6Fin.late_mem hc
  have h7 : ∀ᶠ t in late (Alive U γ), posAt U γ t ∈ W.f '' halfDisk W.r ∧
      (deck j (Ray.logPath U γ t)).im = W.branch (W.inv (posAt U γ t)) := by
    filter_upwards [h2, h6] with t ⟨b1, b2⟩ b3
    rw [N25_6Fin.around_zero, arm_pos hF b3.1] at b2
    refine ⟨?_, b2⟩
    have b1 : (Ray.atClock (around U 0) γ t).η t + 0 ∈ _ := b1
    rw [N25_6Fin.around_zero, add_zero] at b1
    exact b1
  obtain ⟨s, C, hs⟩ := exists_cut hF hWb hbc hba hU.2.2.1 hx (h7.mono fun t ht => ht.1) (by
    refine h1.congr' ?_
    filter_upwards [h6] with t ht using arm_pos hF ht.1) (h7.and h6)
  refine ⟨s, C, fun t ht hst => (hs t ht hst).1.2, fun t ht u hu hst hsu => ?_⟩
  have h8 := h5 u hu t ht (hs u hu hsu).2.2 (hs t ht hst).2.2
  refine (Complex.abs_im_le_norm _).trans_lt ?_
  simpa [deck] using h8

theorem lands_ix {γ : Ray} (h : Nice U γ) (hU : properData U m) (hW : W.good p U m) {j j' : ℤ} {x : ℝ}
    (hl : W.lands U p γ j x) (hnp : ¬ Ray.lands U 0 γ pole) (hj : (W.arm U p γ j).terminalIndex x j') :
    ∃ s : ℚ, IxCut W U p γ s j j' x := by
  obtain ⟨s, C, h1, h2⟩ := lands_cut h hU hW hl hnp
  have ho := isOpen_alive h.fine.walks
  have h3 := hj.2
  rw [arm_I] at h3
  refine ⟨s, C, h1, h2, fun c hc => ?_⟩
  obtain ⟨c', hc', h4⟩ := (late_iff ho (fun t ht => low_alive ht) ⟨s, C.mem⟩).1
    (Filter.inter_mem (N25_6Fin.late_mem hc) h3)
  obtain ⟨e, he, h5⟩ := Metric.isOpen_iff.1 ho c' hc'
  obtain ⟨r, h6, h7⟩ := exists_rat_btwn (show (c' : ℝ) < c' + e by linarith)
  have hr : (r : ℝ) ∈ Alive U γ := h5 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have h8 := h4 r hr h6
  refine ⟨r, hr, h8.1.2, ?_⟩
  have h9 := h8.2.2
  rwa [arm_pos h.fine hr] at h9

/-- **Step 2 from step 0.** -/
theorem overshoot_of (h0 : NoPole) : Overshoot := by
  intro p U m W hp hq hU hW
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  have hprob := (rec_lawG hp hq hU 0 0).1
  have h2 : ∀ᵐ γ ∂(maximal p U m).map Prod.fst, Nice U γ ∧ ∀ (s : ℚ) (j j' : ℤ) (ε : Side),
      ε.sign * gapOf p W.value j j' ε ∉ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ) →
        (s : ℝ) ∈ Alive U γ → ∀ y, ¬ IxCut W U p γ s j j' y :=
    hnice.and (N22_1Fin.ae_map_of_ae' measurable_fst hstd hstdQ (ae_no_ix hp hq hU hW))
  filter_upwards [h2, h0 p U m W hp hq hU hW] with γ ⟨hn, h3⟩ h4 j x hl e d hd
  obtain ⟨j', hj, rfl⟩ := hd
  obtain ⟨s, C⟩ := lands_ix hn hU hW hl (h4 j x hl) hj
  rw [arm_offset]
  by_contra hb
  exact h3 s j j' e hb C.cut.mem x C

end IGBlueprint.Lib.N27_6Fin
