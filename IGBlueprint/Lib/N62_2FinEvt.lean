import IGBlueprint.Lib.N62_2FinWin
import IGBlueprint.Lib.N43_6FinTrial

/-!
# Node 62.2: the event of the model trial

`stays`: a landing ray stays in one of the windows `trialS ε (ε / (N + 2))`. `trial_event`: for some window the rays which land in
`(-ε, ε)` with terminal index zero and stay in the window contain a set with a Borel set of codes and positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Lands lands_null lands_iff rec_law exists_level₀ stdAe_nice exists_fam NM LogArc)
open IGBlueprint.Lib.N28_2Fin (Fine encR low_alive)
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N25_6Fin (Alive endTime_alive)

local notation "V₀" => around hWin Complex.I

def dl (ε : ℝ) (N : ℕ) : ℝ := ε / ((N : ℝ) + 2)

theorem dl_pos {ε : ℝ} (hε : 0 < ε) (N : ℕ) : 0 < dl ε N := by unfold dl; positivity
theorem dl_lt {ε : ℝ} (hε : 0 < ε) (N : ℕ) : dl ε N < ε := by
  unfold dl
  rw [div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- **A landing ray stays in one of the windows.** -/
theorem stays {k ε x : ℝ} (hε : 0 < ε) (hx : |x| < ε) {g : Ray} (hg : Fine V₀ g)
    (hlim : Tendsto (Passage.ray hWin Complex.I g k 0).pos (late (Alive V₀ g)) (𝓝 (x : ℂ))) :
    ∃ N : ℕ, ∀ s ∈ Alive V₀ g, dl ε N < ((Passage.ray hWin Complex.I g k 0).pos s).im ∨
      ‖(Passage.ray hWin Complex.I g k 0).pos s‖ < ε := by
  set m := Passage.ray hWin Complex.I g k 0 with hm
  set v := deck 0 ∘ Ray.logPath V₀ g with hv
  have hvA : LogArc (Alive V₀ g) v := hg.logArc 0
  have hme : ∀ s, m.pos s = Complex.exp (v s) + Complex.I := fun s => rfl
  have hmH : ∀ s ∈ Alive V₀ g, 0 < (m.pos s).im := fun s hs => by
    rw [show m.pos s = _ from hg.pos_eq hs]
    exact N25_6Fin.mem_around_hWin.1 (hg.walks.pos_mem hs)
  have hn : (Alive V₀ g).Nonempty := ⟨_, endTime_alive 0⟩
  obtain ⟨a, ha, h1⟩ := (N43_2Fin.mem_late hn).1 (hlim.norm.eventually_lt_const
    (show ‖(x : ℂ)‖ < ε by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have h2 : Tendsto (fun s => (m.pos s).im) atBot (𝓝 1) := by
    have h3 : Tendsto (fun s => Complex.exp (v s)) atBot (𝓝 0) := by
      rw [Complex.tendsto_exp_nhds_zero_iff]; exact hvA.far
    have h4 := (Complex.continuous_im.tendsto _).comp (h3.add_const Complex.I)
    rw [zero_add, Complex.I_im] at h4
    exact h4
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h2.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num))
  have hcont : ContinuousOn (fun s => (m.pos s).im) (Icc T a) :=
    Complex.continuous_im.comp_continuousOn ((Complex.continuous_exp.comp_continuousOn
      (hvA.cont.mono fun s hs => low_alive ha hs.2)).add continuousOn_const)
  obtain ⟨c, hc, hcT⟩ : ∃ c > 0, ∀ s ∈ Icc T a, c ≤ (m.pos s).im := by
    rcases (Icc T a).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs => by rw [h] at hs; exact hs.elim⟩
    · obtain ⟨s₀, hs₀, h3⟩ := isCompact_Icc.exists_isMinOn h hcont
      exact ⟨_, hmH s₀ (low_alive ha hs₀.2), fun s hs => h3 hs⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (ε / min c (1 / 2))
  have hmin : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  have hN' : dl ε N < min c (1 / 2) := by
    unfold dl
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hmin] at hN
    nlinarith
  refine ⟨N, fun s hs => ?_⟩
  rcases lt_or_ge a s with h3 | h3
  · exact Or.inr (h1 ⟨hs, h3⟩)
  · refine Or.inl (hN'.trans_le ?_)
    rcases le_total s T with h4 | h4
    · exact (min_le_right _ _).trans (hT s h4).le
    · exact (min_le_left _ _).trans (hcT s ⟨h4, h3⟩)

/-- **The event of the model trial.** -/
theorem trial_event {k ρ : ℝ} (hk : flowing k) (hρ : ρ ∈ Ioo (crit k) (avoid k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (S : Set Ray), MeasurableSet (encR '' S) ∧
      (∀ g ∈ S, Fine V₀ g ∧ (∃ x : ℝ, |x| < ε ∧ (Passage.ray hWin Complex.I g k 0).terminalIndex x 0) ∧
        ∀ s ∈ Alive V₀ g, (Passage.ray hWin Complex.I g k 0).pos s ∈ points (trialW ε (dl ε N))) ∧
      0 < maximal (.flow k 0 0) V₀ (fun _ => N43_6Fin.wallH k .left ρ) {x | x.1 ∈ S} := by
  have := N27_1Q12.polish_rayStd
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hprob, -, hfine, -⟩ := rec_law (μ := N43_6Fin.wallH k .left ρ) hk hn₀
  set P := maximal (.flow k 0 0) V₀ (fun _ => N43_6Fin.wallH k .left ρ) with hP
  have hfst : Measurable (Prod.fst : MaxPair V₀ → Ray) := measurable_fst
  have hstd : StdAe (P.map Prod.fst) :=
    stdAe_nice ((ae_map_iff hfst.aemeasurable N27_1Q12.measurableSet_good).2 (hfine.mono fun x hx => hx.2))
  have hn : ∀ᵐ g ∂P.map Prod.fst, Nice V₀ g :=
    N22_1Fin.ae_map_of_ae' hfst (N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)) hstd
      (hfine.mono fun x hx => ⟨hx.1, hx.2⟩)
  set Q := P.map Prod.fst with hQ
  have : IsFiniteMeasure Q := by rw [hQ]; infer_instance
  obtain ⟨L, p, A, hF⟩ := exists_fam hWin Complex.I k 0
  let St : ℕ → Ray → Prop := fun N γ => ∀ s : ℝ, (γ, s) ∈ L → dl ε N < (p (γ, s)).im ∨ ‖p (γ, s)‖ < ε
  have hSt : ∀ N, NM Q (St N) := fun N => by
    refine NM.allB hstd (q := fun γ s => (γ, s) ∈ L → dl ε N < (p (γ, s)).im ∨ ‖p (γ, s)‖ < ε) ?_
    have hp : Measurable fun y : Ray × ℝ => p (y.1, y.2) := hF.mp
    exact (measurableSet_setOfPred.1 (hF.mL : MeasurableSet {y : Ray × ℝ | (y.1, y.2) ∈ L})).imp
      (Measurable.or (N27_1Fin.meas_lt measurable_const (Complex.measurable_im.comp hp)) (N27_1Fin.meas_lt hp.norm measurable_const))
  have hNice : NullMeasurableSet {g | Nice V₀ g} Q :=
    (MeasurableSet.univ.nullMeasurableSet).congr (hn.mono fun g h => propext ⟨fun _ => h, fun _ => trivial⟩)
  have hLd : NullMeasurableSet {g | Lands k .left (Ioo (-ε) ε) g} Q := lands_null hstd hn k .left measurableSet_Ioo
  let E : ℕ → Set Ray := fun N => ({g | Nice V₀ g} ∩ {g | Lands k .left (Ioo (-ε) ε) g}) ∩ {g | St N g}
  have hE : ∀ N, NullMeasurableSet (E N) Q := fun N => (hNice.inter hLd).inter (hSt N)
  obtain ⟨N, hN⟩ : ∃ N, Q (E N) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : Q (⋃ N, E N) = 0 := measure_iUnion_null hcon
    refine N43_6Fin.lands_not_null hk hρ .left isOpen_Ioo (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩) (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hfine, ae_of_ae_map hfst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h1)] with x h2 h3 h4
    refine h3 ?_
    obtain ⟨-, -, u, hu, -, j, ⟨h5, -⟩, -⟩ := (lands_iff h2.1).1 h4
    obtain ⟨N, h6⟩ := stays hε (abs_lt.2 hu) h2.1 h5
    have hx : Nice V₀ x.1 := ⟨h2.1, h2.2⟩
    exact mem_iUnion.2 ⟨N, ⟨hx, h4⟩, fun s hs => by
      have h7 := (hF.eL _ hx s).1 hs
      rw [hF.ep _ hx s h7]; exact h6 s h7⟩
  obtain ⟨S, hS, hSm, hSe⟩ := (hE N).exists_measurable_subset_ae_eq
  refine ⟨N, S, N27_1Q12.measurableSet_codes hSm fun g hg => (hS hg).1.1.good, fun g hg => ?_, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hS hg
    obtain ⟨h4, -, u, hu, -, j, h5, h6⟩ := (lands_iff h1.fine).1 h2
    have hj : j = 0 := by
      have h7 := N27_1Q13.wall_index hk (d := .left) (j := j) (by
        have h8 : (0 : ℝ) = (-0 * _ - ((0 : ℤ) : ℝ) * _) + (j : ℝ) * period k +
          Side.left.select (-lam k) (lam k - period k) - Side.left.sign * lam k := h6
        simpa using h8)
      simpa [Side.select] using h7
    refine ⟨h1.fine, ⟨u, abs_lt.2 hu, hj ▸ h5⟩, fun s hs => ?_⟩
    have h9 := h3 s ((hF.eL _ h1 s).2 hs)
    rw [hF.ep _ h1 s hs] at h9
    refine ⟨?_, h4 s hs, h9⟩
    rw [show (Passage.ray hWin Complex.I g k 0).pos s = _ from h1.fine.pos_eq hs]
    exact N25_6Fin.mem_around_hWin.1 (h1.fine.walks.pos_mem hs)
  · have h1 : Q S ≠ 0 := by rwa [measure_congr hSe]
    rw [hQ, Measure.map_apply hfst hSm] at h1
    exact pos_iff_ne_zero.2 h1

end IGBlueprint.Lib.N62_2Fin
