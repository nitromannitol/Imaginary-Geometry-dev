import IGBlueprint.Lib.N27_6FinOvF
import IGBlueprint.Lib.N27_1FinRdF

/-!
# Node 27.6: the event of a cut with given indices is null-measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

theorem NM.imp {X : Type} [MeasurableSpace X] {Q : Measure X} {q r : X → Prop} (h : NM Q q) (h' : NM Q r) :
    NM Q fun x => q x → r x := by
  have h1 := h.compl.union h'
  unfold NM
  convert h1 using 1
  ext x
  show (q x → r x) ↔ (¬ q x ∨ r x)
  exact imp_iff_not_or

theorem ind_meas {X E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {S : Set X} (hS : MeasurableSet S) {f : X → E} (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : E)) continuousOn_const hS
  convert h using 1
  exact (Set.piecewise_eq_indicator (s := S) (f := f)).symm

/-- Limits at the end, with rational bounds. -/
theorem tendsto_late_iff {I : Set ℝ} (ho : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) (hne : I.Nonempty)
    {E : Type} [PseudoMetricSpace E] {f : ℝ → E} {a : E} : Tendsto f (late I) (𝓝 a) ↔
      ∀ n : ℕ, ∃ c : ℚ, (c : ℝ) ∈ I ∧ ∀ t ∈ I, (c : ℝ) < t → dist (f t) a ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h n
    exact (late_iff ho hl hne).1 (h.eventually (closedBall_mem_nhds a (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ((late_iff ho hl hne).2 (h n)).mono fun t ht => ht.trans_lt hn

/-- The measurable form of the event. -/
def IxB (V : Set ℂ) (r₀ s : ℝ) (j j' : ℤ) (L : Set (Ray × ℝ)) (P : Ray × ℝ → ℂ) (A : Ray × ℝ × ℝ → ℝ)
    (w : ℂ → ℂ) (br : ℂ → ℝ) (tn : ℂ × ℂ → ℝ) (xx : Ray → ℝ) (γ : Ray) : Prop :=
  (γ, s) ∈ L ∧ |xx γ| < r₀ ∧
  (∀ t : ℝ, (γ, t) ∈ L → s ≤ t → Complex.exp (P (γ, t)) ∈ V) ∧
  (∀ y : ℝ × ℝ, (γ, y.1) ∈ L → s < y.1 → y.2 ≤ s → ¬ Complex.exp (P (γ, y.2)) = Complex.exp (P (γ, y.1))) ∧
  (∀ n : ℕ, ∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧
    ∀ t : ℝ, (γ, t) ∈ L → (c : ℝ) < t → ‖w (Complex.exp (P (γ, t))) - xx γ‖ ≤ 1 / ((n : ℝ) + 1)) ∧
  (∀ t : ℝ, (γ, t) ∈ L → s ≤ t → (deck j (P (γ, t))).im = br (Complex.exp (P (γ, t)))) ∧
  (∀ y : ℝ × ℝ, (γ, y.1) ∈ L → (γ, y.2) ∈ L → s ≤ y.1 → s ≤ y.2 → |(P (γ, y.2) - P (γ, y.1)).im| < π) ∧
  ∀ c : ℚ, (γ, (c : ℝ)) ∈ L → ∃ r : ℚ, (γ, (r : ℝ)) ∈ L ∧ (c : ℝ) < r ∧ ∀ n : ℕ, ∃ d : ℚ, (γ, (d : ℝ)) ∈ L ∧
    ∀ t : ℝ, (γ, t) ∈ L → (d : ℝ) < t → (r : ℝ) < t →
      |A (γ, r, t) + expTurn (P (γ, r)) (P (γ, t)) - tn (Complex.exp (P (γ, r)), Complex.exp (P (γ, t))) + j * fullTurn -
        (((xx γ : ℂ) - w (Complex.exp (P (γ, r)))).arg + j' * fullTurn)| ≤ 1 / ((n : ℝ) + 1)

theorem ixB_null {Q : Measure Ray} [IsFiniteMeasure Q] (hQ : StdAe Q) {V : Set ℂ} (hV : MeasurableSet V) (r₀ s : ℝ)
    (j j' : ℤ) {L : Set (Ray × ℝ)} (hL : MeasurableSet L) {P : Ray × ℝ → ℂ} (hP : Measurable P)
    {A : Ray × ℝ × ℝ → ℝ} (hA : Measurable A) {w : ℂ → ℂ} (hw : Measurable w) {br : ℂ → ℝ} (hbr : Measurable br)
    {tn : ℂ × ℂ → ℝ} (htn : Measurable tn) {xx : Ray → ℝ} (hx : Measurable xx) :
    NM Q (IxB V r₀ s j j' L P A w br tn xx) := by
  have hLm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => (y.1, f y) ∈ L := fun hf =>
    measurableSet_setOf.1 ((measurable_fst.prodMk hf) hL)
  have hL0 : ∀ q : ℝ, NM Q fun γ : Ray => (γ, q) ∈ L := fun q =>
    NM.of (measurableSet_setOf.1 ((measurable_id.prodMk measurable_const) hL))
  have hPm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => P (y.1, f y) := fun hf => hP.comp (measurable_fst.prodMk hf)
  have hpm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => Complex.exp (P (y.1, f y)) := fun hf => Complex.measurable_exp.comp (hPm hf)
  have hx' : ∀ {Y : Type} [MeasurableSpace Y], Measurable fun y : Ray × Y => ((xx y.1 : ℝ) : ℂ) := fun {_} _ =>
    Complex.measurable_ofReal.comp (hx.comp measurable_fst)
  refine NM.and (hL0 s) (NM.and (NM.of (meas_lt hx.norm measurable_const)) (NM.and ?_ (NM.and ?_ (NM.and ?_ (NM.and ?_
    (NM.and ?_ ?_))))))
  · exact NM.allB hQ ((hLm measurable_snd).imp (Measurable.imp (meas_le measurable_const measurable_snd)
      (measurableSet_setOf.1 ((hpm measurable_snd) hV))))
  · exact NM.allB hQ ((hLm measurable_snd.fst).imp (Measurable.imp (meas_lt measurable_const measurable_snd.fst)
      (Measurable.imp (meas_le measurable_snd.snd measurable_const)
        (Measurable.not (meas_eqC (hpm measurable_snd.snd) (hpm measurable_snd.fst))))))
  · refine NM.all fun n => NM.ex fun c => (hL0 c).and (NM.allB hQ ?_)
    exact (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (meas_le ((hw.comp (hpm measurable_snd)).sub hx').norm measurable_const))
  · refine NM.allB hQ ((hLm measurable_snd).imp (Measurable.imp (meas_le measurable_const measurable_snd) ?_))
    refine measurableSet_setOf.1 (measurableSet_eq_fun (Complex.measurable_im.comp ?_) (hbr.comp (hpm measurable_snd)))
    have : Measurable (deck j) := by unfold deck; fun_prop
    exact this.comp (hPm measurable_snd)
  · refine NM.allB hQ ((hLm measurable_snd.fst).imp ((hLm measurable_snd.snd).imp (Measurable.imp
      (meas_le measurable_const measurable_snd.fst) (Measurable.imp (meas_le measurable_const measurable_snd.snd)
        (meas_lt (Complex.measurable_im.comp ((hPm measurable_snd.snd).sub (hPm measurable_snd.fst))).norm
          measurable_const)))))
  · refine NM.all fun c => NM.imp (hL0 c) (NM.ex fun r => (hL0 r).and (NM.and (NM.of measurable_const)
      (NM.all fun n => NM.ex fun d => (hL0 d).and (NM.allB hQ ?_))))
    refine (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (Measurable.imp (meas_lt measurable_const measurable_snd) (meas_le (meas_abs ?_ ?_) measurable_const)))
    · refine (((hA.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).add
        (measurable_expTurn.comp ((hPm measurable_const).prodMk (hPm measurable_snd)))).sub
          (htn.comp ((hpm measurable_const).prodMk (hpm measurable_snd)))).add_const _
    · exact (Complex.measurable_arg.comp (hx'.sub (hw.comp (hpm measurable_const)))).add_const _

/-- **The event is null-measurable.** -/
theorem ixCut_null {W : WallCollar} {U : Window} {p : Seed} {m : ℂ → ℝ} (hW : W.good p U m) {Q : Measure Ray}
    [IsFiniteMeasure Q] (hQ : StdAe Q) (hn : ∀ᵐ γ ∂Q, Nice U γ) (s : ℝ) (j j' : ℤ) :
    NullMeasurableSet {γ | ∃ x, IxCut W U p γ s j j' x} Q := by
  classical
  obtain ⟨hWb, -, htn, -, hbc, hba, -⟩ := hW
  obtain ⟨L, P, A, hR⟩ := exists_read U
  set D := halfDisk W.r with hD
  set V := W.f '' D with hV
  have hVo : IsOpen V := isOpen_coll hWb
  let w : ℂ → ℂ := V.indicator W.inv
  have hw : Measurable w := ind_meas hVo.measurableSet (continuousOn_winv hWb)
  let br : ℂ → ℝ := V.indicator (W.branch ∘ W.inv)
  have hbrc : ContinuousOn (W.branch ∘ W.inv) V := hbc.comp (continuousOn_winv hWb) fun z hz => (winv_mem hz).1
  have hbr : Measurable br := ind_meas hVo.measurableSet hbrc
  let S : Set (ℂ × ℂ) := {z | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2}
  have hS : MeasurableSet S := (measurable_fst hVo.measurableSet).inter ((measurable_snd hVo.measurableSet).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  have htc : ContinuousOn (fun z : ℂ × ℂ => W.turn (W.inv z.1) (W.inv z.2)) S := by
    refine htn.1.comp (((continuousOn_winv hWb).comp continuousOn_fst fun z hz => hz.1).prodMk
      ((continuousOn_winv hWb).comp continuousOn_snd fun z hz => hz.2.1)) fun z hz => ?_
    refine ⟨(winv_mem hz.1).1, (winv_mem hz.2.1).1, fun h => hz.2.2 ?_⟩
    have h : W.inv z.1 = W.inv z.2 := h
    rw [← (winv_mem hz.1).2, h, (winv_mem hz.2.1).2]
  let tn : ℂ × ℂ → ℝ := S.indicator fun z => W.turn (W.inv z.1) (W.inv z.2)
  have htm : Measurable tn := ind_meas hS htc
  let xx : Ray → ℝ := fun γ => (limUnder atTop fun n => w (Complex.exp (P (γ, tm U n γ)))).re
  have hxm : Measurable xx := Complex.measurable_re.comp (lim_meas fun n =>
    hw.comp (Complex.measurable_exp.comp (hR.mP.comp (measurable_id.prodMk (measurable_tm U n)))))
  refine (ixB_null hQ hVo.measurableSet W.r s j j' hR.mL hR.mP hR.mA hw hbr htm hxm).congr ?_
  filter_upwards [hn] with γ h
  have hF := h.fine
  have hI := hR.eL γ h
  have hP := hR.eP γ h
  have hA := hR.eA γ h
  have hE : ∀ t ∈ Alive U γ, Complex.exp (P (γ, t)) = posAt U γ t := fun t ht => by
    rw [hP t ht]; exact hF.walks.exp_logPath ht (hF.ne_zero ht)
  have ho := isOpen_alive hF.walks
  have hl : ∀ t ∈ Alive U γ, Iic t ⊆ Alive U γ := fun t ht => low_alive ht
  have hne : (Alive U γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hNB : (late (Alive U γ)).NeBot := N43_2Fin.neBot_late hne ho
  have hw' : ∀ {z}, z ∈ V → w z = W.inv z := fun hz => indicator_of_mem hz _
  have hlg : lg U γ = Ray.logPath U γ := by funext t; simp [lg, deck]
  -- the arguments
  have harg : (∀ t ∈ Alive U γ, s ≤ t → posAt U γ t ∈ V) → ∀ r ∈ Alive U γ, s ≤ r → ∀ t ∈ Alive U γ, r < t →
      A (γ, r, t) + expTurn (P (γ, r)) (P (γ, t)) - tn (Complex.exp (P (γ, r)), Complex.exp (P (γ, t))) + j * fullTurn =
        (W.arm U p γ j).arg r t := fun hin r hr hsr t ht hrt => by
    have h1 : (posAt U γ r, posAt U γ t) ∈ S := ⟨hin r hr hsr, hin t ht (hsr.trans hrt.le), fun h2 =>
      hrt.ne (simple_coll hF hWb hbc hba ht (fun y hy => hin y (low_alive ht hy.2) (hsr.trans hy.1)) hrt.le h2)⟩
    rw [hE r hr, hE t ht, arm_arg hF hr ht, hlg, hA t ht r hrt, hP r hr, hP t ht,
      show tn (posAt U γ r, posAt U γ t) = _ from indicator_of_mem h1 _]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hin : ∀ t ∈ Alive U γ, s ≤ t → posAt U γ t ∈ V := fun t ht hst => by
      rw [← hE t ht]; exact h3 t ((hI t).2 ht) hst
    have hs := (hI s).1 h1
    refine ⟨xx γ, ⟨hs, abs_lt.1 h2, hin, fun t ht hst u hu => ?_, ?_⟩, fun t ht hst => ?_, fun t ht u hu hst hsu => ?_,
      fun c hc => ?_⟩
    · have := h4 (t, u) ((hI t).2 ht) hst hu
      rwa [hE t ht, hE u (low_alive ht (hu.trans hst.le))] at this
    · have h9 : Tendsto (fun t => w (Complex.exp (P (γ, t)))) (late (Alive U γ)) (𝓝 (xx γ : ℂ)) := by
        refine (tendsto_late_iff ho hl hne).2 fun n => ?_
        obtain ⟨c, hc, h10⟩ := h5 n
        exact ⟨c, (hI _).1 hc, fun t ht hct => by rw [dist_eq_norm]; exact h10 t ((hI t).2 ht) hct⟩
      refine h9.congr' ?_
      filter_upwards [N25_6Fin.late_mem hs] with t ht
      rw [hE t ht.1, hw' (hin t ht.1 (le_of_lt ht.2))]
    · have := h6 t ((hI t).2 ht) hst
      rw [hP t ht, ← hP t ht, hE t ht] at this
      rw [← hP t ht, this]; exact indicator_of_mem (hin t ht hst) _
    · have := h7 (t, u) ((hI t).2 ht) ((hI u).2 hu) hst hsu
      rwa [hP t ht, hP u hu] at this
    · obtain ⟨c', hc', h9⟩ := (late_iff ho hl hne).1 (Filter.inter_mem (N25_6Fin.late_mem hc) (N25_6Fin.late_mem hs))
      obtain ⟨r, hr, hcr, h10⟩ := h8 c' ((hI _).2 hc')
      have hr := (hI _).1 hr
      obtain ⟨h11, h12⟩ := h9 r hr hcr
      refine ⟨r, hr, h11.2, (tendsto_late_iff ho hl hne).2 fun n => ?_⟩
      obtain ⟨d, hd, h13⟩ := h10 n
      have hd := (hI _).1 hd
      obtain ⟨d', hd', h14⟩ := (late_iff ho hl hne).1 (Filter.inter_mem (N25_6Fin.late_mem hd) (N25_6Fin.late_mem hr))
      refine ⟨d', hd', fun t ht hdt => ?_⟩
      obtain ⟨h15, h16⟩ := h14 t ht hdt
      have h17 := h13 t ((hI t).2 ht) h15.2 h16.2
      rw [harg hin r hr (le_of_lt h12.2) t ht h16.2, hE r hr, hw' (hin r hr (le_of_lt h12.2))] at h17
      exact h17
  · rintro ⟨x, C, hbra, hstr, hix⟩
    have hs := C.mem
    have hin := C.inn
    have hlim : Tendsto (fun t => w (Complex.exp (P (γ, t)))) (late (Alive U γ)) (𝓝 (x : ℂ)) := by
      refine C.lim.congr' ?_
      filter_upwards [N25_6Fin.late_mem hs] with t ht
      rw [hE t ht.1, hw' (hin t ht.1 (le_of_lt ht.2))]
    have hxx : xx γ = x := by
      have h6 := hlim.comp (late_tm h)
      have h7 : (fun n => w (Complex.exp (P (γ, tm U n γ)))) =
          (fun t => w (Complex.exp (P (γ, t)))) ∘ fun n => Ray.endTime U γ n := by
        funext n; simp only [Function.comp]; rw [tm_eq h]
      show (limUnder atTop fun n => w (Complex.exp (P (γ, tm U n γ)))).re = x
      rw [h7, h6.limUnder_eq, Complex.ofReal_re]
    refine ⟨(hI s).2 hs, by rw [hxx]; exact abs_lt.2 C.hx, fun t ht hst => ?_, fun y hy h1 h2 => ?_, fun n => ?_,
      fun t ht hst => ?_, fun y hy hy' h1 h2 => ?_, fun c hc => ?_⟩
    · have ht := (hI t).1 ht
      rw [hE t ht]; exact hin t ht hst
    · have hy := (hI _).1 hy
      rw [hE _ hy, hE _ (low_alive hy (h2.trans h1.le))]
      exact C.off _ hy h1 _ h2
    · obtain ⟨c, hc, h1⟩ := (tendsto_late_iff ho hl hne).1 hlim n
      exact ⟨c, (hI _).2 hc, fun t ht hct => by
        rw [hxx, ← dist_eq_norm]; exact h1 t ((hI t).1 ht) hct⟩
    · have ht := (hI t).1 ht
      have h1 := hbra t ht hst
      rw [hP t ht, h1, ← hP t ht, hE t ht]
      exact (indicator_of_mem (hin t ht hst) (W.branch ∘ W.inv)).symm
    · have hy := (hI _).1 hy
      have hy' := (hI _).1 hy'
      rw [hP _ hy, hP _ hy']
      exact hstr _ hy _ hy' h1 h2
    · have hc := (hI _).1 hc
      obtain ⟨r, hr, h1, h2⟩ := hix (max c s) (by rcases max_choice (c : ℝ) s with h | h <;> rw [h] <;> assumption)
      have hcr := (le_max_left _ _).trans_lt h1
      have hsr := (le_max_right _ _).trans_lt h1
      refine ⟨r, (hI _).2 hr, hcr, fun n => ?_⟩
      obtain ⟨d, hd, h3⟩ := (tendsto_late_iff ho hl hne).1 h2 n
      refine ⟨d, (hI _).2 hd, fun t ht hdt hrt => ?_⟩
      have ht := (hI t).1 ht
      rw [harg hin r hr hsr.le t ht hrt, hE r hr, hw' (hin r hr hsr.le), hxx]
      exact h3 t ht hdt

end IGBlueprint.Lib.N27_6Fin
