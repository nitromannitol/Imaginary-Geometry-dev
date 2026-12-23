import IGBlueprint.Lib.N57_2FinCvg
import IGBlueprint.Lib.N57_2FinMch
import IGBlueprint.Lib.N57_2FinPrd
import IGBlueprint.Lib.N49_5FinLmg

/-!
# Node 57.2: the banks and the lift are measurable (`MeasStep`)

The lift is a continuous curve with measurable points. The banks are the limits of the images of the later banks (`cvg`), which are random curves
(`map_meas`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep cr tl ix lvl ul gq markovR timeStep)
open IGBlueprint.Lib.N49_1Fin (RT qs Cts)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {s : Side} {v : ℂ} {g : HField}

/-- A cut at an early time, for all large indices. -/
theorem cl_ev (h : Pth K s v g) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ t κ κ', Cl K s v n g t κ κ' ∧ κ (tl K s v n g + t) < ε := by
  obtain ⟨κ, k⟩ := exists_kap h.fine.whole' h.gen
  obtain ⟨u, hu⟩ := k.surj (min ε (1/2)) ⟨(lt_min hε (by norm_num)).le, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hu0 : 0 < u := by rw [← k.mono.lt_iff_lt, k.zero, hu]; exact lt_min hε (by norm_num)
  obtain ⟨t, ht, hct⟩ := h.cuts u hu0
  filter_upwards [h.ev, h.tends.eventually_lt_const hct.1] with n hn hT
  have S := (h.step n hn).1
  obtain ⟨κ', k'⟩ := exists_kap S.whole S.gen
  have e : tl K s v n g + (t - tl K s v n g) = t := add_tsub_cancel_of_le hT.le
  exact ⟨_, κ, κ', ⟨hn, k, ⟨S, k', tsub_pos_of_lt hT, by rw [e]; exact hct⟩⟩, by rw [e]; exact (k.mono ht).trans_le (hu ▸ min_le_left _ _)⟩

/-- **The images of the later banks converge to the banks.** -/
theorem cvg (h : Pth K s v g) (hv : v ∈ H) (e : Side) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, g ∈ Sn K s v n ∧
    ((Zb K s n (gN K s v n g) e).map (Ph (RR K s v g).W (tl K s v n g))).fd (geometricBanks K (s.rootWord K) v g e) ≤ η := by
  set X := liftC (RR K s v g)
  have hX : ContinuousAt X.run 0 := (N17_2Window.continuous_run X).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hX (η / π) (div_pos hη Real.pi_pos)
  filter_upwards [cl_ev h hδ] with n hn
  obtain ⟨t, κ, κ', c, hc⟩ := hn
  refine ⟨c.mem, close_of h hv c ?_ hη.le e⟩
  have key : ∀ p ∈ X.run '' Icc 0 (κ (tl K s v n g + t)), dist p (X.run 0) ≤ η / π := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hd ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hc
  intro p hp q hq
  have h1 := dist_triangle_right p q (X.run 0)
  have h2 := CurveBorel.sdist_le_dist p q
  have h3 : dist p q ≤ 2 * (η / π) := by linarith [key p hp, key q hq]
  calc sdist p q ≤ π / 2 * dist p q := h2
    _ ≤ π / 2 * (2 * (η / π)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = η := by field_simp

theorem aem_ite {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S P) {f : Ω → Y}
    (hf : AEMeasurable f (P.restrict S)) (c : Y) : AEMeasurable (fun ω => if ω ∈ S then f ω else c) P := by
  obtain ⟨S', -, hS', he⟩ := hS.exists_measurable_superset_ae_eq
  refine ⟨fun ω => if ω ∈ S' then hf.mk f ω else c, Measurable.ite hS' hf.measurable_mk measurable_const, ?_⟩
  filter_upwards [he.mem_iff, (ae_restrict_iff'₀ hS).1 hf.ae_eq_mk] with ω a b
  by_cases h : ω ∈ S
  · rw [ite_eq_left h, ite_eq_left (a.2 h), b h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (a.1 h')]

/-- A random curve with measurable points. -/
theorem lift_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} (hR : Measurable R) (hg : ∀ᵐ ω ∂P, Whole (R ω) ∧ AllGen (R ω).W) :
    AEMeasurable (fun ω => liftC (R ω)) P := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  have hin : ∀ ω, ω ∉ N → Whole (R ω) ∧ AllGen (R ω).W := fun ω h => by by_contra hn; exact h (hN hn)
  let Φ : Ω → RawCurve := fun ω => if h : ω ∉ N then ⟨fun u => liftF (R ω) u, continuousOn_iff_continuous_domRestrict.1 (liftF_cont (hin ω h).1 (hin ω h).2)⟩
    else ContinuousMap.const _ pole
  have hΦ1 : ∀ ω, (h : ω ∉ N) → Φ ω = ⟨fun u => liftF (R ω) u, continuousOn_iff_continuous_domRestrict.1 (liftF_cont (hin ω h).1 (hin ω h).2)⟩ :=
    fun ω h => dite_eq_left h
  have hΦ2 : ∀ ω, ω ∈ N → Φ ω = ContinuousMap.const _ pole := fun ω h => dite_eq_right (not_not.2 h)
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have e : (fun ω => Φ ω u) = fun ω => if ω ∈ N then pole else if (u:ℝ) < 1 then wp (N28_1Fin.liftZ ((u:ℝ) / (1 - u)).toNNReal (R ω).W) else pt 0 := by
      funext ω
      by_cases h : ω ∈ N
      · rw [hΦ2 ω h, ite_eq_left h]; rfl
      · rw [hΦ1 ω h, ite_eq_right h, N28_1Fin.liftZ_eq (hin ω h).2]; rfl
    rw [e]
    refine Measurable.ite hNm measurable_const ?_
    by_cases hu : (u:ℝ) < 1
    · simp only [hu, ite_true]
      exact wp_cont.measurable.comp ((N28_1Fin.measurable_liftZ _).comp (N20_1R.measurable_W.comp hR))
    · simp only [hu, ite_false]; exact measurable_const
  refine ⟨_, meas_ofRaw.comp hΦm, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω
  show liftC (R ω) = Curve.ofRaw (Φ ω)
  rw [hΦ1 ω hω]
  exact N17_2Chart.ofFun_eq fun _ => rfl

/-- **The step `MeasStep`.** -/
theorem measStep : MeasStep := fun h35 h50 K s hK v hv => by
  have hK0 : 0 < K := by linarith [hK.1]
  have hprob : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hprobJ : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  have hP := pth_ae h35 h50 hK s hv
  have hR : Measurable (RR K s v) := N49_2Fin.measurable_RR hK0 s hv
  obtain ⟨ht1, -⟩ := timeStep (fineRStep h35) K s hK v hv
  let ρ : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) → ℝ≥0 × (ℕ → ℝ × ℝ) := fun p => (p.1, fun k => p.2 (qs k))
  have hρ : Measurable ρ := measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (qs k)).comp measurable_snd)
  have hG : ∀ n, Given ((JR K s).restrict (Sn K s v n)) (Fp K s v n) (gN K s v n) (fun _ => J K) ∧ NullMeasurableSet (Sn K s v n) (JR K s) := fun n =>
    given_sub (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1 (markovR h35 K s hK v hv _ (ht1 n)).1 hρ (meas_En s n) fun g =>
      ⟨fun h => ⟨(Sn_v h).1, (mem_En n g).2 h⟩, fun h => (mem_En n g).1 h.2⟩
  refine ⟨?_, ?_⟩
  · have hside : ∀ e : Side, AEMeasurable (fun g => geometricBanks K (s.rootWord K) v g e) (JR K s) := fun e => by
      let c0 : Curve := fullLift K .bare v (Classical.choice (JR K s).nonempty_of_neZero)
      refine N49_5Fin.lim_meas (c := fun n g => if g ∈ Sn K s v n then (Zb K s n (gN K s v n g) e).map (Ph (RR K s v g).W (tl K s v n g)) else c0) (fun n => ?_) ?_
      · refine aem_ite (hG n).2 ?_ c0
        have hPr : ∀ᵐ g ∂(JR K s).restrict (Sn K s v n), Pth K s v g ∧ g ∈ Sn K s v n := by
          refine (ae_restrict_iff'₀ (hG n).2).2 ?_
          filter_upwards [hP] with g h1 h2 using ⟨h1, h2⟩
        refine map_meas hR (ht1 n).1.restrict (hPr.mono fun g h => ⟨⟨h.1.fine.cW, h.1.fine.cV⟩, h.1.gen⟩) ?_ (hPr.mono fun g h => ?_)
        · have h1 : AEMeasurable (Zb K s n) (J K) := (h50 K (ul s n) hK (N49_2Fin.ul_mem s n)).1.1
          have h2 := const_ae (hG n).1 h1.ae_eq_mk
          have h3 : AEMeasurable (fun g => h1.mk _ (gN K s v n g) e) ((JR K s).restrict (Sn K s v n)) :=
            ((measurable_pi_apply e).comp h1.measurable_mk).comp_aemeasurable (hG n).1.2.1
          exact h3.congr (h2.mono fun g hg => congrFun hg.symm e)
        · exact (walk_closed e).trans (h.1.step n h.2).1.is.sub
      · filter_upwards [hP] with g h
        refine Metric.tendsto_atTop'.2 fun η hη => ?_
        obtain ⟨n0, hn0⟩ := eventually_atTop.1 (cvg h hv e (half_pos hη))
        refine ⟨n0, fun n hn => ?_⟩
        obtain ⟨a1, a2⟩ := hn0 n hn.le
        rw [ite_eq_left a1, Real.dist_eq, sub_zero, abs_of_nonneg]
        · linarith
        · exact IGBlueprint.Lib.fd_nonneg _ _
    exact aemeasurable_pi_iff.2 hside
  · have h1 := lift_meas (P := JR K s) hR (hP.mono fun g h => ⟨h.fine.whole', h.gen⟩)
    exact h1.congr (hP.mono fun g h => h.lift.symm)

end IGBlueprint.Lib.N57_2Fin
