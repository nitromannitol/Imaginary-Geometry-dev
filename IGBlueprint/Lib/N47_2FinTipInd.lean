import IGBlueprint.Lib.N47_2FinTipBas

/-!
# Node 47.2, schedules of the first paper: the induction

`pth_of`: on the event that the first `n` pieces are longer than their times, the next piece agrees with the next
strand. `stt_all`: the state of the induction for all `n`. `pth_all`: the agreement for all pieces.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Theorem14.GW2Schedule InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.N40_1Fin (cut tip Inc Fresh nwd)
open IGBlueprint.Lib.N42_3Fin (root dat HasData)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {f : Ω → HField} {spec : ExplSpec} {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}
  {θ : ℕ → ℝ} {δ : ℕ → ℝ≥0} {c₀ : Ω → SwitchState} {w : Word} {ℓ : ℝ} {n : ℕ}

/-- The tips at the times of the schedule are interior. -/
theorem Hist.int (h : Hist P k b J f spec E θ δ) (hn : n < spec.2.2.length) : ∀ᵐ ω ∂P, ω ∈ Sn E δ (n + 1) →
    Theorem14.GW2Later.IsInteriorStop (E n ω).1 (Dl δ n) :=
  LightConeAllQ.ae_interiorStop_piece
    (Theorem14.GW2aForce.flowFixedTimeInteriorStatement_of_thm13 Sec5.Aux61Cpt.theorem13Statement_of_cptCover)
    h.hk.1 h.hk.2 h.gw h.prog (Dl_ne δ) h.st h.rg hn (Ioo_subset_Icc_self (h.ang n hn)) (ENNReal.coe_pos.2 (h.pos n hn))

/-- The driver of a piece agrees with the strand. -/
theorem drv_of {a : Stage} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {q : ℝ≥0} (h : DrivesQ e a) (ha : Continuous a.W) (hl : 0 < a.life)
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) : Drv e a (min (q : ℝ≥0∞) e.2) := by
  refine ⟨h.1, fun t ht => h.drives ha hl ((ht.trans (min_le_right _ _)).trans h.1.le) (hp.2.1.mono fun s hs => ?_)⟩
  exact (ENNReal.coe_le_coe.2 hs).trans ht

/-- The interior tip of the first paper is the tip of the strand. -/
theorem eta_int {v : Word} {a : Stage} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {q : ℝ≥0} (hr : Reg v a)
    (hd : Drv e a (min (q : ℝ≥0∞) e.2)) (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2))
    (hq : (q : ℝ≥0∞) < e.2) (hi : Theorem14.GW2Later.IsInteriorStop e.1 q) : a.η q ∈ IGBlueprint.H := by
  obtain ⟨p, hp1, hp2⟩ := hi
  have h1 := radial hr hd hp (t := q) (by rw [min_eq_left hq.le])
  have h2 : Tendsto (fun y : ℝ => QuantumZipper.fwdMapInv (stopDrv q e) q (y * Complex.I)) (𝓝[>] 0) (𝓝 p) := by
    have e1 : stopDrv q e = fun r : ℝ => e.1 (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) q).toNNReal := by
      funext r
      show e.1 (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) (min (q : ℝ≥0∞) e.2)).toNNReal = _
      rw [min_eq_left hq.le]
    rw [e1]
    have h3 : Tendsto (fun y : ℝ => QuantumZipper.fwdMapInv (fun r : ℝ => e.1 (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) q).toNNReal)
      ((q : ℝ≥0∞).toNNReal) (y * Complex.I)) (𝓝[>] 0) (𝓝 p) := hp2
    rwa [ENNReal.toNNReal_coe] at h3
  rw [tendsto_nhds_unique h1 h2]
  exact hp1

/-- **The next piece agrees with the next strand.** -/
theorem pth_of (h : Hist P k b J f spec E θ δ) (hs : Stt P k b J f spec E θ δ c₀ ℓ n) (hn : n < spec.2.2.length) :
    ∀ᵐ ω ∂P, ω ∈ Sn E δ n → Pth k (cn k (c₀ ω) θ δ n) (E n ω) (θ n) (δ n) := by
  obtain ⟨𝓡, _, R, v, F, hf, hF, hA⟩ := hs
  set r : Ω → PastData n := pastMap k b J spec E n with hrd
  have hr : Measurable r := measurable_iff_comap_le.2 (h.st.2.1 n)
  obtain ⟨A', hA', hAr⟩ : ∃ A', MeasurableSet A' ∧ r ⁻¹' A' = Sn E δ n :=
    measurableSet_allSucc (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) E hn.le
  have hm := h.meas hn.le
  have hsb : StandardBorelSpace (PastData n) := inferInstance
  have hcs : MeasurableSpace.CountablySeparated (PastData n) := inferInstance
  have ho : ∀ᵐ ω ∂P, ω ∈ Sn E δ n → Obsd (cn k (c₀ ω) θ δ n) (v (R ω)) (ln ℓ θ n) := by
    filter_upwards [hA] with ω a1 a2 using (a1 a2).2.1
  have hgood : ∀ᵐ ω ∂P, ω ∈ Sn E δ n → Cht k (cn k (c₀ ω) θ δ n) (succChart spec.1 (Dl δ) (fun j => E j ω) n) (f ω) ∧
      ∀ j < n, ContinuousOn (E j ω).1 {t | (t : ℝ≥0∞) ≤ Dl δ j} := by
    filter_upwards [hA, h.co hn.le] with ω a1 a2 a3 using ⟨(a1 a3).2.2.1, a2 a3⟩
  have hstep := step_fresh (X := fun ω => (cn k (c₀ ω) θ δ n).h) (θ := θ n) h.hk hm hf (by
      filter_upwards [ho] with ω a1 a2 using (a1 a2).ord) hr hA' hAr.symm hF (by
      filter_upwards [hA] with ω a1 a2 using (a1 a2).1) (h.st.1 n) (by
    filter_upwards [h.st.2.2.2 n, CondKernelAe.ae_ae_condExpKernel (m := observed r) hgood, hgood,
      ae_eq_fibre (P := P) hr measurable_id] with ω₀ a1 a2 a3 a4 a5
    obtain ⟨b', J', h', -, c1, c2⟩ := a1 _ _
      ((launches_run_gw2 (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) (fun i => E i ω₀) hn).1 a5)
    refine ⟨b', J', h', ?_, c2⟩
    filter_upwards [a2, a4] with ω d1 d2 d3
    have e1 : succChart spec.1 (Dl δ) (fun j => E j ω) n = succChart spec.1 (Dl δ) (fun j => E j ω₀) n := by
      refine Theorem14.GW2Later.succChart_eq_of_recOf_eq spec.1 (Dl_ne δ) n d3 a5 (d1 d3).2 (a3 a5).2 fun j hj => ?_
      have e2 := pastMap_of_allSucc (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) E hn.le d3
      have e3 := pastMap_of_allSucc (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) E hn.le a5
      have e4 : r ω = r ω₀ := d2
      rw [hrd, e2, e3] at e4
      exact congrFun e4 ⟨j, hj⟩
    have e5 := c1 ω
    rw [← e1] at e5
    exact (d1 d3).1.transport e5)
  filter_upwards [hstep, ho, h.pr, good_of_fresh h.hk hm hf ho (θ n), h.int hn] with ω a1 a2 a3 a4 a5 hω
  set c := cn k (c₀ ω) θ δ n with hc
  have b1 := a1 hω
  have b2 := a2 hω
  have b3 := a3 n hn hω
  have hv : c.runs k (θ n) ↔ (N42_1Fin.turnW k (v (R ω)) (θ n - ln ℓ θ n)).ready := b2.runs (θ n)
  have hstr : c.strand k (θ n) = sampleStage (k, N42_1Fin.turnW k (v (R ω)) (θ n - ln ℓ θ n), shift c.h (θ n * chi k)) :=
    b2.strand (θ n)
  have no : ¬ c.runs k (θ n) → (E n ω).2 = 0 := fun h1 => b1.2 fun h2 => h1 (hv.2 h2)
  have yes : c.runs k (θ n) → Reg (c.turn k (θ n)) (c.strand k (θ n)) ∧
      Drv (E n ω) (c.strand k (θ n)) (min (δ n : ℝ≥0∞) (E n ω).2) := fun h1 => by
    obtain ⟨g1, g2⟩ := a4 hω h1
    refine ⟨g1, drv_of ?_ g1.fr.1 g2 b3⟩
    rw [hstr]
    exact (b1.1 (hv.1 h1)).1
  refine ⟨no, yes, fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : c.runs k (θ n) := by
      by_contra h3
      rw [no h3] at h1
      exact not_lt_bot h1
    obtain ⟨g1, g2⟩ := yes h2
    refine ⟨h2, ENNReal.coe_pos.2 (h.pos n hn), ?_, ?_⟩
    · show (δ n : ℝ≥0∞) < (c.strand k (θ n)).life
      rw [← g2.life]; exact h1
    · show (c.strand k (θ n)).η (δ n : ℝ≥0∞).toNNReal ∈ _
      rw [ENNReal.toNNReal_coe]
      exact eta_int g1 g2 b3 h1 (a5 (Sn_succ.2 ⟨hω, h1⟩))
  · rw [(yes h1.1).2.life]
    exact h1.2.2.1

/-- **The step of the induction.** -/
theorem stt_succ (h : Hist P k b J f spec E θ δ) (hs : Stt P k b J f spec E θ δ c₀ ℓ n) (hn : n < spec.2.2.length) :
    Stt P k b J f spec E θ δ c₀ ℓ (n + 1) := by
  have hp := pth_of h hs hn
  obtain ⟨𝓡, _, R, v, F, hf, hF, hA⟩ := hs
  have hm := h.meas hn.le
  have ho : ∀ᵐ ω ∂P, ω ∈ Sn E δ n → Obsd (cn k (c₀ ω) θ δ n) (v (R ω)) (ln ℓ θ n) := by
    filter_upwards [hA] with ω a1 a2 using (a1 a2).2.1
  have hAB : ∀ᵐ ω ∂P, ω ∈ Sn E δ (n + 1) ↔ ω ∈ Sn E δ n ∧ (cn k (c₀ ω) θ δ n).available k (sw (θ n) (δ n)) := by
    filter_upwards [hp] with ω a1
    rw [Sn_succ]
    exact and_congr_right fun h1 => (a1 h1).av
  have hF' : Measurable fun p : 𝓡 × (Stage × Bool) => (Fin.snoc (α := fun _ => RecData) (F p.1)
      ((fun r : ℚ => p.2.1.W (r : ℝ).toNNReal), (δ n : ℝ≥0∞), false) : PastData (n + 1)) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      refine Measurable.prodMk (measurable_pi_iff.2 fun r => ?_) measurable_const
      exact (N40_1Fin.measurable_W _).comp (measurable_fst.comp measurable_snd)
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_iff.1 hF i).comp measurable_fst
  refine ⟨𝓡 × (Stage × Bool), inferInstance, nR k R v (fun ω => cn k (c₀ ω) θ δ n) (ln ℓ θ n) (θ n) (δ n),
    nwd (tv k v (ln ℓ θ n) (θ n)), _, fresh_next h.hk hm (h.meas hn) hf ho hAB, hF', ?_⟩
  filter_upwards [hA, hp, h.pr, next_key h.hk hm hf ho (θ n) (δ n)] with ω a1 a2 a3 a4 hω
  obtain ⟨h1, h2⟩ := Sn_succ.1 hω
  obtain ⟨b1, b2, b3, b4⟩ := a1 h1
  have b5 := a2 h1
  have hav := b5.av.1 h2
  obtain ⟨g1, g2⟩ := b5.yes hav.1
  obtain ⟨d1, -, -, d4⟩ := (a4 h1).2 hav
  refine ⟨?_, d4, b3.cut g1 h2 g2 (a3 n hn h1), b4.cut hav g1⟩
  rw [pastMap_succ, b1, retained_run_gw2 h.gw h.prog (Dl_ne δ) _ hn h1]
  congr 1
  rw [d1]
  refine Prod.ext (funext fun r => ?_) (Prod.ext ?_ ?_)
  · show (E n ω).1 (min (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) (min (δ n : ℝ≥0∞) (E n ω).2)).toNNReal =
      ((cn k (c₀ ω) θ δ n).strand k (θ n)).W (min (δ n) (r : ℝ).toNNReal)
    rw [min_eq_left h2.le, ← ENNReal.coe_min, ENNReal.toNNReal_coe, min_comm]
    exact g2.eq _ (by rw [min_eq_left h2.le]; exact ENNReal.coe_le_coe.2 (min_le_left _ _))
  · exact min_eq_left h2.le
  · exact decide_eq_false (not_le.2 h2)

/-- **The state of the induction.** -/
theorem stt_all (h : Hist P k b J f spec E θ δ) (hs : Strt P k f c₀ w ℓ spec.1) :
    ∀ n ≤ spec.2.2.length, Stt P k b J f spec E θ δ c₀ ℓ n
  | 0, _ => stt_zero hs
  | n + 1, hn => stt_succ h (stt_all h hs n (Nat.le_of_succ_le hn)) hn

/-- **The pieces agree with the strands.** -/
theorem pth_all (h : Hist P k b J f spec E θ δ) (hs : Strt P k f c₀ w ℓ spec.1) :
    ∀ᵐ ω ∂P, ∀ n < spec.2.2.length, ω ∈ Sn E δ n → Pth k (cn k (c₀ ω) θ δ n) (E n ω) (θ n) (δ n) ∧
      Cht k (cn k (c₀ ω) θ δ n) (succChart spec.1 (Dl δ) (fun j => E j ω) n) (f ω) ∧ Inc (cn k (c₀ ω) θ δ n) ∧
      Theorem14.GW1P.PieceRegular (E n ω).1 (min (δ n : ℝ≥0∞) (E n ω).2) := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hn : n < spec.2.2.length
  · have hs' := stt_all h hs n hn.le
    have h1 := pth_of h hs' hn
    obtain ⟨𝓡, _, R, v, F, -, -, hA⟩ := hs'
    filter_upwards [h1, hA, h.pr] with ω a1 a2 a3 _ a4
    exact ⟨a1 a4, (a2 a4).2.2.1, (a2 a4).2.2.2, a3 n hn a4⟩
  · exact ae_of_all _ fun ω h1 => absurd h1 hn

end IGBlueprint.Lib.N47_2FinTip
