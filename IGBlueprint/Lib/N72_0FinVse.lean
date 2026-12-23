import IGBlueprint.Lib.N72_0FinVsd
import IGBlueprint.Lib.N34_5FinAsmG
import IGBlueprint.Lib.N20_0RecordWord

/-!
# Node 72.0: the banks at a visit are lines of the field in the disk

`Germ V O c r φ`: the banks of the path `r` near the target are the two lines `c` of the field `φ`. `Sv`: what is used of the survey of 34.2 for the
field of the plane. `visit_germ`: at each visit of the survey `Germ` holds for the later path and minus the field of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N72_0Fin.Wls
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N34_5Fin (Rcp)

/-- The banks of `r` near the target are the lines `c` of the field `φ`. -/
def Germ (V O : Window) (c : Side → Fld O → RayPath) (r : Radial) (φ : DiskField) : Prop :=
  ∀ Z, Is Z (liftC r) → ∀ s, Same (bk r Z s) (LSet (c s) V (restrictField O φ))

/-- The survey of the plane field modulo the period, with the lifted path in its own clock. -/
structure Sv {Y : Type} [MeasurableSpace Y] (K : ℝ) (p : Seed) (d : InwardSurvey (p.exteriorSeed K) (WPField p.r) Y) (L : WPField p.r → InwardLift) : Prop where
  sec : p.sector K
  val : d.valid (wpField p.r)
  giv : ∀ j, let q := p.exteriorSeed K
    Given (d.law (wpField p.r) j) (d.Z j) (d.chart j) fun z => gffLaw dWin (z.2.2.harmonic q.q (q.C + q.P))
  fld : ∀ x, d.h x = reduceField (p.exteriorSeed K).r x.rep
  pin : d.turn = d.pin
  drv : ∀ᵐ x ∂wpField p.r, Dr (L x) (d.e x).w ∧ (L x).packedPath = conicalPath K p x.rep ∧ ∀ s, (d.e x).U s = win ((L x).regionAt s)

/-- The domain is read from the record. -/
def lastU (c : ℝ → Window) : N2_3.DiskIdx → Bool := fun i => decide (∃ N : ℕ, ∀ n ≥ N, N2_3.wcode (c n) i = true)

theorem meas_lastU : Measurable lastU := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : MeasurableSet {c : ℝ → Window | ∃ N : ℕ, ∀ n ≥ N, N2_3.wcode (c n) i = true} := by
    have e : {c : ℝ → Window | ∃ N : ℕ, ∀ n ≥ N, N2_3.wcode (c n) i = true} = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : n ≥ N), {c | N2_3.wcode (c n) i = true} := by
      ext c; simp
    rw [e]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact ((measurable_pi_apply i).comp (N2_3.measurable_wcode.comp (measurable_pi_apply (n : ℝ)))) (measurableSet_singleton true)
  refine measurable_to_bool ?_
  convert h using 1
  ext c; simp [lastU]

theorem lastU_eq {U : ℝ → Window} (s : ℝ) : lastU (U ∘ min s) = N2_3.wcode (U s) := by
  funext i
  obtain ⟨N, hN⟩ := exists_nat_ge s
  have h : ∀ n : ℕ, n ≥ N → min s (n:ℝ) = s := fun n hn => min_eq_left (hN.trans (by exact_mod_cast hn))
  have e : (∃ N : ℕ, ∀ n ≥ N, N2_3.wcode ((U ∘ min s) n) i = true) ↔ N2_3.wcode (U s) i = true := by
    constructor
    · rintro ⟨M, hM⟩
      have := hM (max M N) (le_max_left _ _)
      rwa [Function.comp_apply, h _ (le_max_right _ _)] at this
    · intro h1
      exact ⟨N, fun n hn => by rw [Function.comp_apply, h n hn]; exact h1⟩
  show decide _ = _
  by_cases h1 : N2_3.wcode (U s) i = true
  · rw [h1]; exact decide_eq_true (e.2 h1)
  · rw [Bool.not_eq_true] at h1
    rw [h1]; exact decide_eq_false fun h2 => by rw [e.1 h2] at h1; exact absurd h1 (by simp)

/-- Small balls about zero. -/
def sB (n : ℕ) : Window := ballWin 0 (1 / (2 * (n + 2)))
def sO (n : ℕ) : Window := ballWin 0 (1 / (n + 2))

theorem pts (r : ℝ) : points (ballWin 0 r) = Metric.ball 0 r := Metric.isOpen_ball.interior_eq

theorem sO_low {U : Window} (h : (0:ℂ) ∈ points U) : ∃ n, insideCompactly (sO n) U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen 0 h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h2 : (1:ℝ) / (n + 2) < ε := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
  have h3 : closure (points (sO n)) ⊆ Metric.closedBall 0 (1 / (n + 2)) := by unfold sO; rw [pts]; exact Metric.closure_ball_subset_closedBall
  exact ⟨n, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h3, h3.trans ((Metric.closedBall_subset_ball h2).trans hb)⟩

theorem s_ob (n : ℕ) {b : Background} (h : insideCompactly (sO n) b.U) : Ob b 0 (sB n) (sO n) where
  mem := by unfold sO; rw [pts]; exact Metric.mem_ball_self (by positivity)
  zero := by unfold sB; rw [pts]; exact Metric.mem_ball_self (by positivity)
  conn := by unfold sB; rw [pts]; exact (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self (by positivity)⟩
  inO := by
    rw [N25_6Fin.around_zero]
    exact N28_2Fin.inside_disc (by rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith)
  inU := h

theorem sB_ball (n : ℕ) : closure (points (sB n)) ⊆ Metric.ball 0 1 := by
  unfold sB; rw [pts]
  refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
  rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem sO_disk (n : ℕ) : insideCompactly (sO n) dWin := by
  have h3 : closure (points (sO n)) ⊆ Metric.closedBall 0 (1 / (n + 2)) := by unfold sO; rw [pts]; exact Metric.closure_ball_subset_closedBall
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h3, ?_⟩
  rw [pD]
  refine h3.trans (Metric.closedBall_subset_ball ?_)
  rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem sO_top (n : ℕ) : insideCompactly (sO n) ⊤ := ⟨(sO_disk n).1, subset_univ _⟩

theorem side_left : Side.θ .left + π = 3 * π / 2 := by simp [Side.θ, Side.sign]; ring
theorem side_right : Side.θ .right + π = π / 2 := by simp [Side.θ, Side.sign]; ring

theorem ext_const {K : ℝ} {p : Seed} (hp : p.sector K) : (p.exteriorSeed K).a = p.A ∧ (p.exteriorSeed K).σ = -p.σ := by
  have hc : (p.exteriorSeed K).σ = -p.σ := by
    show chi K = -chi p.q
    rw [hp.2.1, N41_1Fin.chi_dual (by linarith [hp.1]), neg_neg]
  refine ⟨?_, hc⟩
  show 2 * (p.exteriorSeed K).σ + ((p.exteriorSeed K).r / fullTurn - (p.exteriorSeed K).σ) = p.r / fullTurn - p.σ
  rw [N46_3Fin.ext_r hp, hc]; ring

theorem allGen_turn {W : Angle} (hA : AllGen W) (n : ℤ) : AllGen fun t => W t + fullTurn * n := by
  have h : ∀ s t : ℝ≥0, cis (RadSew.shiftW W s t) = cis (RadSew.shiftW (fun t => W t + fullTurn * n) s t) := fun s t => by
    show cis (W _) = cis (W _ + fullTurn * n)
    unfold cis
    rw [show (((W (s + t) + fullTurn * n : ℝ)) : ℂ) * Complex.I = (W (s + t) : ℂ) * Complex.I + (n : ℂ) * (2 * π * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨hA.cont.add continuous_const, fun s t => (N20_0.diskGenerated_of_cis (h s) t).1 (hA.gen s t), fun s => ?_⟩
  have h1 := (N20_0.radial_geometry_of_cis (h s)).2.2.2
  rw [← h1]; exact hA.tip s

/-- The conditional law of the field depends on the two marks. -/
theorem given_mark {Ω Y A : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] {Q : Measure Ω} {q C ρ : ℝ} (hq : 0 < q)
    {Z : Ω → ℝ × Y × CircleWord} {X : Ω → DiskField} (h : Given Q Z X fun z => gffLaw dWin (z.2.2.harmonic q C)) {F' : Ω → A × (ℝ × ℝ)} (hF : Recovers Q Z F')
    (he : ∀ᵐ x ∂Q, (Z x).2.2 = CircleWord.reciprocal (F' x).2.1 (F' x).2.2 ρ) (hd : ∀ᵐ x ∂Q, CircleWord.reciprocal (F' x).2.1 (F' x).2.2 ρ ∈ Rcp ρ) :
    Given Q F' X fun z => gffLaw dWin ((CircleWord.reciprocal z.2.1 z.2.2 ρ).harmonic q C):= by
  have h1 := N34_5Fin.meas_rcp ρ
  have h2 := N34_5Fin.kern_gff q C ρ hq
  have h3 : Measurable fun z : A × (ℝ × ℝ) => CircleWord.reciprocal z.2.1 z.2.2 ρ := (N20_0.measurable_reciprocalWord ρ).comp measurable_snd
  have h4 : ∀ᵐ x ∂Q, X x = X x := ae_of_all _ fun _ => rfl
  exact N34_5Fin.given_word h1 h2 h3 h hF h4 he hd

/-- **The banks at a visit are lines of the field in the disk.** -/
theorem visit_germ {Y : Type} [MeasurableSpace Y] {K : ℝ} {p : Seed} {d : InwardSurvey (p.exteriorSeed K) (WPField p.r) Y} {L : WPField p.r → InwardLift}
    (S : Sv K p d L) (j : ℕ) {V O : Window} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1)
    {c : Side → Fld O → RayPath} (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    (hw : ∀ᵐ x ∂d.law (wpField p.r) j, Whole (d.tail j x)) :
    ∀ᵐ x ∂d.law (wpField p.r) j, Germ V O c (d.tail j x) (-(d.chart j x)) := by
  have hp := S.sec
  have hg := hp.2.2.1
  have hq4 : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hq : flowing p.q := ⟨hg.1, hq4⟩
  have hr := N21_2.seed_r_pos hg
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hS := std_mod hr
  have hne : Nonempty (WPField p.r) := ⟨reduceField p.r 0⟩
  set Q := d.law (wpField p.r) j with hQ
  have hfin : IsFiniteMeasure Q := by rw [hQ]; unfold InwardSurvey.law; infer_instance
  have hac : Q ≪ wpField p.r := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨-, hch, hv⟩ := S.val
  obtain ⟨-, -, v2, -, v4, -⟩ := hv j
  -- the domain and the two marks
  let U : WPField p.r → Window := fun x => (d.e x).U (d.s j x)
  let W : WPField p.r → ℝ × ℝ := fun x => ((d.Z j x).2.2.w, RMk.headV (d.Z j x).2.2)
  let F' : WPField p.r → (N2_3.DiskIdx → Bool) × (ℝ × ℝ) := fun x => (N2_3.wcode (U x), W x)
  have r1 : Recovers Q (d.Z j) fun x => N2_3.wcode (U x) := by
    have h1 := N34_5Fin.Rea.rec_comp v4 (meas_lastU.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    refine N32_3Fin.recovers_ae h1 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun x => ?_)
    exact lastU_eq (U := (d.e x).U) (d.s j x)
  have r2 : Recovers Q (d.Z j) W := by
    obtain ⟨m1, -⟩ := v4
    refine ⟨m1, fun z => (z.2.2.w, RMk.headV z.2.2), ?_, ae_of_all _ fun _ => rfl⟩
    exact (N34_5Fin.measurable_wordW.comp (measurable_snd.comp measurable_snd)).prodMk (RMk.measurable_headV.comp (measurable_snd.comp measurable_snd))
  have r3 : Recovers Q (d.Z j) F' := N30_4Fin.Recovers.pair r1 r2
  let M : ℝ × ℝ → ℂ → ℝ := fun y => (CircleWord.reciprocal y.1 y.2 (p.exteriorSeed K).ρ).harmonic (p.exteriorSeed K).q ((p.exteriorSeed K).C + (p.exteriorSeed K).P)
  have hG : Given Q F' (d.chart j) fun z => gffLaw dWin (M z.2) := by
    refine given_mark (by show 0 < K; linarith [hp.1]) (Z := d.Z j) (S.giv j) r3 (ae_of_all _ fun x => rfl) ?_
    filter_upwards [hac.ae_le hch] with x hx
    refine N34_5Fin.mem_rcp ?_
    have h1 := (hx.1.2.1.2.2 (d.s j x) (mem_univ _)).1
    show (_ + _) - (_ + _) ∈ _
    rwa [add_sub_add_right_eq_sub]
  have hM : ∀ y, properData dWin (M y) := fun y => by
    have h0 := N26_4Fin.disk_data
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_⟩
    rw [pD]; exact N21_1.harmonic_harmonic _ _ _
  have hUm : AEMeasurable U Q := (N2_3.measurable_wdec.comp_aemeasurable (N34_5Fin.Recovers.meas r1)).congr (ae_of_all _ fun x => N2_3.wdec_wcode _)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ∀ n, Side → Fld (sO n) → RayPath, ∀ n s, Reads p (s.θ+π) (sB n) (sO n) (c₂ n s) ∧ ∀ φ, Ln p (sB n) (rayDecode (c₂ n s φ)) := by
    choose c₂ h using fun n => fun s : Side => exists_nice hg hq (s.θ+π) (s_ob n (b := .proper dWin 0) (sO_disk n))
    exact ⟨c₂, h⟩
  have hF : ∀ᵐ x ∂Q, normalizedDisk (U x) (d.s j x) ((d.e x).f (d.s j x)) := by filter_upwards [hac.ae_le hch] with x hx using hx.1.2.2.2.1 _
  have hX : ∀ᵐ x ∂Q, d.chart j x = pullAdd dWin (localCoord ((d.e x).f (d.s j x))) (tm p ((d.e x).f (d.s j x)) (d.s j x)) (-(d.field j x)) := by
    refine ae_of_all _ fun x => ?_
    show pullAdd _ _ _ _ = _
    congr 1
    funext u
    show (p.exteriorSeed K).a * _ + p.b * _ - (p.exteriorSeed K).σ * _ = _
    rw [ext_const hp |>.1, (ext_const hp).2]
    unfold tm; ring
  have key : ∀ᵐ x ∂Q, ∀ n, ∀ s : Side, insideCompactly (sO n) (U x) →
      On (dat (U x) (d.s j x) ((d.e x).f (d.s j x)) 0).E (rayDecode (c s (restrictField O (-(d.chart j x))))).tipLog (rayDecode (c₂ n s (restrictField (sO n) (d.field j x)))).tipLog
        ((rayDecode (c s (restrictField O (-(d.chart j x))))).exitTime V) ((rayDecode (c₂ n s (restrictField (sO n) (d.field j x)))).exitTime (sB n)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun s =>
      vis_on hg hq (hO 0) hV (fun _ _ h => s_ob n h) (hc s) (hl s) (hc₂ n s).1 (hc₂ n s).2 hUm (N34_5Fin.Recovers.meas r2) v2 hF hX hG hM
  have pl : ∀ᵐ x ∂Q, ∀ n, ∀ s : Side, ∀ k : ℤ, Same (LSet (c₂ n s) (sB n) (restrictField (sO n) (shift x.rep (k * p.r)))) (deck k '' range (originRay p (s.θ+π) x.rep).tipLog) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun s => hac.ae_le
      (plane_line hp (s_ob n (sO_disk n)) (fun m => s_ob n (sO_disk n)) (s_ob n (sO_top n)) (sB_ball n) (hc₂ n s).1 (hc₂ n s).2)
  have hfi : ∀ᵐ x ∂Q, ∀ s : Side, N29_7Fin.Fine (originRay p (s.θ+π) x.rep) := ae_all_iff.2 fun s => hac.ae_le (N40_4Fin.ae_fine_origin hp _)
  filter_upwards [key, pl, hF, hw, hfi, hac.ae_le S.drv, hac.ae_le (sl_ae hp)] with x x1 x2 x3 x4 x5 x6 x7 Z hZ s
  have h0 : (0:ℂ) ∈ points (U x) := by
    have h1 := (bij x3).mapsTo (show (0:ℂ) ∈ D from Metric.mem_ball_self one_pos)
    rwa [show localCoord ((d.e x).f (d.s j x)) 0 = 0 from congrArg value x3.2.1] at h1
  obtain ⟨n, hn⟩ := sO_low h0
  have hW : (d.tail j x).W = fun t => N45_1Fin.drv (d.e x).w (d.s j x) t + fullTurn * (d.turn j x) := by
    funext t; show (d.e x).w _ + (d.turn j x : ℝ) * fullTurn = _; rw [mul_comm fullTurn]; rfl
  have hA : AllGen (d.tail j x).W := by
    rw [hW]
    exact allGen_turn ((N45_1Fin.drives_pre x6.1.drv).allGen _) _
  have h1 := visit_det x6.1 (x7 _ x6.1.val x6.2.1) hW x4 hA hZ (m := 0) (x6.2.2 _) x3 s
  have hE := (dat_good (m := 0) x3 (by
    have h0 := N26_4Fin.disk_data
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩)).li (by rw [pD]; exact subset_rfl)
  have hneg : ∀ t ≤ (rayDecode (c s (restrictField O (-(d.chart j x))))).exitTime V, ((rayDecode (c s (restrictField O (-(d.chart j x))))).tipLog t).re < 0 :=
    fun t ht => (hl s _).neg (hO 0).zero hV ht
  have h2 := (on_same hE (hl s _).lin hneg ((hc₂ n s).2 _).lin (x1 n s hn)).symm
  have hfld : d.field j x = shift x.rep ((d.turn j x) * p.r) := by
    show shift (d.h x).rep ((d.pin j x : ℝ) * (p.exteriorSeed K).r) = _
    rw [S.fld, N46_3Fin.rep_back hr (N46_3Fin.ext_r hp), N46_3Fin.ext_r hp, S.pin]
  have h3 := x2 n s (d.turn j x)
  rw [← hfld] at h3
  have hwal : (wal s (wa p x.rep) (wc p x.rep)).pos = (originRay p (s.θ+π) x.rep).tipLog := by
    have h4 := N40_4Fin.wl_eq (x5 s)
    cases s
    · rw [side_left] at h4 ⊢; exact h4
    · rw [side_right] at h4 ⊢; exact h4
  rw [← hwal] at h3
  exact germ_of hE h1 (h2.trans h3) (by rintro _ ⟨t, ht, rfl⟩; exact hneg t ht)

end IGBlueprint.Lib.N72_0Fin.Vis
