import IGBlueprint.Lib.N59_1FinTrkSta
import IGBlueprint.Lib.N62_8FinDetArr
import IGBlueprint.Lib.N47_3FinHat

/-!
# Node 72.6, `WalkStep`: the stages of a walk for a general plan

`seg_part`: the piece of a strand up to a time is a piece of its path. `Leg`: on the times `[T, T']` the walk is the image of a piece of the path of a tested strand under
the chart of the complement of its past. `leg_of`: a flow stage is a leg. `line_of`: a line stage runs on the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N59_1Fin (View Slit Chart Tested LaunchE Param)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier StageGood stand)
open QuantumZipper (Hbar)

/-- **The piece of a strand up to a time is a piece of its path.** -/
theorem seg_part {v : Word} {X : Stage} (hX : Reg v X) (hl : 0 < X.life) {T : ℝ≥0} (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ X.life) :
    ∃ r₁ ∈ Ioc (0 : ℝ) 1, X.segment T = X.path.part 0 r₁ := by
  rcases hTl.lt_or_eq with h | h
  · obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
    obtain ⟨r₁, hr₁, e⟩ := R.surj T h
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hr0 : 0 < r₁ := hr₁.1.lt_of_ne fun e' => by rw [← e', R.zero] at e; exact hT.ne e
    have hg := hX.geo hT hTl
    have h2 : (X.segment T).Nontrivial := by
      refine ⟨_, mem_segment hX T (r := 0) bot_le, _, mem_segment hX T (r := T) le_rfl, fun e => ?_⟩
      exact hT.ne (hX.inj hTl (by simp) (OnePoint.coe_injective e).symm).symm
    refine ⟨r₁, ⟨hr0, hr₁.2.le⟩, ?_⟩
    rw [← N1_1.part_zero_one (X.segment T)]
    refine N59_1Fin.arc_eq (hg.simple h2) (N59_1Fin.reg_simple hX hl) le_rfl one_pos le_rfl le_rfl hr0 hr₁.2.le
      (show (X.segment T).start = X.path.start from hg.start.trans (N4_3Start.path_start hX.gen).symm) ?_
    change (X.segment T).trace = _
    ext p; constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := segment_pt hX T hp
      obtain ⟨r, hr, rfl⟩ := R.surj u ((ENNReal.coe_le_coe.2 hu).trans_lt h)
      refine ⟨r, ⟨hr.1, ?_⟩, hrun r hr⟩
      by_contra hc
      have := R.mono hr₁ hr (not_le.1 hc)
      rw [e] at this; exact absurd hu (not_le.2 this)
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hr₁.2⟩
      rw [hrun r hrI]
      exact mem_segment hX T (by rw [← e]; exact R.mono.monotoneOn hrI hr₁ hr.2)
  · refine ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
    have h1 : X.life < ⊤ := by rw [← h]; exact ENNReal.coe_lt_top
    rw [N1_1.part_zero_one, N59_1Fin.path_seg hX hl h1, ← h, ENNReal.toNNReal_coe]

/-- **A leg.** On `[T, T']` the walk `R` is the image of the path of the strand `X` up to `r₁`, with the clock `ζ`, under the chart `f` of the complement of its past. -/
structure Leg (k : ℝ) (C S₀ : Set Sample) (h : HField) (R : Curve) (i : BoundaryTurn) (T T' : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (X : Stage) (w : Word) (r₁ : ℝ)
    (ζ : ℝ → ℝ) : Prop where
  tame : ∀ e, FarTame e f θ
  slit : Slit 0 {z | pt z ∈ (R.part 0 T).trace} (f 0) f θ
  good : StageGood k S₀ w X (shift (coordField hWin f θ (chi k) h) (i.θ * chi k))
  test : Tested k C w X (shift (coordField hWin f θ (chi k) h) (i.θ * chi k))
  zero_le : 0 ≤ T
  le_one : T' ≤ 1
  mem : r₁ ∈ Ioc (0 : ℝ) 1
  cont : ContinuousOn ζ (Icc 0 r₁)
  mono : StrictMonoOn ζ (Icc 0 r₁)
  zero : ζ 0 = T
  one : ζ r₁ = T'
  run : ∀ r ∈ Icc 0 r₁, r < 1 → R.run (ζ r) = pt (f (stand X r))

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C S₀ : Set Sample} {E : Set (Word × (Stage × HField))} {R : Curve} {n : ℕ} {T' : ℝ} {i : BoundaryTurn}

/-- The stages of the program. -/
abbrev stg (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (n : ℕ) : Outward := Outward.atStage k b u h n

theorem views (P : Path k b u h) (n : ℕ) : ∃ f θ, View k id (stg k b u h n) h f θ := by
  induction n with
  | zero =>
    refine ⟨_, _, ⟨fun z _ => ?_, N59_1Fin.plate_add 0, N59_1Fin.tame_add 0, ?_⟩⟩
    · rfl
    · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = coordField hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (chi k) h
      unfold coordField
      simp only [mul_zero]
  | succ n ih =>
    obtain ⟨f, θ, h1⟩ := ih
    rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n]
    exact N59_1Fin.view_step (P.launch n) h1

/-- **The walk is cut at the start of a stage** which goes along the curve `Q`. -/
theorem cut_at (P : Path k b u h) (hR : R.Simple) (hd : (stg k b u h n).state.done = false) (h0 : 0 ≤ T') (h1 : T' ≤ 1)
    (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') {Q : Curve}
    (hP : (stg k b u h (n + 1)).state.past = (stg k b u h n).state.past.join (Q.map (stg k b u h n).state.chart))
    (hQs : Q.trace ⊆ closure half) (hQ0 : Q.start = pt 0) (hQi : Q.Simple)
    (hexp : ∀ σ : Side, ∀ x ∈ σ.ray, realPt x ∈ Q.trace → (stg k b u h n).state.chart (realPt x) ∉ (stg k b u h n).state.past.trace) :
    ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T ∧ Q.map (stg k b u h n).state.chart = R.part T T' ∧
      InjOn (stg k b u h n).state.chart Q.trace := by
  have hg := ((P.st n).live hd).1.geo
  have hinj : InjOn (stg k b u h n).state.chart Q.trace := hg.inj_seen.mono (Geo.seen_of hQs hexp)
  obtain ⟨d1, d2, d3⟩ := N7_3Fin.map_facts hQs hg.cont
  obtain ⟨T, hT0, hT1, hT2⟩ := N59_1Fin.split hR h0 h1 (hT.symm.trans hP) (by rw [d1, hQ0, ← hg.tip]) hg.simple fun e => by
    rw [d1, d2] at e
    exact zero_ne_one (hQi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (hinj (N15_8Fin.start_mem Q) (N15_8Fin.finish_mem Q) e))
  exact ⟨T, hT0, hT1, hT2, hinj⟩

/-- A constant piece at the end is invisible. -/
theorem join_const (c : Curve) : c.join (Curve.const c.finish) = c := by
  have e : Curve.ofFun c.run = c := by
    rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]
  have h1 : c.join (Curve.const c.finish) = Curve.ofFun (c.run ∘ fun t : ℝ => min 1 (2 * t)) := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [h, ite_true, Function.comp_apply]
      rw [min_eq_right (by linarith)]
    · simp only [h, ite_false, Function.comp_apply]
      have h2 : (Curve.const c.finish).run (2 * u - 1) ∈ (Curve.const c.finish).trace := ⟨_, ⟨by linarith, by linarith [u.2.2]⟩, rfl⟩
      rw [DefectA06.trace_const] at h2
      rw [show (Curve.const c.finish).run (2 * u - 1) = c.finish from h2, min_eq_left (by linarith)]
      rfl
  rw [h1, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run c).continuousOn
    (fun u hu => ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩)
    (by fun_prop) (fun a _ b _ hab => min_le_min_left _ (by linarith)) (by norm_num) (by norm_num), e]

theorem const_map (p : Sph) (f : SphereMap) : (Curve.const p).map f = Curve.const (f p) := by
  refine N17_2Chart.ofFun_congr fun u => ?_
  have h2 : (Curve.const p).run u ∈ (Curve.const p).trace := ⟨_, u.2, rfl⟩
  rw [DefectA06.trace_const] at h2
  exact congrArg f h2

/-- **A flow stage is a leg.** -/
theorem leg_of (hk : flowing k) (P : Path k b u h) (hE : LaunchE k E u (stg k b u h n)) (hG : ∀ p ∈ E, StageGood k S₀ p.1 p.2.1 p.2.2)
    (hTst : ∀ p ∈ E, Tested k C p.1 p.2.1 p.2.2) (hR : R.Simple) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i)
    (hr : (stg k b u h n).state.runs k i.θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') :
    (stg k b u h n).state.past = R.part 0 T' ∨ ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T ∧
      ∃ f θ X w r₁ ζ, Leg k C S₀ h R i T T' f θ X w r₁ ζ := by
  set c := stg k b u h n with hc
  have hdone : c.state.done = false := hr.1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := ((P.st n).live hdone).1
  change Fit k b u c.state.chart c.state.past c.state.w c.state.last at hfit
  have hg := hfit.geo
  have hs := (P.launch n i hi hr).ok
  change StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ) at hs
  set X := c.state.strand k i.θ with hX
  have hreg := hs.reg
  -- the piece
  obtain ⟨Q, hQ, hP⟩ : ∃ Q : Curve, ((Q = Curve.const (pt 0)) ∨ ∃ r₁ ∈ Ioc (0 : ℝ) 1, Q = X.path.part 0 r₁) ∧
      (stg k b u h (n + 1)).state.past = c.state.past.join (Q.map c.state.chart) := by
    rw [show stg k b u h (n + 1) = c.step k u from atStage_succ n, step_flow hd hi hr]
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · refine ⟨X.segment (ftime c k i).toNNReal, ?_, by rw [flow_fin ht]⟩
      rcases (bot_le : (0 : ℝ≥0) ≤ (ftime c k i).toNNReal).eq_or_lt with e | e
      · left
        rw [← e]
        show Curve.ofFun _ = Curve.ofFun _
        refine N17_2Chart.ofFun_congr fun u => ?_
        rw [show (((⊥ : ℝ≥0) : ℝ) * (u : ℝ)) = 0 by simp, Real.toNNReal_zero, hreg.gen.1.1]
      · exact Or.inr (seg_part hreg hs.pos e (by rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _))
    · exact ⟨X.path, Or.inr ⟨1, ⟨one_pos, le_rfl⟩, (N1_1.part_zero_one _).symm⟩, by rw [flow_top ht]⟩
  rcases hQ with hQ | ⟨r₁, hr₁, hQ⟩
  · left
    rw [← hT, hP, hQ]
    rw [const_map, hg.tip, join_const]
  right
  have hsim := N59_1Fin.reg_simple hreg hs.pos
  have hQt : Q.trace ⊆ X.path.trace := by
    rw [hQ, N47_3Fin.trace_part _ le_rfl hr₁.1.le hr₁.2]; exact image_mono (Icc_subset_Icc le_rfl hr₁.2)
  have hQs := hQt.trans (N4_1.trace_path_subset hreg.gen)
  have hQi : Q.Simple := by rw [hQ]; exact N59_1Fin.arc_simple hsim le_rfl hr₁.1 hr₁.2
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := cut_at P hR hdone h0 h1 hT hP hQs
    (by rw [hQ, N47_3Fin.run_part_zero]; exact N4_3Start.path_start hreg.gen) hQi fun σ x hx hm => by
      obtain ⟨u, hu, hx'⟩ := N62_8Fin.trace_time hreg.gen (hQt hm)
      exact hfit.exp_strand hk.1 hiu hs hu hx hx'
  change c.state.past = R.part 0 T at hT1
  refine ⟨T, hT0, hT1, ?_⟩
  obtain ⟨f, θ, hv⟩ := views P n
  have hlE := hE i hi hr
  rw [show (stg k b u h n).state.h = coordField hWin f θ (chi k) h from hv.fld] at hlE
  have hgd := hG _ hlE
  have hts := hTst _ hlE
  -- the clock
  have hr₁I : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr₁.1.le, hr₁.2⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hms : ∀ r ∈ Icc (0 : ℝ) 1, r * r₁ ∈ Icc 0 r₁ := fun r hr => ⟨mul_nonneg hr.1 hr₁.1.le, mul_le_of_le_one_left hr₁.1.le hr.2⟩
  have hmt : ∀ r ∈ Icc (0 : ℝ) 1, X.path.run (r * r₁) ∈ Q.trace := fun r hr => by
    rw [hQ, N47_3Fin.trace_part _ le_rfl hr₁.1.le hr₁.2]; exact ⟨_, hms r hr, rfl⟩
  have hQc : ContinuousOn c.state.chart Q.trace := hg.cont.mono hQs
  have htr : ∀ p ∈ Q.trace, c.state.chart p ∈ R.run '' Icc T T' := fun p hp => by
    rw [← N47_3Fin.trace_part R hT0.1 hT0.2.le h1, ← hT2, (N7_3Fin.map_facts hQs hg.cont).2.2]; exact ⟨p, hp, rfl⟩
  obtain ⟨φ, hφ⟩ := N59_1Fin.exists_param hR (γ := fun r => c.state.chart (X.path.run (r * r₁))) (a := T) (b := T')
    (hQc.comp ((N17_2Window.continuous_run X.path).comp (by fun_prop)).continuousOn hmt)
    (fun r hr r' hr' e => by
      have h2 := hsim (Icc_subset_Icc le_rfl hr₁.2 (hms r hr)) (Icc_subset_Icc le_rfl hr₁.2 (hms r' hr')) (hinj (hmt r hr) (hmt r' hr') e)
      exact mul_right_cancel₀ hr₁.1.ne' h2)
    (fun r hr => by obtain ⟨t, ht, e⟩ := htr _ (hmt r hr); exact ⟨t, Icc_subset_Icc hT0.1 h1 ht, e⟩) ⟨hT0.1, hT0.2.le.trans h1⟩ ⟨h0, h1⟩ hT0.2.le
    (by
      have h2 : (Q.map c.state.chart).start = R.run T := by rw [hT2]; exact N47_3Fin.run_part_zero ..
      rw [← h2, (N7_3Fin.map_facts hQs hg.cont).1, hQ, N47_3Fin.run_part_zero, zero_mul])
    (by
      have h2 : (Q.map c.state.chart).finish = R.run T' := by rw [hT2]; exact N47_3Fin.run_part_one ..
      rw [← h2, (N7_3Fin.map_facts hQs hg.cont).2.1, hQ, N47_3Fin.run_part_one, one_mul])
  have hdv : ∀ r ∈ Icc 0 r₁, r / r₁ ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨div_nonneg hr.1 hr₁.1.le, (div_le_one hr₁.1).2 hr.2⟩
  have hch : Chart 0 c.state.chart c.state.past f θ {z | pt z ∈ (R.part 0 T).trace} := by
    refine ⟨hg, fun z hz => ?_, hv.plate, hv.tame, fun z => ?_⟩
    · rw [hv.eq z hz, Complex.ofReal_zero]
      show c.state.chart (pt z) = _
      have := N42_1Fin.translate_zero; rw [Complex.ofReal_zero] at this; rw [this]; rfl
    · rw [Complex.ofReal_zero, sub_zero, hT1]; exact Iff.rfl
  refine ⟨f, θ, X, _, r₁, fun r => φ (r / r₁), hv.tame, hch.slit, hgd, hts, hT0.1, h1, hr₁, hφ.cont.comp (continuousOn_id.div_const r₁) hdv,
    fun r hr r' hr' h2 => hφ.mono (hdv r hr) (hdv r' hr') (div_lt_div_of_pos_right h2 hr₁.1), by simp only [zero_div]; exact hφ.zero,
    by simp only [div_self hr₁.1.ne']; exact hφ.one, fun r hr hr1 => ?_⟩
  have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr1⟩
  rw [hφ.run _ (hdv r hr), div_mul_cancel₀ _ hr₁.1.ne', N62_8Fin.stand_pt hgd hrI]
  exact (hv.eq _ (N62_8Fin.stand_up hgd hrI)).symm

end IGBlueprint.Lib.N72_6Fin
