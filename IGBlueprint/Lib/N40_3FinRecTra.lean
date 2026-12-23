import IGBlueprint.Lib.N40_3FinRecCut
import IGBlueprint.Lib.N40_3FinRecEnd
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N22_1FinExist
import IGBlueprint.Lib.N29_8PlaneFib

/-!
# Node 40.3: from fixed states to the run

`transfer`: let `Z` be a set of triples (state, disk pair), not necessarily measurable, which is null at every good state.
Then a measurable event on which the triple of a run lies in `Z` at a fixed time after the last change is null. So no
conditional law of the run is needed: the statement for a fixed state is enough.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {S : List (ℝ × ℤ)} {j : ℕ} {p : Seed} {K θ : ℝ}

/-! ### Codes of continuous functions -/

/-- A rational number near `t`. -/
def rq (t : ℝ) (n : ℕ) : ℚ := (⌊t * (n + 1)⌋ : ℚ) / (n + 1)

theorem tendsto_rq (t : ℝ) : Tendsto (fun n => ((rq t n : ℚ) : ℝ)) atTop (𝓝 t) := by
  have h : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have h1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · show t - 1 / ((n : ℝ) + 1) ≤ ((rq t n : ℚ) : ℝ)
    unfold rq; push_cast
    rw [le_div_iff₀ (h n), sub_mul, one_div_mul_cancel (h n).ne']
    linarith [Int.sub_one_lt_floor (t * ((n : ℝ) + 1))]
  · show ((rq t n : ℚ) : ℝ) ≤ t
    unfold rq; push_cast
    rw [div_le_iff₀ (h n)]
    exact Int.floor_le _

/-- The function with given values at the rational numbers. -/
def dq (f : ℚ → ℝ) (t : ℝ) : ℝ := limsup (fun n => f (rq t n)) atTop

theorem measurable_dq : Measurable dq :=
  Measurable.of_eval fun _ => Measurable.limsup fun _ => measurable_pi_apply _

theorem dq_eq {u : ℝ → ℝ} (h : Continuous u) : dq (fun q => u q) = u :=
  funext fun t => ((h.tendsto t).comp (tendsto_rq t)).limsup_eq

/-! ### Codes of the triples -/

abbrev Tcd := ((ℚ → ℝ) × (ℚ → ℝ) × ℝ × ℝ × (ℕ → ℝ)) × (N21_1Pair.RadialCode × DiskField)

/-- The state without the list of the earlier changes. -/
def st0 (y : St) : St := (y.1, y.2.1, y.2.2.1, [], y.2.2.2.2)

def tco (z : St × DiskPair) : Tcd :=
  ((fun q => z.1.1 q, fun q => z.1.2.1 q, z.1.2.2.1, z.1.2.2.2.2.w, fun i => pl z.1.2.2.2.2 i), N24_2Fin.pc z.2)

def tde (S : List (ℝ × ℤ)) (c : Tcd) : St × DiskPair :=
  ((dq c.1.1, dq c.1.2.1, c.1.2.2.1, [], wd S c.1.2.2.2.1 c.1.2.2.2.2), N24_2Fin.pd c.2)

theorem measurable_tco : Measurable tco := by
  have hw : Measurable fun z : St × DiskPair => z.1.2.2.2.2 := measurable_fst.snd.snd.snd.snd
  have h1 : Measurable fun z : St × DiskPair => fun q : ℚ => z.1.1 q :=
    Measurable.of_eval fun q => measurable_eval_real measurable_fst.fst _
  have h2 : Measurable fun z : St × DiskPair => fun q : ℚ => z.1.2.1 q :=
    Measurable.of_eval fun q => measurable_eval_real measurable_fst.snd.fst _
  have h3 : Measurable fun z : St × DiskPair => z.1.2.2.2.2.w := RMk.measurable_cw.comp hw
  have h4 : Measurable fun z : St × DiskPair => fun i => pl z.1.2.2.2.2 i :=
    Measurable.of_eval fun i => (measurable_pl i).comp hw
  exact (h1.prodMk (h2.prodMk (measurable_fst.snd.snd.fst.prodMk (h3.prodMk h4)))).prodMk
    (N24_2Fin.measurable_pc.comp measurable_snd)

theorem measurable_tde : Measurable (tde S) := by
  have h1 : Measurable fun c : Tcd => wd S c.1.2.2.2.1 c.1.2.2.2.2 :=
    measurable_wdS S measurable_fst.snd.snd.snd.fst fun i => measurable_eval_nat i
  exact ((measurable_dq.comp measurable_fst.fst).prodMk ((measurable_dq.comp measurable_fst.snd.fst).prodMk
    (measurable_fst.snd.snd.fst.prodMk (measurable_const.prodMk h1)))).prodMk
    (N24_2Fin.measurable_pd.comp measurable_snd)
where measurable_eval_nat (i : ℕ) : Measurable fun c : Tcd => c.1.2.2.2.2 i :=
  (measurable_pi_apply i).comp measurable_fst.snd.snd.snd.snd

theorem tde_tco {z : St × DiskPair} (h1 : Continuous z.1.1) (h2 : Continuous z.1.2.1) (h3 : shape z.1.2.2.2.2 = S)
    (h4 : z.2.1 ∈ N21_3.Cset) : tde S (tco z) = (st0 z.1, z.2) := by
  refine Prod.ext (Prod.ext (dq_eq h1) (Prod.ext (dq_eq h2) (Prod.ext rfl (Prod.ext rfl ?_)))) (N24_2Fin.pd_pc h4)
  exact (eq_wd h3).symm

theorem Held.st0 {y : St} {e : PlaneRay} (h : Held S j y e) : Held S j (st0 y) e :=
  ⟨h.gen, h.nice, h.U, h.X, h.w, h.v, h.ord, h.shp⟩

theorem Held.cont_U {y : St} {e : PlaneRay} (h : Held S j y e) : Continuous y.1 := by
  have h1 := (N20_0.continuous_of_generated h.gen).1
  rw [show y.1 = fun t => e.U (min t y.2.2.1) from funext h.U]
  exact h1.comp (continuous_id.min continuous_const)

theorem Held.cont_X {y : St} {e : PlaneRay} (h : Held S j y e) (he : Continuous e.X) : Continuous y.2.1 := by
  rw [show y.2.1 = fun t => e.X (min t y.2.2.1) from funext h.X]
  exact he.comp (continuous_id.min continuous_const)

theorem stdAe_wp (hr : 0 < p.r) {P : Measure (WPField p.r)} : StdAe P :=
  ⟨PlaneField, inferInstance, inferInstance, fun x => x.rep, reduceField p.r, N21_2.measurable_rep hr,
    N22_1Fin.measurable_reduceField _, .of_forall fun x => N21_2Fin.reduce_rep hr x⟩

/-- The triple of a pair at the time `v` after it. -/
def trip (F : CircleWord → DiskField → Radial) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (v : St → ℝ≥0) (x : St × DiskField) :
    St × DiskPair := (ctS S j (v x.1) x.1 (radC (rd F x)), ctD p (v x.1) (rd F x, x.2))

theorem measurable_trip {F : CircleWord → DiskField → Radial} (hF : Choice p F) {v : St → ℝ≥0} (hv : Measurable v) :
    Measurable (trip F p S j v) := by
  have h1 : Measurable fun x : St × DiskField => (x.1, ((rd F x, x.2) : DiskPair)) :=
    measurable_fst.prodMk ((measurable_rawF hF).prodMk measurable_snd)
  exact ((measurable_ctS hv).comp h1).prodMk ((measurable_ctD hv).comp h1)

/-- **From fixed states to the run.** -/
theorem transfer (hp : p.sector K) {F : CircleWord → DiskField → Radial} (hF : Choice p F) (W : End p (WPField p.r))
    (hW : ∀ N, Nul p W.S W.j N → ∀ᵐ x ∂wpField p.r, W.X x ∉ N) {v : St → ℝ≥0} (hv : Measurable v) {Z : Set (St × DiskPair)}
    (hZ : ∀ y, GoodSt W.S W.j y → ∀ᵐ x ∂dlaw p y.2.2.2.2, (y, x) ∉ Z) {A : Set (WPField p.r)} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂wpField p.r, x ∈ A → (st0 (trip F p W.S W.j v (W.X x)).1, (trip F p W.S W.j v (W.X x)).2) ∈ Z ∧
      tde W.S (tco (trip F p W.S W.j v (W.X x))) =
        (st0 (trip F p W.S W.j v (W.X x)).1, (trip F p W.S W.j v (W.X x)).2)) :
    ∀ᵐ x ∂wpField p.r, x ∉ A := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hpr : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  set μ := (wpField p.r).restrict A with hμ
  set T : WPField p.r → St × DiskPair := fun x => trip F p W.S W.j v (W.X x) with hT
  have mT : Measurable T := (measurable_trip hF hv).comp W.mX
  have hf : Measurable fun x => tco (T x) := measurable_tco.comp mT
  have h1 : ∀ᵐ x ∂μ, tde W.S (tco (T x)) ∈ Z := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae h] with x h2 h3
    obtain ⟨h4, h5⟩ := h3 h2
    rw [h5]; exact h4
  have h2 : ∀ᵐ c ∂μ.map (fun x => tco (T x)), tde W.S c ∈ Z :=
    N27_3Fin.ae_map_std (stdAe_wp hr) hf.aemeasurable h1
  -- a measurable part of `Z`
  set ν := μ.map fun x => tco (T x) with hν
  set N := toMeasurable ν {c | ¬ tde W.S c ∈ Z} with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h2
  have hNZ : ∀ c ∉ N, tde W.S c ∈ Z := fun c hc => by
    by_contra h3; exact hc (subset_toMeasurable _ _ h3)
  have hM : Nul3 p W.S W.j (tco ⁻¹' Nᶜ) := by
    refine ⟨measurable_tco mN.compl, fun y ⟨e, hy⟩ => ?_⟩
    have ho : y.2.2.2.2.ordered := hy.ord
    have hj := W.stage.shp.lt
    filter_upwards [hZ (st0 y) ⟨e, Held.st0 hy⟩, ae_dlaw_fst hp.2.2.1.1 ho (W.stage.ae_from hp hy.shp ho)] with x h3 h4 h5
    have h6 := hNZ _ h5
    have hg := hy.glue hj h4
    rw [tde_tco (Held.cont_U hy) (Held.cont_X hg (hy.glued_cont hj h4).2.2) hy.shp h4.reg.cont] at h6
    exact h3 h6
  have h3 := hW _ (read_null hF hp W.stage (cut_null hp W.stage hv hM))
  have h4 : ν Nᶜ = 0 := by
    rw [hν, Measure.map_apply hf mN.compl]
    have h5 : ∀ᵐ x ∂μ, tco (T x) ∈ N := ae_restrict_of_ae (h3.mono fun x hx => by
      by_contra h5
      exact hx h5)
    exact ae_iff.1 h5
  have h5 : μ univ = 0 := by
    have h6 : ν univ = 0 := by
      rw [← union_compl_self N]; exact measure_union_null hN0 h4
    rwa [hν, Measure.map_apply hf .univ, preimage_univ] at h6
  rw [hμ, Measure.restrict_apply_univ] at h5
  exact measure_eq_zero_iff_ae_notMem.1 h5

end IGBlueprint.Lib.N40_3Fin
