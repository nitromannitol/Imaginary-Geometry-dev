import IGBlueprint.Lib.N79_1FchCgr
import IGBlueprint.Lib.N79_1FchTxt
import IGBlueprint.Lib.N79_1FstSta
import IGBlueprint.Lib.N79_1RecChart
import IGBlueprint.Lib.N79_1ForLoc
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 79.1, second line: the fibre over the record of the stub

`ae_fine`: for a FIXED chart and almost every free field `b` of the disc, all the turned and raised fields made from `b` move with the chart and allow the change of the seeds.
`rd`: a Polish reading of the record of the stub and of the reduced field; it sees the chart, the turn and the reduced field (`rd_stub`, `chart_of_rat`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N79_1Fst (turnF stub)
open IGBlueprint.Lib.N79_1For (seedPts chart_diff)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N40_2Rep (redD)

/-- What is asked of one field for one chart. -/
def Fine (q s : ℝ) (Ω : Set ℂ) (Z Z₁ : ℕ → ℂ) (f : ℂ → ℂ) (φ : DiskField) : Prop :=
  Moves q s f Z₁ φ ∧ ∀ W : Angle, AllGen W → ∀ t : ℝ≥0, 0 < t → radialTip W t ∈ Ω → Clause q s (D \ {0}) Z₁ W φ t → Clause q s Ω Z W φ t

theorem ae_fine (hsw : SeedSwapStep) {q : ℝ} (hq : flowing q) (s : ℝ) {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (D \ {0})) (hfi : InjOn f (D \ {0}))
    (hf0 : ∀ u ∈ D \ {0}, f u ≠ 0) (Z₁ Z : ℕ → ℂ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (hZ : Ω ⊆ closure (range Z ∩ Ω)) {M : ℂ → ℝ}
    (hM : Harmonic (points dWin) M) (σ c : ℝ) (d : ℤ → ℝ) : ∀ᵐ b ∂gffLaw dWin M, ∀ m : ℤ, Fine q s Ω Z Z₁ f (turnF σ (d m) (b, c)) := by
  refine ae_all_iff.2 fun m => ?_
  have hpg := (IGBlueprint.n28_3 q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  have hm : Measurable fun b : DiskField => turnF σ (d m) (b, c) := (N79_1Fst.measurable_turnF σ (d m)).comp (measurable_id.prodMk measurable_const)
  have hMc : ContinuousOn M (points dWin) := fun z hz => (hM z hz).1.continuousAt.continuousWithinAt
  have hM' : Harmonic (points dWin) fun z => M (cis c * z) + d m + c * σ := fun z hz =>
    ((N4_1.harmonicAt_comp (f := fun z => cis c * z) (hM _ ((N36_2Fin.Rad.bij_turn c).2.mapsTo hz)) (by fun_prop)).add
      (InnerProductSpace.harmonicAt_const _)).add (InnerProductSpace.harmonicAt_const _)
  refine ae_of_ae_map (p := fun φ => Fine q s Ω Z Z₁ f φ) hm.aemeasurable ?_
  rw [N79_1Fst.map_turnF hMc]
  filter_upwards [N79_1DiskCharts.ae_chartsIn_piece hq hpg s hfd hfi hf0 Z₁ hM', hsw q hq s _ hM' Z₁ Z Ω hΩ hΩD hZ] with φ h1 h2
  exact ⟨h1, h2⟩

/-! ### The reading -/

/-- The turn, read from the record. -/
def rv (v : ℝ) (z : ExteriorRecord) : ℝ := RMk.headV z.2.2 - v

/-- The values of the chart at the rational points, the turn, and the reduced field. -/
def rd {r : ℝ} (v : ℝ) (Φ : ExteriorRecord × ℂ → ℂ) (z : ExteriorRecord × ModField punctured r) : (ℚ × ℚ → ℂ) × ℝ × ModField punctured r :=
  (fun j => Φ (z.1, cis (rv v z.1) * ratC j), rv v z.1, z.2)

theorem measurable_rv (v : ℝ) : Measurable (rv v) := (RMk.measurable_headV.comp measurable_snd.snd).sub_const v

theorem measurable_rd {r : ℝ} (v : ℝ) {Φ : ExteriorRecord × ℂ → ℂ} (hΦ : Measurable Φ) : Measurable (rd (r := r) v Φ) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have h1 : Measurable fun z : ExteriorRecord × ModField punctured r => rv v z.1 := (measurable_rv v).comp measurable_fst
  exact (Measurable.of_eval fun j => hΦ.comp (measurable_fst.prodMk ((hcis.measurable.comp h1).mul_const _))).prodMk (h1.prodMk measurable_snd)

variable {p : PairParameters}

/-- **The reading of the stub.** -/
theorem rd_stub {v : ℝ} {k : Smp p} (hc : (one p k).canonical) {Φ : ExteriorRecord × ℂ → ℂ}
    (hΦ : ∀ (ρ : ℝ) (a : PlaneRay), a.canonical → (fun u => Φ (a.record ρ 1, u)) = (D \ {0}).indicator (localCoord (a.inv 1))) {r : ℝ} (y : ModField punctured r) :
    rd v Φ (stub p k, y) = (fun j => (D \ {0}).indicator (chart p v k) (ratC j), rot p v k, y) := by
  have e1 : rv v (stub p k) = rot p v k := rfl
  unfold rd
  simp only [e1]
  refine Prod.ext (funext fun j => ?_) rfl
  show Φ (stub p k, cis (rot p v k) * ratC j) = (D \ {0}).indicator (chart p v k) (ratC j)
  have e2 : Φ (stub p k, cis (rot p v k) * ratC j) = (D \ {0}).indicator (localCoord ((one p k).inv 1)) (cis (rot p v k) * ratC j) :=
    congrFun (hΦ (ps p).ρ (one p k) hc) _
  have hc0 : cis (rot p v k) ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖cis (rot p v k) * ratC j‖ = ‖ratC j‖ := by
    rw [norm_mul, show ‖cis (rot p v k)‖ = 1 by unfold cis; exact Complex.norm_exp_ofReal_mul_I _, one_mul]
  have hmem : cis (rot p v k) * ratC j ∈ D \ {0} ↔ ratC j ∈ D \ {0} := by
    show (cis (rot p v k) * ratC j ∈ ball (0 : ℂ) 1 ∧ ¬cis (rot p v k) * ratC j = 0) ↔ (ratC j ∈ ball (0 : ℂ) 1 ∧ ¬ratC j = 0)
    rw [mem_ball_zero_iff, mem_ball_zero_iff, hn, mul_eq_zero, or_iff_right hc0]
  rw [e2]
  by_cases h : ratC j ∈ D \ {0}
  · rw [indicator_of_mem h, indicator_of_mem (hmem.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hmem.1 h')]

theorem dense_ratC : DenseRange ratC := fun u => Metric.mem_closure_range_iff.2 fun ε hε => by
  obtain ⟨c, hc⟩ := N79_1ForP.exists_ratC u hε
  exact ⟨c, by first | exact hc | (rw [dist_comm]; exact hc)⟩

/-- Two functions which are continuous on the punctured disc and agree at its rational points agree on it. -/
theorem chart_of_rat {f g : ℂ → ℂ} (hf : ContinuousOn f (D \ {0})) (hg : ContinuousOn g (D \ {0}))
    (h : (fun j => (D \ {0}).indicator f (ratC j)) = fun j => (D \ {0}).indicator g (ratC j)) : EqOn f g (D \ {0}) := by
  have hU : IsOpen (D \ {0} : Set ℂ) := (show IsOpen D from isOpen_ball).sdiff isClosed_singleton
  refine EqOn.of_subset_closure (s := (D \ {0}) ∩ range ratC) ?_ hf hg inter_subset_left (dense_ratC.open_subset_closure_inter hU)
  rintro _ ⟨hu, j, rfl⟩
  have h1 := congrFun h j
  simpa only [indicator_of_mem hu] using h1

/-- **The field of the second line is, off 0, a turned and raised field of the fibre.** -/
theorem off_of_matches (hp : p.good) {v : ℝ} {k : Smp p} (hg : (one p k).generated) {φ : DiskField} (hM : Matches p v k φ) {b : DiskField}
    (hb : redD (ps p) b = (one p k).rechart (ps p) 1 k) : ∃ m : ℤ, Off φ (turnF ((ps p).r / (2 * π)) (p.d + m * (ps p).r) (b, rot p v k)) := by
  obtain ⟨φ₀, rfl, h2⟩ := hM
  have h3 := N79_1Fst.rechart_raise hg (ps_good hp) 1 p.d k hb
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 (h3.trans h2.symm : reduceField (ps p).r (restrictField punctured (shift b p.d)) = _)
  refine ⟨m, ?_⟩
  have h4 : restrictField punctured φ₀ = restrictField punctured (shift b (p.d + m * (ps p).r)) := by
    rw [hm, ← N40_2Rep.restrict_shift', N25_2Pin.shift_shift]
  have h5 := turn_off h4 (rot p v k) (rot p v k * (ps p).r / (2 * π))
  rwa [mul_div_assoc] at h5 ⊢

end IGBlueprint.Lib.N79_1Fch
