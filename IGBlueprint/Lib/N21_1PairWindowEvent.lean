import IGBlueprint.Lib.N21_1PairChartCertificate
import IGBlueprint.Lib.N21_1PairMarkovGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.SW
open IGBlueprint.Lib.RadSew InteractingSLE.Sec7.RandRestart

/-- The countable family of clamp levels used by canonical pole windows. -/
def wordWindowPrm (x : ℝ) (k : ℤ) (n : ℕ) : Prm := ⟨1/((n:ℝ)+1)/4,x,k⟩

theorem wordWindowPrm_pos (x : ℝ) (k : ℤ) (n : ℕ) : 0<(wordWindowPrm x k n).ε := by
  simp only [wordWindowPrm]
  positivity

theorem wordWindowPrm_bound (x : ℝ) (k : ℤ) (n : ℕ) : 4*(wordWindowPrm x k n).ε≤π := by
  have h : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [wordWindowPrm]
  linarith [Real.pi_gt_three]

/-- Clearance is a Borel event on continuous driver paths. -/
theorem measurable_chart_clear {Ω : Type} {mΩ : MeasurableSpace Ω} {w : ℝ≥0 → Ω → ℝ}
    (hwm : ∀ t,Measurable (w t)) (hwc : ∀ ω,Continuous (w · ω))
    {p : Prm} (hε : 0<p.ε) (hεπ : p.ε<π) (T : ℝ≥0) :
    Measurable fun ω => ∀ r∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) r∈Icc (4*p.ε) (2*π-4*p.ε) := by
  let F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hw : StronglyAdapted F w := fun t => (hwm t).stronglyMeasurable
  have he (ω : Ω) : (∀ r∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) r∈Icc (4*p.ε) (2*π-4*p.ε)) ↔
      ∀ r : ℚ,Yt p w (min T (r:ℝ).toNNReal) ω∈Icc (4*p.ε) (2*π-4*p.ε) := by
    constructor
    · intro h r
      exact h _ ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.2 (min_le_left _ _)⟩
    · intro h r hr
      have hh : ∀ s : ℝ,Yt p w (min T s.toNNReal) ω∈Icc (4*p.ε) (2*π-4*p.ε) :=
        isClosed_property Rat.denseRange_cast (isClosed_Icc.preimage
          ((continuous_Yt hwc hε hεπ ω).comp (continuous_const.min continuous_real_toNNReal))) h
      have hs := hh r
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)] at hs
      simpa only [Yt,Real.coe_toNNReal _ hr.1] using hs
  rw [show (fun ω => ∀ r∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) r∈Icc (4*p.ε) (2*π-4*p.ε))=
    (fun ω => ∀ r : ℚ,Yt p w (min T (r:ℝ).toNNReal) ω∈Icc (4*p.ε) (2*π-4*p.ε)) from funext fun ω => propext (he ω)]
  exact Measurable.forall fun r => (measurable_mem.2 measurableSet_Icc).comp (measurable_Yt hw hwc hε hεπ _)

/-- A Borel certificate for a rational-time radial window. Its input is
first decoded to ensure continuous paths on every sample. -/
def wordWindowEvent (N : ℕ) (T : ℝ≥0) (x : ℝ) (r : Radial) : Prop :=
  let R := decodeRadial (encodeRadial r)
  let w : ℝ → ℝ := fun t => R.W t.toNNReal
  (T:ℝ≥0∞)<R.life → (∀ i : Fin N,AvoidsMod x (R.V i.val 0)) →
    ∀ k : ℤ,∀ n : ℕ,
      let p := wordWindowPrm x k n
      let y := x-R.W 0-2*π*k
      (∀ t∈Icc 0 (T:ℝ),Yp p.ε y w t∈Icc (4*p.ε) (2*π-4*p.ε)) →
      FinCond (fun t : ℝ≥0 => chD 1 p.ε y w T t) (ENNReal.ofReal (up 1 p.ε y w T))

theorem measurable_wordWindowEvent (N : ℕ) (T : ℝ≥0) (x : ℝ) : Measurable (wordWindowEvent N T x) := by
  let X : Radial → Radial := decodeRadial ∘ encodeRadial
  let w : ℝ≥0 → Radial → ℝ := fun t r => (X r).W t
  have hX : Measurable X := measurable_decodeRadial.comp measurable_encodeRadial
  have hwm (t : ℝ≥0) : Measurable (w t) := (IGBlueprint.Lib.RadTransfer.measurable_W t).comp hX
  have hwc (r : Radial) : Continuous (w · r) := (decodeRadial_continuous _).1
  have hl : Measurable (fun r : Radial => (T:ℝ≥0∞)<(X r).life) := measurableSet_setOfPred.1 (measurableSet_lt measurable_const (IGBlueprint.Lib.OneUnique.measurable_life.comp hX))
  have ha : Measurable (fun r : Radial => ∀ i : Fin N,AvoidsMod x ((X r).V i.val 0)) := by
    refine Measurable.forall fun i => ?_
    simp only [avoidsMod_iff_sin_ne]
    exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (Real.continuous_sin.measurable.comp
      ((measurable_const.sub ((IGBlueprint.Lib.RadTransfer.measurable_V i.val 0).comp hX)).div_const 2)) measurable_const)).not
  refine hl.imp (ha.imp (Measurable.forall fun k => Measurable.forall fun n => ?_))
  let p := wordWindowPrm x k n
  have hε := wordWindowPrm_pos x k n
  have hεπ : p.ε<π := by linarith [wordWindowPrm_bound x k n,Real.pi_pos]
  exact (measurable_chart_clear (p := p) hwm hwc hε hεπ T).imp
    (measurable_chart_finCond (p := p) hwm hwc hε hεπ T)

/-- A certified window gives the desired actual radial geometry,
including all possible choices of pole path. -/
theorem wordWindowEvent_traced {N : ℕ} {T : ℝ≥0} {x : ℝ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (h : wordWindowEvent N T x r)
    (hT : (T:ℝ≥0∞)<r.life) (ha : ∀ i : Fin N,AvoidsMod x (r.V i.val 0)) :
    WinTracedE r.W 0 T x := by
  apply winTracedE_of_canon hc.1 T.2
  intro k n hin
  let p := wordWindowPrm x k n
  let w : ℝ → ℝ := fun t => r.W t.toNNReal
  let y := x-r.W 0-2*π*k
  have he : wOf r.W 0=w := by funext t; simp [wOf,shiftW,w]
  have hε := wordWindowPrm_pos x k n
  have hεπ : p.ε<π := by linarith [wordWindowPrm_bound x k n,Real.pi_pos]
  have h4 : 4*p.ε=1/((n:ℝ)+1) := by simp only [p,wordWindowPrm];ring
  have h0 : w 0=r.W 0 := by simp [w]
  rw [he,h0] at hin ⊢
  have hin' : ∀ t∈Icc 0 (T:ℝ),Yp p.ε y w t∈Icc (4*p.ε) (2*π-4*p.ε) := by
    intro t ht
    rw [h4]
    exact hin t ht
  unfold wordWindowEvent at h
  simp only [decodeRadial_encode hc] at h
  have hfin := h hT ha k n hin'
  have hw := hc.1.comp continuous_real_toNNReal
  have hη := (finCond_real_trace_iff (chart_driver_continuous hw hε hεπ T.2)
    (chart_driver_zero hw hε hεπ T.2) (up_nonneg hw hε hεπ one_pos T.2)).1 hfin
  exact ⟨1,one_pos,hη⟩

end IGBlueprint.Lib.N21_1Pair
