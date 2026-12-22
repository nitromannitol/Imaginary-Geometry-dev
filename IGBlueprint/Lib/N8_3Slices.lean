import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N6_3Fix
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.CurveBorel

/-!
# Piece E3 of node 8.3: restarting at the first test time of a grid

`testSet` is the later live cut at a fixed time. It is determined by the past (a.e.) and, on
generating stages, stays true a little after a time at which it holds. If at every rational test
time the restarted path is near the two passive points with probability at most `ε`, then the
stages which have a rational test time and are near at every one of them have mass at most `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N6_1 IGBlueprint.Lib.StageMarkov

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ## The definitions -/

/-- The image at time `q` of the passive zero-weight site `A`. -/
def passR (A : ℝ) (c : Stage) (q : ℝ≥0) : ℝ := rightImg c.realDriver A q

/-- The image at time `q` of the passive zero-weight site `-A`. -/
def passL (A : ℝ) (c : Stage) (q : ℝ≥0) : ℝ := limg c.realDriver (-A) q

/-- The later live cut at time `q`: alive, the trace outside radius `4 B` since its first hit of
radius `√L`, passive width in `(b L / 3, 2 b L)` and both gaps more than `lam` times the width. -/
def testSet (B b lam A L : ℝ) (q : ℝ≥0) : Set Stage :=
  {c | (q : ℝ≥0∞) < c.life ∧
    (∃ s ≤ q, ‖c.η s‖ = Real.sqrt L ∧ (∀ u < s, ‖c.η u‖ < Real.sqrt L) ∧
      ∀ u, s ≤ u → u ≤ q → 4 * B < ‖c.η u‖) ∧
    b * L / 3 < passR A c q - passL A c q ∧ passR A c q - passL A c q < 2 * b * L ∧
    lam * (passR A c q - passL A c q) < passR A c q - c.W q ∧
    lam * (passR A c q - passL A c q) < c.W q - passL A c q}

/-- Curves which come within `r` of one of two real points. -/
def nearSet (r p m : ℝ) : Set Curve :=
  {γ | ∃ z ∈ γ.finiteTrace, ‖z - (p : ℂ)‖ ≤ r ∨ ‖z - (m : ℂ)‖ ≤ r}

/-! ## The event `near` is closed in the curve and the two points together -/

theorem isClosed_trace_graph : IsClosed {p : Sph × Curve | p.1 ∈ p.2.trace} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  rw [mem_setOf_eq, N17_2Ends.trace_eq_range]
  have hcl : IsClosed (range p.2.rep) := (isCompact_range p.2.rep.continuous).isClosed
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨d, hd, hdp⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (half_pos hε)
  rw [Prod.dist_eq, max_lt_iff] at hdp
  rw [mem_setOf_eq, N17_2Ends.trace_eq_range] at hd
  obtain ⟨s, hs⟩ := hd
  have hmc : matchCost d.2.rep p.2.rep < ε / 2 := by
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep, dist_comm]
    exact hdp.2
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hmc
  refine ⟨p.2.rep (e s), ⟨_, rfl⟩, ?_⟩
  have h1 : dist (d.2.rep s) (p.2.rep (e s)) < ε / 2 :=
    (CurveBorel.dist_le_sdist _ _).trans_lt
      ((CurveBorel.le_mc d.2.rep p.2.rep e s).trans_lt he)
  have h2 : dist p.1 (d.2.rep s) < ε / 2 := by rw [hs]; exact hdp.1
  calc dist p.1 (p.2.rep (e s)) ≤ dist p.1 (d.2.rep s) + dist (d.2.rep s) (p.2.rep (e s)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

theorem isClosed_near_graph (r : ℝ) :
    IsClosed {x : (ℝ × ℝ) × Curve | x.2 ∈ nearSet r x.1.1 x.1.2} := by
  set K : Set ℂ := Metric.closedBall 0 r with hK
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 r)
  have h1 : ∀ g : ℝ × ℝ → ℝ, Continuous g →
      IsClosed {x : (ℝ × ℝ) × Curve | ∃ s : K, pt ((g x.1 : ℂ) + s) ∈ x.2.trace} := by
    intro g hg
    have hc : IsClosed {y : ((ℝ × ℝ) × Curve) × K | pt ((g y.1.1 : ℂ) + y.2) ∈ y.1.2.trace} := by
      refine isClosed_trace_graph.preimage (f := fun y : ((ℝ × ℝ) × Curve) × K =>
        (pt ((g y.1.1 : ℂ) + y.2), y.1.2)) (Continuous.prodMk ?_ (by fun_prop))
      exact OnePoint.continuous_coe.comp
        ((Complex.continuous_ofReal.comp (hg.comp (by fun_prop))).add (by fun_prop))
    have h := isClosedMap_fst_of_compactSpace _ hc
    convert h using 1
    ext x
    simp
  have e : {x : (ℝ × ℝ) × Curve | x.2 ∈ nearSet r x.1.1 x.1.2} =
      {x | ∃ s : K, pt ((x.1.1 : ℂ) + s) ∈ x.2.trace} ∪
      {x | ∃ s : K, pt ((x.1.2 : ℂ) + s) ∈ x.2.trace} := by
    ext x
    constructor
    · rintro ⟨z, hz, h | h⟩
      · refine Or.inl ⟨⟨z - (x.1.1 : ℂ), by simpa [hK] using h⟩, ?_⟩
        show pt ((x.1.1 : ℂ) + (z - (x.1.1 : ℂ))) ∈ x.2.trace
        rw [add_sub_cancel]; exact hz
      · refine Or.inr ⟨⟨z - (x.1.2 : ℂ), by simpa [hK] using h⟩, ?_⟩
        show pt ((x.1.2 : ℂ) + (z - (x.1.2 : ℂ))) ∈ x.2.trace
        rw [add_sub_cancel]; exact hz
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · exact ⟨_, hs, Or.inl (by simp only [add_sub_cancel_left]; exact mem_closedBall_zero_iff.1 s.2)⟩
      · exact ⟨_, hs, Or.inr (by simp only [add_sub_cancel_left]; exact mem_closedBall_zero_iff.1 s.2)⟩
  rw [e]
  exact (h1 _ continuous_fst).union (h1 _ continuous_snd)

/-! ## The trace conditions as a set of paths -/

/-- Paths on `[0, t]` which reach radius `R`, and stay outside radius `r` after doing so. -/
def pathSet (t : ℝ≥0) (R r : ℝ) : Set C(Icc (0 : ℝ≥0) t, ℂ) :=
  {g | (∃ s, R ≤ ‖g s‖) ∧ ¬ ∃ p : Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t,
    p.1 ≤ p.2 ∧ R ≤ ‖g p.1‖ ∧ ‖g p.2‖ ≤ r}

theorem measurableSet_pathSet (t : ℝ≥0) (R r : ℝ) : MeasurableSet (pathSet t R r) := by
  have h1 : IsClosed {g : C(Icc (0 : ℝ≥0) t, ℂ) | ∃ s, R ≤ ‖g s‖} := by
    have hc : IsClosed {y : C(Icc (0 : ℝ≥0) t, ℂ) × Icc (0 : ℝ≥0) t | R ≤ ‖y.1 y.2‖} :=
      isClosed_le continuous_const (continuous_norm.comp continuous_eval)
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext g
    simp
  have h2 : IsClosed {g : C(Icc (0 : ℝ≥0) t, ℂ) | ∃ p : Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t,
      p.1 ≤ p.2 ∧ R ≤ ‖g p.1‖ ∧ ‖g p.2‖ ≤ r} := by
    have hc : IsClosed {y : C(Icc (0 : ℝ≥0) t, ℂ) × (Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t) |
        y.2.1 ≤ y.2.2 ∧ R ≤ ‖y.1 y.2.1‖ ∧ ‖y.1 y.2.2‖ ≤ r} := by
      have ha : IsClosed {y : C(Icc (0 : ℝ≥0) t, ℂ) × (Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t) |
          y.2.1 ≤ y.2.2} := isClosed_le (by fun_prop) (by fun_prop)
      have hb : IsClosed {y : C(Icc (0 : ℝ≥0) t, ℂ) × (Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t) |
          R ≤ ‖y.1 y.2.1‖} := isClosed_le continuous_const (continuous_norm.comp
            (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
      have hd : IsClosed {y : C(Icc (0 : ℝ≥0) t, ℂ) × (Icc (0 : ℝ≥0) t × Icc (0 : ℝ≥0) t) |
          ‖y.1 y.2.2‖ ≤ r} := isClosed_le (continuous_norm.comp
            (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
            continuous_const
      exact ha.inter (hb.inter hd)
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext g
    simp
  exact h1.measurableSet.inter h2.measurableSet.compl

/-- `pathSet` is the trace condition of `testSet`, for a continuous trace started at `0`. -/
theorem mem_pathSet {η : ℝ≥0 → ℂ} {t : ℝ≥0} {R r : ℝ} (hR : 0 < R) (h0 : η 0 = 0)
    (hc : Continuous η) (g : C(Icc (0 : ℝ≥0) t, ℂ)) (hg : ∀ u : Icc (0 : ℝ≥0) t, g u = η u) :
    g ∈ pathSet t R r ↔ ∃ s ≤ t, ‖η s‖ = R ∧ (∀ u < s, ‖η u‖ < R) ∧
      ∀ u, s ≤ u → u ≤ t → r < ‖η u‖ := by
  constructor
  · rintro ⟨⟨s₁, hs₁⟩, hbad⟩
    set S : Set ℝ≥0 := Icc 0 t ∩ {s | R ≤ ‖η s‖} with hS
    have hSc : IsCompact S := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_norm.comp hc))
    have hSne : S.Nonempty := ⟨s₁.1, s₁.2, by
      show R ≤ ‖η s₁.1‖
      rw [← hg s₁]; exact hs₁⟩
    obtain ⟨s, hsS, hmin⟩ := hSc.exists_isLeast hSne
    have hbefore : ∀ u < s, ‖η u‖ < R := fun u hu => by
      by_contra h
      exact absurd (hmin ⟨⟨zero_le, hu.le.trans hsS.1.2⟩, not_lt.1 h⟩) (not_le.2 hu)
    have heq : ‖η s‖ = R := by
      refine le_antisymm ?_ hsS.2
      by_contra h
      obtain ⟨u, hu, hue⟩ : R ∈ (fun u => ‖η u‖) '' Icc 0 s :=
        intermediate_value_Icc zero_le (continuous_norm.comp hc).continuousOn
          ⟨by simp [h0, hR.le], hsS.2⟩
      have hue' : ‖η u‖ = R := hue
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · exact absurd (hbefore u hlt) (by rw [hue']; exact lt_irrefl _)
      · exact h hue'.le
    refine ⟨s, hsS.1.2, heq, hbefore, fun u hsu hut => ?_⟩
    by_contra h
    refine hbad ⟨(⟨s, hsS.1⟩, ⟨u, zero_le, hut⟩), hsu, ?_, ?_⟩
    · rw [hg]; exact hsS.2
    · rw [hg]; exact not_lt.1 h
  · rintro ⟨s, hst, heq, hbefore, hafter⟩
    refine ⟨⟨⟨s, zero_le, hst⟩, by rw [hg]; exact heq.ge⟩, ?_⟩
    rintro ⟨⟨p, q⟩, hpq, hp, hq⟩
    rw [hg] at hp hq
    have hsp : s ≤ p.1 := by
      by_contra h
      exact absurd hp (not_le.2 (hbefore _ (not_le.1 h)))
    exact absurd hq (not_le.2 (hafter _ (hsp.trans hpq) q.2.2))

/-! ## The past-measurable version of `testSet` -/

section Past

variable (w : Word) (t : ℝ≥0)

/-- The driver frozen at `t`. -/
def frz (a : Stage) : ℝ≥0 → ℝ :=
  InteractingSLE.Restart.RetLeaf.frozenDrv (fun s (a : Stage) => a.W s) (fun a => a.life) t a

def regDrv (s : ℝ≥0) (a : Stage) : ℝ := StageLaw.reg (frz t a) s

def pR (A : ℝ) (a : Stage) : ℝ := rightImg (InteractingSLE.Bessel.realPath (regDrv t) a) A t

def pL (A : ℝ) (a : Stage) : ℝ := limg (InteractingSLE.Bessel.realPath (regDrv t) a) (-A) t

def pW (a : Stage) : ℝ := frz t a t

/-- The frozen trace on `[0, t]`. -/
def pTr (a : Stage) : C(Icc (0 : ℝ≥0) t, ℂ) :=
  ⟨fun u => N6_3.dTrace t (frz t a) u,
    (StageLaw.continuous_creg _).comp continuous_subtype_val⟩

/-- `testSet` read from the frozen driver. -/
def testD (B b lam A L : ℝ) : Set Stage :=
  {a | (t : ℝ≥0∞) < a.life ∧ pTr t a ∈ pathSet t (Real.sqrt L) (4 * B) ∧
    b * L / 3 < pR t A a - pL t A a ∧ pR t A a - pL t A a < 2 * b * L ∧
    lam * (pR t A a - pL t A a) < pR t A a - pW t a ∧
    lam * (pR t A a - pL t A a) < pW t a - pL t A a}

theorem measurable_frz_apply (s : ℝ≥0) : Measurable[N6_3.pastσ w t] fun a => frz t a s :=
  InteractingSLE.Restart.RetLeaf.measurable_frozenDrv_apply
    (W := fun s (a : Stage) => a.W s) (VL := fun i s (a : Stage) => a.toDrive.left w i s)
    (VR := fun j s (a : Stage) => a.toDrive.right w j s) (ζ := fun a => a.life) t s

theorem measurable_past_data (A : ℝ) :
    Measurable[N6_3.pastσ w t] (pR t A) ∧ Measurable[N6_3.pastσ w t] (pL t A) ∧
      Measurable[N6_3.pastσ w t] (pW t) := by
  let m : MeasurableSpace Stage := N6_3.pastσ w t
  have hm : m ≤ Stage.instMeasurableSpace := N6_3.past_le w t
  have hY : ∀ s, Measurable[m] (regDrv t s) := fun s =>
    (measurable_pi_apply s).comp (@StageLaw.measurable_reg Stage m (fun s a => frz t a s)
      (fun u => measurable_frz_apply w t u))
  have hYc : ∀ a, Continuous fun s => regDrv t s a := fun a => StageLaw.continuous_reg _
  set F : Filtration ℝ≥0 Stage.instMeasurableSpace := Filtration.const ℝ≥0 m hm
  refine ⟨?_, ?_, measurable_frz_apply w t t⟩
  · exact InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := F) (W := regDrv t) hY hYc A t
  · have := InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := F)
      (W := fun s a => -regDrv t s a) (fun s => (hY s).neg) (fun a => (hYc a).neg) (- -A) t
    unfold pL limg
    exact this.neg

theorem measurable_pTr :
    Measurable[N6_3.pastσ w t] (pTr t) := by
  let m : MeasurableSpace Stage := N6_3.pastσ w t
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h : Measurable[m] fun a => N6_3.dTrace t (frz t a) :=
    StageLaw.measurable_creg fun s =>
      (InteractingSLE.LP.measurable_traceAt (min s t)).comp
        (measurable_pi_iff.2 fun v => measurable_frz_apply w t v)
  exact (measurable_pi_apply (u.1 : ℝ≥0)).comp h

theorem pastMeasurable_testD (B b lam A L : ℝ) :
    PastMeasurable w t (testD t B b lam A L) := by
  obtain ⟨hR, hL, hW⟩ := measurable_past_data w t A
  have hlife : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life} :=
    InteractingSLE.Restart.RetLeaf.measurableSet_live_killedDrivingSigma
      (W := fun s (a : Stage) => a.W s) (VL := fun i s (a : Stage) => a.toDrive.left w i s)
      (VR := fun j s (a : Stage) => a.toDrive.right w j s) (ζ := fun a => a.life) t
  let m : MeasurableSpace Stage := N6_3.pastσ w t
  show MeasurableSet[m] _
  refine hlife.inter ((measurable_pTr w t (measurableSet_pathSet t _ _)).inter ?_)
  exact (measurableSet_lt measurable_const (hR.sub hL)).inter
    ((measurableSet_lt (hR.sub hL) measurable_const).inter
      ((measurableSet_lt ((hR.sub hL).const_mul lam) (hR.sub hW)).inter
        (measurableSet_lt ((hR.sub hL).const_mul lam) (hW.sub hL))))

end Past

/-! ## On generating stages -/

theorem gen_data {a : Stage} (ha : a ∈ N4_6Gen.Gen) :
    Continuous a.W ∧ a.W 0 = 0 ∧ Continuous a.η ∧ a.η 0 = 0 :=
  ⟨ha.1.1.1, ha.1.2.1, ha.1.1.2.2, ha.2.1.1⟩

theorem frz_eq {a : Stage} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    frz t a = fun s => a.W (min s t) := by
  funext s
  simp [frz, InteractingSLE.Restart.RetLeaf.frozenDrv, ht]

theorem mem_testD {a : Stage} (ha : a ∈ N4_6Gen.Gen) {t : ℝ≥0} {B b lam A L : ℝ} (hL : 0 < L) :
    (a ∈ testSet B b lam A L t ↔ a ∈ testD t B b lam A L) ∧
      ((t : ℝ≥0∞) < a.life → pR t A a = passR A a t ∧ pL t A a = passL A a t ∧ pW t a = a.W t) := by
  obtain ⟨hW, hW0, hη, hη0⟩ := gen_data ha
  have key : (t : ℝ≥0∞) < a.life →
      pR t A a = passR A a t ∧ pL t A a = passL A a t ∧ pW t a = a.W t ∧
        ∀ u : Icc (0 : ℝ≥0) t, pTr t a u = a.η u := by
    intro ht
    have hf : Continuous fun s => a.W (min s t) := hW.comp (by fun_prop)
    have hreg : ∀ s, regDrv t s a = a.W (min s t) := fun s => by
      rw [regDrv, frz_eq ht, StageLaw.reg_eq hf]
    have hpath : InteractingSLE.Bessel.realPath (regDrv t) a =
        fun s : ℝ => a.W (min s.toNNReal t) := by
      funext s
      exact hreg _
    have hcd : Continuous a.realDriver := hW.comp continuous_real_toNNReal
    have hag : ∀ r ∈ Icc (0 : ℝ) t, a.W (min r.toNNReal t) = a.realDriver r := fun r hr => by
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
      rfl
    refine ⟨?_, ?_, ?_, fun u => ?_⟩
    · rw [pR, hpath, passR]
      exact InteractingSLE.Supp8.GB6.rightImg_congr hcd t.2 hag
    · rw [pL, hpath, passL]
      exact limg_congr hcd t.2 hag _
    · show frz t a t = a.W t
      rw [frz_eq ht]
      exact congrArg a.W (min_self t)
    · have htr : (fun s => InteractingSLE.LP.traceAt (min s t) (frz t a)) =
          fun s => a.η (min s t) := by
        funext s
        have hst : ((min s t : ℝ≥0) : ℝ≥0∞) < a.life :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) ht
        rw [InteractingSLE.LP.traceAt_congr (w' := a.W) fun r hr => by
          rw [frz_eq ht]
          exact congrArg a.W (min_eq_left (hr.trans (min_le_right _ _)))]
        exact InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace ha.2.1 hW.continuousOn hW0 hst
      show N6_3.dTrace t (frz t a) u = a.η u
      have hcη : Continuous fun s => a.η (min s t) := hη.comp (by fun_prop)
      rw [N6_3.dTrace, htr, StageLaw.creg_eq hcη]
      exact congrArg a.η (min_eq_left u.2.2)
  refine ⟨?_, fun ht => ⟨(key ht).1, (key ht).2.1, (key ht).2.2.1⟩⟩
  have hR : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  constructor
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨e1, e2, e3, e4⟩ := key ht
    refine ⟨ht, (mem_pathSet hR hη0 hη _ e4).2 h1, ?_⟩
    rw [e1, e2, e3]
    exact h2
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨e1, e2, e3, e4⟩ := key ht
    refine ⟨ht, (mem_pathSet hR hη0 hη _ e4).1 h1, ?_⟩
    rw [e1, e2, e3] at h2
    exact h2

/-- A test time of a generating stage is followed by an interval of test times. -/
theorem testSet_right {a : Stage} (ha : a ∈ N4_6Gen.Gen) {t : ℝ≥0} {B b lam A L : ℝ}
    (h : a ∈ testSet B b lam A L t) : ∀ᶠ u in 𝓝[≥] t, a ∈ testSet B b lam A L u := by
  obtain ⟨hW, -, hη, -⟩ := gen_data ha
  have hlife' : ∀ᶠ u in 𝓝 t, ((u : ℝ≥0) : ℝ≥0∞) < a.life :=
    (ENNReal.continuous_coe.tendsto t).eventually (p := (· < a.life)) (Iio_mem_nhds h.1)
  have hcd : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨ht, ⟨s, hst, hs1, hs2, hs3⟩, h1, h2, h3, h4⟩ := h
  have hR : Continuous fun u : ℝ≥0 => passR A a u := continuous_rightImg_nn hcd A
  have hL : Continuous fun u : ℝ≥0 => passL A a u := continuous_limg_nn hcd (-A)
  have c1 : ∀ᶠ u in 𝓝 t, b * L / 3 < passR A a u - passL A a u :=
    (isOpen_lt continuous_const (hR.sub hL)).mem_nhds h1
  have c2 : ∀ᶠ u in 𝓝 t, passR A a u - passL A a u < 2 * b * L :=
    (isOpen_lt (hR.sub hL) continuous_const).mem_nhds h2
  have c3 : ∀ᶠ u in 𝓝 t, lam * (passR A a u - passL A a u) < passR A a u - a.W u :=
    (isOpen_lt (continuous_const.mul (hR.sub hL)) (hR.sub hW)).mem_nhds h3
  have c4 : ∀ᶠ u in 𝓝 t, lam * (passR A a u - passL A a u) < a.W u - passL A a u :=
    (isOpen_lt (continuous_const.mul (hR.sub hL)) (hW.sub hL)).mem_nhds h4
  have htr : ∀ᶠ u in 𝓝 t, 4 * B < ‖a.η u‖ :=
    (isOpen_lt continuous_const (continuous_norm.comp hη)).mem_nhds (hs3 t hst le_rfl)
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (nhdsWithin_le_nhds htr)
  filter_upwards [nhdsWithin_le_nhds hlife', nhdsWithin_le_nhds c1, nhdsWithin_le_nhds c2,
    nhdsWithin_le_nhds c3, nhdsWithin_le_nhds c4, Ico_mem_nhdsGE hv,
    self_mem_nhdsWithin] with u h0 h1 h2 h3 h4 huv (htu : t ≤ u)
  refine ⟨h0, ⟨s, hst.trans htu, hs1, hs2, fun x hsx hxu => ?_⟩, h1, h2, h3, h4⟩
  rcases le_total x t with hxt | htx
  · exact hs3 x hsx hxt
  · exact hsub ⟨htx, hxu.trans_lt huv.2⟩

/-! ## The restart at the first test time of a grid -/

theorem pastσ_mono (w : Word) {s t : ℝ≥0} (h : s ≤ t) : N6_3.pastσ w s ≤ N6_3.pastσ w t := by
  unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
  refine MeasurableSpace.generateFrom_mono ?_
  rintro E ⟨r, hr, A, hA, e⟩
  exact ⟨r, hr.trans h, A, hA, e⟩

/-- The `j`-th dyadic time of level `n`. -/
def grid (n j : ℕ) : ℚ := (j : ℚ) / 2 ^ n

def gtime (n j : ℕ) : ℝ≥0 := ((grid n j : ℚ) : ℝ).toNNReal

theorem gtime_coe (n j : ℕ) : (gtime n j : ℝ) = (j : ℝ) / 2 ^ n := by
  rw [gtime, grid]
  push_cast
  exact Real.coe_toNNReal _ (by positivity)

theorem gtime_mono (n : ℕ) : Monotone (gtime n) := fun i j h => by
  rw [← NNReal.coe_le_coe, gtime_coe, gtime_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- E3. -/
theorem slices (k : ℝ) (hk : 0 < k) (y : Word) (hy : y.ordered) (B b lam A L r : ℝ)
    (hL : 0 < L) (ε : ℝ≥0∞)
    (h : ∀ᵐ a ∂stageLaw k y, ∀ q : ℚ, a ∈ testSet B b lam A L (q : ℝ).toNNReal →
      chordal k (a.reword y (q : ℝ).toNNReal)
        (nearSet r (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
          (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)) ≤ ε) :
    stageLaw k y {a | (∃ q : ℚ, a ∈ testSet B b lam A L (q : ℝ).toNNReal) ∧
      ∀ q : ℚ, a ∈ testSet B b lam A L (q : ℝ).toNNReal →
        StrongMarkov.rpathAt y (fun _ => (q : ℝ).toNNReal) a ∈
          nearSet r (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
            (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)} ≤ ε := by
  classical
  haveI := StrongMarkov.isProbabilityMeasure_stageLaw' hk hy
  set μ := stageLaw k y with hμ
  have hgen : ∀ᵐ a ∂μ, a ∈ N4_6Gen.Gen := N8_2Arc.ae_gen_stageLaw hk hy
  have h0 : μ (N4_6Gen.Gen)ᶜ = 0 := ae_iff.1 hgen
  set D : ℕ → ℕ → Set Stage := fun n j => testD (gtime n j) B b lam A L with hD
  set F : ℕ → ℕ → Set Stage := fun n j => D n j \ ⋃ i ∈ Finset.range j, D n i with hF
  set Y : ℕ → ℕ → Stage → ℝ × ℝ := fun n j a =>
    (pR (gtime n j) A a - pW (gtime n j) a, pL (gtime n j) A a - pW (gtime n j) a) with hY
  set N : Set ((ℝ × ℝ) × Curve) := {x | x.2 ∈ nearSet r x.1.1 x.1.2} with hN
  have hNm : MeasurableSet N := (isClosed_near_graph r).measurableSet
  have hFp : ∀ n j, PastMeasurable y (gtime n j) (F n j) := fun n j => by
    refine MeasurableSet.diff (pastMeasurable_testD y (gtime n j) B b lam A L) ?_
    refine Finset.measurableSet_biUnion _ fun i hi => ?_
    exact pastσ_mono y (gtime_mono n (Finset.mem_range.1 hi).le) _
      (pastMeasurable_testD y (gtime n i) B b lam A L)
  have hFm : ∀ n j, MeasurableSet (F n j) := fun n j => N6_3.past_le y _ _ (hFp n j)
  have hYp : ∀ n j, Measurable[N6_3.pastσ y (gtime n j)] (Y n j) := fun n j => by
    obtain ⟨hR, hL', hW⟩ := measurable_past_data y (gtime n j) A
    exact (hR.sub hW).prodMk (hL'.sub hW)
  set G : ℕ → ℕ → Set Stage := fun n j =>
    {a | a ∈ F n j ∧ (Y n j a, StrongMarkov.rpathAt y (fun _ => gtime n j) a) ∈ N} with hG
  have hGF : ∀ n j, μ (G n j) ≤ ε * μ (F n j) := by
    intro n j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : G n 0 ⊆ (N4_6Gen.Gen)ᶜ := by
        intro a ha haG
        have h1 : a ∈ testSet B b lam A L (gtime n 0) := (mem_testD haG hL).1.2 ha.1.1
        have h00 : gtime n 0 = 0 := by
          rw [← NNReal.coe_eq_zero, gtime_coe]
          simp
        obtain ⟨-, ⟨s, hs, hs1, -⟩, -⟩ := h1
        rw [h00] at hs
        rw [nonpos_iff_eq_zero.1 hs, (gen_data haG).2.2.2, norm_zero] at hs1
        exact (Real.sqrt_pos.2 hL).ne hs1
      rw [measure_mono_null hz h0]
      exact zero_le
    have hpos : 0 < gtime n j := by
      rw [← NNReal.coe_pos, gtime_coe]
      have : (0 : ℝ) < j := by exact_mod_cast hj
      positivity
    have hBT : ∀ a ∈ F n j, 0 < gtime n j ∧ (gtime n j : ℝ≥0∞) < a.life :=
      fun a ha => ⟨hpos, ha.1.1⟩
    have hT : ∀ t : ℝ≥0, ∃ E, PastMeasurable y t E ∧
        ∀ᵐ a ∂μ, (gtime n j ≤ t ↔ a ∈ E) := fun t => by
      by_cases h : gtime n j ≤ t
      · exact ⟨univ, @MeasurableSet.univ Stage (N6_3.pastσ y t),
          Eventually.of_forall fun a => iff_of_true h (mem_univ a)⟩
      · exact ⟨∅, @MeasurableSet.empty Stage (N6_3.pastσ y t),
          Eventually.of_forall fun a => iff_of_false h (notMem_empty a)⟩
    have hYA : ∀ A₂ : Set (ℝ × ℝ), MeasurableSet A₂ → ∀ t : ℝ≥0, ∃ E, PastMeasurable y t E ∧
        ∀ᵐ a ∂μ, (a ∈ F n j ∧ Y n j a ∈ A₂ ∧ gtime n j ≤ t ↔ a ∈ E) := fun A₂ hA₂ t => by
      by_cases h : gtime n j ≤ t
      · refine ⟨F n j ∩ Y n j ⁻¹' A₂, pastσ_mono y h _ ?_, Eventually.of_forall fun a => ?_⟩
        · exact MeasurableSet.inter (hFp n j) (hYp n j hA₂)
        · simp [h]
      · exact ⟨∅, @MeasurableSet.empty Stage (N6_3.pastσ y t),
          Eventually.of_forall fun a => iff_of_false (fun hc => h hc.2.2) (notMem_empty a)⟩
    have hm := StrongMarkov.stage_strong_markov_joint hk hy (T := fun _ => gtime n j)
      measurable_const hT (hFm n j) hBT (Y := Y n j)
      ((hYp n j).mono (N6_3.past_le y _) le_rfl) hYA hNm
    calc μ (G n j) = ∫⁻ a in F n j, chordal k (a.reword y (gtime n j))
            (Prod.mk (Y n j a) ⁻¹' N) ∂μ := hm
      _ ≤ ∫⁻ _ in F n j, ε ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae hgen,
            ae_restrict_mem (hFm n j)] with a ha haG haF
          have htest : a ∈ testSet B b lam A L (gtime n j) := (mem_testD haG hL).1.2 haF.1
          obtain ⟨e1, e2, e3⟩ := (mem_testD haG (B := B) (b := b) (lam := lam) (A := A) hL).2
            haF.1.1
          have e : Prod.mk (Y n j a) ⁻¹' N = nearSet r (passR A a (gtime n j) - a.W (gtime n j))
              (passL A a (gtime n j) - a.W (gtime n j)) := by
            simp only [hY, e1, e2, e3]
            rfl
          rw [e]
          exact ha (grid n j) htest
      _ = ε * μ (F n j) := setLIntegral_const _ _
  have hdis : ∀ n, Pairwise (Function.onFun Disjoint (F n)) := by
    intro n i j hij
    wlog h : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
    refine disjoint_left.2 fun a hi hj => hj.2 ?_
    exact mem_biUnion (Finset.mem_range.2 h) hi.1
  have hE : ∀ n, μ (⋃ j, G n j) ≤ ε := fun n => by
    calc μ (⋃ j, G n j) ≤ ∑' j, μ (G n j) := measure_iUnion_le _
      _ ≤ ∑' j, ε * μ (F n j) := ENNReal.tsum_le_tsum (hGF n)
      _ = ε * μ (⋃ j, F n j) := by rw [ENNReal.tsum_mul_left, measure_iUnion (hdis n) (hFm n)]
      _ ≤ ε * 1 := mul_le_mul_right prob_le_one _
      _ = ε := mul_one _
  set S : ℕ → Set Stage := fun M => ⋂ n ∈ Ici M, ⋃ j, G n j with hS
  have hSm : Monotone S := fun M M' h => biInter_subset_biInter_left (Ici_subset_Ici.2 h)
  have hSε : μ (⋃ M, S M) ≤ ε := by
    rw [hSm.measure_iUnion]
    exact iSup_le fun M => (measure_mono (biInter_subset_of_mem (mem_Ici.2 le_rfl))).trans (hE M)
  refine (measure_mono (t := (⋃ M, S M) ∪ (N4_6Gen.Gen)ᶜ) ?_).trans
    ((measure_union_le _ _).trans (by rw [h0, add_zero]; exact hSε))
  rintro a ⟨⟨q, hq⟩, hnear⟩
  by_cases haG : a ∈ N4_6Gen.Gen
  swap
  · exact Or.inr haG
  refine Or.inl ?_
  set t0 : ℝ≥0 := (q : ℝ).toNNReal with ht0
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (testSet_right haG hq)
  have hv' : (0 : ℝ) < (v : ℝ) - t0 := sub_pos.2 (NNReal.coe_lt_coe.2 hv)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hv' (show (1 / 2 : ℝ) < 1 by norm_num)
  refine mem_iUnion.2 ⟨M, mem_iInter₂.2 fun n hn => ?_⟩
  have hex : ∃ j, a ∈ D n j := by
    set j := ⌈(t0 : ℝ) * 2 ^ n⌉₊ with hj
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hlo : (t0 : ℝ) ≤ gtime n j := by
      rw [gtime_coe, le_div_iff₀ h2]
      exact Nat.le_ceil _
    have hhi : (gtime n j : ℝ) < v := by
      have h3 : (j : ℝ) < t0 * 2 ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : (1 / 2 : ℝ) ^ n < v - t0 :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Ici.1 hn)) hM
      have h5 : (j : ℝ) / 2 ^ n < t0 + (1 / 2) ^ n := by
        rw [div_lt_iff₀ h2, add_mul, div_pow, one_pow, one_div_mul_cancel h2.ne']
        exact h3
      rw [gtime_coe]
      linarith
    have htest : a ∈ testSet B b lam A L (gtime n j) :=
      hsub ⟨NNReal.coe_le_coe.1 hlo, NNReal.coe_lt_coe.1 hhi⟩
    exact ⟨j, (mem_testD haG hL).1.1 htest⟩
  set j := Nat.find hex with hj
  have haD : a ∈ D n j := Nat.find_spec hex
  have haF : a ∈ F n j := by
    refine ⟨haD, fun hc => ?_⟩
    obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 hc
    exact Nat.find_min hex (Finset.mem_range.1 hi) hai
  have htest : a ∈ testSet B b lam A L (gtime n j) := (mem_testD haG hL).1.2 haD
  obtain ⟨e1, e2, e3⟩ := (mem_testD haG (B := B) (b := b) (lam := lam) (A := A) hL).2 haD.1
  refine mem_iUnion.2 ⟨j, haF, ?_⟩
  show StrongMarkov.rpathAt y (fun _ => gtime n j) a ∈ nearSet r (Y n j a).1 (Y n j a).2
  simp only [hY, e1, e2, e3]
  exact hnear (grid n j) htest

end IGBlueprint.Lib.N8_3
