import MoT.S04B2H
import MoT.S03F5Def

/-!
# P6, part D: the radial path up to and after the first hit

`e = ((T, q), F)`: `T` the distance to the hit, `r - q` the path up to the hit, `r - F` the path after it. On the event that `r` is reached beyond the
cut, `e` has the law `stoppedLaw ⊗ driftLaw` times `e^{-c(r-m)}`; and the bead at its first hit of `r` gives the same law (Lemma 4.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S06P6

open S04L1 S04L2 S04B2 MoT.Anc

/-- Time to the hit, path before it, path after it. -/
abbrev RadData : Type := (ℝ≥0 × HalfPath) × HalfPath

/-- The radial coordinate in the chart of the hit, for `x ≥ -T`. -/
def radOf (r : ℝ) (e : RadData) (x : ℝ) : ℝ := if 0 ≤ x then r - e.2 x.toNNReal else r - e.1.2 (e.1.1 + x).toNNReal

/-- The common law. -/
def radData (c a : ℝ) : Measure RadData := (Lev.stoppedLaw 2 c a).prod (Lev.driftLaw 2 c 0)

/-- `w + a`. -/
def upBy (a : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => w t + a, by fun_prop⟩

theorem measurable_upBy (a : ℝ) : Measurable (upBy a) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).add_const a

/-- `c t - b(t)`: the way down from the start. -/
def fall (c : ℝ) (b : HalfPath) : HalfPath := ⟨fun t => c * t - b t, by fun_prop⟩

theorem measurable_fall (c : ℝ) : Measurable (fall c) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).const_sub _

/-- The data of the radial path beyond the cut, `a = r - m`. -/
def cutData (c a : ℝ) (b : HalfPath) : RadData := (stopP (upBy a (fall c b)), pst a (fall c b))

theorem measurable_cutData (c a : ℝ) : Measurable (cutData c a) :=
  ((measurable_stopP.comp (measurable_upBy a)).comp (measurable_fall c)).prodMk ((measurable_pst a).comp (measurable_fall c))

theorem map_fall (c : ℝ) : S03F5.mixRad.map (fall c) = Lev.driftLaw 2 c 0 := by
  have h1 : MeasurePreserving (fun w : HalfPath => lin 2 c 0 (-w)) MoT.wiener (Lev.driftLaw 2 c 0) :=
    MeasurePreserving.comp ⟨measurable_lin_right 2 c 0, (S04L1.driftLaw_eq 2 c 0).symm⟩ mp_neg
  have ms : Measurable fun w : HalfPath => √2 • w := ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).const_mul _
  rw [← h1.map_eq, S03F5.mixRad, Measure.map_map (measurable_fall c) ms]
  congr 1
  funext w; ext t
  show c * (t : ℝ) - √2 * w t = 0 + √2 * -w t + c * t
  ring

theorem hitZero_upBy (a : ℝ) (w : HalfPath) : Lev.hitZero (upBy a w) = hit a w := by
  show sInf {t | w t + a = 0} = sInf {t | w t = -a}
  congr 1; ext t; exact (eq_neg_iff_add_eq_zero (a := w t) (b := a)).symm

theorem stopP_upBy_stp {a : ℝ} {w : HalfPath} (h : w ∈ Hits a) : stopP (upBy a (stp a w)) = stopP (upBy a w) := by
  refine Prod.ext ?_ (ContinuousMap.ext fun u => ?_)
  · show Lev.hitZero _ = Lev.hitZero _
    rw [hitZero_upBy, hitZero_upBy, hit_stp h]
  · show w (min (min u (Lev.hitZero (upBy a (stp a w)))) (hit a w)) + a = w (min u (Lev.hitZero (upBy a w))) + a
    rw [hitZero_upBy, hitZero_upBy, hit_stp h, min_assoc, min_self]

theorem map_upBy (v d a : ℝ) : (Lev.driftLaw v d 0).map (upBy a) = Lev.driftLaw v d a := by
  rw [S04L1.driftLaw_eq, S04L1.driftLaw_eq, Measure.map_map (measurable_upBy a) (measurable_lin_right v d 0)]
  congr 1
  funext w; ext t
  show (0 + √v * w t + d * t) + a = a + √v * w t + d * t
  ring

/-- **Radial part beyond the cut**: "Its radial path up to the hit has drift `+c`, and after it has drift `-c` with independent increments from that hit." -/
theorem map_cutData {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    (S03F5.mixRad.restrict (fall c ⁻¹' Hits a)).map (cutData c a) = ENNReal.ofReal (Real.exp (-(c * a))) • radData c a := by
  have m1 : Measurable fun p : HalfPath × HalfPath => (stopP (upBy a p.1), p.2) :=
    ((measurable_stopP.comp (measurable_upBy a)).comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun w => (stp a w, pst a w) := (measurable_stp a).prodMk (measurable_pst a)
  have m3 : Measurable fun w => (stopP (upBy a w), pst a w) := (measurable_stopP.comp (measurable_upBy a)).prodMk (measurable_pst a)
  have m4 : Measurable fun w => stopP (upBy a w) := measurable_stopP.comp (measurable_upBy a)
  have e1 : cutData c a = (fun w => (stopP (upBy a w), pst a w)) ∘ fall c := rfl
  rw [e1, ← Measure.map_map m3 (measurable_fall c), ← Measure.restrict_map (measurable_fall c) (measurableSet_Hits a), map_fall]
  have e2 : ((Lev.driftLaw 2 c 0).restrict (Hits a)).map (fun w => (stopP (upBy a w), pst a w)) =
      (((Lev.driftLaw 2 c 0).restrict (Hits a)).map fun w => (stp a w, pst a w)).map fun p => (stopP (upBy a p.1), p.2) := by
    rw [Measure.map_map m1 m2]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Hits a)] with w hw
    exact Prod.ext (stopP_upBy_stp hw).symm rfl
  have e3 : ((Lev.driftLaw 2 (-c) 0).map (stp a)).map (fun w => stopP (upBy a w)) = Lev.stoppedLaw 2 c a := by
    rw [Measure.map_map m4 (measurable_stp a), Lev.stoppedLaw, ← stopP_eq, ← map_upBy 2 (-c) a, Measure.map_map measurable_stopP (measurable_upBy a)]
    refine Measure.map_congr ?_
    filter_upwards [ae_hits two_pos hc.le ha.le] with w hw
    exact stopP_upBy_stp hw
  have e4 := Measure.map_prod_map ((Lev.driftLaw 2 (-c) 0).map (stp a)) (Lev.driftLaw 2 c 0) m4 measurable_id
  rw [e3, Measure.map_id] at e4
  rw [e2, map_parts, map_stp two_pos hc.le ha.le, Measure.prod_smul_left, Measure.map_smul]
  · rw [show -(2 * c / 2) * a = -(c * a) by ring, radData, e4]; rfl
  all_goals exact m1.aemeasurable

/-- The data of a bead at its first hit of `r`; `a > 0` is the depth from which it is observed. -/
def beadData (c a : ℝ) (b : TwoSided) : RadData := ((splitP a (cp 2 c b.2.1)).1, (fd 2 c b).1)

theorem measurable_beadData (c a : ℝ) : Measurable (beadData c a) :=
  ((measurable_splitP a).comp ((mp_fd 2 c).measurable.snd)).fst.prodMk (mp_fd 2 c).measurable.fst

/-- **Radial part of the bead**, by the last passage at `a` (Lemma 4.1). -/
theorem map_beadData {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : twoSided.map (beadData c a) = radData c a := by
  have h1 := (last_passage two_pos hc.le ha).2
  rw [← splitP_eq] at h1
  have : IsProbabilityMeasure (Lev.stoppedLaw 2 c a) := by
    unfold Lev.stoppedLaw; rw [← stopP_eq]; infer_instance
  have h2 : MeasurePreserving (fun x => (splitP a x).1) (Lev.condPosLaw 2 c) (Lev.stoppedLaw 2 c a) :=
    measurePreserving_fst.comp ⟨measurable_splitP a, h1⟩
  have h3 := ((h2.prod (MeasurePreserving.id (Lev.driftLaw 2 c 0))).comp Measure.measurePreserving_swap).comp (mp_fd 2 c)
  exact h3.map_eq

/-- Beyond the cut the radial coordinate is `radOf`. -/
theorem radOf_cut {c a m r : ℝ} (har : a = r - m) {b : HalfPath} (_ : fall c b ∈ Hits a) {x : ℝ}
    (hx : -((cutData c a b).1.1 : ℝ) ≤ x) :
    m + -c * (x + (cutData c a b).1.1) + b (x + (cutData c a b).1.1).toNNReal = radOf r (cutData c a b) x := by
  have hT : (cutData c a b).1.1 = hit a (fall c b) := hitZero_upBy a _
  have hs : ∀ s : ℝ≥0, m + -c * s + b s = m - fall c b s := fun s => by
    show _ = m - (c * s - b s)
    ring
  unfold radOf
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0]
    lift x to ℝ≥0 using h0
    have e : (x : ℝ) + (cutData c a b).1.1 = ((hit a (fall c b) + x : ℝ≥0) : ℝ) := by rw [hT]; push_cast; ring
    rw [e, Real.toNNReal_coe, Real.toNNReal_coe, hs]
    show _ = r - (fall c b (hit a (fall c b) + x) - -a)
    rw [har]; ring
  · rw [ite_eq_right h0]
    obtain ⟨s, hs'⟩ : ∃ s : ℝ≥0, (s : ℝ) = x + (cutData c a b).1.1 := ⟨⟨x + (cutData c a b).1.1, by linarith⟩, rfl⟩
    have hle : s ≤ hit a (fall c b) := by
      rw [← hT, ← NNReal.coe_le_coe, hs']; linarith [not_le.1 h0]
    rw [← hs', add_comm ((cutData c a b).1.1 : ℝ) x, ← hs', Real.toNNReal_coe, hs]
    show _ = r - (fall c b (min s (Lev.hitZero (upBy a (fall c b)))) + a)
    rw [hitZero_upBy, min_eq_left hle, har]; ring

/-- The radial coordinate of the bead is `radOf`. -/
theorem radOf_bead {c a r : ℝ} {b : TwoSided} (h0 : b.1 0 = 0) (h1 : cp 2 c b.2.1 0 = 0) {x : ℝ} (hx : -((beadData c a b).1.1 : ℝ) ≤ x) :
    firstDown 2 c r b x = radOf r (beadData c a b) x := by
  unfold radOf firstDown
  by_cases hx0 : 0 ≤ x
  · rw [ite_eq_left hx0, ite_eq_left hx0]
    show _ = r - (0 + √2 * -b.1 x.toNNReal + c * (x.toNNReal : ℝ))
    rw [Real.coe_toNNReal x hx0]; ring
  · rw [ite_eq_right hx0, ite_eq_right hx0]
    show _ = r - cp 2 c b.2.1 (Lev.lastVisit (cp 2 c b.2.1) a - ((Lev.lastVisit (cp 2 c b.2.1) a : ℝ) + x).toNNReal)
    have hx' : -(Lev.lastVisit (cp 2 c b.2.1) a : ℝ) ≤ x := hx
    have e : Lev.lastVisit (cp 2 c b.2.1) a - ((Lev.lastVisit (cp 2 c b.2.1) a : ℝ) + x).toNNReal = (-x).toNNReal := by
      refine NNReal.coe_injective ?_
      rw [NNReal.coe_sub, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith [not_le.1 hx0])]
      · ring
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; linarith [not_le.1 hx0]
    rw [e]; rfl

end MoT.S06P6
