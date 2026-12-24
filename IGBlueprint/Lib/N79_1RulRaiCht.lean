import IGBlueprint.Lib.N79_1RulRaiRun
import IGBlueprint.Lib.N79_1RulLevTrn
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.SphereRiemann

/-!
# The chart of a disk near a point of the held line is a chart on one side of the line

`disk_bank`: near a point `x` where the wall of `D` runs along the held line, the chart of `D`, moved to `x` and to the lift `A` of the line,
is a `Bank`, and the turn of `D` which fits both walls is a turn which fits there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {e : Side} {M : ℝ} {W : ℂ}

/-- The number of the lift of the line on the side `e` of the disks. -/
def copy (second : Bool) (e : Side) : ℤ := if second then e.select 1 0 else e.select 0 (-1)

theorem deck0 (z : ℂ) : deck 0 z = z := by unfold deck; simp
theorem deck_neg (j : ℤ) (z : ℂ) : deck (-j) (deck j z) = z := by unfold deck; push_cast; ring
theorem deck_neg' (j : ℤ) (z : ℂ) : deck j (deck (-j) z) = z := by unfold deck; push_cast; ring
theorem deck_sub (j : ℤ) (z w : ℂ) : deck j z - deck j w = z - w := by unfold deck; ring

theorem rail_eq (I : AnnularCut) (A : Curve) (second : Bool) (e : Side) : rail I A second e = deck (copy second e) ∘ ext A := by
  funext t
  cases second <;> cases e
  · exact (deck0 _).symm
  · rfl
  · rfl
  · exact (deck0 _).symm

theorem look_deck (j : ℤ) (w : ℂ) : look I (deck j w) = look I w := by unfold look; rw [I.logPoint_deck]

theorem clear_deck (j : ℤ) {w : ℂ} (h : w ∈ clear I A) : deck j w ∈ clear I A :=
  ⟨I.deck_mem_openStrip j h.1, by rw [look_deck]; exact h.2⟩

theorem shift_mem {x r : ℝ} {z : ℂ} (hz : z ∈ closure (halfDisk r)) : z + (x : ℂ) ∈ closure H ∧ ‖z‖ ≤ r := by
  obtain ⟨h1, h2⟩ := N27_6Fin.clHalf_sub hz
  refine ⟨?_, h2⟩
  have h3 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h3]
  show 0 ≤ (z + (x : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1

theorem pt_half {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩

/-- **The chart near a point of the held line.** -/
theorem disk_bank (G : Graph M A W) (hD : D ∈ I.disks A second) (hoff : ∀ z ∈ H, look I (localCoord D.chart z) ∈ points (off I A))
    {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (hF : Fits I A second D T a) {x : ℝ} (hx : x ∈ e.ray) (hA : RailAt I A second D e x) :
    ∃ r : ℝ, Bank I A e.opp 0 1 r (fun z => deck (-copy second e) (localCoord D.chart (z + x))) ∧
      Fit I A e.opp r (fun z => deck (-copy second e) (localCoord D.chart (z + x))) (fun z w => T (z + x) (w + x)) (fun z => a (z + x)) := by
  set j := copy second e with hj
  set F := localCoord D.chart with hFd
  set f : ℂ → ℂ := fun z => deck (-j) (F (z + x)) with hf
  obtain ⟨d1, d2⟩ := disk_map hD
  obtain ⟨δ, hδ, hA⟩ := Metric.eventually_nhds_iff.1 hA
  have hx0 : 0 < |x| := abs_pos.2 fun h => by rw [h] at hx; exact absurd hx (by show ¬ 0 < e.sign * 0; simp)
  set r := min (δ / 2) (|x| / 2) with hrd
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr2 : r < |x| := (min_le_right _ _).trans_lt (by linarith)
  -- the real points
  have hre : ∀ y ∈ Icc (-r) r, y + x ∈ e.ray ∧ ∃ s ∈ Ioo (0 : ℝ) 1, D.chart (realPt (y + x)) = pt (rail I A second e s) := by
    intro y hy
    have h1 : |y| ≤ r := abs_le.2 hy
    refine ⟨?_, (hA (y := y + x) (by rw [Real.dist_eq, add_sub_cancel_right]; linarith)).2⟩
    have h2 := abs_le.1 h1
    cases e
    · have hx' : 0 < (-1 : ℝ) * x := hx
      have h3 : |x| = -x := abs_of_neg (by linarith)
      show 0 < (-1 : ℝ) * (y + x)
      linarith [h2.2]
    · have hx' : 0 < (1 : ℝ) * x := hx
      have h3 : |x| = x := abs_of_pos (by linarith)
      show 0 < (1 : ℝ) * (y + x)
      linarith [h2.1]
  have hfr : ∀ y : ℝ, f (y : ℝ) = deck (-j) (value (D.chart (realPt (y + x)))) := fun y => by
    show deck (-j) (value (D.chart (pt ((y : ℂ) + (x : ℂ))))) = _
    rw [← Complex.ofReal_add]; rfl
  have hrail : ∀ s : ℝ, deck (-j) (rail I A second e s) = ext A s := fun s => by
    rw [rail_eq]; exact deck_neg _ _
  have hfs : ∀ y : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1, D.chart (realPt (y + x)) = pt (rail I A second e s) → f (y : ℝ) = value (A.run s) := by
    intro y s hs h
    rw [hfr, h, ← Graph.ext_mid ⟨hs.1.le, hs.2.le⟩, ← hrail s]; rfl
  -- finite values
  have hfin : ∀ z ∈ closure (halfDisk r), D.chart (pt (z + x)) ≠ pole := by
    intro z hz
    obtain ⟨h1, h2⟩ := N27_6Fin.clHalf_sub hz
    rcases h1.eq_or_lt with h3 | h3
    · have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h3.symm)
      have h5 : z.re ∈ Icc (-r) r := abs_le.1 ((Complex.abs_re_le_norm z).trans h2)
      obtain ⟨-, s, -, h6⟩ := hre _ h5
      have h7 : pt (z + x) = realPt (z.re + x) := by
        show pt _ = pt _
        rw [Complex.ofReal_add, ← h4]
      rw [h7, h6]; exact OnePoint.coe_ne_infty _
    · have h4 : z + (x : ℂ) ∈ H := by
        show 0 < (z + (x : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h3
      have h5 := (chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨_, h4, rfl⟩
      obtain ⟨y, -, h6⟩ := hD.1
      rw [h6] at h5
      obtain ⟨w, -, h7⟩ := (connectedComponentIn_subset _ _ h5).1
      rw [← h7]; exact OnePoint.coe_ne_infty _
  have hval : ∀ z ∈ closure (halfDisk r), pt (F (z + x)) = D.chart (pt (z + x)) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show pt (value (D.chart (pt (z + x)))) = _
    rw [← hw]; rfl
  have hinj : InjOn f (closure (halfDisk r)) := by
    intro z hz w hw h
    have h1 : F (z + x) = F (w + x) := by
      have h2 := congrArg (deck j) h
      simpa only [hf, deck_neg'] using h2
    have h3 : D.chart (pt (z + x)) = D.chart (pt (w + x)) := by rw [← hval z hz, ← hval w hw, h1]
    have h4 := chart_inj hD.2.1 (pt_half (shift_mem hz).1) (pt_half (shift_mem hw).1) h3
    exact add_right_cancel (OnePoint.coe_injective h4)
  have hcont : ContinuousOn f (closure (halfDisk r)) := by
    have h1 : ContinuousOn (fun z : ℂ => D.chart (pt (z + x))) (closure (halfDisk r)) :=
      (chart_cont hD.2.1).comp (OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousOn
        fun z hz => pt_half (shift_mem hz).1
    have h2 : ContinuousOn (fun z : ℂ => F (z + x)) (closure (halfDisk r)) := by
      intro z hz
      have h3 : ContinuousAt value (D.chart (pt (z + x))) := by
        rw [← hval z hz]; exact SphereRiemann.continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => D.chart (pt (z + x))) h3 (h1 z hz)
    exact h2.add continuousOn_const
  have hHr : ∀ z ∈ halfDisk r, z + (x : ℂ) ∈ H := fun z hz => by
    show 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1
  have horder : ∀ y ∈ Icc (-r) r, ∀ y' ∈ Icc (-r) r, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, f (y : ℝ) = value (A.run s) →
      f (y' : ℝ) = value (A.run t) → |y + x| < |y' + x| →
        s < t ∧ logSecants univ (rail I A second e) s t = T ((y + x : ℝ) : ℂ) ((y' + x : ℝ) : ℂ) + e.select π 0 := by
    intro y hy y' hy' s hs t ht h1 h2 h3
    obtain ⟨a1, s', hs', a2⟩ := hre y hy
    obtain ⟨b1, t', ht', b2⟩ := hre y' hy'
    have c1 : s' = s := G.proper.inj (by
      rw [Graph.ext_mid ⟨hs'.1.le, hs'.2.le⟩, Graph.ext_mid ⟨hs.1.le, hs.2.le⟩, ← h1, hfs y s' hs' a2])
    have c2 : t' = t := G.proper.inj (by
      rw [Graph.ext_mid ⟨ht'.1.le, ht'.2.le⟩, Graph.ext_mid ⟨ht.1.le, ht.2.le⟩, ← h2, hfs y' t' ht' b2])
    rw [c1] at a2; rw [c2] at b2
    exact hF.2.2 e _ a1 _ b1 h3 s hs t ht a2 b2
  have habs : ∀ y ∈ Icc (-r) r, ∀ y' ∈ Icc (-r) r, y < y' → e.opp.select (|y + x| < |y' + x|) (|y' + x| < |y + x|) := by
    intro y hy y' hy' h
    have h1 := (hre y hy).1
    have h2 := (hre y' hy').1
    cases e
    · have h1' : 0 < (-1 : ℝ) * (y + x) := h1
      have h2' : 0 < (-1 : ℝ) * (y' + x) := h2
      show |y' + x| < |y + x|
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · have h1' : 0 < (1 : ℝ) * (y + x) := h1
      have h2' : 0 < (1 : ℝ) * (y' + x) := h2
      show |y + x| < |y' + x|
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  refine ⟨r, ⟨hr, hcont, hinj, ?_, fun z hz => ?_, fun y hy => ?_, fun y hy y' hy' h s hs t ht h1 h2 => ?_⟩, ⟨?_, fun z hz => ?_, ?_⟩⟩
  · have h1 : DifferentiableOn ℂ (fun z : ℂ => F (z + x)) (halfDisk r) :=
      d1.comp (differentiable_id.add_const _).differentiableOn hHr
    exact h1.add_const _
  · exact clear_deck _ ⟨d2 (hHr z hz), hoff _ (hHr z hz)⟩
  · obtain ⟨-, s, hs, h1⟩ := hre y hy
    exact ⟨s, hs, hfs y s hs h1⟩
  · have h3 := habs y hy y' hy' h
    cases e
    · exact (horder y' hy' y hy t ht s hs h2 h1 h3).1
    · exact (horder y hy y' hy' s hs t ht h1 h2 h3).1
  · refine ⟨?_, fun z hz w hw hne => ?_⟩
    · exact hF.1.1.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)).continuousOn
        fun z hz => ⟨(shift_mem hz.1).1, (shift_mem hz.2.1).1, fun h => hz.2.2 (add_right_cancel h)⟩
    · have h1 := hF.1.2 _ (shift_mem (x := x) hz).1 _ (shift_mem (x := x) hw).1 fun h => hne (add_right_cancel h)
      refine ⟨?_, h1.2⟩
      show ArgOf _ ((deck (-j) (F (w + x)) - deck (-j) (F (z + x))) / (w - z))
      rw [deck_sub, ← add_sub_add_right_eq_sub w z (x : ℂ)]
      exact h1.1
  · have h1 := hF.2.1 _ (hHr z hz)
    have h0 : Tendsto (fun w : ℂ => (z + (x : ℂ), w + (x : ℂ))) (𝓝[≠] z) (𝓝[{w | w.1 ≠ w.2}] (z + (x : ℂ), z + (x : ℂ))) := ?_
    · exact h1.comp h0
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun w : ℂ => (z + (x : ℂ), w + (x : ℂ)) := continuous_const.prodMk (continuous_id.add continuous_const)
      exact (h2.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun h => hw (add_right_cancel h).symm
  · intro y hy y' hy' s hs t ht h1 h2 hst
    have h3 : |y + x| < |y' + x| := by
      rcases lt_trichotomy y y' with h | h | h
      · have h4 := habs y hy y' hy' h
        cases e
        · exact absurd (horder y' hy' y hy t ht s hs h2 h1 h4).1 hst.not_gt
        · exact h4
      · rw [h] at h1
        have h4 : s = t := G.proper.inj (by
          rw [Graph.ext_mid ⟨hs.1.le, hs.2.le⟩, Graph.ext_mid ⟨ht.1.le, ht.2.le⟩, ← h1, ← h2])
        exact absurd h4 hst.ne
      · have h4 := habs y' hy' y hy h
        cases e
        · exact h4
        · exact absurd (horder y' hy' y hy t ht s hs h2 h1 h4).1 hst.not_gt
    have h4 := (horder y hy y' hy' s hs t ht h1 h2 h3).2
    rw [rail_eq, N29_1.logSecants_deck] at h4
    show logSecants univ (ext A) s t = T ((y : ℂ) + (x : ℂ)) ((y' : ℂ) + (x : ℂ)) + _
    rw [h4, Complex.ofReal_add, Complex.ofReal_add]
    cases e <;> rfl

end IGBlueprint.Lib.N79_1Rul.Rai
