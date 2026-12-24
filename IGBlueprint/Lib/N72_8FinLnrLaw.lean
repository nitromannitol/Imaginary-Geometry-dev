import IGBlueprint.Lib.N72_8FinLnrMap
import IGBlueprint.Lib.N72_7FinAcnFull
import IGBlueprint.Lib.N72_5FinLoc
import IGBlueprint.Lib.N72_4FinLndLaw
import IGBlueprint.Lib.N42_4FinRld
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N5_2FinP
import IGBlueprint.Lib.N4_1Mk

/-!
# Node 72.8, `LandRun`: from a sample of the flat word to a walk with one turn

`dt k h s`: constant data for which the walk of the angle of the side `s` is a sample of the word `adjacent h (-2-h)`. `walk_ae`: for almost every sample `(C, G₀)` of this word there is a
field `G` in a given full set of the data such that the walk in `G` is a sample in a given carrier, and near `0` its field is that of `G₀` in the chart `cq r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_7Fin.Acn (first_chord tw_law)

/-- The word of the probes. -/
def wd (h : ℝ) : Word := Word.adjacent h (-2-h)

/-- The constant data. -/
def dt (k h : ℝ) (s : Side) : Steps := N27_1Q3.flat (-(1 + h) * lam k - s.θ * chi k)

/-- The program of one turn. -/
def pl (s : Side) : BoundaryPlan := [foreverTurn s.θ s]

/-- The walk in the field `G`. -/
def wk (k h : ℝ) (s : Side) (G : HField) : Curve := (Outward.result k (dt k h s) (pl s) G).state.past

variable {k h r : ℝ} {s : Side}

theorem dt_valid : (dt k h s).valid := N27_1Q3.flat_valid _

theorem pl_valid : (pl s).valid := N47_2Fin.side_valid s

theorem dt_word (hk : 0 < k) : (N72_7Fin.Acn.tw k s.θ (dt k h s)).word k 0 0 = wd h := by
  have hl := (N9_5Fin.lam_pos hk).ne'
  have e : ∀ x : ℝ, (N72_7Fin.Acn.tw k s.θ (dt k h s)).value x = -(1 + h) * lam k := fun x => by
    show -(1 + h) * lam k - s.θ * chi k + s.θ * chi k = _; ring
  rw [N42_4Fin.word_two (k := k) (fun x _ => e x) (fun x _ => e x)]
  unfold wd; congr 1 <;> field_simp <;> ring

theorem dt_law (hk : 0 < k) : (dt k h s).law.map (fun g => shift g (s.θ * chi k)) = gffLaw hWin fun _ => -(1 + h) * lam k := by
  rw [tw_law dt_valid hk, ← N27_1Q3.flat_field hk]
  congr 2
  unfold N72_7Fin.Acn.tw dt N27_1Q3.flat Steps.withHeight
  simp

theorem wd_field (hk : 0 < k) : (wd h).field k = gffLaw hWin fun _ => -(1 + h) * lam k := by
  rw [← dt_law (s := .left) hk, tw_law dt_valid hk, dt_word hk]

theorem dt_reading (hk : 0 < k) (h1 : -2 < h) (h2 : h < 0) (s' : Side) (x : ℝ) : -2 < (dt k h s).reading k s.θ s' x := by
  have hl := N9_5Fin.lam_pos hk
  have e : (dt k h s).value x + s.θ * chi k = -(1 + h) * lam k := by
    show -(1 + h) * lam k - s.θ * chi k + s.θ * chi k = _; ring
  unfold Steps.reading
  rw [e]
  have e2 : s'.sign * (-(1 + h) * lam k) / lam k = s'.sign * (-(1 + h)) := by field_simp
  rw [e2]
  cases s' <;> simp only [Side.sign] <;> linarith

theorem dt_permits (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) : (dt k h s).permits k (pl s) := by
  intro i hi s' x _ _
  obtain rfl := List.mem_singleton.1 hi
  refine lt_trans ?_ (dt_reading hk.1 h1 h2 s' x)
  have := hk.2
  unfold avoid; linarith

theorem cq_bank (hr : 0 < r) : bankChart (points hWin) (1/2) (cq r) := by
  have hs := cq_sym hr
  refine ⟨by norm_num, hs.diff.mono inter_subset_right, hs.inj.mono inter_subset_right, fun z hz => hs.up z hz.2 hz.1, fun x hx L hL hLc => ?_⟩
  have hm : (x:ℂ) ∈ ball (0:ℂ) (1/2) := N5_2Fin.Sym.mem_ball_real.2 (abs_lt.2 hx)
  have h1 : cq r x ∉ L := fun h => by
    have h2 : 0 < (cq r x).im := hL h
    rw [hs.real x (abs_lt.2 hx)] at h2
    exact lt_irrefl _ h2
  exact ((hs.hasDerivAt hm).continuousAt.eventually_mem (hLc.isClosed.isOpen_compl.mem_nhds h1)).filter_mono nhdsWithin_le_nhds

/-- **The law in the chart.** -/
theorem chart_ac (hr : 0 < r) (σ c : ℝ) : (gffLaw hWin fun _ => c).map (coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) σ) ≪
    (gffLaw hWin fun _ => c).map (restrictField (hCap (1/4))) := by
  refine N27_1Q3.bank_ac N7_1F.hWin_adm (fun z _ => InnerProductSpace.harmonicAt_const _) (cq_bank hr)
    ⟨(ct_lift hr).1.mono inter_subset_right, fun z hz => (ct_lift hr).2 z hz.2⟩ (fun x hx => ?_) (by norm_num) (by norm_num)
  have hx' := abs_lt.2 hx
  have h1 := ((ct_lift hr).1.continuousAt (isOpen_ball.mem_nhds (N5_2Fin.Sym.mem_ball_real.2 hx'))).tendsto
  rw [ct_real hx'] at h1
  have h2 := (h1.const_mul σ).const_sub c
  rw [mul_zero, sub_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The walks for the samples.** -/
theorem walk_ae (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) {S : Set Sample} (hS : Carrier k S) {A : Set HField} (hA : ∀ᵐ G ∂(dt k h s).law, G ∈ A) (hr : 0 < r) :
    ∀ᵐ u ∂paired k (wd h), ∃ G ∈ A, (wk k h s G).Simple ∧ halfChord (wk k h s G) ∧ (wd h, (wk k h s G, shift G (s.θ * chi k))) ∈ S ∧
      restrictField (hCap (1/4)) (shift G (s.θ * chi k)) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) u.2 := by
  have hw : (wd h).ready := N37_3.adjacent_ready h1 (by linarith)
  have hl : (wd h).legal := N72_4Fin.Lnd.adj_legal hw
  have hsm : Measurable fun g : HField => shift g (s.θ * chi k) := N25_2.measurable_add_fld _
  have a1 := first_chord (θ := s.θ) (s := s) hk (dt_valid (k := k) (h := h) (s := s)) pl_valid (dt_permits hk h1 h2) (fun s' => Eventually.of_forall fun z => dt_reading hk.1 h1 h2 s' _)
    (by rw [dt_word hk.1]; exact hl)
  rw [dt_word hk.1] at a1
  have a2 : ∀ᵐ g ∂(dt k h s).law, (wd h, (graphPath k (wd h) (shift g (s.θ * chi k)), shift g (s.θ * chi k))) ∈ S := by
    have := N5_2Fin.ae_graph hk.1 hw.1 (hS.2.2 _ hw)
    rw [← dt_word (s := s) hk.1, ← tw_law dt_valid hk.1, dt_word hk.1] at this
    exact ae_of_ae_map hsm.aemeasurable this
  have hle : hCap (1/4) ≤ hWin := by
    show points (hCap (1/4)) ⊆ points hWin
    rw [N27_1Q3.points_hCap]; exact inter_subset_left
  have m1 : Measurable (restrictField (hCap (1/4)) : HField → Fld (hCap (1/4))) := N2_3R.measurable_restrictField hle
  have hs := cq_sym hr
  have hp := N27_1Q3.points_hCap (1/4)
  have hb : points (hCap (1/4)) ⊆ ball 0 (1/2) := by rw [hp]; exact inter_subset_right.trans (ball_subset_ball (by norm_num))
  have m2 : Measurable (coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) : HField → Fld (hCap (1/4))) :=
    N27_1Fin.coord_meas _ (hs.diff.mono hb) (hs.inj.mono hb) (fun z hz => hs.up z (hb hz) (hle hz)) ((ct_lift hr).1.mono hb)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap (1/4))) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure (dt k h s).law := by
    have := N7_1F.isProb_word k ((dt k h s).word k 0 0)
    rwa [N42_1Fin.field_word hk.1 dt_valid] at this
  have key := N72_5Fin.ae_image (μ := (dt k h s).law) (ν := paired k (wd h)) (m1.comp hsm) (m2.comp measurable_snd) (by
      rw [← Measure.map_map m2 measurable_snd, N4_1.paired_snd' hk.1 hw.1, wd_field hk.1, ← Measure.map_map m1 hsm, dt_law hk.1]
      exact chart_ac hr _ _) (a1.and (a2.and hA))
  filter_upwards [key] with u hu
  obtain ⟨G, ⟨⟨b1, b2, b3⟩, b4, b5⟩, b6⟩ := hu
  have e : wk k h s G = graphPath k (wd h) (shift G (s.θ * chi k)) := b1
  exact ⟨G, b5, b2, b3, by rw [e]; exact b4, b6⟩

end IGBlueprint.Lib.N72_8Fin.Lnr
