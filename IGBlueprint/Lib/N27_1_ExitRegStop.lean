import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N30_1PastGeometry

/-! # Node 27.1, piece 9.02: regularity of an exit on shorter and on stopped histories -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

theorem liftedSecants_congr {I : Set ℝ} {v v' : ℝ → ℂ} (h : EqOn v v' I) (a : ℝ → ℝ → ℝ) :
    liftedSecants I v a ↔ liftedSecants I v' a := by
  unfold liftedSecants
  refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
  rw [h hp.1, h hp.2.1]

theorem logSecants_congr {T : ℝ} {v v' : ℝ → ℂ} (h : EqOn v v' (Iic T)) :
    logSecants (Iic T) v = logSecants (Iic T) v' := by
  unfold logSecants
  congr 1
  funext a
  refine propext (and_congr (liftedSecants_congr h a) (forall₂_congr fun t ht => ?_))
  refine eventually_congr ?_
  filter_upwards [eventually_le_atBot T] with s hs
  rw [h ht, h hs]

theorem eqOn_tipLog_absolute (b : PlaneRay) (T : ℝ) :
    EqOn (b.absolute T).tipLog b.tipLog (Iic T) := fun _ ht => N29_1.tipLog_absolute ht

/-- An exit is regular at every earlier time. -/
theorem exitReg_mono {U : Window} {b : PlaneRay} {T S : ℝ} (h : ExitReg U b T) (hS : S ≤ T) :
    ExitReg U b S := by
  obtain ⟨ha, hK, hKU, hc, hi, he, hr, hl, hn, hX⟩ := h
  have hsub : Iic S ⊆ Iic T := Iic_subset_Iic.2 hS
  have hgeo : b.geometricTo S := N30_1PastGeometry.geometricTo_mono ha.1 hS
  have hco : b.coherentTo S := fun s t hst ht => ha.2 s t hst (ht.trans hS)
  have htr : b.trace S ⊆ b.trace T := N21_3.trace_mono b hS
  have hcl : IsClosed (b.trace S) := N21_3.isClosed_trace b S hgeo.1 hgeo.2.2.1
  have hls : liftedSecants (Iic S) b.tipLog (logSecants (Iic T) b.tipLog) :=
    ⟨hl.1.mono fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩,
      fun p hp => hl.2 p ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩⟩
  have hsp := Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ => liftedSecants (Iic S) b.tipLog a ∧
    ∀ t ∈ Iic S, ∀ᶠ s in atBot, a s t = (b.tipLog t - b.tipLog s).arg)
    ⟨_, hls, fun t ht => hn t (hsub ht)⟩
  exact ⟨⟨hgeo, hco⟩, hK.of_isClosed_subset hcl htr, htr.trans hKU, hc.mono hsub, hi.mono hsub,
    fun t ht => he t (ht.trans hS), hr, hsp.1, hsp.2, fun q hq => hX q (hq.trans hS)⟩

/-- The stopped ray is regular at its stopping time. -/
theorem exitReg_absolute {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T) :
    ExitReg U (b.absolute T) T := by
  obtain ⟨ha, hK, hKU, hc, hi, he, hr, hl, hn, hX⟩ := h
  have tl := eqOn_tipLog_absolute b T
  have htr : (b.absolute T).trace T = b.trace T := by rw [N22_1.trace_absolute, min_self]
  refine ⟨N22_1.admissibleTo_absolute ha le_rfl, htr ▸ hK, htr ▸ hKU, hc.congr tl,
    hi.congr tl.symm, fun t ht => ?_, ?_, ?_, fun t ht => ?_, fun q hq => ?_⟩
  · rw [tl ht, he t ht]
    show b.η t = b.η (min T t)
    rw [min_eq_right ht]
  · refine hr.congr' ?_
    filter_upwards [eventually_le_atBot T] with s hs
    simp only [Function.comp_apply, tl hs]
  · rw [logSecants_congr tl]
    exact (liftedSecants_congr tl _).2 hl
  · rw [logSecants_congr tl]
    filter_upwards [hn t ht, eventually_le_atBot T] with s hs hsT
    rw [hs, tl ht, tl hsT]
  · show b.X (min T q) ∈ _
    rw [min_eq_right hq]
    exact hX q hq

theorem localArc_congr {a a' : Passage} (hI : a.I = a'.I) (hp : EqOn a.pos a'.pos a.I)
    (ha : ∀ s ∈ a.I, ∀ t ∈ a.I, a.arg s t = a'.arg s t) {s : ℝ} (h : a.localArc s) :
    a'.localArc s := by
  obtain ⟨d, hd, hs, hc, hi, hl⟩ := h
  refine ⟨d, hd, hI ▸ hs, hc.congr fun t ht => (hp (hs ht)).symm, hi.congr (hp.mono hs),
    hl.1.congr fun p hq => (ha _ (hs hq.1) _ (hs hq.2.1)).symm, fun p hq => ?_⟩
  have h := hl.2 p hq
  rwa [ha _ (hs hq.1) _ (hs hq.2.1), hp (hs hq.1), hp (hs hq.2.1)] at h

theorem isolatedIn_congr {a a' : Passage} (hI : a.I = a'.I) (hp : EqOn a.pos a'.pos a.I)
    (ha : ∀ s ∈ a.I, ∀ t ∈ a.I, a.arg s t = a'.arg s t) {J : Set ℝ} (hJ : J ⊆ a.I) {s : ℝ}
    (h : a.isolatedIn J s) : a'.isolatedIn J s := by
  refine ⟨localArc_congr hI hp ha h.1, h.2.1, fun N hN => ?_⟩
  rw [← hp (hJ h.2.1), ← image_congr fun t ht => hp (hJ ht.1)]
  exact h.2.2 N hN

/-- The same chart reads a second field whose difference vanishes at the diameter. -/
theorem oldRead_transfer {a a' : Passage} (hI : a.I = a'.I) (hp : EqOn a.pos a'.pos a.I)
    (ha : ∀ s ∈ a.I, ∀ t ∈ a.I, a.arg s t = a'.arg s t) {u u' F : ℂ → ℝ} {g : ℂ → ℂ}
    {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ} {k r : ℝ} {e : Side} (h : oldRead a u F g p L k r e)
    (hu : ∀ x ∈ Ioo (-r) r, Tendsto (fun z => u' (g z) - u (g z)) (𝓝[halfDisk r] (x:ℂ)) (𝓝 0)) :
    oldRead a' u' F g p L k r e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6,
    fun x hx => ⟨hI ▸ (h7 x hx).1, (h7 x hx).2.trans (hp (h7 x hx).1)⟩, h8,
    fun x hx y hy hxy => (ha _ (h7 x hx).1 _ (h7 y hy).1).symm.trans (h9 x hx y hy hxy),
    fun x hx => ?_⟩
  have h := (h10 x hx).add (hu x hx)
  rw [add_zero] at h
  exact h.congr fun z => by ring

/-- The old line of the stopped ray and the old line of the ray agree on the history. -/
theorem oldLine_absolute (b : PlaneRay) (T : ℝ) :
    EqOn (oldLine b T).pos (oldLine (b.absolute T) T).pos (Iic T) ∧
    ∀ s ∈ Iic T, ∀ t ∈ Iic T, (oldLine b T).arg s t = (oldLine (b.absolute T) T).arg s t := by
  have tl := eqOn_tipLog_absolute b T
  refine ⟨fun t ht => ?_, fun s hs t ht => ?_⟩
  · show Complex.exp (b.tipLog t) + 0 = Complex.exp ((b.absolute T).tipLog t) + 0
    rw [tl ht]
  · show logSecants (Iic T) b.tipLog s t + expTurn (b.tipLog s) (b.tipLog t) =
      logSecants (Iic T) (b.absolute T).tipLog s t +
        expTurn ((b.absolute T).tipLog s) ((b.absolute T).tipLog t)
    rw [logSecants_congr tl, tl hs, tl ht]

end Items

end IGBlueprint.Lib.N27_1.Q025
