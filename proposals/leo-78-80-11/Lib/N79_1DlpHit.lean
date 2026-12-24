import IGBlueprint.Lib.N79_1DlpEnd
import IGBlueprint.Lib.N79_1HitLemmaOBoth

/-!
# Node 79.1, change of coordinates in a pocket: the contact, and the edge lines as chords

`hit_up`, `hit_low`: exactly one translate of the grown piece passes `i tp`, at one time before `T`. `line_edge`, `field_zero`, `field_low`: the edge lines
of `XLines`, `XLinesLow` in the words of `finish`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail IGBlueprint.Root79Line2 IGBlueprint.Root79Transport
open IGBlueprint.QGrow (LineData)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1RingEdge

variable {p : PairParameters} {I J : AnnularCut} {A : Curve} {T t tp : ℝ} {Φ Φc : ℂ → ℂ}

/-- The contacts of line 1 (`LineOneArcT` for one line). -/
def Arcs (p : PairParameters) (I : AnnularCut) (A : Curve) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → p.r < 2*lam p.q ∧ ∃ y : ℝ, TurnArc I y ∧ A.run t = pt ((y:ℂ)*Complex.I)

theorem im_inj {a b : ℝ} (h : pt ((a:ℂ)*Complex.I) = pt ((b:ℂ)*Complex.I)) : a = b := by
  have := congrArg Complex.im (OnePoint.coe_injective h)
  simpa using this

theorem arc_of (k : Arcs p I A) (ht : t ∈ Ioo (0:ℝ) 1) {y : ℝ} (e : A.run t = pt ((y:ℂ)*Complex.I)) : TurnArc I y := by
  obtain ⟨-, y', h, e'⟩ := k t ht ⟨_, show ((y:ℂ)*Complex.I).re = 0 by simp, e.symm⟩
  rwa [im_inj (e.symm.trans e')]

/-- A translate at `i tp`. -/
theorem trans_run (hI : I.marked) (g : LineData I A) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {n : ℤ} (e : value (A.run u) + n * τ = (tp:ℂ)*Complex.I) :
    A.run u = pt (((tp + ((-n : ℤ) : ℝ) * fullTurn : ℝ) : ℂ)*Complex.I) := by
  rw [(line_val hI g.2.2.2).1 u hu, eq_sub_of_add_eq e]
  congr 1
  unfold τ fullTurn
  push_cast
  ring

/-- The start of line 1 is no translate of `i tp`. -/
theorem trans_pos (g : LineData I A) (htp : tp ∈ Ioo I.driver (I.driver + fullTurn)) {u : ℝ} (hu : 0 ≤ u) {n : ℤ}
    (e : A.run u = pt (((tp + (n : ℝ) * fullTurn : ℝ) : ℂ)*Complex.I)) : 0 < u := by
  refine hu.lt_of_ne fun h => ?_
  subst h
  have h0 : A.run 0 = pt ((I.driver:ℂ)*Complex.I) := g.2.1
  have h1 := im_inj (h0.symm.trans e)
  have hft : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have a : (-1:ℝ) < n := by
    have : (-1) * fullTurn < (n:ℝ) * fullTurn := by linarith [htp.2]
    exact lt_of_mul_lt_mul_right this hft.le
  have b : (n:ℝ) < 0 := by
    have : (n:ℝ) * fullTurn < 0 * fullTurn := by linarith [htp.1]
    exact lt_of_mul_lt_mul_right this hft.le
  have a' : -1 < n := by exact_mod_cast a
  have b' : n < 0 := by exact_mod_cast b
  omega

theorem image (hI : Good p I) (hm : J.marked) (hs : J.separated) (g : LineData I A) (k : Arcs p I A) (hG : GrownAt I A T J)
    (hR : Reads I (A.part 0 T) J Φ) (hc : Closes I J Φ Φc) (hne : Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I)
    (hΦ : Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) :
    (I.force < tp ∧ (∃ s ∈ Ioo 0 T, A.run s = pt ((tp:ℂ)*Complex.I)) ∧
              ∀ u ∈ Icc 0 T, ∀ y : ℝ, A.run u = pt ((y:ℂ)*Complex.I) → y ≤ tp) ∨
            (tp < I.force ∧ (∃ s ∈ Ioo 0 T, A.run s = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I)) ∧
              ∀ u ∈ Icc 0 T, ∀ y : ℝ, A.run u = pt ((y:ℂ)*Complex.I) → tp - fullTurn ≤ y) := by
  obtain ⟨tp', e, F⟩ := forceImageB p I J hI hm hs A T g.1 g.2.1 g.2.2.2
    (fun t ht hb => by
      obtain ⟨-, y, hy, e⟩ := k t ht hb
      exact ⟨y, turnArc_out hI.2.1 hy, e⟩) hG Φ hR Φc hc hne (by rw [hΦ]; simp)
  have : tp' = tp := by
    have := congrArg Complex.im (e.symm.trans hΦ)
    simpa using this
  rwa [this] at F

/-- **The upper arc.** -/
theorem hit_up (hI : Good p I) (hm : J.marked) (hs : J.separated) (g : LineData I A) (k : Arcs p I A) (hG : GrownAt I A T J)
    (hR : Reads I (A.part 0 T) J Φ) (hc : Closes I J Φ Φc) (hne : Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I)
    (hΦ : Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) (htp : tp ∈ Ioo I.driver (I.driver + fullTurn))
    (ht : t ∈ Ioo (0:ℝ) 1) (e : A.run t = pt ((tp:ℂ)*Complex.I)) : I.force < tp ∧ Hit A T t tp 0 := by
  have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hft : (0:ℝ) < fullTurn := hsep.1.trans hsep.2
  have T1 : T < 1 := hG.1.2
  have hF : I.force < tp := (turnArc_out hsep (arc_of k ht e)).resolve_right fun h => by linarith [htp.1, hsep.2]
  obtain ⟨-, ⟨s, hs0, es⟩, hmax⟩ := (image hI hm hs g k hG hR hc hne hΦ).resolve_right fun h => h.1.not_gt hF
  have ts : t = s := g.1 ⟨ht.1.le, ht.2.le⟩ ⟨hs0.1.le, (hs0.2.trans T1).le⟩ (e.trans es.symm)
  refine ⟨hF, ht.1, ts ▸ hs0.2, T1.le, by rw [e]; simp [value, pt], fun u hu n en => ?_⟩
  have uI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans T1.le⟩
  have e1 := trans_run hI.1 g uI en
  have h0 := turnArc_up hsep ⟨hF, htp.2⟩ (arc_of k ⟨trans_pos g htp hu.1 e1, hu.2.trans_lt T1⟩ e1) (hmax u hu _ e1)
  refine g.1 uI ⟨ht.1.le, ht.2.le⟩ (e1.trans ?_)
  rw [e, h0]; simp

/-- **The lower arc.** -/
theorem hit_low (hI : Good p I) (hm : J.marked) (hs : J.separated) (g : LineData I A) (k : Arcs p I A) (hG : GrownAt I A T J)
    (hR : Reads I (A.part 0 T) J Φ) (hc : Closes I J Φ Φc) (hne : Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I)
    (hΦ : Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) (htp : tp ∈ Ioo I.driver (I.driver + fullTurn))
    (ht : t ∈ Ioo (0:ℝ) 1) (e : A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I)) : tp < I.force ∧ Hit A T t tp 1 := by
  have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hft : (0:ℝ) < fullTurn := hsep.1.trans hsep.2
  have T1 : T < 1 := hG.1.2
  have hF : tp < I.force := by
    have := (turnArc_out hsep (arc_of k ht e)).resolve_left fun h => by linarith [htp.2, hsep.1]
    linarith
  obtain ⟨-, ⟨s, hs0, es⟩, hmin⟩ := (image hI hm hs g k hG hR hc hne hΦ).resolve_left fun h => h.1.not_gt hF
  have ts : t = s := g.1 ⟨ht.1.le, ht.2.le⟩ ⟨hs0.1.le, (hs0.2.trans T1).le⟩ (e.trans es.symm)
  refine ⟨hF, ht.1, ts ▸ hs0.2, T1.le, ?_, fun u hu n en => ?_⟩
  · rw [e]
    show ((tp - fullTurn : ℝ):ℂ)*Complex.I + _ = _
    unfold τ fullTurn; push_cast; ring
  have uI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans T1.le⟩
  have e1 := trans_run hI.1 g uI en
  have h0 := turnArc_low hsep ⟨htp.1, hF⟩ (arc_of k ⟨trans_pos g htp hu.1 e1, hu.2.trans_lt T1⟩ e1) (hmin u hu _ e1)
  refine g.1 uI ⟨ht.1.le, ht.2.le⟩ (e1.trans ?_)
  rw [e, h0]; congr 1; push_cast; ring

/-! ### The edge lines -/

theorem line_edge (b : Steps) (k x θ c ε : ℝ) (g : HField) :
    ((b.line k (-x) θ g).through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ).map (fun y => pt (-Complex.I*value y)) =
      edgeOf (graphPath k (b.word k (-x) θ) (pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => θ * chi k) g)) x c ε := rfl

theorem shift_read (x a d : ℝ) (g : HField) :
    shift (pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => a) g) d = pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => a + d) g :=
  N42_1ChartAffine.shift_pullAdd (f := fun z => z + ((-x : ℝ) : ℂ)) (α := fun _ => a) (differentiable_id.add_const _).differentiableOn
    (fun _ _ _ _ e => add_right_cancel e) (fun z hz => by
      show 0 < (z + ((-x : ℝ) : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz) continuousOn_const d g

/-- The field of line 1 at the root `x`. -/
theorem field_zero (hp : p.good) (x : ℚ) (g : HField) :
    pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => pathAngle p false * chi p.q) g = shift (xfield p x g) (-p.d) := by
  unfold xfield
  rw [shift_read, pathAngle_true_chi p hp, add_neg_cancel]
  simp [pathAngle]

/-- The field of line 2 from the one of the moved line 1. -/
theorem field_low (hp : p.good) (x : ℚ) (g : HField) : shift (yfield p x g) (-(p.r - p.d)) = xfield p x g := by
  unfold yfield xfield
  rw [shift_read, pathAngle_true_chi p hp, lowAngle_chi p hp]
  congr 1; funext _; ring

end IGBlueprint.Lib.N79_1Dlp
