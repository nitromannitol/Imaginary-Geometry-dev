import IGBlueprint.Lib.N79_1StyLin
import IGBlueprint.Lib.N79_1TrwBas

/-!
# Second line of node 79.1: `StayFreshAt s` from `FreshAt s`

The proof of `N79_1Fed.stayFreshStep_of`, for the lines of the angle `pathAngle p s`: at a fresh contact the path runs along a line from a near rational height;
this line and the given one do not branch, and the given line does not end at the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD exists_rot_clock rot_simple)
open IGBlueprint.Lib.N79_1Pos (capOut ApartRays time_in subarc_eq)
open IGBlueprint.Lib.N79_1PosSho (apart_map)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn ready_change steps_same halfD_sub halfDisc_le two_readers neg_near edgeField_restrict
  edgeLine_rot rot_through half_ne)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

variable {s : Bool} {p : PairParameters} {I : AnnularCut} {x : ℝ} {h : Fld I.window}

/-! ### Two lines of the edge, one from a smaller half disc -/

/-- The two lines, for the field of the strip. -/
structure TwoEdgeS (s : Bool) (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε y c' ε' y' : ℝ) : Prop where
  two : TwoLinesS s p I c ε y y' (I.edgeField p h c ε)
  big : I.edgeLine p s c ε y h = (lineIn p I s c ε y (I.edgeField p h c ε)).map rot
  sml : I.edgeLine p s c' ε' y' h = ((lineIn p I s c ε y' (I.edgeField p h c ε)).map rot).through (capOut c' ε')
  sim : (I.edgeLine p s c' ε' y' h).Simple

theorem ae_twoEdgeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    {L : CircleWord → Measure DiskPair} (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε y c' ε' y' : ℚ}
    (h0 : 0 < ε) (hε : 2*(ε : ℝ) < min π I.modulus) (hεx : (ε : ℝ) < mid I x) (hy : |(y:ℝ) - c| < ε) (hW : (edgeWord p I s c ε y).ready)
    (h0' : 0 < ε') (hd : |(c':ℝ) - c| + ε' ≤ ε) (hy' : |(y':ℝ) - c'| < ε') (hW' : (edgeWord p I s c' ε' y').ready) :
    ∀ᵐ w ∂L (refWordAt p I s), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → TwoEdgeS s p I h c ε y c' ε' y' := by
  have h0r : (0:ℝ) < ε := by exact_mod_cast h0
  have h0r' : (0:ℝ) < ε' := by exact_mod_cast h0'
  have hW2 := (ready_change hp h0r' hd hy').2 hW'
  have hy2 : |(y':ℝ) - c| < ε := by have := abs_sub_le (y':ℝ) c' c; linarith
  have hle : (ε':ℝ) ≤ ε := by linarith [abs_nonneg ((c':ℝ) - c)]
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I c' ε').1
  obtain ⟨F, -, hF, hF'⟩ := two_readers hp.1 hb hb' (-(y':ℝ)) (pathAngle p s) c' ε' hW2 hW' (neg_near hy')
    fun x hx h1 h2 => steps_same h0r' hd hx h1 h2
  have a1 := edge_transferS hp hI hs ht hx hL s h0' (by linarith) (by linarith)
    (P := fun k => lineIn p I s c' ε' y' k = F k ∧ InHalf c' ε' y' (lineIn p I s c' ε' y' k)) (by
      filter_upwards [(lineIn_spec hp hy' hW').2, hF', ae_lineIn hp hy' hW'] with g g1 g2 g3
      exact ⟨by rw [g1]; exact g2.symm, g3⟩)
  have a2 := edge_transferS hp hI hs ht hx hL s h0 hε hεx
    (P := fun k => F (restrictField (halfDisc c' ε') k) = (lineIn p I s c ε y' k).through (halfD c' ε')ᶜ ∧ TwoLinesS s p I c ε y y' k) (by
      filter_upwards [(lineIn_spec hp hy2 hW2).2, hF, ae_twoLinesS hp hy hy2 hW hW2] with g g1 g2 g3
      refine ⟨?_, g3⟩
      rw [g1, N77_3Fin.Sup.through_through (compl_subset_compl.2 (halfD_sub hd)),
        N43_1Fin.restrict_restrict (N79_1Clo.disc_sub hd) (halfDisc_le (c:ℝ) ε)]
      exact g2)
  filter_upwards [a1, a2] with w w1 w2 h hh
  obtain ⟨b1, b2⟩ := w1 h hh
  obtain ⟨b3, b4⟩ := w2 h hh
  refine ⟨b4, edgeLine_rot b4.fst, ?_, by rw [edgeLine_rot b2]; exact rot_simple b2.simple⟩
  rw [edgeLine_rot b2, rot_through b4.snd.half (fun x hx => half_ne (b4.snd.near hx)), ← b3, b1, edgeField_restrict hI hε h0r hd h]

/-- **The path goes on along the first line.** -/
theorem go_edgeS {c ε y c' ε' y' : ℝ} (H : TwoEdgeS s p I h c ε y c' ε' y') {A : Curve} (hA : A.Simple) {a t a' b' Y : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t < 1)
    (hY : A.run t = pt ((Y:ℂ) * Complex.I)) (hYc : |Y - c| < ε) (h1 : (A.part a t).subarc (I.edgeLine p s c ε y h))
    (ha' : 0 ≤ a') (hat' : a' < t) (htb : t < b') (hb' : b' ≤ 1) (h2 : (A.part a' b').subarc (I.edgeLine p s c' ε' y' h)) :
    ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε y h) := by
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, f6, f7, f8⟩ := H
  set C := lineIn p I s c ε y (I.edgeField p h c ε) with hC
  set D := lineIn p I s c ε y' (I.edgeField p h c ε) with hD
  have hE : (I.edgeLine p s c ε y h).Simple := by rw [f6]; exact rot_simple f1.simple
  have hrot : ∀ q : Sph, rot q = pt ((Y:ℂ) * Complex.I) → q = realPt (-Y) := fun q e => N79_1Edge.injective_rot (by
    rw [e]; show _ = rot (pt _); rw [N79_1Edge.rot_pt]; congr 1; push_cast; ring)
  -- the contact is at a good point
  have hgood : N79_1Cov.Good (I.edgeSteps p c ε) p.q (pathAngle p s) (-Y) := by
    obtain ⟨σ, hσ, e, -⟩ := time_in hA f8 ha' hat' htb hb' h2
    rw [f7] at e f8
    obtain ⟨u, hu, e1⟩ := through_time f8 hσ
    obtain ⟨v, hv, e2⟩ := rot_time f2.simple hu
    exact f5 v hv _ (hrot _ (by rw [← e2, ← e1, e, hY]))
  obtain ⟨p₁, q, hp₁, hpq, hq, e⟩ := subarc_eq hA ha hat ht.le h1
  have hqt : (I.edgeLine p s c ε y h).run q = A.run t := by
    have h3 := congrArg Curve.finish e
    rwa [N31_6.finish_part, N31_6.finish_part] at h3
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [f6, rot_last f1.simple, hY] at hqt
    refine f4 (-Y) ?_ (hrot _ hqt) hgood
    rw [show -Y + c = -(Y - c) by ring, abs_neg]; exact hYc
  have hτ : q ∈ Ioo (0:ℝ) 1 := ⟨hp₁.trans_lt hpq, lt_of_le_of_ne hq hq1⟩
  have hap := apart_map isCompact_univ N79_1Edge.continuous_rot.continuousOn N79_1Edge.injective_rot.injOn (subset_univ _) (subset_univ _)
    f1.simple f2.simple f3 ∅ (capOut c' ε')
  rw [← f7, ← f6, N6_3Fin.through_miss (disjoint_empty _)] at hap
  exact stay_of hA hE ha hat ht h1 hτ hqt hat' htb hτ.1 hτ.2 h2
    (show ((I.edgeLine p s c ε y h).part 0 1).subarc _ from ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (apart_symm hap)

/-- One line of the edge is simple and stays in the closed disc. -/
theorem ae_nearEdgeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    {L : CircleWord → Measure DiskPair} (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε y : ℚ}
    (h0 : 0 < ε) (hε : 2*(ε : ℝ) < min π I.modulus) (hεx : (ε : ℝ) < mid I x) (hy : |(y:ℝ) - c| < ε) (hW : (edgeWord p I s c ε y).ready) :
    ∀ᵐ w ∂L (refWordAt p I s), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
      InHalf c ε y (lineIn p I s c ε y (I.edgeField p h c ε)) :=
  edge_transferS hp hI hs ht hx hL s h0 hε hεx (P := fun k => InHalf c ε y (lineIn p I s c ε y k)) (ae_lineIn hp hy hW)

theorem near_edgeS {c ε y Y : ℝ} (H : InHalf c ε y (lineIn p I s c ε y (I.edgeField p h c ε)))
    (e : pt ((Y:ℂ) * Complex.I) ∈ (I.edgeLine p s c ε y h).trace) : |Y - c| ≤ ε := by
  rw [edgeLine_rot H, N30_2Trace.trace_map _ N79_1Edge.continuous_rot] at e
  obtain ⟨_, h1, h2⟩ := e
  obtain ⟨z, hz, rfl⟩ := H.near h1
  rw [N79_1Edge.rot_pt] at h2
  have h3 : -Complex.I * z = Y * Complex.I := OnePoint.coe_injective h2
  have h4 : z = -Y := by
    have := congrArg (Complex.I * ·) h3
    simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at this
    rw [this, mul_right_comm, Complex.I_mul_I]; ring
  rw [mem_closedBall_iff_norm, h4] at hz
  rwa [show -(Y:ℂ) - -(c:ℂ) = ((-(Y - c) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg] at hz

/-- **At fresh contacts the path stays on the line**, from `FreshAt s`. -/
theorem stayFreshAt_of (s : Bool) (hF : FreshAt s) : StayFreshAt s := by
  intro p I hp hI hs ht x hx L hL
  have h1 : ∀ᵐ w ∂L (refWordAt p I s), ∀ n : ℕ, ∀ A : Curve, RefLineAt I x w.1 s A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.base → Fresh A t →
        EdgeAtS s p I h A t (1 / (n + 1)) :=
    ae_all_iff.2 fun n => hF (1 / (n + 1)) (by positivity) p I hp hI hs ht x hx L hL
  have h2 : ∀ᵐ w ∂L (refWordAt p I s), ∀ c ε y c' ε' y' : ℚ, 0 < ε → 2*(ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |(y:ℝ) - c| < ε →
      (edgeWord p I s c ε y).ready → 0 < ε' → |(c':ℝ) - c| + ε' ≤ ε → |(y':ℝ) - c'| < ε' → (edgeWord p I s c' ε' y').ready →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → TwoEdgeS s p I h c ε y c' ε' y' := by
    simp only [ae_all_iff]
    intro c ε y c' ε' y' a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ae_twoEdgeS hp hI hs ht hx hL a1 a2 a3 a4 a5 a6 a7 a8 a9
  have h3 : ∀ᵐ w ∂L (refWordAt p I s), ∀ c ε y : ℚ, 0 < ε → 2*(ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |(y:ℝ) - c| < ε →
      (edgeWord p I s c ε y).ready → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        InHalf c ε y (lineIn p I s c ε y (I.edgeField p h c ε)) := by
    simp only [ae_all_iff]
    intro c ε y a1 a2 a3 a4 a5
    exact ae_nearEdgeS hp hI hs ht hx hL a1 a2 a3 a4 a5
  filter_upwards [h1, h2, h3] with w h1 h2 h3 A hA h hh c ε y hO a t ha hat ht1 hK hd hsub
  obtain ⟨⟨z, hz, hzt⟩, hfr⟩ := hK
  set Y := z.im with hY
  have hzY : z = (Y:ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hY, show z.re = 0 from hz]
  have hYt : A.run t = pt ((Y:ℂ) * Complex.I) := by rw [← hzt, hzY]
  have hYc : |Y - c| < ε := by
    obtain ⟨z', hz', e⟩ := hd
    have : z' = (Y:ℂ) * Complex.I := OnePoint.coe_injective (e.trans hYt)
    rw [mem_ball_iff_norm, this, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real] at hz'
    exact hz'
  have hW : (edgeWord p I s c ε y).ready := hO.ready
  have hm : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (mid I x) ((ε - |Y - c|) / 2) from lt_min hm (by linarith))
  have ht0 := ha.trans hat
  obtain ⟨c', ε', y', a', b', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h1 n A hA h hh t ⟨ht0, ht1⟩ ⟨z, hz, hzt⟩ hfr
  rcases e5 with ⟨e5, -, -⟩ | ⟨a1, a2, y₁, rfl⟩
  · exact absurd e5 ht0.ne'
  have g1 := e3.trans hn
  have g2 := g1.trans_le (min_le_left _ _)
  have g3 := g1.trans_le (min_le_right _ _)
  have g4 := near_edgeS (h3 c' ε' y₁ e1 e2 g2 e4 e6 h hh) (Y := Y) (by
    rw [← hYt]
    obtain ⟨p₁, hp₁, q₁, hq₁, e⟩ := e9
    have h5 : A.run t ∈ (A.part a' b').trace := by
      rw [N15_1.trace_part A a1.le (a2.trans e7).le e8.le]; exact ⟨t, ⟨a2.le, e7.le⟩, rfl⟩
    rw [← e, N15_1.trace_part _ hp₁.1 hq₁.1 hq₁.2] at h5
    obtain ⟨u, hs, h6⟩ := h5
    exact ⟨u, ⟨hp₁.1.trans hs.1, hs.2.trans hq₁.2⟩, h6⟩)
  have g5 : |(c':ℝ) - c| + ε' ≤ ε := by
    have := abs_sub_le (c':ℝ) Y c
    rw [abs_sub_comm (c':ℝ) Y] at this
    linarith
  exact go_edgeS (h2 c ε y c' ε' y₁ hO.pos hO.small hO.lt hO.near hW e1 g5 e4 e6 h hh) hA.1 ha.le hat ht1 hYt hYc hsub a1.le a2 e7 e8.le e9

end IGBlueprint.Lib.N79_1Sty
