import IGBlueprint.Lib.N79_1SndTailDeep
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import IGBlueprint.Lib.N27_3_OrientPrefix
import IGBlueprint.Lib.N10_9MsFin

/-!
# `StoppedContinues` (79.1) from two named parts

A stopped line 2 which is high enough has a point off all translates of line 1.  From such a point the outer edge is
reached by a simple arc in the strip which meets neither the older piece of line 2 nor a translate of line 1
(Janiszewski, read through the exponential map).  Line 2, run until it first meets this arc, and then the arc, is the
curve which is asked for.  The two parts left are: a stopped line 2 has no piece on a translate of line 1, and the
continued curve is in order with line 1.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root79StoppedCont

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79XCover IGBlueprint.Root79TailDeep
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-- Part: a stopped line 2 has no piece in the strip which lies on one translate of line 1. -/
def StoppedMeetsThin (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ G0 B : Curve, I.graphAt p h false G0 →
    G0.finish ∈ I.receive false → I.lineBefore p h true B → ∀ j : ℤ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ t ∈ Icc a b, B.run t ∈ I.strip) → ∃ t ∈ Icc a b, B.run t ∉ (liftShift G0 j).trace

/-- Part: a stopped line 2, cut at a time `T` and continued to the outer edge by a simple arc which meets no translate of
line 1, is in order with line 1. -/
def OrderedOfStopped (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ G0 B β : Curve, I.graphAt p h false G0 →
    G0.finish ∈ I.receive false → I.lineBefore p h true B → ∀ T ∈ Ioc (0 : ℝ) 1, β.Simple →
      β.start = (B.part 0 T).finish → β.finish ∈ I.oneEdge → (∀ t ∈ Ico (0 : ℝ) 1, β.run t ∈ I.strip) →
      (∀ q ∈ (B.part 0 T).trace, q ∈ β.trace → q = (B.part 0 T).finish) →
      (∀ j : ℤ, Disjoint β.trace (liftShift G0 j).trace) → I.ordered (G0, (B.part 0 T).join β)

theorem value_continuousOn (c : Curve) (hc : LineFinite c) :
    ContinuousOn (fun t => value (c.run t)) unitInterval := by
  refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
  exact (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn.congr fun t ht => (hc t ht).symm

theorem trace_liftShift (G : Curve) (hG : LineFinite G) (j : ℤ) :
    (liftShift G j).trace = (fun t => pt (deck j (value (G.run t)))) '' unitInterval := by
  have e : liftShift G j = Curve.ofFun (fun t => pt (deck j (value (G.run t)))) := by
    refine IGBlueprint.Lib.N17_2Chart.ofFun_congr fun u => ?_
    show atInfinity (deck j) (G.run u) = pt (deck j (value (G.run u)))
    conv_lhs => rw [hG u u.2]
    rfl
  rw [e]
  refine IGBlueprint.Lib.N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn ?_)
  exact ((value_continuousOn G hG).add continuousOn_const)

theorem part0_part0 (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part 0 a).part 0 b = c.part 0 (a * b) := by
  refine IGBlueprint.Lib.N17_2Chart.ofFun_congr fun u => ?_
  have m : 0 + (b - 0) * (u : ℝ) = b * u := by ring
  have m' : 0 + (a * b - 0) * (u : ℝ) = a * (b * u) := by ring
  rw [m, m']
  exact IGBlueprint.Lib.N1_1.part_run c ha (unitInterval.mul_mem hb u.2)

/-- **The outer edge is reached.**  Every point high enough in the strip and off all translates of `G0` is joined to the
outer edge by a simple arc in the strip which meets neither `A` nor a translate of `G0`. -/
theorem outerReach (I : AnnularCut) (hM : 0 < I.modulus) (G0 A : Curve) (Gs : G0.Simple)
    (Gf : G0.finish ∈ I.oneEdge) (Gfirst : G0.firstTime I.oneEdge = 1)
    (Gtr : G0.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) (Atr : A.trace ⊆ I.strip ∪ I.base) :
    ∃ m < I.modulus, ∀ z : ℂ, m < z.re → z.re < I.modulus → (∀ j : ℤ, pt z ∉ (liftShift G0 j).trace) →
      ∃ β : Curve, β.Simple ∧ β.start = pt z ∧ β.finish ∈ I.oneEdge ∧ (∀ t ∈ Ico (0 : ℝ) 1, β.run t ∈ I.strip) ∧
        Disjoint β.trace A.trace ∧ ∀ j : ℤ, Disjoint β.trace (liftShift G0 j).trace := by
  set M : ℝ := I.modulus with hMd
  have Gfin : LineFinite G0 := lineFinite_of Gtr
  have Afin : LineFinite A := lineFinite_of (Atr.trans subset_union_left)
  set g : ℝ → ℂ := fun t => value (G0.run t) with hg
  set a : ℝ → ℂ := fun t => value (A.run t) with haa
  have gc : ContinuousOn g unitInterval := value_continuousOn G0 Gfin
  have ac : ContinuousOn a unitInterval := value_continuousOn A Afin
  have one : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have gend : (g 1).re = M := by
    obtain ⟨z, hz, e⟩ := Gf
    have e' : G0.run 1 = pt z := e.symm
    show (value (G0.run 1)).re = M
    rw [e']; exact hz
  have glt : ∀ t ∈ unitInterval, t < 1 → (g t).re < M := by
    intro t ht t1
    have mem : G0.run t ∈ G0.trace := mem_image_of_mem _ ht
    rcases Gtr mem with (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩) | h1
    · have : g t = v := by show value (G0.run t) = v; rw [← ev]; rfl
      rw [this]; exact hv.2
    · have : g t = v := by show value (G0.run t) = v; rw [← ev]; rfl
      rw [this, show v.re = 0 from hv]; exact hM
    · have le : G0.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, fun x hx => by
          rcases hx with rfl | hx
          · exact zero_le_one
          · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨ht, h1⟩)
      rw [Gfirst] at le
      exact absurd le (not_le.2 t1)
  have alt : ∀ t ∈ unitInterval, (a t).re < M := by
    intro t ht
    have mem : A.run t ∈ A.trace := mem_image_of_mem _ ht
    rcases Atr mem with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · have : a t = v := by show value (A.run t) = v; rw [← ev]; rfl
      rw [this]; exact hv.2
    · have : a t = v := by show value (A.run t) = v; rw [← ev]; rfl
      rw [this, show v.re = 0 from hv]; exact hM
  -- the last part of `G0` turns by less than a full turn
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (gc 1 one) 1 one_pos
  set η : ℝ := min (δ / 2) (1 / 2) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : η ≤ δ / 2 := min_le_left _ _
  have η2 : η ≤ 1 / 2 := min_le_right _ _
  have nearEnd : ∀ t ∈ Icc (1 - η) 1, t ∈ unitInterval ∧ |(g t).im - (g 1).im| < 1 := by
    intro t ht
    have tI : t ∈ unitInterval := ⟨by linarith [ht.1], ht.2⟩
    refine ⟨tI, ?_⟩
    have d : dist t 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hδ tI d
    rw [dist_eq_norm] at this
    rw [← Complex.sub_im]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm _) this
  -- the largest heights
  have sub1 : Icc (0 : ℝ) (1 - η) ⊆ unitInterval := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨u1, hu1, max1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ 1 - η))
    (Complex.continuous_re.comp_continuousOn (gc.mono sub1))
  obtain ⟨uA, huA, maxA⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn ac)
  set c1 : ℝ := (g u1).re with hc1
  set cA : ℝ := (a uA).re with hcA
  have c1M : c1 < M := glt u1 (sub1 hu1) (by linarith [hu1.2])
  have cAM : cA < M := alt uA huA
  have le1 : ∀ t ∈ Icc (0 : ℝ) (1 - η), (g t).re ≤ c1 := fun t ht => max1 ht
  have leA : ∀ t ∈ unitInterval, (a t).re ≤ cA := fun t ht => maxA ht
  set c3 : ℝ := max (max c1 cA) 0 with hc3
  have c3M : c3 < M := max_lt (max_lt c1M cAM) hM
  have rc : ContinuousWithinAt (fun t => (g t).re) unitInterval 1 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt (gc 1 one)
  obtain ⟨δ2, δ20, hδ2⟩ := Metric.continuousWithinAt_iff.1 rc (M - c3) (sub_pos.2 c3M)
  set t2 : ℝ := 1 - min (δ2 / 2) (η / 2) with ht2
  have k0 : 0 < min (δ2 / 2) (η / 2) := lt_min (by linarith) (by linarith)
  have k1 : min (δ2 / 2) (η / 2) ≤ δ2 / 2 := min_le_left _ _
  have k2 : min (δ2 / 2) (η / 2) ≤ η / 2 := min_le_right _ _
  have t2lt : t2 < 1 := by rw [ht2]; linarith
  have t2gt : 1 - η < t2 := by rw [ht2]; linarith
  have t2I : t2 ∈ unitInterval := ⟨by linarith, t2lt.le⟩
  have high : ∀ t ∈ Icc t2 1, c3 < (g t).re := by
    intro t ht
    have tI : t ∈ unitInterval := ⟨t2I.1.trans ht.1, ht.2⟩
    have d : dist t 1 < δ2 := by
      have := ht.1
      rw [ht2] at this
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [ht.2]⟩
    have := hδ2 tI d
    rw [Real.dist_eq, gend] at this
    have := (abs_lt.1 this).1
    linarith
  have sub2 : Icc (0 : ℝ) t2 ⊆ unitInterval := fun t ht => ⟨ht.1, ht.2.trans t2lt.le⟩
  have sub3 : Icc t2 1 ⊆ unitInterval := fun t ht => ⟨t2I.1.trans ht.1, ht.2⟩
  obtain ⟨u2, hu2, max2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 t2I.1)
    (Complex.continuous_re.comp_continuousOn (gc.mono sub2))
  set c2 : ℝ := (g u2).re with hc2
  have c2M : c2 < M := glt u2 (sub2 hu2) (lt_of_le_of_lt hu2.2 t2lt)
  have le2 : ∀ t ∈ Icc (0 : ℝ) t2, (g t).re ≤ c2 := fun t ht => max2 ht
  set m : ℝ := max c2 (max cA 0) with hm
  have mM : m < M := max_lt c2M (max_lt cAM hM)
  -- the ring picture
  set E : ℂ → ℂ := fun w => cexp (w - M) with hE
  have Ec : Continuous E := by fun_prop
  have En : ∀ w, ‖E w‖ = Real.exp (w.re - M) := fun w => by
    simp only [hE, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have Eeq : ∀ v w : ℂ, E v = E w → ∃ n : ℤ, v = w + n * (2 * π * Complex.I) := by
    intro v w h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact ⟨n, by linear_combination hn⟩
  have inj : ∀ s t : ℝ, s ∈ Icc (1 - η) 1 → t ∈ Icc (1 - η) 1 → E (g s) = E (g t) → s = t := by
    intro s t hs ht h
    obtain ⟨n, hn⟩ := Eeq _ _ h
    obtain ⟨sI, hsi⟩ := nearEnd s hs
    obtain ⟨tI, hti⟩ := nearEnd t ht
    have im : (g s).im = (g t).im + n * (2 * π) := by
      rw [hn]; simp
    have small : |(n : ℝ) * (2 * π)| < 2 := by
      have e : (n : ℝ) * (2 * π) = ((g s).im - (g 1).im) - ((g t).im - (g 1).im) := by rw [im]; ring
      rw [e]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have n0 : n = 0 := by
      by_contra ne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs ne
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at small
      have h2 := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
      have := Real.pi_gt_three
      linarith
    have gg : g s = g t := by rw [hn, n0]; simp
    have : G0.run s = G0.run t := by
      rw [Gfin s sI, Gfin t tI]
      exact congrArg pt gg
    exact Gs sI tI this
  set S1 : Set ℂ := Metric.closedBall 0 (Real.exp (-M)) with hS1
  set S2 : Set ℂ := (fun t => E (a t)) '' unitInterval with hS2
  set S3 : Set ℂ := (fun t => E (g t)) '' Icc 0 t2 with hS3
  set τa : Set ℂ := (fun t => E (g t)) '' Icc t2 1 with hτa
  set X1 : Set ℂ := S1 ∪ S2 ∪ S3 with hX1
  have X1c : IsCompact X1 :=
    ((isCompact_closedBall _ _).union (isCompact_Icc.image_of_continuousOn (Ec.comp_continuousOn ac))).union
      (isCompact_Icc.image_of_continuousOn (Ec.comp_continuousOn (gc.mono sub2)))
  have τcont : ContinuousOn (fun t => E (g t)) (Icc t2 1) := Ec.comp_continuousOn (gc.mono sub3)
  have τc : IsCompact τa := isCompact_Icc.image_of_continuousOn τcont
  have τinj : InjOn (fun t => E (g t)) (Icc t2 1) := fun s hs t ht h =>
    inj s t ⟨t2gt.le.trans hs.1, hs.2⟩ ⟨t2gt.le.trans ht.1, ht.2⟩ h
  have τcompl : IsConnected τaᶜ :=
    InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc t2lt τcont τinj
  have meetOne : X1 ∩ τa = {E (g t2)} := by
    apply Subset.antisymm
    · rintro q ⟨hq1, t, ht, rfl⟩
      have hi := high t ht
      have q1 : (g t).re ≤ c1 → False := fun h => by
        have : c1 ≤ c3 := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      rcases hq1 with (h1 | ⟨s, hs, es⟩) | ⟨s, hs, es⟩
      · rw [hS1, Metric.mem_closedBall, dist_zero_right, En, Real.exp_le_exp] at h1
        have : (0 : ℝ) ≤ c3 := le_max_right _ _
        linarith
      · have := congrArg norm es
        simp only [En, Real.exp_eq_exp] at this
        have h2 : cA ≤ c3 := (le_max_right _ _).trans (le_max_left _ _)
        have := leA s hs
        linarith
      · have nr := congrArg norm es
        simp only [En, Real.exp_eq_exp] at nr
        have sn : 1 - η ≤ s := by
          by_contra h
          rw [not_le] at h
          have := le1 s ⟨hs.1, h.le⟩
          exact q1 (by linarith)
        have st : s = t := inj s t ⟨sn, hs.2.trans t2lt.le⟩ ⟨t2gt.le.trans ht.1, ht.2⟩ es
        have : t = t2 := le_antisymm (st ▸ hs.2) ht.1
        rw [this]; rfl
    · rintro q rfl
      exact ⟨Or.inr ⟨t2, ⟨t2I.1, le_rfl⟩, rfl⟩, t2, ⟨le_rfl, t2lt.le⟩, rfl⟩
  have normX : ∀ q ∈ X1 ∪ τa, ‖q‖ ≤ 1 := by
    have key : ∀ w : ℂ, w.re ≤ M → ‖E w‖ ≤ 1 := fun w h => by
      rw [En, Real.exp_le_one_iff]; linarith
    rintro q (((h1 | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · rw [hS1, Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (by rw [Real.exp_le_one_iff]; linarith)
    · exact key _ (alt s hs).le
    · exact key _ (glt s (sub2 hs) (lt_of_le_of_lt hs.2 t2lt)).le
    · refine key _ ?_
      rcases hs.2.lt_or_eq with h | h
      · exact (glt s (sub3 hs) h).le
      · rw [h, gend]
  refine ⟨m, mM, fun z mz zM off => ?_⟩
  -- the point is in the open ring, off the two sets
  set a0 : ℂ := E z with ha0
  have a0n : ‖a0‖ = Real.exp (z.re - M) := En z
  have a00 : 0 < ‖a0‖ := by rw [a0n]; exact Real.exp_pos _
  have a01 : ‖a0‖ < 1 := by rw [a0n, Real.exp_lt_one_iff]; linarith
  have m0 : 0 ≤ m := (le_max_right cA 0).trans (le_max_right _ _)
  have mA : cA ≤ m := (le_max_left cA 0).trans (le_max_right _ _)
  have m2 : c2 ≤ m := le_max_left _ _
  set b : ℂ := ((2 / ‖a0‖ : ℝ) : ℂ) * a0 with hb
  have bn : ‖b‖ = 2 := by
    rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos a00),
      div_mul_cancel₀ _ a00.ne']
  have far : ∀ q : ℂ, ‖a0‖ ≤ ‖q‖ → q ∉ X1 := by
    intro q hq
    have low : ∀ w : ℂ, w.re ≤ m → E w = q → False := by
      intro w hw e
      rw [← e, a0n, En, Real.exp_le_exp] at hq
      linarith
    rintro ((h1 | ⟨s, hs, e⟩) | ⟨s, hs, e⟩)
    · rw [hS1, Metric.mem_closedBall, dist_zero_right] at h1
      have := hq.trans h1
      rw [a0n, Real.exp_le_exp] at this
      linarith
    · exact low _ ((leA s hs).trans mA) e
    · exact low _ ((le2 s hs).trans m2) e
  have zoff : ∀ t ∈ unitInterval, E (g t) ≠ a0 := by
    intro t ht e
    obtain ⟨n, hn⟩ := Eeq _ _ e.symm
    refine off n ?_
    rw [trace_liftShift G0 Gfin]
    refine ⟨t, ht, ?_⟩
    show pt (deck n (g t)) = pt z
    refine congrArg pt ?_
    rw [hn]
    simp only [deck, fullTurn]
    push_cast
    ring
  have a0X : a0 ∉ X1 ∪ τa := by
    rintro (h | ⟨s, hs, e⟩)
    · exact far a0 le_rfl h
    · exact zoff s (sub3 hs) e
  have bX : b ∉ X1 ∪ τa := fun h => by
    have := normX b h
    rw [bn] at this
    linarith
  have r1 : b ∈ connectedComponentIn X1ᶜ a0 := by
    set R : Set ℂ := (fun r : ℝ => (r : ℂ) * a0) '' Icc 1 (2 / ‖a0‖) with hR
    have one2 : (1 : ℝ) ≤ 2 / ‖a0‖ := by
      rw [le_div_iff₀ a00]; linarith
    have Rc : IsPreconnected R := isPreconnected_Icc.image _ (by fun_prop)
    have Rs : R ⊆ X1ᶜ := by
      rintro q ⟨r, hr, rfl⟩
      refine far _ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos hr.1)]
      exact le_mul_of_one_le_left a00.le hr.1
    exact Rc.subset_connectedComponentIn ⟨1, ⟨le_rfl, one2⟩, by simp⟩ Rs ⟨_, ⟨one2, le_rfl⟩, rfl⟩
  have r2 : b ∈ connectedComponentIn τaᶜ a0 :=
    τcompl.isPreconnected.subset_connectedComponentIn (fun h => a0X (Or.inr h)) Subset.rfl (fun h => bX (Or.inr h))
  have both : b ∈ connectedComponentIn (X1 ∪ τa)ᶜ a0 :=
    QuantumZipper.CA.Topo.janiszewski X1c τc (by rw [meetOne]; exact isPreconnected_singleton) a0X bX r1 r2
  set W : Set ℂ := connectedComponentIn (X1 ∪ τa)ᶜ a0 with hW
  have Wo : IsOpen W := (X1c.union τc).isClosed.isOpen_compl.connectedComponentIn
  have ab : a0 ≠ b := fun e => by
    rw [← e] at bn; linarith
  obtain ⟨σ, ⟨σc, σi, σ0, σ1⟩, σW⟩ := IGBlueprint.Lib.N27_3.exists_arc_in_open Wo isPreconnected_connectedComponentIn
    (mem_connectedComponentIn a0X) both ab
  have σX : ∀ s ∈ unitInterval, σ s ∉ X1 ∪ τa := fun s hs =>
    connectedComponentIn_subset _ _ (σW (mem_image_of_mem σ hs))
  -- stop at the first hit of the outer circle
  have nc : ContinuousOn (fun s => ‖σ s‖) (Icc 0 1) := σc.norm
  set H : Set ℝ := unitInterval ∩ (fun s => ‖σ s‖) ⁻¹' {1} with hH
  have Hne : H.Nonempty := by
    have : (1 : ℝ) ∈ Icc (‖σ 0‖) (‖σ 1‖) := by rw [σ0, σ1, bn]; exact ⟨a01.le, one_le_two⟩
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one nc this
    exact ⟨s, hs, e⟩
  have Hcl : IsClosed H := nc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have Hb : BddBelow H := ⟨0, fun x hx => hx.1.1⟩
  set T : ℝ := sInf H with hT
  have TH : T ∈ H := Hcl.csInf_mem Hne Hb
  have T1 : T ≤ 1 := TH.1.2
  have Tn : ‖σ T‖ = 1 := TH.2
  have T0 : 0 < T := by
    refine lt_of_le_of_ne TH.1.1 fun e => ?_
    rw [← e, σ0] at Tn
    linarith
  have before : ∀ s ∈ Ico (0 : ℝ) T, ‖σ s‖ < 1 := by
    intro s hs
    by_contra h
    rw [not_lt] at h
    have s1 : s ≤ 1 := hs.2.le.trans T1
    have : (1 : ℝ) ∈ Icc (‖σ 0‖) (‖σ s‖) := by rw [σ0]; exact ⟨a01.le, h⟩
    obtain ⟨s', hs', e⟩ := intermediate_value_Icc hs.1 (nc.mono (Icc_subset_Icc_right s1)) this
    have : s' ∈ H := ⟨⟨hs'.1, hs'.2.trans s1⟩, e⟩
    exact absurd (csInf_le Hb this) (not_le.2 (lt_of_le_of_lt hs'.2 hs.2))
  have Tm : ∀ u ∈ unitInterval, T * u ∈ unitInterval := fun u hu => unitInterval.mul_mem TH.1 hu
  have inner : ∀ s ∈ unitInterval, Real.exp (-M) < ‖σ s‖ := by
    intro s hs
    have := σX s hs
    by_contra h
    rw [not_lt] at h
    exact this (Or.inl (Or.inl (Or.inl (by rw [hS1, Metric.mem_closedBall, dist_zero_right]; exact h))))
  have σne : ∀ s ∈ unitInterval, σ s ≠ 0 := fun s hs e => by
    have := inner s hs
    rw [e, norm_zero] at this
    exact absurd this (not_lt.2 (Real.exp_pos _).le)
  -- lift to the strip
  have γc : Continuous fun u : unitInterval => σ (T * u) :=
    σc.comp_continuous (continuous_const.mul continuous_subtype_val) fun u => Tm u u.2
  set γ : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ⟨fun u => ⟨σ (T * u), σne _ (Tm u u.2)⟩, γc.subtype_mk _⟩ with hγ
  have γ0 : γ 0 = ⟨cexp (z - M), Complex.exp_ne_zero _⟩ := by
    refine Subtype.ext ?_
    show σ (T * ((0 : unitInterval) : ℝ)) = E z
    rw [Set.Icc.coe_zero, mul_zero, σ0]
  set L := Complex.isCoveringMap_exp.liftPath γ (z - M) γ0 with hL
  set l : ℝ → ℂ := IccExtend zero_le_one L with hl
  have lc : Continuous l := L.continuous.Icc_extend'
  have lex : ∀ u ∈ unitInterval, cexp (l u) = σ (T * u) := by
    intro u hu
    have := congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ (z - M) γ0) ⟨u, hu⟩
    have := congrArg Subtype.val this
    rw [hl, IccExtend_of_mem _ _ hu]
    exact this
  have l0 : l 0 = z - M := by
    rw [hl, IccExtend_of_mem _ _ zero]
    exact Complex.isCoveringMap_exp.liftPath_zero γ (z - M) γ0
  set F : ℝ → Sph := fun u => pt (l u + M) with hF
  have Fc : ContinuousOn F unitInterval := (OnePoint.continuous_coe.comp (lc.add continuous_const)).continuousOn
  have Fi : InjOn F unitInterval := by
    intro u hu v hv e
    have e' : l u = l v := add_right_cancel (OnePoint.coe_injective e)
    have : σ (T * u) = σ (T * v) := by rw [← lex u hu, ← lex v hv, e']
    exact mul_left_cancel₀ T0.ne' (σi (Tm u hu) (Tm v hv) this)
  obtain ⟨βs, β0, β1, βtr, -⟩ := IGBlueprint.Lib.N79_1Lift.simple_ends Fc Fi
  have lre : ∀ u ∈ unitInterval, Real.exp (l u).re = ‖σ (T * u)‖ := fun u hu => by
    rw [← lex u hu, Complex.norm_exp]
  have re_add : ∀ u, (l u + M).re = (l u).re + M := fun u => by simp
  have F1 : (l 1 + M).re = M := by
    have := lre 1 one
    rw [mul_one, Tn, Real.exp_eq_one_iff] at this
    rw [re_add, this, zero_add]
  have off1 : ∀ u ∈ unitInterval, ∀ w : ℂ, l u + M = w → E w = σ (T * u) := by
    intro u hu w e
    rw [← lex u hu, ← e, hE]
    simp
  refine ⟨Curve.ofFun F, βs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [β0]
    show pt (l 0 + M) = pt z
    rw [l0, sub_add_cancel]
  · rw [β1]
    exact ⟨l 1 + M, F1, rfl⟩
  · intro t ht
    have tI : t ∈ unitInterval := ⟨ht.1, ht.2.le⟩
    obtain ⟨u, hu, eu⟩ := βtr (mem_image_of_mem _ tI)
    have u1 : u < 1 := by
      refine lt_of_le_of_ne hu.2 fun e => ?_
      have : (Curve.ofFun F).run t = (Curve.ofFun F).run 1 := by
        rw [← eu, e]
        exact β1.symm
      exact ht.2.ne (βs tI one this)
    have Tu : T * u < T := mul_lt_of_lt_one_right T0 u1
    have hi : Real.exp (l u).re < 1 := by
      rw [lre u hu]; exact before _ ⟨(Tm u hu).1, Tu⟩
    have lo : Real.exp (-M) < Real.exp (l u).re := by
      rw [lre u hu]; exact inner _ (Tm u hu)
    rw [Real.exp_lt_one_iff] at hi
    rw [Real.exp_lt_exp] at lo
    rw [← eu]
    refine ⟨l u + M, ?_, rfl⟩
    show (l u + M).re ∈ Ioo 0 M
    rw [re_add]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.disjoint_left]
    rintro q hq ⟨s, hs, es⟩
    obtain ⟨u, hu, eu⟩ := βtr hq
    have e : l u + M = a s := by
      refine OnePoint.coe_injective ?_
      show pt (l u + M) = pt (a s)
      rw [← Afin s hs, es, ← eu]
    refine σX _ (Tm u hu) (Or.inl (Or.inl (Or.inr ⟨s, hs, ?_⟩)))
    exact off1 u hu _ e
  · intro j
    rw [Set.disjoint_left, trace_liftShift G0 Gfin]
    rintro q hq ⟨s, hs, es⟩
    obtain ⟨u, hu, eu⟩ := βtr hq
    have e : l u + M = deck j (g s) := OnePoint.coe_injective (eu.trans es.symm)
    have ee : E (g s) = σ (T * u) := by
      rw [← off1 u hu _ e, hE]
      refine (Complex.exp_eq_exp_iff_exists_int.2 ⟨-j, ?_⟩)
      simp only [deck, fullTurn]
      push_cast
      ring
    refine σX _ (Tm u hu) ?_
    rcases le_total s t2 with h | h
    · exact Or.inl (Or.inr ⟨s, ⟨hs.1, h⟩, ee⟩)
    · exact Or.inr ⟨s, ⟨h, hs.2⟩, ee⟩

/-- **`StoppedContinues` from the two parts.** -/
theorem stoppedContinues_of (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hT : StoppedMeetsThin p) (hO : OrderedOfStopped p) : StoppedContinues p := by
  intro I good
  have lI := hL I good.1 good.2.1
  have hM : 0 < I.modulus := good.1.2.2.2.1
  have levels : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ B, I.lineBefore p h true B ∧
      (∃ w, B.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
      B.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · exact (lI.2.1 true n hn).mono fun h x _ => x
    · exact ae_of_all _ fun h x => absurd x hn
  filter_upwards [levels, lI.2.2.2.1, hT I good, hO I good] with h lev cmp thin ord
  intro G0 A hG0 hrec hA _
  obtain ⟨m, mM, reach⟩ := outerReach I hM G0 A hG0.1 hG0.2.2.1 hG0.2.2.2.1 hG0.2.2.2.2.1 hA.2.2.2.1
  have one : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have finite : ∀ c : Curve, c.trace ⊆ I.strip ∪ I.base → LineFinite c := fun c hc =>
    lineFinite_of (hc.trans subset_union_left)
  have below : ∀ c : Curve, c.trace ⊆ I.strip ∪ I.base → ∀ t ∈ unitInterval, (value (c.run t)).re < I.modulus := by
    intro c hc t ht
    rcases hc (mem_image_of_mem _ ht) with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · rw [← ev]; exact hv.2
    · rw [← ev]
      show v.re < I.modulus
      rw [show v.re = 0 from hv]; exact hM
  have Atr := hA.2.2.2.1
  obtain ⟨uA, huA, maxA⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (Complex.continuous_re.comp_continuousOn (value_continuousOn A (finite A Atr)))
  set cA : ℝ := (value (A.run uA)).re with hcA
  have leA : ∀ t ∈ unitInterval, (value (A.run t)).re ≤ cA := fun t ht => maxA ht
  set m' : ℝ := max m (max cA 0) with hm'
  have m'M : m' < I.modulus := max_lt mM (max_lt (below A Atr uA huA) hM)
  have mm : m ≤ m' := le_max_left _ _
  have mA : cA ≤ m' := (le_max_left cA 0).trans (le_max_right _ _)
  have m0 : 0 ≤ m' := (le_max_right cA 0).trans (le_max_right _ _)
  -- a stopped line 2 which ends above all of this
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 m'M)
  obtain ⟨B, hB, ⟨w, Bw, wre⟩, -⟩ := lev n (by linarith)
  have Btr := hB.2.2.2.1
  have wm : m' < w.re := by rw [wre]; linarith
  have Bfin : LineFinite B := finite B Btr
  have AB : A.Prefix B := by
    rcases cmp true A B hA hB with h1 | ⟨t, ht, e⟩
    · exact h1
    exfalso
    have : B.finish = A.run t := by
      rw [← e]; exact IGBlueprint.Lib.N31_6.finish_part A 0 t
    have v : value (A.run t) = w := by rw [← this, Bw]; rfl
    have := leA t ht
    rw [v] at this
    linarith
  -- a point of its end off all translates of line 1
  have v1 : (value (B.run 1)).re = w.re := by
    have : B.run 1 = pt w := Bw
    rw [this]; rfl
  have rc : ContinuousWithinAt (fun t => (value (B.run t)).re) unitInterval 1 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt (value_continuousOn B Bfin 1 one)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 rc (w.re - m') (sub_pos.2 wm)
  set c : ℝ := 1 - min (δ / 2) (1 / 2) with hc
  have k0 : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have k1 : min (δ / 2) (1 / 2 : ℝ) ≤ δ / 2 := min_le_left _ _
  have k2 : min (δ / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have c0 : 0 ≤ c := by rw [hc]; linarith
  have c1 : c < 1 := by rw [hc]; linarith
  have instrip : ∀ t ∈ Icc c 1, B.run t ∈ I.strip ∧ m' < (value (B.run t)).re := by
    intro t ht
    have tI : t ∈ unitInterval := ⟨c0.trans ht.1, ht.2⟩
    have d : dist t 1 < δ := by
      have := ht.1
      rw [hc] at this
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [ht.2]⟩
    have := hδ tI d
    rw [Real.dist_eq, v1] at this
    have hi : m' < (value (B.run t)).re := by
      have := (abs_lt.1 this).1
      linarith
    refine ⟨?_, hi⟩
    rw [Bfin t tI]
    exact ⟨_, ⟨lt_of_le_of_lt m0 hi, below B Btr t tI⟩, rfl⟩
  have Bc : Continuous B.run := IGBlueprint.Lib.N17_2Window.continuous_run B
  have free : ∃ t0 ∈ Icc c 1, ∀ j : ℤ, B.run t0 ∉ (liftShift G0 j).trace := by
    by_contra none
    push Not at none
    have : Nonempty (Icc c 1) := ⟨⟨c, le_rfl, c1.le⟩⟩
    have cl : ∀ j : ℤ, IsClosed {t : Icc c 1 | B.run t ∈ (liftShift G0 j).trace} := fun j =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run (liftShift G0 j))).isClosed.preimage
        (Bc.comp continuous_subtype_val)
    have all : (⋃ j : ℤ, {t : Icc c 1 | B.run t ∈ (liftShift G0 j).trace}) = univ :=
      eq_univ_of_forall fun t => mem_iUnion.2 (none t.1 t.2)
    obtain ⟨j, x, hx⟩ := nonempty_interior_of_iUnion_of_closed cl all
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have x1 := x.2.1
    have x2 := x.2.2
    have lo : max c (x.1 - ε / 2) < min 1 (x.1 + ε / 2) :=
      max_lt (lt_min c1 (by linarith)) (lt_min (by linarith) (by linarith))
    have inc : ∀ t ∈ Icc (max c (x.1 - ε / 2)) (min 1 (x.1 + ε / 2)), t ∈ Icc c 1 := fun t ht =>
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    obtain ⟨t, ht, out⟩ := thin G0 B hG0 hrec hB j _ _ (c0.trans (le_max_left _ _)) lo (min_le_left _ _)
      fun t ht => (instrip t (inc t ht)).1
    have d : (⟨t, inc t ht⟩ : Icc c 1) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have a1 := (le_max_right c (x.1 - ε / 2)).trans ht.1
      have a2 := ht.2.trans (min_le_right 1 (x.1 + ε / 2))
      exact ⟨by linarith, by linarith⟩
    exact out (interior_subset (s := {t : Icc c 1 | B.run t ∈ (liftShift G0 j).trace}) (hε d))
  obtain ⟨t0, ht0, off⟩ := free
  have t0I : t0 ∈ unitInterval := ⟨c0.trans ht0.1, ht0.2⟩
  set z : ℂ := value (B.run t0) with hz
  have ez : B.run t0 = pt z := Bfin t0 t0I
  obtain ⟨β, βs, β0, βf, βin, βA, βG⟩ := reach z (lt_of_le_of_lt mm (instrip t0 ht0).2) (below B Btr t0 t0I)
    fun j => ez ▸ off j
  -- the first time line 2 meets the arc
  have βc : Continuous β.run := IGBlueprint.Lib.N17_2Window.continuous_run β
  set H : Set ℝ := unitInterval ∩ B.run ⁻¹' β.trace with hH
  have t0H : t0 ∈ H := ⟨t0I, 0, zero, by rw [ez]; exact β0⟩
  have Hcl : IsClosed H := isClosed_Icc.inter ((isCompact_Icc.image βc).isClosed.preimage Bc)
  have Hb : BddBelow H := ⟨0, fun x hx => hx.1.1⟩
  set T : ℝ := sInf H with hT'
  have TH : T ∈ H := Hcl.csInf_mem ⟨t0, t0H⟩ Hb
  have TI : T ∈ unitInterval := TH.1
  obtain ⟨σ, hσ, eσ⟩ := AB
  have runA : ∀ v ∈ unitInterval, A.run v = B.run (σ * v) := fun v hv => by
    rw [← eσ, IGBlueprint.Lib.N1_1.part_run B hσ hv]
  have σT : σ < T := by
    by_contra h1
    rw [not_lt] at h1
    have : ∃ v ∈ unitInterval, σ * v = T := by
      rcases hσ.1.lt_or_eq with s0 | s0
      · exact ⟨T / σ, ⟨div_nonneg TI.1 s0.le, (div_le_one s0).2 h1⟩, mul_div_cancel₀ _ s0.ne'⟩
      · exact ⟨0, zero, by rw [mul_zero]; exact le_antisymm TI.1 (s0 ▸ h1)⟩
    obtain ⟨v, hv, e⟩ := this
    exact Set.disjoint_left.1 βA TH.2 ⟨v, hv, by rw [runA v hv, e]⟩
  have T0 : 0 < T := lt_of_le_of_lt hσ.1 σT
  set B1 := B.part 0 T with hB1
  have run1 : ∀ v ∈ unitInterval, B1.run v = B.run (T * v) := fun v hv =>
    IGBlueprint.Lib.N1_1.part_run B TI hv
  have B1s : B1.Simple := IGBlueprint.Lib.N4_5B.simple_part hB.1 le_rfl T0 TI.2
  have B1f : B1.finish = B.run T := by
    show B1.run 1 = B.run T
    rw [run1 1 one, mul_one]
  have B1tr : B1.trace ⊆ I.strip ∪ I.base := by
    rintro _ ⟨v, hv, rfl⟩
    rw [run1 v hv]
    exact Btr (mem_image_of_mem _ (unitInterval.mul_mem TI hv))
  have noEdge : ∀ q ∈ I.strip ∪ I.base, q ∉ I.oneEdge := by
    rintro q hq ⟨y, hy, ey⟩
    rcases hq with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · have : y = v := OnePoint.coe_injective (ey.trans ev.symm)
      rw [this] at hy
      exact hv.2.ne hy
    · have : y = v := OnePoint.coe_injective (ey.trans ev.symm)
      rw [this] at hy
      exact hM.ne (hv.symm.trans hy)
  -- the arc from that point
  obtain ⟨u, hu, eu⟩ := TH.2
  have u1 : u < 1 := by
    refine lt_of_le_of_ne hu.2 fun e => ?_
    have : B.run T = β.finish := by rw [← eu, e]; rfl
    exact noEdge _ (Btr (mem_image_of_mem _ TI)) (this ▸ βf)
  set β' := β.part u 1 with hβ'
  have β's : β'.Simple := IGBlueprint.Lib.N4_5B.simple_part βs hu.1 u1 le_rfl
  have β'0 : β'.start = B1.finish := by
    rw [B1f, ← eu]
    exact IGBlueprint.Lib.N31_6.start_part β u 1
  have β'1 : β'.finish = β.finish := IGBlueprint.Lib.N31_6.finish_part β u 1
  have β'tr : β'.trace ⊆ β.trace := by
    have e : β' = Curve.ofFun (fun s => β.run (u + (1 - u) * s)) := rfl
    have cf : ContinuousOn (fun s => β.run (u + (1 - u) * s)) unitInterval :=
      (βc.comp (by fun_prop)).continuousOn
    rw [e, IGBlueprint.Lib.N5_2.trace_ofFun cf]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨u + (1 - u) * s, ⟨?_, ?_⟩, rfl⟩
    · exact add_nonneg hu.1 (mul_nonneg (by linarith) hs.1)
    · have := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 u1.le)
      linarith
  have hab : B1.finish = β'.start := β'0.symm
  have cross : ∀ q ∈ B1.trace, q ∈ β'.trace → q = B1.finish := by
    rintro _ ⟨v, hv, rfl⟩ h2
    have m1 : T * v ∈ H := ⟨unitInterval.mul_mem TI hv, by
      show B.run (T * v) ∈ β.trace
      rw [← run1 v hv]; exact β'tr h2⟩
    have le : T ≤ T * v := csInf_le Hb m1
    have v1' : v = 1 := le_antisymm hv.2 (by
      by_contra h3
      rw [not_le] at h3
      exact absurd le (not_le.2 (mul_lt_of_lt_one_right T0 h3)))
    rw [v1']; rfl
  have β'in : ∀ t ∈ Ico (0 : ℝ) 1, β'.run t ∈ I.strip := by
    intro t ht
    have tI : t ∈ unitInterval := ⟨ht.1, ht.2.le⟩
    obtain ⟨s, hs, es⟩ := β'tr (mem_image_of_mem _ tI)
    have s1 : s < 1 := by
      refine lt_of_le_of_ne hs.2 fun e => ?_
      have : β'.run t = β'.run 1 := by
        rw [← es, e]
        exact β'1.symm
      exact ht.2.ne (β's tI one this)
    rw [← es]; exact βin s ⟨hs.1, s1⟩
  set G := B1.join β' with hG
  have Gs : G.Simple := IGBlueprint.Lib.N42_1JoinGeometry.simple_join B1s β's hab fun q hq => cross q hq.1 hq.2
  have Gtr : G.trace = B1.trace ∪ β'.trace := IGBlueprint.Lib.N42_1JoinGeometry.trace_join hab
  have Gstart : G.start = I.start true := by
    rw [hG, IGBlueprint.Lib.N31_6.start_join hab]
    show B1.run 0 = I.start true
    rw [run1 0 zero, mul_zero]
    exact hB.2.1
  have Gfin : G.finish = β.finish := by rw [hG, IGBlueprint.Lib.N31_6.finish_join hab, β'1]
  have Gedge : G.finish ∈ I.oneEdge := Gfin ▸ βf
  -- only the end is on the outer edge
  have only : ∀ t ∈ unitInterval, G.run t ∈ I.oneEdge → t = 1 := by
    intro t ht he
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ ht
    rw [Gtr] at mem
    rcases mem with h1 | h1
    · exact absurd he (noEdge _ (B1tr h1))
    obtain ⟨s, hs, es⟩ := h1
    rcases hs.2.lt_or_eq with s1 | s1
    · exact absurd he (noEdge _ (Or.inl (es ▸ β'in s ⟨hs.1, s1⟩)))
    have : G.run t = G.run 1 := by
      rw [← es, s1]
      exact β'1.trans Gfin.symm
    exact Gs ht one this
  have Gfirst : G.firstTime I.oneEdge = 1 := by
    have e : insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge} = {1} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
      rintro t (h1 | ⟨h1, h2⟩)
      · exact h1
      · exact only t h1 h2
    show sInf (insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge}) = 1
    rw [e, csInf_singleton]
  have Gsub : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
    rw [Gtr]
    refine union_subset (B1tr.trans subset_union_left) ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with s1 | s1
    · exact Or.inl (Or.inl (β'in s ⟨hs.1, s1⟩))
    · refine Or.inr ?_
      rw [s1]
      exact (show β'.run 1 = β.finish from β'1) ▸ βf
  -- the older piece of line 2 is a prefix
  have pre : A.Prefix G := by
    obtain ⟨r, hr, er⟩ := IGBlueprint.Lib.N10_9Fin.prefix_join hab
    have σr : σ / T ∈ unitInterval := ⟨div_nonneg hσ.1 T0.le, (div_le_one T0).2 σT.le⟩
    refine ⟨r * (σ / T), unitInterval.mul_mem hr σr, ?_⟩
    rw [← part0_part0 G hr σr, hG, er, hB1, part0_part0 B TI σr, mul_div_cancel₀ _ T0.ne', eσ]
  refine ⟨G, pre, Gs, Gstart, Gedge, Gfirst, Gsub, ?_⟩
  refine ord G0 B β' hG0 hrec hB T ⟨T0, TI.2⟩ β's β'0 (β'1 ▸ βf) β'in cross fun j => ?_
  exact (βG j).mono_left β'tr

end IGBlueprint.Root79StoppedCont

