import IGBlueprint.Lib.N79_1RulOrdGrf
import IGBlueprint.Lib.N79_1RulMat
import IGBlueprint.Lib.N1_1

/-!
# Step 1b of 79.1: `OrderStep` from four parts

`orderStep_of (hMeet : MeetStep) (hBase : BaseStep) (hMark : MarkStep) (hApart : ApartStep) : OrderStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext Good value_pt pt_ne pt_value)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window}

theorem deck_re (j : ℤ) (z : ℂ) : (deck j z).re = z.re := by rw [deck_eq]; simp

theorem deck_im (j : ℤ) (z : ℂ) : (deck j z).im = z.im + fullTurn * j := by rw [deck_eq]; simp

theorem deck_back {i j : ℤ} {z w : ℂ} (e : deck i z = deck j w) : z = deck (j - i) w := by
  have := congrArg (deck (-i)) e
  rw [deck_deck, deck_deck, add_neg_cancel, deck_zero] at this
  rw [this, sub_eq_add_neg]

/-- **Two neighbours form an ordered pair.** -/
theorem pair_of (hp : p.good) (hI : 0 < I.modulus) (hs : I.separated) {s : Bool} {A B : Curve}
    (gA : I.graphAt p h s A) (gB : I.graphAt p h (!s) B)
    (hMeet : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v →
      ((full p s 0 A).pos u).re ∈ Ioo 0 I.modulus → Contact p.q (full p s 0 A) (full p (!s) (next s) B) u v)
    (hBase : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v →
      ((full p s 0 A).pos u).re = 0 → (∀ w ≤ v, (full p (!s) (next s) B).pos w ∈ closure (upSet (full p s 0 A).pos)) →
        ¬ ∃ᶠ w in 𝓝[>] v, (full p (!s) (next s) B).pos w ∈ downSet (full p s 0 A).pos)
    (mA : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace)
    (mB : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ B.openTrace)
    (hthin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base)
    (hap : ∀ j : ℤ, value A.finish ≠ deck j (value B.finish)) :
    Pair p.q I.modulus (full p s 0 A) (full p (!s) (next s) B) (deck 0 (value (I.start s))) (deck (next s) (value (I.start (!s)))) := by
  have GA := graph_of hI gA
  have GB := graph_of hI gB
  have hstart : (deck 0 (value (I.start s))).im < (deck (next s) (value (I.start (!s)))).im := by
    have h1 : I.driver < I.force := by linarith [hs.1]
    have h2 : I.force < I.driver + fullTurn := by linarith [hs.2]
    rw [deck_im, deck_im, start_value, start_value]
    cases s <;> simp [next] <;> linarith
  have ex : ∀ u, (full p s 0 A).pos u = deck 0 (ext A u) := fun _ => rfl
  have ey : ∀ v, (full p (!s) (next s) B).pos v = deck (next s) (ext B v) := fun _ => rfl
  have hedge : ∀ u v, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v → ((full p s 0 A).pos u).re < I.modulus := by
    intro u v e
    by_contra hn
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    rw [ex, deck_re] at hn
    rw [ex, ey, deck_re, deck_re] at hre
    have hu : 1 ≤ u := by
      by_contra h1
      rcases lt_or_ge u 0 with h2 | h2
      · rw [GA.re_neg h2] at hn; linarith [not_lt.1 hn]
      · exact hn (GA.re_mid ⟨h2, not_le.1 h1⟩).2
    have hv : 1 ≤ v := by
      by_contra h1
      rw [hre] at hn
      rcases lt_or_ge v 0 with h2 | h2
      · rw [GB.re_neg h2] at hn; linarith [not_lt.1 hn]
      · exact hn (GB.re_mid ⟨h2, not_le.1 h1⟩).2
    rw [GA.re_ge hu, GB.re_ge hv] at hre
    obtain rfl : u = v := by linarith
    refine hap (next s) ?_
    rw [ex, ey, Graph.ext_ge hu, Graph.ext_ge hu, deck_eq, deck_eq] at e
    rw [deck_eq]
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at e
    linear_combination e
  have hmark : ∀ u v, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v → 0 ≤ ((full p s 0 A).pos u).re →
      u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 := by
    intro u v e h0
    have h1 := hedge u v e
    have h2 := e
    rw [ex, ey] at h2
    rw [ex, deck_re] at h0 h1
    have hre := congrArg Complex.re h2
    rw [deck_re, deck_re] at hre
    have hu := GA.time_of h0 h1
    have hv := GB.time_of (hre ▸ h0) (hre ▸ h1)
    have huv : u = 0 → v = 0 → False := by
      rintro rfl rfl
      rw [GA.ext_zero, GB.ext_zero] at h2
      rw [h2] at hstart
      exact lt_irrefl _ hstart
    have h3 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun hu0 => ?_
      have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun hv0 => huv hu0.symm hv0.symm
      rw [← hu0, GA.ext_zero] at h2
      refine mB (0 - next s) s ⟨v, ⟨hv0, hv.2⟩, ?_⟩
      rw [← GB.pt_ext ⟨hv.1, hv.2.le⟩, deck_back h2.symm]
    have h4 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun hv0 => ?_
      rw [← hv0, GB.ext_zero] at h2
      refine mA (next s - 0) (!s) ⟨u, ⟨h3, hu.2⟩, ?_⟩
      rw [← GA.pt_ext ⟨hu.1, hu.2.le⟩, deck_back h2]
    exact ⟨⟨h3, hu.2⟩, h4, hv.2⟩
  refine ⟨GA.line s 0, GB.line (!s) (next s), hstart, ?_, fun u v e hr => ?_, fun u v e h0 hup => ?_, hedge, fun u v huv => ?_⟩
  · show -(if (!s) then p.d else 0) - ((next s : ℤ) : ℝ) * p.r < -(if s then p.d else 0) - ((0 : ℤ) : ℝ) * p.r
    cases s <;> simp [next]
    · exact hp.2.1
    · exact hp.2.2
  · obtain ⟨hu, hv⟩ := hmark u v e hr.1.le
    exact hMeet u hu v hv e hr
  · obtain ⟨hu, hv⟩ := hmark u v e h0.ge
    exact hBase u hu v hv e h0 hup
  · have key : ∃ r ∈ Ioo u v, (ext A r).re ≠ 0 := by
      rcases lt_or_ge u 0 with h1 | h1
      · obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min huv h1)
        exact ⟨r, ⟨hr1, hr2.trans_le (min_le_left _ _)⟩, by rw [GA.re_neg (hr2.trans_le (min_le_right _ _))]; exact (hr2.trans_le (min_le_right _ _)).ne⟩
      rcases lt_or_ge u 1 with h2 | h2
      · obtain ⟨r, hr, hb⟩ := hthin u (min v 1) h1 (lt_min huv h2) (min_le_right _ _)
        have hrI : r ∈ Icc (0:ℝ) 1 := ⟨h1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
        refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, fun h0 => hb ?_⟩
        rw [← GA.pt_ext hrI]; exact ⟨_, h0, rfl⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_between huv
        exact ⟨r, ⟨hr1, hr2⟩, by rw [GA.re_ge (h2.trans hr1.le)]; have := h2.trans hr1.le; linarith⟩
    obtain ⟨r, hr, h0⟩ := key
    exact ⟨r, hr, by rw [ex, deck_re]; exact h0⟩

/-- A curve which lands is the graph line. -/
theorem graph_of_land {s : Bool} {A : Curve} (hI : 0 < I.modulus) (hA : I.lineOrConst p h s A) (hf : A.finish ∈ I.oneEdge) : I.graphAt p h s A := by
  rcases hA with h1 | ⟨rfl, -⟩
  · exact h1
  · exfalso
    obtain ⟨w, hw, e⟩ := hf
    have h2 : (Curve.const (I.start s)).finish = I.start s := by
      have h3 : ∀ u : unitInterval, (ContinuousMap.const unitInterval (I.start s) : RawCurve) u = (fun _ : ℝ => I.start s) u := fun _ => rfl
      show (Curve.ofFun fun _ => I.start s).finish = _
      rw [N17_2Chart.ofFun_eq h3, N79_1Cross.finish_ofRaw]; rfl
    rw [h2] at e
    have h3 : w = value (I.start s) := OnePoint.coe_injective e
    have h4 : w.re = I.modulus := hw
    rw [h3, start_value] at h4
    simp at h4
    exact hI.ne h4

/-- **`OrderStep` from the four parts.** -/
theorem orderStep_of (hMeet : MeetStep) (hBase : BaseStep) (hMark : MarkStep) (hApart : ApartStep) : N79_1Rul.OrderStep := by
  intro p hp hL I hI hs hm second
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hae, hgr⟩ := (hL I hI hs).1
  have hheld : AEMeasurable (fun h => N79_1Rul.held second (I.experiment p h)) (I.gaussian p) := by
    cases second
    · exact measurable_snd.comp_aemeasurable hae
    · exact measurable_fst.comp_aemeasurable hae
  have hE : NullMeasurableSet {h | (N79_1Rul.held second (I.experiment p h)).finish ∈ I.receive (!second)} (I.gaussian p) :=
    hheld.nullMeasurableSet_preimage (N1_1.measurable_finish (N79_1Rul.receiveStep I hI (!second)))
  filter_upwards [ae_restrict_mem₀ hE, ae_restrict_of_ae hgr, ae_restrict_of_ae (hMeet p hp hL I hI hs), ae_restrict_of_ae (hBase p hp hL I hI hs),
    ae_restrict_of_ae (hMark p hp hL I hI hs), hApart p hp hL I hI hs hm second] with h h1 h2 h3 h4 h5 h6 h7
  have h8 : (N79_1Rul.held second (I.experiment p h)).finish ∈ I.oneEdge := h1.1
  have h9 := h6 h7
  set x := I.experiment p h
  have hfin : x.1.finish ∈ I.oneEdge ∧ x.2.finish ∈ I.oneEdge := by
    cases second
    · exact ⟨h7, h8⟩
    · exact ⟨h8, h7⟩
  have hap : (∀ j : ℤ, value x.1.finish ≠ deck j (value x.2.finish)) ∧ ∀ j : ℤ, value x.2.finish ≠ deck j (value x.1.finish) := by
    have flip : ∀ z w : ℂ, (∀ j : ℤ, z ≠ deck j w) → ∀ j : ℤ, w ≠ deck j z := fun z w H j e => by
      refine H (-j) ?_
      rw [e, deck_deck, add_neg_cancel, deck_zero]
    cases second
    · exact ⟨h9, flip _ _ h9⟩
    · exact ⟨flip _ _ h9, h9⟩
  have g1 := graph_of_land hM h2.1 hfin.1
  have g2 := graph_of_land hM h2.2 hfin.2
  have m1 := h5 false _ g1
  have m2 := h5 true _ g2
  have P1 := pair_of (s := false) hp hM hs g1 g2 (h3 false _ _ g1 g2) (h4 false _ _ g1 g2) m1.1 m2.1 m1.2.2 hap.1
  have P2 := pair_of (s := true) hp hM hs g2 g1 (h3 true _ _ g2 g1) (h4 true _ _ g2 g1) m2.1 m1.1 m2.2.2 hap.2
  have one : ∀ (s : Bool) (A : Curve), I.graphAt p h s A → (∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace) →
      A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧ A.trace ⊆ closure I.strip ∧ A.firstTime I.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ A.openTrace := fun s A g m => by
    refine ⟨g.1, g.2.1, g.2.2.1, ?_, g.2.2.2.1, m⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, e, hz⟩ := graph_trace hM g ht
    rw [e]
    exact (N79_1Cross.mem_closure_strip I.modulus _).2 ⟨hM, Or.inr hz⟩
  refine ⟨fun s => ?_, m1.2.1 rfl, fun j => ?_⟩
  · cases s
    · exact one false _ g1 m1.1
    · exact one true _ g2 m2.1
  · have e0 : ∀ (i : ℤ) (z : ℂ), deck i z = deck i (deck 0 z) := fun i z => by rw [deck_zero]
    obtain ⟨a1, a2⟩ := P1.shift (j := j) (X := (I.extendedLine x.1).translate j) (Y := (I.extendedLine x.2).translate j)
      (funext fun t => e0 j _) (funext fun t => e0 j _)
    obtain ⟨b1, b2⟩ := P2.shift (j := j) (X := (I.extendedLine x.2).translate j) (Y := (I.extendedLine x.1).translate (j + 1))
      (funext fun t => e0 j _) (funext fun t => by
        show deck (j + 1) _ = deck j (deck 1 _)
        rw [deck_deck, add_comm]; rfl)
    exact ⟨a1, b1, a2, b2⟩

end IGBlueprint.Lib.N79_1RulOrd
