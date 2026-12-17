import IGBlueprint.S17Refine
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N74_1Full

/-!
# Node 19.2: density of traces, the far cut and the deterministic step

* `Cov T A ε`: every point of `A` is within `ε` (up to any `η > 0`) of `T`, in `sdist`.
  It passes to unions and closures (`cov_iUnion`, `cov_closure`), the curves whose trace is
  `ε`-dense over a fixed set form a closed set (`isClosed_cov`), and density at every scale
  gives inclusion in a closed set (`subset_of_cov`).
* `exists_far_real`: a strip chart onto a region of `half` of diameter at least `ε` has a real
  cut point off any finite set whose image is `ε/64`-far from both ends (the far cut of 17.2
  for a general strip chart).
* `step_det`: the deterministic step of the refinement. If the pieces of a curve over the
  chambers of a cut either move `m` times or are `ε`-dense over their chambers, the curve moves
  `m + 1` times or is `ε`-dense over the whole region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N19_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N17_2Far

theorem realPt_mem_closure (r : ℝ) : realPt r ∈ closure half :=
  frontier_subset_closure (pt_real_mem r)

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem continuous_sdist_real {g : SphereMap} (hg : ContinuousOn g (closure half)) (y : Sph) :
    Continuous fun x : ℝ => sdist (g (realPt x)) y :=
  N17_2Moves.continuous_sdist.comp
    ((hg.comp_continuous continuous_realPt realPt_mem_closure).prodMk continuous_const)

attribute [local instance] sphMetric sph_secondCountable

/-! ### Traces of curves -/

theorem range_subset_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) :
    range f ⊆ range g := by
  rintro _ ⟨u, rfl⟩
  have hc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost f g < ε by rw [h]; exact hε)
  exact ⟨g (e u), ⟨_, rfl⟩,
    (dist_le_sdist _ _).trans_lt ((le_mc f g e u).trans_lt he)⟩

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, run_coe c u⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := ofRaw_rep _
  have h0 : matchCost (Curve.ofRaw p).rep p = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  rw [trace_eq_range]
  exact Subset.antisymm (range_subset_of_matchCost h0)
    (range_subset_of_matchCost (by rw [matchCost_comm]; exact h0))

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

/-! ### Density -/

/-- Every point of `A` lies within `ε` of `T`, up to any `η > 0`. -/
def Cov (T A : Set Sph) (ε : ℝ) : Prop := ∀ z ∈ A, ∀ η > 0, ∃ p ∈ T, sdist z p < ε + η

theorem cov_mono {T T' A A' : Set Sph} {ε : ℝ} (h : Cov T A ε) (hT : T ⊆ T') (hA : A' ⊆ A) :
    Cov T' A' ε := fun z hz η hη => by
  obtain ⟨p, hp, h'⟩ := h z (hA hz) η hη
  exact ⟨p, hT hp, h'⟩

theorem cov_iUnion {T : Set Sph} {S : Set ℕ} {A : ℕ → Set Sph} {ε : ℝ}
    (h : ∀ i ∈ S, Cov T (A i) ε) : Cov T (⋃ i ∈ S, A i) ε := fun z hz => by
  simp only [mem_iUnion] at hz
  obtain ⟨i, hi, hz⟩ := hz
  exact h i hi z hz

theorem sdist_lt_of_dist {x y : Sph} {r : ℝ} (h : dist x y < r / 2) : sdist x y < r := by
  have hpi : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  calc sdist x y ≤ π / 2 * dist x y := sdist_le_dist x y
    _ ≤ 2 * dist x y := mul_le_mul_of_nonneg_right hpi dist_nonneg
    _ < r := by linarith

theorem cov_closure {T A : Set Sph} {ε : ℝ} (h : Cov T A ε) : Cov T (closure A) ε := by
  intro z hz η hη
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (η / 4) (by positivity)
  have h1 : sdist z w < η / 2 := sdist_lt_of_dist (by linarith)
  obtain ⟨p, hp, hwp⟩ := h w hw (η / 2) (by positivity)
  refine ⟨p, hp, ?_⟩
  have := sdist_triangle z w p
  linarith

theorem isClosed_cov (A : Set Sph) (ε : ℝ) : IsClosed {c : Curve | Cov c.trace A ε} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  intro z hz η hη
  obtain ⟨b, hb, hcb⟩ := Metric.mem_closure_iff.1 hc (η / 2) (by positivity)
  have hmc : matchCost b.rep c.rep < η / 2 := by
    rw [← dist_ofRaw, ofRaw_rep, ofRaw_rep, dist_comm]
    exact hcb
  obtain ⟨e, he⟩ := exists_mc_lt hmc
  obtain ⟨p, hp, hzp⟩ := hb z hz (η / 2) (by positivity)
  rw [trace_eq_range] at hp
  obtain ⟨u, rfl⟩ := hp
  refine ⟨c.rep (e u), rep_mem_trace c _, ?_⟩
  have h1 := (le_mc b.rep c.rep e u).trans_lt he
  have := sdist_triangle z (b.rep u) (c.rep (e u))
  linarith

theorem subset_of_cov {T A : Set Sph} (hT : IsClosed T)
    (h : ∀ n : ℕ, Cov T A (1 / ((n : ℝ) + 1))) : A ⊆ T := by
  intro z hz
  refine hT.closure_subset (Metric.mem_closure_iff.2 fun r hr => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨p, hp, hzp⟩ := h n z hz (r / 2) (half_pos hr)
  exact ⟨p, hp, (dist_le_sdist z p).trans_lt (by linarith)⟩

/-! ### Regions of strip charts -/

theorem closure_subset_image {g : SphereMap} {W : Region} {a b : Sph} (hg : StripChart g W a b) :
    closure W ⊆ g '' closure half := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine closure_minimal ?_ (hK.image_of_continuousOn hg.1.1.2).isClosed
  rw [← hg.1.1.1.2.2.1.image_eq]
  exact image_mono subset_closure

theorem image_closure_subset {g : SphereMap} {W : Region} {a b : Sph} (hg : StripChart g W a b) :
    g '' closure half ⊆ closure W := by
  rw [← hg.1.1.1.2.2.1.image_eq]
  exact hg.1.1.2.image_closure

/-- A simple arc leaves `half` dense in itself. -/
theorem closure_half_subset {T : Set Sph} (hT : interior T = ∅) :
    closure half ⊆ closure (half \ T) := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  rw [mem_closure_iff]
  intro o ho hzo
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : o ∩ half ⊆ T := fun p hp => by
    by_contra hpT
    have : p ∈ o ∩ (half \ T) := ⟨hp.1, hp.2, hpT⟩
    rw [hne] at this
    exact this
  have hint : o ∩ half ⊆ interior T := interior_maximal hsub (ho.inter isOpen_half)
  rw [hT] at hint
  exact hint ⟨hzo, hz⟩

/-- The chambers of a cut cover the complement of the arc. -/
theorem subset_chambers {T : Set Sph} {L : Layout}
    (hcomp : (fun C : Chamber => C.U) '' (L.disk '' L.used) = componentsOf (half \ T)) :
    half \ T ⊆ ⋃ i ∈ L.used, (L.disk i).U := by
  intro p hp
  have hmem : connectedComponentIn (half \ T) p ∈ componentsOf (half \ T) := ⟨p, hp, rfl⟩
  rw [← hcomp] at hmem
  obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := hmem
  simp only [mem_iUnion]
  refine ⟨i, hi, ?_⟩
  show p ∈ (fun C : Chamber => C.U) (L.disk i)
  rw [he]
  exact mem_connectedComponentIn hp

/-! ### The far cut -/

theorem exists_far_cut' {g : SphereMap} {W : Region} {a b : Sph} (hg : StripChart g W a b)
    (hW : W ⊆ half) {ε : ℝ} (hε : 0 < ε) (hd : ε ≤ sDiam (closure W)) :
    ∃ z ∈ frontier half \ {pt 0, pole}, ε / 32 ≤ sdist (g z) a ∧ ε / 32 ≤ sdist (g z) b := by
  by_contra hno
  push Not at hno
  have hr : 0 < ε / 32 := by positivity
  have hcover : ∀ z ∈ frontier half,
      g z ∈ Metric.ball a (ε / 32) ∪ Metric.ball b (ε / 32) := by
    intro z hz
    by_cases h0 : z = pt 0
    · left
      rw [h0, hg.1.2.1]
      exact Metric.mem_ball_self hr
    by_cases h1 : z = pole
    · right
      rw [h1, hg.1.2.2]
      exact Metric.mem_ball_self hr
    have hz' : z ∈ frontier half \ {pt 0, pole} := by
      refine ⟨hz, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h0, h1⟩
    by_cases hfar : ε / 32 ≤ sdist (g z) a
    · right
      exact Metric.mem_ball.2 ((dist_le_sdist _ _).trans_lt (hno z hz' hfar))
    · left
      exact Metric.mem_ball.2 ((dist_le_sdist _ _).trans_lt (not_le.1 hfar))
  have hconn : IsPreconnected (g '' frontier half) :=
    isPreconnected_frontier_half.image _ (hg.1.1.2.mono frontier_subset_closure)
  have h0 : pt 0 ∈ frontier half := by simpa using pt_real_mem 0
  have he : a ∈ g '' frontier half := ⟨pt 0, h0, hg.1.2.1⟩
  have hl : b ∈ g '' frontier half := ⟨pole, pole_mem_frontier, hg.1.2.2⟩
  obtain ⟨m, -, hm1, hm2⟩ := hconn _ _ Metric.isOpen_ball Metric.isOpen_ball
    (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := hp
      exact hcover z hz)
    ⟨_, he, Metric.mem_ball_self hr⟩ ⟨_, hl, Metric.mem_ball_self hr⟩
  have hm1' := Metric.mem_ball.1 hm1
  have hm2' := Metric.mem_ball.1 hm2
  have hdist : ∀ p ∈ g '' frontier half, dist p m < 2 * (ε / 32) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hcover z hz with h | h
    · have h' := Metric.mem_ball.1 h
      have := dist_triangle (g z) a m
      have := dist_comm m a
      linarith
    · have h' := Metric.mem_ball.1 h
      have := dist_triangle (g z) b m
      have := dist_comm m b
      linarith
  have hfr : sDiam (frontier W) ≤ 8 * (ε / 32) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hp' := hdist p (frontier_subset_image hg hp)
    have hq' := hdist q (frontier_subset_image hg hq)
    have h1 := dist_triangle p m q
    have h2 := dist_comm m q
    have h3 := sdist_le_dist p q
    have h4 : π / 2 * dist p q ≤ 2 * dist p q :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) dist_nonneg
    linarith
  have hcl := sDiam_closure_le hg.1.1.1.2.1.1 hW
  linarith

/-- **The far cut off a finite set.** -/
theorem exists_far_real {g : SphereMap} {W : Region} {a b : Sph} (hg : StripChart g W a b)
    (hW : W ⊆ half) {ε : ℝ} (hε : 0 < ε) (hd : ε ≤ sDiam (closure W)) {M : Set ℝ}
    (hM : M.Finite) :
    ∃ x : ℝ, x ≠ 0 ∧ x ∉ M ∧ ε / 64 ≤ sdist (g (realPt x)) a ∧
      ε / 64 ≤ sdist (g (realPt x)) b := by
  obtain ⟨z, hzm, ha, hb⟩ := exists_far_cut' hg hW hε hd
  have hz : z ∈ frontier half := hzm.1
  have hz0 : z ≠ pt 0 := fun h => hzm.2 (Or.inl h)
  have hz1 : z ≠ pole := fun h => hzm.2 (Or.inr h)
  rcases frontier_half_cases hz with h | ⟨r, rfl⟩
  · exact absurd h hz1
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hz0 (by simp)
  have hca := continuous_sdist_real hg.1.1.2 a
  have hcb := continuous_sdist_real hg.1.1.2 b
  set O : Set ℝ := {x : ℝ | ε / 64 < sdist (g (realPt x)) a ∧ ε / 64 < sdist (g (realPt x)) b ∧
    x ≠ 0} with hOdef
  have hO : IsOpen O :=
    ((isOpen_lt continuous_const hca).inter ((isOpen_lt continuous_const hcb).inter isOpen_ne))
  have hrO : r ∈ O := by
    have e : g (realPt r) = g (pt (r : ℂ)) := rfl
    refine ⟨?_, ?_, hr0⟩
    · rw [e]
      linarith
    · rw [e]
      linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO r hrO
  have hinf : (Metric.ball r ρ \ M).Nonempty := by
    have : (Metric.ball r ρ).Infinite := by
      rw [Real.ball_eq_Ioo]
      exact Ioo_infinite (by linarith)
    exact (this.diff hM).nonempty
  obtain ⟨x, hx, hxM⟩ := hinf
  obtain ⟨h1, h2, h3⟩ := hball hx
  exact ⟨x, h3, hxM, h1.le, h2.le⟩

/-! ### The deterministic step -/

/-- The facts of a cut used by the step: the arc, the chambers and their traversal. -/
def Facts (arc : Curve) (L : Layout) (x : ℝ) (c : Curve) : Prop :=
  arc.Simple ∧ arc.start = realPt x ∧ L.valid ∧
  (fun C : Chamber => C.U) '' (L.disk '' L.used) = componentsOf (half \ arc.trace) ∧
  arc.start ∈ c.trace ∧
  L.realized (c.firstTime {arc.start}) c (fun i => (L.disk i).first c)
    (fun i => (L.disk i).last c)

/-- **The deterministic step.** -/
theorem step_det {g : SphereMap} {W : Region} {a b : Sph} (hg : StripChart g W a b)
    {arc c : Curve} {L : Layout} {x : ℝ} (hF : Facts arc L x c)
    (htr : c.trace ⊆ closure half) (h0 : c.start = realPt 0) (h1 : c.finish = pole)
    {δ ε : ℝ} {m : ℕ}
    (hfar0 : δ ≤ sdist (g (realPt x)) a) (hfar1 : δ ≤ sdist (g (realPt x)) b)
    (hp : ∀ i ∈ L.used, N17_2Moves.Moves (((L.disk i).piece c).map g) δ m ∨
      Cov (((L.disk i).piece c).map g).trace (closure (g '' (L.disk i).U)) ε) :
    N17_2Moves.Moves (c.map g) δ (m + 1) ∨ Cov (c.map g).trace (closure W) ε := by
  obtain ⟨hsimp, hstart, -, hcomp, hmem, hreal⟩ := hF
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (closure half) := hg.1.1.2
  set q := comp g c.rep hgc (fun u => htr (rep_mem_trace c u)) with hq
  have hmap : c.map g = Curve.ofRaw q := map_eq hK htr hgc
  have hpart : ∀ i, ((L.disk i).piece c).map g =
      Curve.ofRaw (N17_2Raw.piece q ((L.disk i).first c) ((L.disk i).last c)) :=
    fun i => N17_2Raw.part_map hK htr hgc _ _
  set t := c.firstTime {arc.start} with ht
  obtain ⟨htI, hrun⟩ := N17_2Step.firstTime_spec hmem
  have hq0 : q (N17_2Raw.pr 0) = a := by
    rw [hq, N17_2Raw.comp_pr hgc htr]
    show g c.start = a
    rw [h0, show realPt 0 = pt 0 by simp [realPt]]
    exact hg.1.2.1
  have hq1 : q (N17_2Raw.pr 1) = b := by
    rw [hq, N17_2Raw.comp_pr hgc htr]
    show g c.finish = b
    rw [h1]
    exact hg.1.2.2
  have hqt : q (N17_2Raw.pr t) = g (realPt x) := by
    rw [hq, N17_2Raw.comp_pr hgc htr, hrun, hstart]
  by_cases hM : ∃ i ∈ L.used, N17_2Moves.Moves (((L.disk i).piece c).map g) δ m
  · left
    obtain ⟨i, hi, hmv⟩ := hM
    rw [hpart i, N17_2Moves.Moves_iff] at hmv
    rw [hmap, N17_2Moves.Moves_iff]
    obtain ⟨hu0, huv, hv1, hside, -⟩ := hreal.2.1 i hi
    rcases hside with hvt | htu
    · refine N17_2Raw.moves_succ_after hu0 huv.le hvt htI.2 le_rfl ?_ hmv
      rw [hqt, hq1]
      exact hfar1
    · refine N17_2Raw.moves_succ_before le_rfl htI.1 htu huv.le hv1 ?_ hmv
      rw [hq0, hqt, sdist_comm]
      exact hfar0
  · right
    push Not at hM
    have hsub : ∀ i ∈ L.used, (((L.disk i).piece c).map g).trace ⊆ (c.map g).trace := by
      intro i hi
      rw [hpart i, hmap, trace_ofRaw, trace_ofRaw]
      rintro _ ⟨s, rfl⟩
      exact ⟨_, (N17_2Raw.piece_apply q _ _ s).symm⟩
    have hcov : Cov (c.map g).trace (⋃ i ∈ L.used, g '' (L.disk i).U) ε :=
      cov_iUnion fun i hi =>
        cov_mono ((hp i hi).resolve_left (hM i hi)) (hsub i hi) subset_closure
    refine cov_mono (cov_closure hcov) subset_rfl ?_
    have hint := N74_1Full.interior_trace hsimp
    have hhalf : half \ arc.trace ⊆ closure half := diff_subset.trans subset_closure
    calc closure W ⊆ g '' closure half := closure_subset_image hg
      _ ⊆ g '' closure (half \ arc.trace) := image_mono (closure_half_subset hint)
      _ ⊆ closure (g '' (half \ arc.trace)) :=
          (hgc.mono (closure_minimal hhalf isClosed_closure)).image_closure
      _ ⊆ closure (g '' ⋃ i ∈ L.used, (L.disk i).U) :=
          closure_mono (image_mono (subset_chambers hcomp))
      _ = closure (⋃ i ∈ L.used, g '' (L.disk i).U) := by
          rw [image_iUnion₂]

end IGBlueprint.Lib.N19_2
