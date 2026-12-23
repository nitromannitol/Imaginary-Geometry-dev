import IGBlueprint.Lib.N34_4ChartSide
import IGBlueprint.Lib.N29_8NameEvent
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.ChartChoice

/-! Node 34.4, `above_measurable`: the set of pairs (chord, point) with the point reaching the
negative half line off the chord is Borel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_8

private lemma meas_disjoint {s : Set ℂ} (hs : IsOpen s) :
    Measurable fun c : Curve => Disjoint c.trace (pt '' s) := by
  refine measurableSet_setOf.1 ?_
  have ho : IsOpen (pt '' s : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hs
  have h := (Lib.N10_7.measurableSet_trace_meets ho).compl
  simpa only [compl_setOf, not_not] using h

private lemma disjoint_iff_finiteTrace (c : Curve) (s : Set ℂ) :
    Disjoint c.trace (pt '' s) ↔ ∀ z ∈ s, z ∉ c.finiteTrace := by
  constructor
  · intro h z hz hc
    exact h.le_bot ⟨hc, mem_image_of_mem _ hz⟩
  · intro h
    rw [disjoint_left]
    rintro _ hc ⟨z, hz, rfl⟩
    exact h z hz hc

/-- Reaching the negative half line, as a countable condition. -/
lemma reaches_iff_chain (c : Curve) (z : ℂ) :
    Reaches c z ↔ ∃ (q : ℚ) (n : ℕ), (q : ℝ) < 0 ∧
      (∀ u ∈ ball ((q : ℝ) : ℂ) (1/((n : ℝ)+1)), u ∉ c.finiteTrace) ∧
      ballChain (fun b => ratBall b ⊆ H \ c.finiteTrace) z
        (((q : ℝ) : ℂ) + ((1/((n : ℝ)+1)/2 : ℝ) : ℂ) * Complex.I) := by
  set O : Set ℂ := H \ c.finiteTrace with hOdef
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hO : IsOpen O := hH.sdiff (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c)
  have hchain : ∀ w : ℂ, w ∈ connectedComponentIn O z ↔
      ballChain (fun b => ratBall b ⊆ O) z w :=
    fun w => ballChain_iff hO (fun _ => Iff.rfl) z w
  have hwim : ∀ (x t : ℝ), (((x : ℂ)) + (t : ℂ) * Complex.I).im = t := by
    intro x t
    simp
  have hwd : ∀ (x t : ℝ), 0 ≤ t → dist (((x : ℂ)) + (t : ℂ) * Complex.I) (x : ℂ) = t := by
    intro x t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht]
  have hS : ∀ (x δ : ℝ), Convex ℝ (ball (x : ℂ) δ ∩ H) := fun x δ =>
    (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hdef : Reaches c z ↔ z ∈ O ∧
      (closure (connectedComponentIn O z) ∩ (Complex.ofReal '' Iio 0 \ c.finiteTrace)).Nonempty :=
    Iff.rfl
  rw [hdef]
  constructor
  · rintro ⟨_, _, hcl, ⟨x, hx, rfl⟩, hxT⟩
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c).isOpen_compl _ hxT
    have hx0 : x < 0 := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (show 0 < ε/3 by linarith)
      (show 0 < -x/2 by linarith))
    set δ : ℝ := 1/((n : ℝ)+1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδε : δ < ε/3 := hn.trans_le (min_le_left _ _)
    have hδx : δ < -x/2 := hn.trans_le (min_le_right _ _)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ/4 < x + δ/4 by linarith)
    have hqx : dist (((q : ℝ)) : ℂ) (x : ℂ) < δ/4 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hfree : ∀ u ∈ ball ((x : ℝ) : ℂ) (2*δ), u ∉ c.finiteTrace := fun u hu =>
      hεO (ball_subset_ball (by linarith) hu)
    refine ⟨q, n, by linarith, fun u hu => hfree u ?_, (hchain _).1 ?_⟩
    · rw [← hδ] at hu
      rw [mem_ball] at hu ⊢
      linarith [dist_triangle u ((q : ℝ) : ℂ) (x : ℂ)]
    · rw [← hδ]
      set w : ℂ := ((q : ℝ) : ℂ) + ((δ/2 : ℝ) : ℂ) * Complex.I with hw
      obtain ⟨c', hc', hcd⟩ := Metric.mem_closure_iff.1 hcl δ hδ0
      have hsub : ball (x : ℂ) δ ∩ H ⊆ O := fun u hu =>
        ⟨hu.2, hfree u (ball_subset_ball (by linarith) hu.1)⟩
      have hc'S : c' ∈ ball (x : ℂ) δ ∩ H :=
        ⟨by rw [mem_ball, dist_comm]; exact hcd, (connectedComponentIn_subset _ _ hc').1⟩
      have hwS : w ∈ ball (x : ℂ) δ ∩ H := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball]
          have h1 := hwd q (δ/2) (by linarith)
          rw [← hw] at h1
          linarith [dist_triangle w ((q : ℝ) : ℂ) (x : ℂ)]
        · show 0 < w.im
          rw [hw, hwim]
          linarith
      have h := (hS x δ).isPreconnected.subset_connectedComponentIn (F := O) hc'S hsub hwS
      rwa [← connectedComponentIn_eq hc'] at h
  · rintro ⟨q, n, hq, hfree, hch⟩
    set δ : ℝ := 1/((n : ℝ)+1) with hδ
    have hδ0 : 0 < δ := by positivity
    set w : ℂ := ((q : ℝ) : ℂ) + ((δ/2 : ℝ) : ℂ) * Complex.I with hw
    have hwC : w ∈ connectedComponentIn O z := (hchain w).2 hch
    have hzO : z ∈ O := by
      by_contra h
      rw [connectedComponentIn_eq_empty h] at hwC
      exact hwC
    have hsub : ball (((q : ℝ)) : ℂ) δ ∩ H ⊆ O := fun u hu => ⟨hu.2, hfree u hu.1⟩
    have hwS : w ∈ ball (((q : ℝ)) : ℂ) δ ∩ H := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, hw, hwd _ _ (by linarith)]
        linarith
      · show 0 < w.im
        rw [hw, hwim]
        linarith
    have hSC : ball (((q : ℝ)) : ℂ) δ ∩ H ⊆ connectedComponentIn O z := by
      have h := (hS q δ).isPreconnected.subset_connectedComponentIn (F := O) hwS hsub
      rwa [← connectedComponentIn_eq hwC] at h
    refine ⟨hzO, ((q : ℝ) : ℂ), ?_, ⟨q, hq, rfl⟩, hfree _ (mem_ball_self hδ0)⟩
    refine closure_mono hSC (Metric.mem_closure_iff.2 fun ε hε => ?_)
    set t : ℝ := min (ε/2) (δ/2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have ht1 : t ≤ ε/2 := min_le_left _ _
    have ht2 : t ≤ δ/2 := min_le_right _ _
    refine ⟨((q : ℝ) : ℂ) + (t : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, hwd _ _ ht0.le]
      linarith
    · show 0 < (((q : ℝ) : ℂ) + (t : ℂ) * Complex.I).im
      rw [hwim]
      exact ht0
    · rw [dist_comm, hwd _ _ ht0.le]
      linarith

/-- **Borel.** Whether the point reaches the negative half line off the chord. -/
theorem measurableSet_reaches : MeasurableSet {p : Curve × ℂ | Reaches p.1 p.2} := by
  set G : Curve → ℕ × ℕ → Prop := fun c b => ratBall b ⊆ H \ c.finiteTrace with hGdef
  have hG : ∀ b, Measurable fun c => G c b := by
    intro b
    have e : (fun c => G c b) =
        fun c => ratBall b ⊆ H ∧ Disjoint c.trace (pt '' ratBall b) := by
      funext c
      rw [disjoint_iff_finiteTrace]
      exact propext ⟨fun h => ⟨fun u hu => (h hu).1, fun u hu => (h hu).2⟩,
        fun h u hu => ⟨h.1 hu, h.2 u hu⟩⟩
    rw [e]
    exact measurable_const.and (meas_disjoint isOpen_ball)
  have key : ∀ (c : Curve) (z w : ℂ), ballChain (G c) z w ↔ ∃ b : ℕ × ℕ, G c b ∧ z ∈ ratBall b ∧
      ballChain (G c) (TopologicalSpace.denseSeq ℂ b.1) w := by
    intro c z w
    have hc : ∀ b : ℕ × ℕ, TopologicalSpace.denseSeq ℂ b.1 ∈ ratBall b := fun b =>
      mem_ball_self (ratBall_radius b)
    constructor
    · rintro ⟨b, d, h1, h2, h3, h4⟩
      exact ⟨b, h1, h2, b, d, h1, hc b, h3, h4⟩
    · rintro ⟨b, h1, h2, b', d, h1', h2', h3, h4⟩
      exact ⟨b, d, h1, h2, h3.head ⟨h1', _, hc b, h2'⟩, h4⟩
  have e : {p : Curve × ℂ | Reaches p.1 p.2} = {p | ∃ (q : ℚ) (n : ℕ), (q : ℝ) < 0 ∧
      Disjoint p.1.trace (pt '' ball ((q : ℝ) : ℂ) (1/((n : ℝ)+1))) ∧
      ∃ b : ℕ × ℕ, G p.1 b ∧ p.2 ∈ ratBall b ∧ ballChain (G p.1) (TopologicalSpace.denseSeq ℂ b.1)
        (((q : ℝ) : ℂ) + ((1/((n : ℝ)+1)/2 : ℝ) : ℂ) * Complex.I)} := by
    ext p
    change Reaches p.1 p.2 ↔ _
    rw [reaches_iff_chain]
    exact exists_congr fun q => exists_congr fun n => and_congr Iff.rfl
      (and_congr (disjoint_iff_finiteTrace _ _).symm (key _ _ _))
  rw [e]
  refine measurableSet_setOf.2 (Measurable.exists fun q => Measurable.exists fun n =>
    measurable_const.and (((meas_disjoint isOpen_ball).comp measurable_fst).and
      (Measurable.exists fun b => ((hG b).comp measurable_fst).and (Measurable.and ?_ ?_))))
  · exact measurableSet_setOf.1 (measurable_snd (show IsOpen (ratBall b) from isOpen_ball).measurableSet)
  · exact (measurable_ballChain hG _ _).comp measurable_fst

end IGBlueprint.Lib.N34_4
