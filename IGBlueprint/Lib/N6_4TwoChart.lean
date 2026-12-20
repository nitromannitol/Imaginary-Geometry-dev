import IGBlueprint.Lib.N6_4Hull
import IGBlueprint.Lib.N6_4Cluster
import IGBlueprint.Lib.N4_6Unzip
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.RS.TraceShift
import InteractingSLE.Foundations.Loewner.YuanShift

/-! Node 6.4, interior tips. The two-chart comparison data of the interior
turn lemma: two Loewner traces with a common prefix read through one
injective chart, which is holomorphic on an open set of the half plane and
real on an open set of the real line, and one live positive anchor of the
first trace inside the real set, whose image is live for the second trace.
We prove the actual comparison interval: an open real interval from beyond
the tip to beyond the anchor image on which every half ball is sent by the
first inverse map into the chart domain and then by the chart off the
second hull. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol)

namespace IGBlueprint.Lib.N6_4

open InteractingSLE

/-- Two-chart comparison data with a live anchor. -/
structure TwoChart where
  W₁ : ℝ → ℝ
  W₂ : ℝ → ℝ
  η₁ : ℝ → ℂ
  η₂ : ℝ → ℂ
  t : ℝ
  q : ℝ
  f : ℂ → ℂ
  a : ℂ → ℝ
  D : Set ℂ
  J : Set ℝ
  y : ℝ
  vy : ℝ → ℂ
  wy : ℝ → ℂ
  hW₁ : Continuous W₁
  hW₁0 : W₁ 0 = 0
  hη₁ : IsLoewnerTrace W₁ η₁
  ht : 0 < t
  hW₂ : Continuous W₂
  hW₂0 : W₂ 0 = 0
  hη₂ : IsLoewnerTrace W₂ η₂
  hq : 0 ≤ q
  D_open : IsOpen D
  D_sub : D ⊆ QuantumZipper.H
  J_open : IsOpen J
  collar : ∀ x ∈ J, ∃ ε > 0, ∀ z : ℂ, ‖z - x‖ < ε → 0 < z.im → z ∈ D
  cont : ContinuousOn f (D ∪ Complex.ofReal '' J)
  inj : InjOn f (D ∪ Complex.ofReal '' J)
  diff : DifferentiableOn ℂ f D
  maps : MapsTo f D QuantumZipper.H
  real : ∀ x ∈ J, (f x).im = 0
  lift : Lift D f a
  arg_lim : ∀ x ∈ J, Tendsto a (𝓝[D] (x : ℂ)) (𝓝 0)
  trace_sub : η₁ '' Icc 0 t ⊆ D ∪ Complex.ofReal '' J
  trace_eq : f '' (η₁ '' Icc 0 t) = η₂ '' Icc 0 q
  y_pos : 0 < y
  y_sub : Ioc 0 y ⊆ J
  vy_sol : IsForwardSol W₁ (y : ℂ) t vy
  wy_sol : IsForwardSol W₂ (f y) q wy

namespace TwoChart

variable (T : TwoChart)

/-- The image of the anchor in the post-stop coordinate of the first trace. -/
def ξ : ℝ := (T.vy T.t).re

theorem xi_pos : 0 < T.ξ :=
  QuantumZipper.re_pos_isForwardSol_real T.hW₁ T.ht.le T.vy_sol (by rw [T.hW₁0]; exact T.y_pos)
    T.t ⟨T.ht.le, le_rfl⟩

theorem xi_eq : ((T.ξ : ℝ) : ℂ) = T.vy T.t := by
  have him := QuantumZipper.im_isForwardSol_real T.hW₁ T.ht.le T.vy_sol T.t ⟨T.ht.le, le_rfl⟩
  apply Complex.ext
  · simp [TwoChart.ξ]
  · simp [him]

theorem ofReal_mem_Hbar (u : ℝ) : (u : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (u : ℂ).im by simp

/-- Landings on the closed tip-to-anchor interval lie in the chart domain. -/
theorem good_Icc {u : ℝ} (hu : u ∈ Icc 0 T.ξ) :
    extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J := by
  rcases hu.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [ofReal_zero]
    have htip := T.hη₁.loewnerTip_eq T.hW₁ T.hW₁0 T.ht.le
    rw [show extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) 0 = T.η₁ T.t from htip]
    exact T.trace_sub ⟨T.t, ⟨T.ht.le, le_rfl⟩, rfl⟩
  · rcases landing_interval T.hη₁ T.hW₁ T.hW₁0 T.ht T.vy_sol hpos hu.2 with h | ⟨him, -, hp, hle⟩
    · exact T.trace_sub h
    · right
      exact ⟨_, T.y_sub ⟨hp, hle⟩, Complex.ext (by simp) (by simp [him])⟩

/-- Landing in the chart domain is an open condition on the real line. -/
theorem isOpen_good :
    IsOpen {u : ℝ | extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J} := by
  rw [Metric.isOpen_iff]
  intro u₀ hu₀
  set F := extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) with hFdef
  have hFc : ContinuousOn F Hbar := (T.hη₁.fiber_hyps T.hW₁ T.hW₁0 T.ht.le).2.1
  have hcont : ContinuousAt (fun u : ℝ => F u) u₀ :=
    (hFc.comp_continuous continuous_ofReal (fun u => ofReal_mem_Hbar u)).continuousAt
  rcases hu₀ with hD | ⟨x₀, hx₀, hxe⟩
  · obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_mem (T.D_open.mem_nhds hD))
    exact ⟨ε, hε, fun u hu => Or.inl (hεs hu)⟩
  · obtain ⟨ε₁, hε₁, hcol⟩ := T.collar x₀ hx₀
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 T.J_open x₀ hx₀
    have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    obtain ⟨ε, hε, hεs⟩ :=
      Metric.eventually_nhds_iff.1 (hcont.eventually_mem (Metric.ball_mem_nhds (F u₀) hm))
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hd : dist (F u) (F u₀) < min ε₁ ε₂ := hεs hu
    rw [← hxe, dist_eq_norm] at hd
    have hFH : (0 : ℝ) ≤ (F u).im :=
      Supp8.BHMean.extendFrom_mem_Hbar T.hη₁ T.hW₁ T.hW₁0 T.ht.le (ofReal_mem_Hbar u)
    rcases hFH.lt_or_eq with hpos | h0
    · exact Or.inl (hcol (F u) (hd.trans_le (min_le_left _ _)) hpos)
    · right
      refine ⟨(F u).re, hball ?_, Complex.ext (by simp) (by simp [← h0])⟩
      rw [mem_ball, Real.dist_eq]
      calc |(F u).re - x₀| = |(F u - (x₀ : ℂ)).re| := by simp
        _ ≤ ‖F u - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
        _ < ε₂ := hd.trans_le (min_le_right _ _)

/-- **The comparison interval** from beyond the tip to beyond the anchor image. -/
theorem exists_interval : ∃ l r : ℝ, l < 0 ∧ T.ξ < r ∧
    Ioo l r ⊆ {u : ℝ | extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J} := by
  have hO := T.isOpen_good
  have h0 := T.good_Icc ⟨le_rfl, T.xi_pos.le⟩
  have hξ := T.good_Icc ⟨T.xi_pos.le, le_rfl⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hO 0 h0
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hO T.ξ hξ
  refine ⟨-ε₁, T.ξ + ε₂, by linarith, by linarith, fun u hu => ?_⟩
  rcases lt_or_ge u 0 with hneg | hnn
  · apply h₁
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
    linarith [hu.1]
  · rcases le_or_gt u T.ξ with hle | hgt
    · exact T.good_Icc ⟨hnn, hle⟩
    · apply h₂
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hu.2]

/-- Half balls at a landing in the chart domain go into the chart domain. -/
theorem local_dom {u : ℝ}
    (hu : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J) :
    ∃ δ > 0, MapsTo (fwdMapInv T.W₁ T.t) (ball (u : ℂ) δ ∩ QuantumZipper.H) T.D := by
  have hlim := tendsto_bext T.hη₁ T.hW₁ T.hW₁0 T.ht.le (ofReal_mem_Hbar u)
  rcases hu with hD | ⟨x₀, hx₀, hxe⟩
  · obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (T.D_open.mem_nhds hD))
    exact ⟨δ, hδ, fun ζ hζ => hs hζ⟩
  · obtain ⟨ε, hε, hcol⟩ := T.collar x₀ hx₀
    rw [← hxe] at hlim
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (Metric.ball_mem_nhds (x₀ : ℂ) hε))
    refine ⟨δ, hδ, fun ζ hζ => hcol _ ?_
      (QuantumZipper.RS.fwdMapInv_mem_H T.hW₁ T.hW₁0 T.ht.le hζ.2)⟩
    have h := hs hζ
    rw [mem_preimage, mem_ball, dist_eq_norm] at h
    exact h

theorem isClosed_trace₂ : IsClosed (T.η₂ '' Icc 0 T.q) := (isCompact_trace T.hη₂ T.hq).isClosed

/-- **The live comparison interval.** -/
theorem live_interval : ∃ l r : ℝ, l < 0 ∧ T.ξ < r ∧ ∀ u ∈ Ioo l r,
    extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J ∧
    ∃ δ > 0, ∀ ζ ∈ ball (u : ℂ) δ ∩ QuantumZipper.H, fwdMapInv T.W₁ T.t ζ ∈ T.D ∧
      T.f (fwdMapInv T.W₁ T.t ζ) ∈ QuantumZipper.H \ fwdHull T.W₂ T.q := by
  obtain ⟨l, r, hl, hr, hsub⟩ := T.exists_interval
  have hξ : T.ξ ∈ Ioo l r := ⟨by linarith [T.xi_pos], hr⟩
  have hloc : ∀ u ∈ Ioo l r, ∃ δ > 0,
      ContinuousOn (T.f ∘ fwdMapInv T.W₁ T.t) (ball (u : ℂ) δ ∩ QuantumZipper.H) ∧
      MapsTo (T.f ∘ fwdMapInv T.W₁ T.t) (ball (u : ℂ) δ ∩ QuantumZipper.H) (QuantumZipper.H \ T.η₂ '' Icc 0 T.q) := by
    intro u hu
    obtain ⟨δ, hδ, hD⟩ := T.local_dom (hsub hu)
    refine ⟨δ, hδ, ?_, ?_⟩
    · exact (T.cont.mono subset_union_left).comp
        ((QuantumZipper.RS.differentiableOn_fwdMapInv T.hW₁ T.hW₁0 T.ht.le).continuousOn.mono
          inter_subset_right) hD
    · intro ζ hζ
      refine ⟨T.maps (hD hζ), ?_⟩
      rw [← T.trace_eq]
      exact image_avoid T.inj T.trace_sub (Or.inl (hD hζ))
        (fwdMapInv_notMem_trace T.hη₁ T.hW₁ T.hW₁0 T.ht.le hζ.2)
  have hanc : ∃ δ > 0, ∀ ζ ∈ ball (T.ξ : ℂ) δ ∩ QuantumZipper.H,
      (T.f ∘ fwdMapInv T.W₁ T.t) ζ ∉ fillH (T.η₂ '' Icc 0 T.q) := by
    have hland : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (T.ξ : ℂ) = T.y := by
      rw [T.xi_eq]
      exact landing_anchor T.hη₁ T.hW₁ T.hW₁0 T.ht.le T.vy_sol
    have hlim := tendsto_bext T.hη₁ T.hW₁ T.hW₁0 T.ht.le (ofReal_mem_Hbar T.ξ)
    rw [hland] at hlim
    have hyJ : T.y ∈ T.J := T.y_sub ⟨T.y_pos, le_rfl⟩
    have hfy : ContinuousWithinAt T.f (T.D ∪ Complex.ofReal '' T.J) (T.y : ℂ) :=
      T.cont _ (Or.inr ⟨T.y, hyJ, rfl⟩)
    obtain ⟨δ₀, hδ₀, hD₀⟩ := T.local_dom (hsub hξ)
    have hlim' : Tendsto (fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (T.ξ : ℂ))
        (𝓝[T.D ∪ Complex.ofReal '' T.J] (T.y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
      filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ₀))
        self_mem_nhdsWithin] with ζ hζ
      exact Or.inl (hD₀ hζ)
    have hf := hfy.tendsto.comp hlim'
    have hout : T.f T.y ∉ closure (fwdHull T.W₂ T.q) :=
      Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol T.hW₂ T.hq T.wy_sol
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1
      (hf (isClosed_closure.isOpen_compl.mem_nhds hout))
    refine ⟨δ, hδ, fun ζ hζ hmem => ?_⟩
    rw [← T.hη₂.2.2 T.q T.hq] at hmem
    exact hs hζ (subset_closure hmem)
  have hcorr := hull_correspondence T.isClosed_trace₂ hloc hξ hanc
  refine ⟨l, r, hl, hr, fun u hu => ⟨hsub hu, ?_⟩⟩
  obtain ⟨δ₁, hδ₁, -, hmaps, hnot⟩ := hcorr u hu
  obtain ⟨δ₂, hδ₂, hD⟩ := T.local_dom (hsub hu)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ => ?_⟩
  have h1 : ζ ∈ ball (u : ℂ) δ₁ ∩ QuantumZipper.H := ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζ.2⟩
  have h2 : ζ ∈ ball (u : ℂ) δ₂ ∩ QuantumZipper.H := ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩
  refine ⟨hD h2, (hmaps h1).1, ?_⟩
  rw [T.hη₂.2.2 T.q T.hq]
  exact hnot ζ h1

end TwoChart

end IGBlueprint.Lib.N6_4
