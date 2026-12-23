import IGBlueprint.Lib.N43_4FinSda
import IGBlueprint.Lib.N43_4FinMmc

/-!
# Node 43.4: the order of the contacts, almost surely

`OrdQ`: the order of the contacts in rational terms, a measurable condition. `ae_ord`: after a wrong landing of the positive colour the two arcs
have the order `Ord` on the right shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N43_1Fin (given_all)
open IGBlueprint.Lib.N42_1Fin (StrandOK ae_strand)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {z : ℂ} {T : Curve}

/-- The part of `T` between two times touches a real interval. -/
def Touch (T : Curve) (b c r s : ℝ) : Prop := ((T.part b c).trace ∩ realPt '' Icc r s).Nonempty

theorem touch_iff {b c r s : ℝ} (h0 : 0 ≤ b) (h : b ≤ c) (h1 : c ≤ 1) : Touch T b c r s ↔ ∃ σ ∈ Icc b c, ∃ x ∈ Icc r s, T.run σ = realPt x := by
  unfold Touch
  rw [N15_1.trace_part _ h0 h h1]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, x, hx, e⟩; exact ⟨σ, hσ, x, hx, e.symm⟩
  · rintro ⟨σ, hσ, x, hx, e⟩; exact ⟨_, ⟨σ, hσ, rfl⟩, x, hx, e.symm⟩

/-- **The order in rational terms**, on the right shore. -/
def OrdQ (K : ℝ) (w : Word) (T : Curve) : Prop :=
  ∀ m m' r s b c : ℚ, ((0 : ℝ) < b ∧ (b : ℝ) < c ∧ (c : ℝ) < 1 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ s ∧ (0 : ℝ) < m ∧ ∀ β ∈ w.breaks, β ∉ Icc (r : ℝ) s) →
    ((¬ w.cum .right r < 0 ∧ (s : ℝ) ≤ m) ∨ (¬ crit K < w.cum .right r ∧ (m' : ℝ) ≤ r)) → ¬ (Touch T 0 b m m' ∧ Touch T c 1 r s)

theorem measurableSet_ordQ (K : ℝ) (w : Word) : MeasurableSet {T : Curve | OrdQ K w T} := by
  have e : {T : Curve | OrdQ K w T} = ⋂ m : ℚ, ⋂ m' : ℚ, ⋂ r : ℚ, ⋂ s : ℚ, ⋂ b : ℚ, ⋂ c : ℚ,
      {T : Curve | (((0 : ℝ) < b ∧ (b : ℝ) < c ∧ (c : ℝ) < 1 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ s ∧ (0 : ℝ) < m ∧ ∀ β ∈ w.breaks, β ∉ Icc (r : ℝ) s) ∧
        ((¬ w.cum .right r < 0 ∧ (s : ℝ) ≤ m) ∨ (¬ crit K < w.cum .right r ∧ (m' : ℝ) ≤ r))) → ¬ (Touch T 0 b m m' ∧ Touch T c 1 r s)} := by
    ext T
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h m m' r s b c hh => h m m' r s b c hh.1 hh.2, fun h m m' r s b c h1 h2 => h m m' r s b c ⟨h1, h2⟩⟩
  rw [e]
  have ht : ∀ b c r s : ℝ, MeasurableSet {T : Curve | Touch T b c r s} := fun b c r s =>
    (measurable_partAt b c) (measurableSet_meets
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal) : IsCompact (realPt '' Icc r s)).isClosed)
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' => MeasurableSet.iInter fun r => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun b => MeasurableSet.iInter fun c => (MeasurableSet.const _).imp ((ht _ _ _ _).inter (ht _ _ _ _)).compl

/-- The cumulative is constant between two breaks. -/
theorem cum_const (hw : w.ordered) {r s : ℝ} (hr : 0 < r) (hb : ∀ β ∈ w.breaks, β ∉ Icc r s) {x : ℝ} (hx : x ∈ Icc r s) :
    w.cum .right x = w.cum .right r := by
  have h1 : ∀ x ∈ Icc r s, ∀ᶠ y in 𝓝 x, w.cum .right |y| = w.cum .right |x| := fun x hx =>
    cum_near (e := .right) hw (show 0 < (1 : ℝ) * x by linarith [hx.1]) fun h => hb x h hx
  have h2 := constant_of_has_deriv_right_zero (f := fun y => w.cum .right |y|) (a := r) (b := s)
    (fun x hx => ((continuousAt_const (y := w.cum .right |x|)).congr ((h1 x hx).mono fun y hy => hy.symm)).continuousWithinAt)
    (fun x hx => ((hasDerivAt_const x (w.cum .right |x|)).congr_of_eventuallyEq (h1 x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt) x hx
  have h3 : w.cum .right |x| = w.cum .right |r| := h2
  rwa [abs_of_pos hr, abs_of_pos (hr.trans_le hx.1)] at h3

theorem Ord.rat (h : Ord K w .right T) (hw : w.ordered) (hs : T.start ∈ half) (hf : ∀ x : ℝ, 0 < x → T.finish ≠ realPt x) : OrdQ K w T := by
  rintro m m' r s b c ⟨h1, h2, h3, h4, h5, h6, h7⟩ hh ⟨g1, g2⟩
  obtain ⟨σ, hσ, y, hy, ey⟩ := (touch_iff le_rfl h1.le (h2.trans h3).le).1 g1
  obtain ⟨τ, hτ, x, hx, ex⟩ := (touch_iff (h1.trans h2).le h3.le le_rfl).1 g2
  have hy0 : 0 < y := h6.trans_le hy.1
  have hx0 : 0 < x := h4.trans_le hx.1
  have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun e => real_not_half y (by rw [← ey, ← e]; exact hs)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => hf x hx0 (by rw [← ex, e]; rfl)
  have hc := cum_const hw h4 h7 hx
  have h8 := h σ τ hσ0 (by linarith [hσ.2, hτ.1]) hτ1 y (show 0 < (1 : ℝ) * y by linarith) x (show 0 < (1 : ℝ) * x by linarith) ey ex
  rw [abs_of_pos hx0, abs_of_pos hy0, hc] at h8
  rcases hh with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases h8 with ⟨j1, j2⟩ | ⟨j1, j2⟩
  · exact k1 j1
  · linarith [hx.2, hy.1]
  · linarith [hx.1, hy.2]
  · exact k1 j1

theorem OrdQ.ord (h : OrdQ K w T) (hT : T.Simple) (hb : ∀ β ∈ w.breaks, realPt β ∉ T.trace) (hw : w.ordered) : Ord K w .right T := by
  intro σ τ h0 hst h1 y hy x hx ey ex
  have hy0 : 0 < y := by have : 0 < (1 : ℝ) * y := hy; linarith
  have hx0 : 0 < x := by have : 0 < (1 : ℝ) * x := hx; linarith
  have hxb : x ∉ w.breaks := fun h2 => hb x h2 ⟨τ, ⟨(h0.trans hst).le, h1.le⟩, ex⟩
  have hne : x ≠ y := fun e => hst.ne (hT ⟨h0.le, (hst.trans h1).le⟩ ⟨(h0.trans hst).le, h1.le⟩ (by rw [ey, ex, e]))
  rw [abs_of_pos hx0, abs_of_pos hy0]
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn hst
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn b2
  -- an interval around `x` without breaks
  have hU : ((w.breaks : Set ℝ)ᶜ) ∈ 𝓝 x := (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hxb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have key : ∀ δ > 0, ∃ r s : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < x ∧ x < s ∧ x - δ < r ∧ (s : ℝ) < x + δ ∧ ∀ β ∈ w.breaks, β ∉ Icc (r : ℝ) s := fun δ hδ => by
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show max 0 (max (x - δ) (x - ε)) < x from max_lt hx0 (max_lt (by linarith) (by linarith)))
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show x < min (x + δ) (x + ε) from lt_min (by linarith) (by linarith))
    refine ⟨r, s, (le_max_left _ _).trans_lt r1, r2, s1, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt r1, s2.trans_le (min_le_left _ _),
      fun β hβ hh => hball (a := β) ?_ hβ⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have r3 : x - ε < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt r1
    have s3 : (s : ℝ) < x + ε := s2.trans_le (min_le_right _ _)
    constructor <;> linarith [hh.1, hh.2]
  rcases hne.lt_or_gt with h2 | h2
  · left
    refine ⟨?_, h2⟩
    by_contra hcon
    obtain ⟨r, s, r0, r1, s1, -, s2, hbr⟩ := key (y - x) (by linarith)
    obtain ⟨m, m1, m2⟩ := exists_rat_btwn (show (s : ℝ) < y by linarith)
    obtain ⟨m', m1', -⟩ := exists_rat_btwn (lt_add_one y)
    rw [cum_const hw r0 hbr ⟨r1.le, s1.le⟩] at hcon
    refine h m m' r s b c ⟨h0.trans b1, c1, c2.trans h1, r0, (r1.trans s1).le, by linarith, hbr⟩ (.inl ⟨hcon, m1.le⟩) ⟨?_, ?_⟩
    · exact (touch_iff le_rfl (h0.trans b1).le (b2.trans h1).le).2 ⟨σ, ⟨h0.le, b1.le⟩, y, ⟨m2.le, m1'.le⟩, ey⟩
    · exact (touch_iff ((h0.trans b1).trans c1).le (c2.trans h1).le le_rfl).2 ⟨τ, ⟨c2.le, h1.le⟩, x, ⟨r1.le, s1.le⟩, ex⟩
  · right
    refine ⟨?_, h2⟩
    by_contra hcon
    obtain ⟨r, s, r0, r1, s1, r2, -, hbr⟩ := key (x - y) (by linarith)
    obtain ⟨m, m1, m2⟩ := exists_rat_btwn hy0
    obtain ⟨m', m1', m2'⟩ := exists_rat_btwn (show y < (r : ℝ) by linarith)
    rw [cum_const hw r0 hbr ⟨r1.le, s1.le⟩] at hcon
    refine h m m' r s b c ⟨h0.trans b1, c1, c2.trans h1, r0, (r1.trans s1).le, m1, hbr⟩ (.inr ⟨hcon, m2'.le⟩) ⟨?_, ?_⟩
    · exact (touch_iff le_rfl (h0.trans b1).le (b2.trans h1).le).2 ⟨σ, ⟨h0.le, b1.le⟩, y, ⟨m2.le, m1'.le⟩, ey⟩
    · exact (touch_iff ((h0.trans b1).trans c1).le (c2.trans h1).le le_rfl).2 ⟨τ, ⟨c2.le, h1.le⟩, x, ⟨r1.le, s1.le⟩, ex⟩

/-- **After a wrong landing of the positive colour** the contacts are in order. -/
theorem ae_ord (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → Ord K w .right (two (inp K w z h)) := by
  have hk := dual_flowing hK
  have hE := null_wrong hK w hz
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 (steps_valid K w)
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hre := ae_reach R hR hK hw hz ∅
  have hsec : ∀ᵐ h ∂wr K w z, Second (inp K w z h) ∅ := (ae_restrict_iff'₀ hE).2 (positiveStep R hR K w z ∅ hK hw hz)
  refine (ae_restrict_iff'₀ hE).1 ?_
  have key : ∀ᵐ h ∂wr K w z, OrdQ K w (two (inp K w z h)) := by
    obtain ⟨Q, hQ, hF⟩ := slit_fibres R hR hK hw hz
    refine ae_back hQ ((aem_two R hR hK hw hz).nullMeasurableSet_preimage (measurableSet_ordQ K w)) ?_
    filter_upwards [hF, given_all hQ hre, given_all hQ hsec] with s a1 a3 a4
    obtain ⟨h, l, -, c2⟩ := a1 _ a3
    have hlow := low_valid c2.steps
    have ew : (low l (inp K w z h)).word (dual K) 0 pang = l.word (inp K w z h) := low_word c2.steps
    have hrd : ((low l (inp K w z h)).word (dual K) 0 pang).ready := by rw [ew]; exact c2.ready
    have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit (dual K) < ((low l (inp K w z h)).word (dual K) 0 pang).cum s |x| := fun s x _ => by
      rw [ew]; exact slit_crit (a := inp K w z h) hK hw c2.arc c2.valid c2.steps s x
    have d2 := N43_1Fin.ae_sample hk.1 hlow hrd (Q := fun p => StrandOK (dual K) (l.word (inp K w z h)) p.1) (by
      have h1 := ae_strand hk.1 hrd hcr
      rw [← N15_6.coupled_fst hk.1.1 hrd.1, ew] at h1
      rw [ew]
      exact ae_of_ae_map measurable_fst.aemeasurable h1)
    rw [← c2.law.2] at d2
    filter_upwards [ae_of_ae_map c2.law.1 d2, c2.all, a3, a4] with x g x1 ⟨_, t, S, x3⟩ x4
    have hst : (inp K w z x).slit.stage (inp K w z x) =
        boundarySample (dual K) pang (low l (inp K w z h)) (shift (l.actual (inp K w z x)) (-(pang * chi (dual K)))) := by
      rw [stage_eq x4.steps, x1.2.2]; rfl
    have hO : StrandOK (inp K w z x).k ((inp K w z x).slit.word (inp K w z x)) ((inp K w z x).slit.stage (inp K w z x)) := by
      rw [hst, x1.2.2]; exact g
    have h1 : Ord K w .right (two (inp K w z x)) := two_ord (a := inp K w z x) hK hw x1.1 x4 hO x3
    refine h1.rat hw.1.1 ?_ fun y hy e => ?_
    · have h2 : (two (inp K w z x)).start = (inp K w z x).first.start := N43_3Fin.join_start x4.start.symm
      rw [h2, x1.1.start]; exact ⟨_, x1.1.seed, rfl⟩
    · have h2 : (two (inp K w z x)).finish = ((inp K w z x).slit.tail (inp K w z x)).finish := N43_3Fin.join_finish x4.start.symm
      rw [h2, x4.finish] at e
      have h3 := x4.shore
      have h4 := OnePoint.coe_injective e
      rw [Complex.ofReal_inj.1 h4] at h3
      exact lt_asymm h3 hy
  filter_upwards [key, hsec] with h h1 h2
  exact h1.ord h2.simple (fun β hβ h3 => Set.disjoint_left.1 h2.avoids h3 (.inr ⟨β, Finset.mem_coe.2 (Finset.mem_union_left _ hβ), rfl⟩)) hw.1.1

end IGBlueprint.Lib.N43_4Fin
