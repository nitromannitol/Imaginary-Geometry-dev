import IGBlueprint.Lib.N47_3FinCos
import IGBlueprint.Lib.N47_2FinPieTip
import IGBlueprint.Lib.N36_2FinVisPol

/-!
# Node 47.3: a program misses a given interior point

`step_pts`: the interior points of one more step. `miss_run`: a point which is missed by all rays of the field is missed by the program
(deterministic). `slit_miss`: almost surely a program at the tip of a slit misses a given point, and so does the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N7_3Fin

local notation "𝕀" => unitInterval

variable {ι : Type} {k : ℝ} {b : Steps} {v V : BoundaryPlan} {i : BoundaryTurn} {T : ℝ≥0}

/-- **The interior points of one more step** are points of the past or interior points of a strand before its end. -/
theorem step_pts (hk : flowing k) {c : Outward} (h : St k b v c) (hg : N42_1Fin.Launch k v c) {p : Sph}
    (hp : p ∈ (c.step k v).state.past.trace) (hin : p ∈ half) : p ∈ c.state.past.trace ∨
      ∃ i, ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < (c.state.strand k i.θ).life ∧ (t : ℝ≥0∞) ≤ ftime c k i ∧ Act k v i t c ∧
        p = c.state.chart (pt ((c.state.strand k i.θ).η t)) ∧ (c.state.strand k i.θ).η t ∈ H := by
  by_cases he : c.ended v
  · rw [step_ended he] at hp; exact Or.inl hp
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain ⟨hfit, -⟩ := h.live hd
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr] at hp
    have hG := hg i hidx hr
    have hs := hG.ok
    set a := c.state.strand k i.θ with ha
    have hle : ftime c k i ≤ a.life := min_le_right _ _
    -- a point of the strand
    have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ftime c k i → p = c.state.chart (pt (a.η t)) → p ∈ c.state.past.trace ∨
        ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) ≤ ftime c k i ∧ Act k v i t c ∧ p = c.state.chart (pt (a.η t)) ∧ a.η t ∈ H := by
      intro t ht e
      have htl := ht.trans hle
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
      · left
        obtain rfl : (0 : ℝ≥0) = t := h0
        rw [e, hs.reg.gen.1.1]
        show c.state.chart (pt 0) ∈ _
        rw [hfit.geo.tip]; exact finish_mem _
      · right
        have h1 : a.η t ∈ H := strand_in hk.1 hfit hi hs h0 htl (e ▸ hin)
        refine ⟨t, h0, lt_of_le_of_ne htl fun h2 => ?_, ht, ⟨hd, hidx, hr.2, htl⟩, e, h1⟩
        obtain ⟨s, x, hx, hx'⟩ := tip_real hG (turnW_ordered hfit.ord _) (T := t) h2.symm
        rw [hx'] at h1
        exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℂ)).im from h1))
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht] at hp
      have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ a.life := by rwa [ENNReal.coe_toNNReal ht.ne]
      have h1 := (flow_fit hk (u := [i]) (fun x hx y hy => by
        rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy, sub_self, abs_zero]; exact Real.pi_pos.le)
        (fit_mono hfit (by intro x hx; rw [List.mem_singleton.1 hx]; exact hi)) (List.mem_singleton_self i) hs ht').2
      have hp' : p ∈ (c.state.past.join ((a.segment (ftime c k i).toNNReal).map c.state.chart)).trace := hp
      rw [h1] at hp'
      rcases hp' with hp' | ⟨y, hy, rfl⟩
      · exact Or.inl hp'
      · obtain ⟨r, hr', rfl⟩ := segment_pt hs.reg _ hy
        refine (key r ?_ rfl).imp id fun ⟨t, h2⟩ => ⟨i, t, h2⟩
        exact (ENNReal.coe_le_coe.2 hr').trans_eq (ENNReal.coe_toNNReal ht.ne)
    · rw [flow_top ht] at hp
      have hl : a.life = ⊤ := top_le_iff.1 (ht ▸ hle)
      have hp' : p ∈ (c.state.past.join (a.path.map c.state.chart)).trace := hp
      rw [(flow_path hk hfit hi hs hl).2.2] at hp'
      rcases hp' with hp' | ⟨y, hy, rfl⟩
      · exact Or.inl hp'
      · rcases path_pt hs.reg.gen hl hy with rfl | ⟨r, rfl⟩
        · rw [hfit.geo.inf] at hin; exact absurd hin pole_not_half
        · exact (key r (by rw [ht]; exact le_top) rfl).imp id fun ⟨t, h2⟩ => ⟨i, t, h2⟩
  · rw [step_walk he hidx hr] at hp
    have hn : ¬ (c.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
    have hcum := wside_dead (turnW_ordered hfit.ord _) hn
    left
    have key : ∀ x : ℝ, 0 ≤ (wside c k i).sign * x → (∀ z ∈ (turnW k c.state.w (i.θ - c.state.last)).sites (wside c k i),
        z ∈ (wside c k i).ray → (wside c k i).sign * x ≤ (wside c k i).sign * z) → p = c.state.chart (realPt x) → p ∈ c.state.past.trace := by
      intro x hx hf e
      rcases hx.eq_or_lt with h1 | h1
      · have h2 : x = 0 := (mul_eq_zero.1 h1.symm).resolve_left (N7_3Fin.sign_ne _)
        rw [e, h2, N7_3Fin.realPt_zero, hfit.geo.tip]; exact finish_mem _
      · exact absurd (e ▸ hin) (real_off hfit.geo h1 (hfit.exp_walk hk.1 hi hcum h1 hf))
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht] at hp
      have h1 := (walk_fit hk (u := [i]) (fun x hx y hy => by
        rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy, sub_self, abs_zero]; exact Real.pi_pos.le)
        (fit_mono hfit (by intro x hx; rw [List.mem_singleton.1 hx]; exact hi)) (List.mem_singleton_self i) hcum
        (wend_nonneg (c := c) (k := k) (i := i)) fun x hx hx' => wend_free hx hx').2
      have hp' : p ∈ (c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart)).trace := hp
      rw [h1] at hp'
      rcases hp' with hp' | ⟨y, hy, rfl⟩
      · exact hp'
      · rw [linePiece_trace wend_nonneg] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact key x hx.1 (fun z hz hz' => hx.2.trans (wend_free hz hz')) rfl
    · rw [walk_top ht] at hp
      have hp' : p ∈ (c.state.past.join ((alongRay (wside c k i)).map c.state.chart)).trace := hp
      rw [(walk_ray hk hfit hi hcum fun x hx hx' => absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)).2.2] at hp'
      rcases hp' with hp' | ⟨y, hy, rfl⟩
      · exact hp'
      · rw [alongRay_trace] at hy
        rcases hy with rfl | ⟨x, hx, rfl⟩
        · rw [hfit.geo.inf] at hin; exact absurd hin pole_not_half
        · exact key x hx (fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)) rfl

/-- A strand point before the time `T` is an inner point of the piece. -/
theorem piece_inner {c : Outward} (h : St k b v c) (hg : N42_1Fin.Launch k v c) (hA : Act k v i T c) {f : SphereMap} {q : Curve}
    (hf : Geo f q) {t : ℝ≥0} (h0 : 0 < t) (ht : t < T) {x : Sph} (hx : f (c.state.chart (pt ((c.state.strand k i.θ).η t))) = x)
    (hs : f c.state.past.finish ≠ x) (he : f (c.state.chart (pt ((c.state.strand k i.θ).η T))) ≠ x) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ((piece k i T c).map f).run s = x := by
  have hsub := piece_sub h hg hA
  obtain ⟨hd, hidx, hr, hl⟩ := hA
  have hS := (hg i hidx ⟨hd, hr⟩).ok
  have hgeo := (h.live hd).1.geo
  set a := c.state.strand k i.θ with ha
  have hseg : (a.segment T).trace ⊆ closure half := by
    rintro p hp
    obtain ⟨r, hr, rfl⟩ := segment_pt hS.reg T hp
    exact N40_1Fin.pt_half hS.reg ((ENNReal.coe_le_coe.2 hr).trans hl)
  obtain ⟨R, hR, hRu⟩ := hS.reg.segment_eq T
  have m1 := map_facts hseg hgeo.cont
  have m2 : ((piece k i T c).map f).start = f (piece k i T c).start ∧ ((piece k i T c).map f).finish = f (piece k i T c).finish ∧
      ((piece k i T c).map f).trace = f '' (piece k i T c).trace := map_facts hsub hf.cont
  have m3 : (piece k i T c).trace = c.state.chart '' (a.segment T).trace := m1.2.2
  have hst : (a.segment T).start = pt 0 := by
    rw [hR, N4_3Rep.start_ofRaw, hRu]
    show pt (a.η ((T : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal) = _
    rw [Set.Icc.coe_zero, mul_zero, Real.toNNReal_zero, hS.reg.gen.1.1]
  have hfi : (a.segment T).finish = pt (a.η T) := by
    rw [hR, N4_3Rep.finish_ofRaw, hRu]
    show pt (a.η ((T : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = _
    rw [Set.Icc.coe_one, mul_one, Real.toNNReal_coe]
  have hin : x ∈ ((piece k i T c).map f).trace := by
    rw [m2.2.2, m3, hR, N19_2.trace_ofRaw]
    have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 (h0.trans ht)
    refine ⟨_, ⟨_, ⟨⟨(t : ℝ) / T, by positivity, (div_le_one hT0).2 (NNReal.coe_le_coe.2 ht.le)⟩, rfl⟩, rfl⟩, ?_⟩
    rw [hRu]
    show f (c.state.chart (pt (a.η ((T : ℝ) * ((t : ℝ) / T)).toNNReal))) = x
    rw [mul_div_cancel₀ _ hT0.ne', Real.toNNReal_coe]; exact hx
  obtain ⟨s, hs', rfl⟩ := hin
  refine ⟨s, ⟨lt_of_le_of_ne hs'.1 fun e => hs ?_, lt_of_le_of_ne hs'.2 fun e => he ?_⟩, rfl⟩
  · rw [← e]
    refine Eq.trans ?_ m2.1.symm
    show _ = f ((a.segment T).map c.state.chart).start
    rw [m1.1, hst, hgeo.tip]
  · rw [e]
    refine Eq.trans ?_ m2.2.1.symm
    show _ = f ((a.segment T).map c.state.chart).finish
    rw [m1.2.1, hfi]

/-- An inner point of a curve which follows the curves `R` lies on one of them. -/
theorem fol_point {A : Set Sph} {X : Curve} {R : ι → Curve} (hF : Fol A X.run R) (hA : IsOpen A) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : X.run s ∈ A) : ∃ j, X.run s ∈ (R j).trace := by
  have hc := (N17_2Window.continuous_run X).continuousAt (x := s)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (hA.mem_nhds hx))
  set δ := min (ε / 2) (min (s / 2) ((1 - s) / 2)) with hδ
  have h1 : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
  have d1 : δ ≤ ε / 2 := min_le_left _ _
  have d2 : δ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨j, t, ht, v', hv', q, q', a1, a2, a3, a4, -⟩ := hF (s - δ) (s - δ / 2) (s + δ) (by linarith [hs.1]) (by linarith) (by linarith)
    (by linarith [hs.2]) (by
      rintro _ ⟨y, hy, rfl⟩
      refine hb ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2])
  refine ⟨j, ?_⟩
  have htv : 0 < v' - t := by linarith [ht.2, hv'.1]
  have h2 : X.run s ∈ ((R j).part q q').trace := by
    have h3 : Continuous fun s : ℝ => t + (v' - t) * s := by fun_prop
    have h4 : ContinuousOn (fun s : ℝ => X.run (t + (v' - t) * s)) 𝕀 := ((N17_2Window.continuous_run X).comp h3).continuousOn
    rw [← a4, N5_2.trace_ofFun h4]
    refine ⟨(s - t) / (v' - t), ⟨div_nonneg (by linarith [ht.2]) htv.le, (div_le_one htv).2 (by linarith [hv'.1])⟩, ?_⟩
    show X.run (t + (v' - t) * ((s - t) / (v' - t))) = X.run s
    rw [mul_div_cancel₀ _ htv.ne']; congr 1; ring
  exact N17_3Fin.part_sub _ ⟨a1, a2.trans a3⟩ ⟨a1.trans a2, a3⟩ a2 h2

/-- **A point which is missed by the rays is missed by the program.** -/
theorem miss_run (hk : flowing k) {h : HField} (hP : Path k b v h) {f : SphereMap} {q : Curve} (hf : Geo f q) {x : Sph} (hx : x ∈ half)
    (hq : x ∉ q.trace) {R : ℝ → ι → Curve} (hR : ∀ i ∈ v, ∀ j, x ∉ (R i.θ j).trace)
    (hF : ∀ n i, ∀ T : ℚ, 0 < rt T → Act k v i (rt T) (Outward.atStage k b v h n) →
      Fol (half \ q.trace) ((piece k i (rt T) (Outward.atStage k b v h n)).map f).run (R i.θ)) (n : ℕ) :
    ∀ p ∈ (Outward.atStage k b v h n).state.past.trace, f p ≠ x := by
  have hop : IsOpen (half \ q.trace) := N1_1.isOpen_half.sdiff (N37_3.isCompact_trace q).isClosed
  induction n with
  | zero =>
    intro p hp e
    have hp' : p ∈ (Curve.const (realPt 0)).trace := hp
    rw [const_eq hp', hf.tip] at e
    exact hq (e ▸ finish_mem _)
  | succ n ih =>
    intro p hp e
    rw [atStage_succ] at hp
    set c := Outward.atStage k b v h n with hc
    have hst := hP.st n
    have hla := hP.launch n
    -- only interior points can go to `x`
    have hback : ∀ {z : ℂ}, 0 ≤ z.im → f (pt z) = x → z ∈ H := fun {z} hz e => by
      by_contra hH
      have h3 : z.im = 0 := le_antisymm (not_lt.1 hH) hz
      have h4 : z = (z.re : ℂ) := Complex.ext rfl (by rw [h3, Complex.ofReal_im])
      rw [h4] at e
      by_cases h5 : z.re = 0
      · rw [h5] at e
        have e' : f (pt 0) = x := by simpa using e
        rw [hf.tip] at e'
        exact hq (e' ▸ finish_mem _)
      · obtain ⟨s, hs⟩ := exists_side h5
        exact real_off hf hs (show f (realPt z.re) ∉ q.trace from fun h6 => hq (e ▸ h6)) (show f (realPt z.re) ∈ half from e.symm ▸ hx)
    have hbackS : ∀ y ∈ closure half, f y = x → y ∈ half := fun y hy e => by
      rcases closed_cases hy with h1 | rfl | ⟨r, rfl⟩
      · exact h1
      · rw [hf.inf] at e; exact absurd (e.symm ▸ hx) pole_not_half
      · exact absurd (hback (z := (r : ℂ)) (by simp) e) (by show ¬ (0 : ℝ) < _; simp)
    have hpc : p ∈ closure half := by
      have h1 := (hP.st (n + 1)).tame.sub
      rw [atStage_succ] at h1; exact h1 hp
    rcases step_pts hk hst hla hp (hbackS p hpc e) with h1 | ⟨i, t, h0, htl, -, hA, rfl, hH⟩
    · exact ih p h1 e
    -- a rational time after `t`
    obtain ⟨T, hT1, hT2⟩ : ∃ T : ℚ, t < rt T ∧ (rt T : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
      obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
      obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hr1))
      have h3 : (rt T : ℝ) = T := Real.coe_toNNReal _ (t.coe_nonneg.trans hT1.le)
      refine ⟨T, NNReal.coe_lt_coe.1 (h3 ▸ hT1), le_of_lt (lt_trans (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ?_)) hr2)⟩
      rw [h3]; exact hT2
    have hA' : Act k v i (rt T) c := ⟨hA.1, hA.2.1, hA.2.2.1, hT2⟩
    have hs := (hla i hA.2.1 ⟨hA.1, hA.2.2.1⟩).ok
    have hgeo := (hst.live hA.1).1.geo
    obtain ⟨s, hs', hrun⟩ := piece_inner hst hla hA' hf h0 hT1 e (ih _ (finish_mem _)) fun e2 => by
      have hc1 : c.state.chart (pt ((c.state.strand k i.θ).η (rt T))) ∈ closure half :=
        hgeo.maps (N40_1Fin.pt_half hs.reg hT2)
      have h5 := hf.inj (hbackS _ hc1 e2) (hbackS _ hpc e) (e2.trans e.symm)
      have h6 : (c.state.strand k i.θ).η (rt T) ∈ H := by
        refine strand_in hk.1 (hst.live hA.1).1 (List.mem_of_getElem? hA.2.1) hs (h0.trans hT1) hT2 (hbackS _ hc1 e2)
      have h7 := OnePoint.coe_injective (hgeo.inj ⟨_, h6, rfl⟩ ⟨_, hH, rfl⟩ h5)
      exact hT1.ne' (hs.reg.inj hT2 htl.le h7)
    obtain ⟨j, hj⟩ := fol_point (hF n i T (h0.trans hT1) hA') hop hs' (by rw [hrun]; exact ⟨hx, hq⟩)
    exact hR i (List.mem_of_getElem? hA.2.1) j (hrun ▸ hj)

end IGBlueprint.Lib.N47_3Fin
