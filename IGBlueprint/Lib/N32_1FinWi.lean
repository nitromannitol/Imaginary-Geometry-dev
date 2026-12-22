import IGBlueprint.Lib.N32_1FinOrd
import IGBlueprint.Lib.N31_2FinNet

/-!
# Node 32.1: the winding of the walks

* `windStep`: the step `WindStep`, from the deterministic form of 31.6.
* `winds_far`: a closed curve in a disc does not wind around the points outside of the disc.
* `boundStep`: the step `BoundStep`.
* `walk_sub`: the walk of two seeds stays in a disc in which both pairs of rays are joined.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N31_1Fin (Joined)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v a : ℂ}

theorem least_merger (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    IsLeast ((cv e u).tailPairs (cv e v)) ((cv e u).merger (cv e v)) := by
  obtain ⟨s, t, hm, hl⟩ := least W hu hv huv
  obtain ⟨h1, h2⟩ := isLeast_merger (W.ridge hu) (W.ridge hv) hm hl
  rwa [h2]

/-- The points with a winding number are off the curve. -/
theorem notMem_of_winds {c : Curve} {n : ℤ} (h : c.winds a n) : a ∉ c.finiteTrace := by
  rintro ⟨t, ht, h1⟩
  obtain ⟨-, -, α, -, h2, -⟩ := h
  have h3 := (h2 t ht).1
  rw [h1] at h3
  exact h3 (sub_self a)

open scoped Classical in
/-- **Step `WindStep`.** -/
theorem windStep : WindStep := by
  intro k e e' S W u hu v hv a ha huv hua hva
  have key : ∀ {i j : Fin 2}, Idx e 0 u a i → Idx e 0 v a j → (wlk e e' u v).winds a ((i.val : ℤ) - (j.val : ℤ)) :=
    fun hi hj => walk_winds gapOnce stripLift tailIndex tailShift freeTail (W.hub ha) huv (W.arm hu ha hua)
      (W.arm hv ha hva) (W.arm' hu ha hua) (W.arm' hv ha hva) (W.noRun hv ha) (least_merger W hu hv huv)
      (least_merger W.sw hv hu huv.symm) hi hj
  have hw : (wlk e e' u v).winds a ((if Lt e u a then 0 else 1) - if Lt e v a then 0 else 1) := by
    have o1 := idx_one W hu ha hua 0
    have o2 := idx_one W hv ha hva 0
    by_cases h1 : Lt e u a <;> by_cases h2 : Lt e v a <;> simp only [h1, h2, ite_true, ite_false]
    · exact key h1.2 h2.2
    · exact key h1.2 (o2.2 fun h => h2 ⟨hva, h⟩)
    · exact key (o1.2 fun h => h1 ⟨hua, h⟩) h2.2
    · exact key (o1.2 fun h => h1 ⟨hua, h⟩) (o2.2 fun h => h2 ⟨hva, h⟩)
  exact ⟨notMem_of_winds hw, hw⟩

/-- An argument as a function. -/
theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z := by
  refine ⟨hz, ?_⟩
  unfold cis
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem argOf_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  conv_lhs => rw [hz.2, hw.2]
  unfold cis
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem continuous_run (c : Curve) : Continuous c.run := by
  have : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := funext fun t => N17_2Window.run_eq _ t
  rw [this]; exact c.rep.continuous.comp continuous_projIcc

/-- **No winding around far points.** -/
theorem winds_far {c : Curve} {R : ℝ} (h : c.finiteTrace ⊆ closedBall 0 R) (ha : R < ‖a‖) {n : ℤ}
    (hw : c.winds a n) : n = 0 := by
  obtain ⟨h0, hpole, β, hβ, h1, h2⟩ := hw
  have hval : ∀ t ∈ unitInterval, c.run t = pt (value (c.run t)) := fun t ht => by
    rcases hc : c.run t with _ | z
    · exact absurd ⟨t, ht, hc⟩ hpole
    · rfl
  have hR : ∀ t ∈ unitInterval, ‖value (c.run t)‖ ≤ R := fun t ht => by
    have := h (show value (c.run t) ∈ c.finiteTrace from ⟨t, ht, hval t ht⟩)
    simpa using this
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := (norm_nonneg _).trans (hR 0 ⟨le_rfl, zero_le_one⟩)
    rw [norm_zero] at ha; linarith
  have hp : ContinuousOn (fun t => value (c.run t)) unitInterval := fun t ht => by
    have h3 : ContinuousAt value (c.run t) := by
      rw [hval t ht]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (ContinuousAt.comp (f := c.run) h3 (continuous_run c).continuousAt).continuousWithinAt
  have hs : ∀ t ∈ unitInterval, 1 - value (c.run t) / a ∈ Complex.slitPlane := fun t ht => by
    have h4 : ‖-(value (c.run t) / a)‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 ha0)]; exact (hR t ht).trans_lt ha
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one h4
  let α : ℝ → ℝ := fun t => (-a).arg + (1 - value (c.run t) / a).arg
  have hα : ContinuousOn α unitInterval := by
    refine continuousOn_const.add fun t ht => ?_
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => 1 - value (c.run t) / a)
      (Complex.continuousAt_arg (hs t ht)) ((continuousOn_const.sub (hp.div_const a)) t ht)
  have h3 : ∀ t ∈ unitInterval, ArgOf (α t) (value (c.run t) - a) := fun t ht => by
    have := argOf_mul (argOf_arg (neg_ne_zero.2 ha0)) (argOf_arg (Complex.slitPlane_ne_zero (hs t ht)))
    rwa [show -a * (1 - value (c.run t) / a) = value (c.run t) - a by field_simp; ring] at this
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h5 := N29_1.arg_lifts_sub_const (A := unitInterval) isPreconnected_Icc hα hβ (fun t ht => ⟨h3 t ht, h1 t ht⟩)
    m0 m1
  have h6 : α 0 = α 1 := by
    show (-a).arg + (1 - value (c.run 0) / a).arg = (-a).arg + (1 - value (c.run 1) / a).arg
    rw [show c.run 0 = c.run 1 from h0]
  have h7 : (n : ℝ) * fullTurn = 0 := by linarith
  have h8 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast (mul_eq_zero.1 h7).resolve_right h8

/-- The finite trace of a curve in the plane is bounded. -/
theorem trace_bounded {c : Curve} (h : pole ∉ c.trace) : ∃ R, c.finiteTrace ⊆ closedBall 0 R := by
  have h1 : IsCompact c.trace := isCompact_Icc.image (continuous_run c)
  have h2 := (OnePoint.isOpen_iff_of_mem (s := c.traceᶜ) h).1 h1.isClosed.isOpen_compl
  have h3 : IsCompact c.finiteTrace := by
    have : ((↑) ⁻¹' c.traceᶜ : Set ℂ)ᶜ = c.finiteTrace := by
      ext p; simp [Curve.finiteTrace, pt]
    rw [← this]; exact h2.2
  exact h3.isBounded.subset_closedBall 0

/-- **Step `BoundStep`.** -/
theorem boundStep : BoundStep := by
  intro k e e' S W u hu v hv huv
  obtain ⟨w, hw⟩ : ∃ w, (wlk e e' u v).finiteTrace ⊆ closedBall 0 w ∨ {a ∈ S | Lt e u a ∧ Lt e a v} = ∅ := by
    rcases eq_empty_or_nonempty {a ∈ S | Lt e u a ∧ Lt e a v} with h | ⟨a, ha, h1, h2⟩
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨R, hR⟩ := trace_bounded (windStep k e e' S W u hu v hv a ha huv.1 h1.1 h2.1.symm).2.2.1
      exact ⟨R, Or.inl hR⟩
  rcases hw with hw | hw
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := w)).subset fun a ⟨ha, h1, h2⟩ => ?_
    by_contra hcon
    have h3 := (windStep k e e' S W u hu v hv a ha huv.1 h1.1 h2.1.symm).2
    have h4 := (antiStep k e e' S W a ha v hv h2.1).1 h2
    have h5 := winds_far hw (by simpa using hcon) h3
    simp [h1, h4] at h5
  · rw [hw]; exact Bornology.isBounded_empty

/-- The trace of a join. -/
theorem join_sub {x y : ℝ → ℂ} {z w : ℂ} (hx : Ridge x z) (hy : Ridge y w) (hzw : z ≠ w) (hxw : ∀ s, x s ≠ w)
    (hyz : ∀ t, y t ≠ z) {T : Set ℂ} (hT : IsClosed T) (h : Joined x y T) :
    ((crv x z).joinPath (crv y w)).trace ⊆ pt '' T ∧ ((crv x z).joinPath (crv y w)).start = pt z ∧
      ((crv x z).joinPath (crv y w)).finish = pt w := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  obtain ⟨s₀, t₀, h0, hs, ht⟩ := h
  obtain ⟨s, t, hst, hl⟩ := exists_least hx hy hzw hxw hyz ⟨s₀, t₀, h0⟩
  have hne : ¬ (crv x z).start = (crv y w).start := fun he =>
    hzw (hinj ((run_zero hx).symm.trans (he.trans (run_zero hy))))
  obtain ⟨hs0, ht0⟩ := hl _ _ h0
  have hj : ((crv x z).part 0 (ck hx s)).finish = ((crv y w).part 0 (ck hy t)).rev.start := by
    rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, run_ck, run_ck, hst.pos]
  have hz : z ∈ T := hT.mem_of_tendsto hx.bot (eventually_atBot.2 ⟨s₀, hs⟩)
  have hw : w ∈ T := hT.mem_of_tendsto hy.bot (eventually_atBot.2 ⟨t₀, ht⟩)
  unfold Curve.joinPath
  rw [ite_eq_right hne, (isLeast_merger hx hy hst hl).2]
  show (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).trace ⊆ _ ∧
    (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).start = _ ∧
    (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).finish = _
  refine ⟨?_, ?_, ?_⟩
  · rw [N7_3Fin.trace_join hj, N14_1.trace_rev_eq, N31_2Fin.crv_part_eq, N31_2Fin.crv_part_eq, ← image_union]
    refine image_mono (union_subset (insert_subset hz ?_) (insert_subset hw ?_))
    · rintro _ ⟨r, hr, rfl⟩; exact hs r (le_trans hr hs0)
    · rintro _ ⟨r, hr, rfl⟩; exact ht r (le_trans hr ht0)
  · rw [N31_6.start_join hj]
    have := N31_6.start_part (crv x z) 0 (ck hx s)
    rw [this, run_zero hx]
  · rw [N31_6.finish_join hj, N31_6.finish_rev]
    have := N31_6.start_part (crv y w) 0 (ck hy t)
    rw [this, run_zero hy]

/-- **The walk stays in a disc in which the rays are joined.** -/
theorem walk_sub (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {R : ℝ}
    (h : Joined (pth e u) (pth e v) (closedBall 0 R)) (h' : Joined (pth e' v) (pth e' u) (closedBall 0 R)) :
    (wlk e e' u v).finiteTrace ⊆ closedBall 0 R := by
  obtain ⟨h1, -, h2⟩ := join_sub (W.ridge hu) (W.ridge hv) huv (W.neL u hu v hv huv) (W.neL v hv u hu huv.symm)
    isClosed_closedBall h
  obtain ⟨h3, h4, -⟩ := join_sub (W.sw.ridge hv) (W.sw.ridge hu) huv.symm (W.neR v hv u hu huv.symm)
    (W.neR u hu v hv huv) isClosed_closedBall h'
  intro p hp
  have h5 : pt p ∈ (wlk e e' u v).trace := hp
  unfold wlk at h5
  rw [N7_3Fin.trace_join (h2.trans h4.symm)] at h5
  obtain ⟨q, hq, h6⟩ := h5.elim (fun h => h1 h) fun h => h3 h
  exact OnePoint.coe_injective h6 ▸ hq

/-- Outside of the disc the two seeds are on the same side. -/
theorem same_far (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) {R : ℝ}
    (h : Joined (pth e u) (pth e v) (closedBall 0 R)) (h' : Joined (pth e' v) (pth e' u) (closedBall 0 R))
    (ha : a ∈ S) (hR : R < ‖a‖) (hua : u ≠ a) (hva : v ≠ a) : Lt e u a ↔ Lt e v a := by
  classical
  rcases eq_or_ne u v with rfl | huv
  · exact Iff.rfl
  have h1 := winds_far (walk_sub W hu hv huv h h') hR (windStep k e e' S W u hu v hv a ha huv hua hva).2
  by_cases h2 : Lt e u a <;> by_cases h3 : Lt e v a <;> simp [h2, h3] at h1 ⊢

end IGBlueprint.Lib.N32_1Fin
