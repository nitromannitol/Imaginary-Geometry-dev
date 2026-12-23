import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N28_2P2bRide
import IGBlueprint.Lib.N28_2P2cLaunch
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N27_3FinEdge

/-!
# Node 28.2, piece P3, step 3: the curves

`seg_good`: the segment of a simple chord in a launch is simple and ends at the inner edge. `seg_through`: the segment
only reads the curve up to a later edge. `tail_through`: the ray after the landing, cut at the inner edge of a nest of the
opening, is the curve of the interior test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

variable {N N' : Nest} {A : Launch} {c d : Curve}

/-- A curve which leaves the image of the inner cap meets the image of the inner edge. -/
theorem hits_edge (hN : N.valid) (hA : A.valid N) (h0 : d.start = pt 0) (hd : d.trace ⊆ closure half) {y : Sph}
    (hy : y ∈ d.trace) (hy' : y ∉ A.embed '' closure (onSphere N.inner.inside)) :
    ¬ Disjoint d.trace (A.embed '' N.inner.edge.trace) := fun h => by
  have h1 : d.firstTime (A.embed '' N.inner.edge.trace) = 1 := by
    unfold Curve.firstTime
    have h2 : {t ∈ unitInterval | d.run t ∈ A.embed '' N.inner.edge.trace} = ∅ :=
      eq_empty_of_forall_notMem fun t ht => disjoint_left.1 h ⟨t, ht.1, rfl⟩ ht.2
    rw [h2]; simp
  have h3 : d.through (A.embed '' N.inner.edge.trace) = d := by
    show d.part 0 _ = d
    rw [h1, N1_1.part_zero_one]
  have h4 := N4_1.segment_trace_subset hN hA h0 hd
  rw [h3] at h4
  exact hy' (h4 hy)

/-- The image of the inner edge is met before a set off the image of the inner cap. -/
theorem edge_order (hN : N.valid) (hA : A.valid N) {E : Set Sph} (hE : IsClosed E)
    (hoff : ∀ y ∈ closure (onSphere N.inner.inside), A.embed y ∉ E) (h0 : d.start = pt 0)
    (hd : d.trace ⊆ closure half) : d.firstTime (A.embed '' N.inner.edge.trace) ≤ d.firstTime E := by
  by_contra h
  have h := not_le.1 h
  set T := d.firstTime (A.embed '' N.inner.edge.trace) with hT
  have hTI : T ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem _ _
  have hSI : d.firstTime E ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem _ _
  have hT0 : 0 < T := hSI.1.trans_lt h
  have h1 := N28_2P2b.first_hit hE (h.trans_le hTI.2)
  have hs : d.firstTime E / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hSI.1 hT0.le, (div_le_one hT0).2 h.le⟩
  have h2 : (d.through (A.embed '' N.inner.edge.trace)).run (d.firstTime E / T) = d.run (T * (d.firstTime E / T)) :=
    N1_1.part_run d hTI hs
  rw [mul_div_cancel₀ _ hT0.ne'] at h2
  obtain ⟨y, hy, he⟩ := N4_1.segment_trace_subset hN hA h0 hd ⟨_, hs, h2⟩
  exact hoff y hy (he ▸ h1)

/-- **The segment only reads the curve up to a later edge.** -/
theorem seg_through (hN : N.valid) (hA : A.valid N) {E : Set Sph} (hE : IsClosed E)
    (hoff : ∀ y ∈ closure (onSphere N.inner.inside), A.embed y ∉ E) (h0 : d.start = pt 0)
    (hd : d.trace ⊆ closure half) (hhit : ¬ Disjoint d.trace (A.embed '' N.inner.edge.trace)) :
    A.segment N (d.through E) = A.segment N d := by
  have h1 : (d.part 0 (d.firstTime E)).through (A.embed '' N.inner.edge.trace) =
      d.through (A.embed '' N.inner.edge.trace) :=
    N4_6ClosedHit.through_part (N4_1.firstTime_mem _ _) (edge_order hN hA hE hoff h0 hd)
      (N4_6ClosedHit.first_hits (N4_1.isClosed_E hN hA) hhit)
  show ((d.part 0 (d.firstTime E)).through _).map _ = (d.through _).map _
  rw [h1]

/-- **The segment of a simple chord** is simple and ends at the inner edge. -/
theorem seg_good (hN : N.valid) (hA : A.valid N) (hs : c.Simple) (hc : halfChord c) :
    (A.segment N c).Simple ∧ (A.segment N c).finish ∈ N.inner.edge.trace := by
  set K0 := closure (onSphere N.inner.inside) with hK0
  set K := closure (onSphere N.outer.inside) with hK
  set E := A.embed '' N.inner.edge.trace with hEd
  set T := c.firstTime E with hTd
  set J := InverseOn A.embed K with hJd
  have hKK : K0 ⊆ K := N4_1.closure_inner_subset hN
  have hedge : N.inner.edge.trace ⊆ K0 := by
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  have hJ : ∀ x ∈ K, J (A.embed x) = x := fun x hx => by
    have h1 := Classical.epsilon_spec (p := fun y => y ∈ K ∧ A.embed y = A.embed x) ⟨x, hx, rfl⟩
    exact hA.2.2.2.1 h1.1 hx h1.2
  have hEc : IsClosed E := N4_1.isClosed_E hN hA
  have hstart : c.run 0 = pt 0 := hc.1
  have hsub : (c.through E).trace ⊆ A.embed '' K0 := N4_1.segment_trace_subset hN hA hstart hc.2.2
  have hTI : T ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem c E
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (c.through E).run r = c.run (T * r) := fun r hr => N1_1.part_run c hTI hr
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, c.run (T * r) ∈ A.embed '' K0 := fun r hr => hrun r hr ▸ hsub ⟨r, hr, rfl⟩
  have hhit : c.run T ∈ E := N4_6ClosedHit.first_hits hEc (hits_edge hN hA hstart hc.2.2 (y := pole)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hc.2.1⟩ fun h => hA.2.2.2.2.2.1 (image_mono hKK h))
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    rw [← h, hstart, ← hA.2.1] at hhit
    obtain ⟨x, hx, hx'⟩ := hhit
    have h0 : realPt 0 ∈ K := N4_1.realPt_mem_closure hN.2.2.1 (Ioo_subset_Icc_self (N28_2P2b.zero_mem_Ioo hN.2.2.1))
    have h1 : x = realPt 0 := hA.2.2.2.1 (hKK (hedge hx)) h0 (by rw [hx']; simp [realPt])
    rw [h1] at hx
    rcases N4_1Chain.real_edge hN.1 hx with h2 | h2
    · exact hN.1.1.ne' h2
    · exact hN.1.2.1.ne h2
  set F : ℝ → Sph := J ∘ (c.through E).run with hF
  have hFc : ContinuousOn F unitInterval :=
    (N4_1.continuousOn_inverseOn hN hA).comp (N17_2Window.continuous_run _).continuousOn fun r hr => hsub ⟨r, hr, rfl⟩
  have hFi : InjOn F unitInterval := fun r hr r' hr' he => by
    have h1 : J (c.run (T * r)) = J (c.run (T * r')) := by rw [← hrun r hr, ← hrun r' hr']; exact he
    obtain ⟨x, hx, hx'⟩ := hin r hr
    obtain ⟨y, hy, hy'⟩ := hin r' hr'
    rw [← hx', ← hy', hJ x (hKK hx), hJ y (hKK hy)] at h1
    have h2 : c.run (T * r) = c.run (T * r') := by rw [← hx', ← hy', h1]
    exact mul_left_cancel₀ hT0.ne' (hs (unitInterval.mul_mem hTI hr) (unitInterval.mul_mem hTI hr') h2)
  let p : RawCurve := ⟨fun u => F u, hFc.domRestrict⟩
  have hseg : A.segment N c = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  rw [hseg]
  refine ⟨N4_5B.simple_ofRaw fun a b h => Subtype.ext (hFi a.2 b.2 h), ?_⟩
  rw [N4_3Rep.finish_ofRaw]
  obtain ⟨x, hx, hx'⟩ := hhit
  have h7 : p 1 = J (c.run T) := by
    show J ((c.through E).run ((1 : unitInterval) : ℝ)) = _
    rw [hrun _ (1 : unitInterval).2]; simp
  rw [h7, ← hx', hJ x (hKK (hedge hx))]
  exact hx

/-! ### The ray after the landing -/

/-- The inverse of the opening is continuous on the sphere. -/
theorem continuous_sinv {o : Opening} (hz : 0 < o.z.im) : Continuous (sinv o) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = o.poleImage
  · subst hv
    have h0 : sinv o o.poleImage = pole := by unfold sinv; simp
    unfold ContinuousAt
    rw [h0, ← pure_sup_nhdsNE, tendsto_sup]
    refine ⟨by rw [tendsto_pure_left]; intro s hs; rw [h0]; exact mem_of_mem_nhds hs, ?_⟩
    have h1 : Tendsto (fun v => pt (o.inv v)) (𝓝[≠] o.poleImage) (𝓝 pole) := by
      refine N1_1.tendsto_pole_of_norm ?_
      have h2 : Tendsto (fun v : ℂ => ‖v - o.poleImage‖⁻¹) (𝓝[≠] o.poleImage) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp ?_
        exact tendsto_norm_sub_self_nhdsNE o.poleImage
      have h3 : ContinuousAt (fun v : ℂ => ‖v * star o.z - o.poleImage * o.z‖) o.poleImage := by fun_prop
      have h4 : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := by
        rw [norm_pos_iff, ← mul_sub]
        refine mul_ne_zero (N24_1Fin.pole_ne_zero hz) fun h => ?_
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
        linarith
      refine ((h3.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop h4 h2).congr fun v => ?_
      unfold Opening.inv
      rw [norm_div, div_eq_mul_inv]
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun v hv => ?_)
    unfold sinv
    rw [ite_eq_right (show v ≠ o.poleImage from hv)]
  · have h1 : sinv o =ᶠ[𝓝 v] fun v => pt (o.inv v) := by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      unfold sinv
      rw [ite_eq_right hw]
    refine ContinuousAt.congr ?_ h1.symm
    exact ContinuousAt.comp (OnePoint.continuous_coe.continuousAt) (N27_1Fin.continuousAt_inv hv)

theorem sinv_of_ne {o : Opening} {v : ℂ} (hv : v ≠ o.poleImage) : sinv o v = pt (o.inv v) := by
  unfold sinv; rw [ite_eq_right hv]

theorem sinv_half {o : Opening} (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ ≤ 1) : sinv o v ∈ closure half := by
  by_cases h : v = o.poleImage
  · have : sinv o v = pole := by unfold sinv; simp [h]
    rw [this]; exact N17_2Chart.pole_mem
  · rw [sinv_of_ne h]
    exact N14_1.mem_closure_half_of_im (N27_1Fin.im_inv_nonneg hz hv h)

/-- **The ray after the landing up to the inner edge** is the curve of the interior test. -/
theorem tail_through {o : Opening} (hz : 0 < o.z.im) {e : PlaneRay} {τ S : ℝ} (hS : τ < S)
    (hc : ContinuousOn (e.inward τ).tip {t : ℝ≥0 | τ + t ≤ S}) {n : Nest}
    (hL : τ + o.exitClock n (e.inward τ) < S)
    (hedge : pt (o.inv ((e.inward τ).tip (o.exitClock n (e.inward τ)))) ∈ n.inner.edge.trace)
    (hne : ∀ t ≤ o.exitClock n (e.inward τ), (e.inward τ).tip t ≠ o.poleImage) :
    ∃ q : RawCurve, tail o e τ S = Curve.ofRaw q ∧ (∀ u : unitInterval, q u =
        sinv o ((e.inward τ).tip ((S - τ) * u).toNNReal)) ∧
      (tail o e τ S).through n.inner.edge.trace = o.toEdge n (e.inward τ) ∧
      ¬ Disjoint (tail o e τ S).trace n.inner.edge.trace := by
  set r := e.inward τ with hr
  set L := o.exitClock n r with hLd
  have hb : 0 < S - τ := sub_pos.2 hS
  have hcont : Continuous fun u : unitInterval => sinv o (r.tip ((S - τ) * u).toNNReal) := by
    refine (continuous_sinv hz).comp (hc.comp_continuous (by fun_prop) fun u => ?_)
    show τ + (((S - τ) * u).toNNReal : ℝ) ≤ S
    rw [Real.coe_toNNReal _ (mul_nonneg hb.le u.2.1)]
    nlinarith [u.2.2]
  let q : RawCurve := ⟨_, hcont⟩
  have hq : tail o e τ S = Curve.ofRaw q := N17_2Chart.ofFun_eq fun u => rfl
  have hLb : (L : ℝ) < S - τ := by linarith
  let a : unitInterval := ⟨L / (S - τ), div_nonneg L.2 hb.le, (div_le_one hb).2 hLb.le⟩
  have hqa : q a = pt (o.inv (r.tip L)) := by
    show sinv o (r.tip ((S - τ) * (L / (S - τ))).toNNReal) = _
    rw [mul_div_cancel₀ _ hb.ne', Real.toNNReal_coe, sinv_of_ne (hne L le_rfl)]
  have h1 : (Curve.ofRaw q).through n.inner.edge.trace = Curve.ofRaw (N6_1C.cut.curry (q, a)) := by
    refine N6_1.through_ofRaw q (fun u hu h => ?_) (Or.inl (hqa ▸ hedge))
    have h2 : (S - τ) * u < L := by
      have : (u : ℝ) < L / (S - τ) := hu
      rw [mul_comm]; exact (lt_div_iff₀ hb).1 this
    have h3 : ((S - τ) * u).toNNReal < L := (Real.toNNReal_lt_iff_lt_coe (mul_nonneg hb.le u.2.1)).2 h2
    have h4 : q u = pt (o.inv (r.tip ((S - τ) * u).toNNReal)) := sinv_of_ne (hne _ h3.le)
    rw [h4] at h
    exact notMem_of_lt_csInf h3 (OrderBot.bddBelow _) h
  refine ⟨q, hq, fun u => rfl, ?_, ?_⟩
  · rw [hq, h1]
    refine (N17_2Chart.ofFun_eq fun u => ?_).symm
    show sinv o (r.tip ((S - τ) * (L / (S - τ) * u)).toNNReal) = pt (o.inv (r.tip ((L : ℝ) * u).toNNReal))
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
    refine sinv_of_ne (hne _ ?_)
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right L.2 u.2.2
  · refine not_disjoint_iff.2 ⟨q a, ?_, hqa ▸ hedge⟩
    rw [hq, N4_1.trace_ofRaw]; exact mem_range_self a

end IGBlueprint.Lib.N28_2P3
