import IGBlueprint.Lib.N5_3FinMark
import IGBlueprint.Lib.N29_1LineArg

/-! A pocket of the branch on the far side of the pasted curve is a pocket of the pasted curve: the
chart is the composite chart and the arguments add up. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {σ : Side} {c y : Curve} {p q r p' q' : Pocket}

theorem sign_mem_ray (s : Side) : s.sign ∈ s.ray := by
  show 0 < s.sign * s.sign
  rw [N6_6.sign_mul_self]; norm_num

theorem cell_closed (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ) :
    closure (cell p q) ∩ (half \ y.trace) ⊆ cell p q := by
  have hf := h.2.2.2.1 p hp hs
  have hbsub : onSphere q.dom ⊆ half := (dom_in hq).trans sdiff_subset
  have hct := (chart_cont hp).mono (closure_mono hbsub)
  have hcl : closure (cell p q) ⊆ p.chart '' closure (onSphere q.dom) :=
    closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed
  rintro z ⟨hzc, hzh, hzy⟩
  obtain ⟨u, hu, rfl⟩ := hcl hzc
  rcases closed_cases hq hu with h' | h' | ⟨t, -, rfl⟩
  · exact mem_image_of_mem _ h'
  · exact (Set.disjoint_left.1 (N6_6Compose.base_off hp)
      (N6_6Compose.composite_base hq (hqs.trans hs.symm) h') hzh).elim
  · exact (hzy (N6_6Compose.map_branch hp h.2.1 hf (N9_8.run_mem_trace _ t))).elim

/-- **The composite pocket.** -/
theorem exists_composite (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ) :
    ∃ r : Pocket, r.ofChord y ∧ r.side = σ ∧ onSphere r.dom = cell p q ∧
      EqOn r.chart (p.chart ∘ q.chart) (closure half) := by
  have hy := good_pasted h
  have hf := h.2.2.2.1 p hp hs
  have hoff := fun z hz => cell_off hc h hp hs hq (a := z) hz
  have hoffy : cell p q ⊆ half \ y.trace := fun z hz => ⟨(hoff z hz).1, fun a => (hoff z hz).2 (Or.inr a)⟩
  -- off the branch
  have havoid : ∀ z ∈ q.base, p.chart z ∉ y.trace := fun z hz => by
    have hcl := closure_mono ((dom_in hq).trans sdiff_subset) (base_closure hq hz)
    exact avoid_closed hc h hp hs hcl (Set.disjoint_left.1 hq.2.2.2.2.2.2.1 hz)
  have hmem (t : ℝ) (ht : t ∈ q.side.ray) : q.chart (realPt t) ∈ q.base := ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hbase (t : ℝ) (ht : t ∈ q.side.ray) : p.chart (q.chart (realPt t)) ∈ p.base :=
    N6_6Compose.composite_base hq (hqs.trans hs.symm) (hmem t ht)
  have h1 := hbase _ (sign_mem_ray q.side)
  obtain ⟨x, hx, hxe⟩ := hp.2.2.2.2.2.1 h1
  have hxy : realPt x ∉ y.trace := by
    rw [hxe]; exact havoid _ (hmem _ (sign_mem_ray _))
  obtain ⟨r, hr⟩ := N6_6Pocket.exists_ispec hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hxy
  have hrs : r.side = σ := by
    rw [← hs]
    exact N6_6.side_eq_of_sign (N6_6.ispec_sign hr) hx
  have hcell := cell_chart (y := y) hp hq
  have hdom : cell p q = onSphere r.dom := by
    refine region_at hcell.1.1.1.2.1 (dom_region hr.1) hoffy (dom_in hr.1)
      (cell_closed h hp hs hq hqs) (dom_closed hr.1) hxy ?_ (base_closure hr.1 hr.2.1)
    rw [hxe]
    exact ((chart_cont hp).mono (closure_mono ((dom_in hq).trans sdiff_subset))).image_closure
      (mem_image_of_mem _ (base_closure hq (hmem _ (sign_mem_ray _))))
  refine ⟨r, hr.1, hrs, hdom.symm, ?_⟩
  have hrc := hr.1.2.2.2.2.1
  rw [hdom] at hcell
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := σ.sign) (T := y.trace) (N6_6.sign_mul_self _)
    hcell.1.1 hrc.1.1 hrc.2 (fun u hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_)
  · exact havoid _ (hmem t (by rw [hqs]; exact ht))
  · exact N6_6Compose.map_branch hp h.2.1 hf (N6_6Compose.opp_mem hq (by rwa [hqs]))
  · exact Set.disjoint_left.1 hr.1.2.2.2.2.2.2.1 ⟨_, ⟨t, by rw [hrs]; exact ht, rfl⟩, rfl⟩
  · exact N6_6Compose.opp_mem hr.1 (by rwa [hrs])
  · rw [hrc.1.2.1]
    exact N9_8.run_mem_trace y _
  · have e := hr.2.2.1
    rw [hrs] at e
    rw [e, hxe, hqs]
    rfl

theorem local_comp (hq : q.ofChord (p.branch y)) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    localCoord (p.chart ∘ q.chart) ζ = localCoord p.chart (localCoord q.chart ζ) := by
  show value (p.chart (q.chart (pt ζ))) = value (p.chart (pt (value (q.chart (pt ζ)))))
  rw [N17_2Chart.pt_value (upper_finite hq hζ)]

/-- The arguments of the composite chart add up. -/
theorem composite_arg (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) (hs : q.side = p.side)
    (hr : r.ofChord y) (hrs : r.side = p.side) (he : EqOn r.chart (p.chart ∘ q.chart) (closure half))
    {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    r.arg ζ = p.arg (localCoord q.chart ζ) + q.arg ζ := by
  have fp := N4_5J.pocket_facts hp
  have fq := N4_5J.pocket_facts hq
  have fr := N4_5J.pocket_facts hr
  have cp := hp.2.2.2.2.2.2.2.2.2
  have cq := hq.2.2.2.2.2.2.2.2.2
  have cr := hr.2.2.2.2.2.2.2.2.2
  have hop : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have hloc : EqOn (localCoord r.chart) (localCoord p.chart ∘ localCoord q.chart) QuantumZipper.H :=
    fun z hz => (congrArg value (he (N6_1.pt_mem_closure_half' (le_of_lt hz)))).trans (local_comp hq hz)
  have hd : ∀ z ∈ QuantumZipper.H, ArgOf (p.arg (localCoord q.chart z) + q.arg z)
      (deriv (localCoord r.chart) z) := by
    intro z hz
    have hz' := fq.2.1 hz
    have h1 := (fp.1.differentiableAt (hop.mem_nhds hz')).hasDerivAt
    have h2 := (fq.1.differentiableAt (hop.mem_nhds hz)).hasDerivAt
    rw [(hloc.eventuallyEq_of_mem (hop.mem_nhds hz)).deriv_eq, (h1.comp z h2).deriv]
    exact N4_5X.argOf_mul (cp.1.2 _ hz') (cq.1.2 _ hz)
  have hcont : ContinuousOn (fun z => p.arg (localCoord q.chart z) + q.arg z) QuantumZipper.H :=
    (fp.2.2.2.2.comp fq.1.continuousOn fq.2.1).add fq.2.2.2.2
  set x := q.side.sign
  have hx : x ∈ q.side.ray := sign_mem_ray _
  have hx' : x ∈ r.side.ray := by rw [hrs, ← hs]; exact hx
  obtain ⟨-, hlx, hax⟩ := coord_base hq hx
  have hne : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
    simp
  have hqx : Tendsto (localCoord q.chart) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] ((q.atReal x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => fq.2.1 hz⟩
    have hn : q.chart (pt (x:ℂ)) ≠ pole := by
      have := (coord_base hq hx).1
      exact fun h => OnePoint.coe_ne_infty _ (this.symm.trans h)
    have := coord_cont hq (z := (x:ℂ)) (by simp) hn
    rw [← hlx]
    exact this.mono fun z (hz : 0 < z.im) => hz.le
  have h2 : Tendsto (fun z => p.arg (localCoord q.chart z) + q.arg z)
      (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
    have := ((cp.2 _ (hs ▸ hax)).comp hqx).add (cq.2 x hx)
    rwa [add_zero] at this
  have h3 := (cr.2 x hx').sub h2
  rw [sub_zero] at h3
  have hconst := fun z (hz : z ∈ QuantumZipper.H) => N29_1.arg_lifts_sub_const hconv fr.2.2.2.2 hcont
    (fun t ht => ⟨cr.1.2 t ht, hd t ht⟩) hz hζ
  have h4 : r.arg ζ - (p.arg (localCoord q.chart ζ) + q.arg ζ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun z hz => (hconst z hz).symm)) h3
  linarith

end IGBlueprint.Lib.N5_3Fin
