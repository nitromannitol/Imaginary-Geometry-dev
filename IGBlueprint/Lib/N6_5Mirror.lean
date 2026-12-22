import IGBlueprint.Lib.N6_5Exchange

/-!
# Node 6.5, part 5: mirror symmetry of `sideD`, `sideTilt`, `HolderLaw`, and `n6_6`

Mirror reflection `mirror : z ↦ -conj z` commutes with `exchange` and `changeEnds`, negates real
positions, swaps `left`/`right`, and preserves `sideD` (`sideD (c.map mirror) (-x) = sideD c x`).
This yields:
* `sideTilt_swap`: `sideTilt k (w.swap.atSide s.opp) (c.map mirror) = sideTilt k (w.atSide s) c`.
* `holder_mirror`, `pasted_mirror`, `holderDraw_mirror`: mirror symmetry of `Holder`, `Pasted`,
  and `holderDraw`.
* `componentProduct_left`: the `.left` counterpart of `n6_6` (node 6.6).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### `mirror` basics and commutation with `exchange` and `changeEnds` -/

theorem mirror_injective : Function.Injective mirror := fun a b h => by
  have := congrArg mirror h
  simpa [N1_1.mirror_mirror] using this

theorem mirror_realPt (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  unfold realPt
  rw [N1_1.mirror_pt]
  simp

theorem mirror_exchange (z : Sph) : mirror (exchange z) = exchange (mirror z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [show (OnePoint.infty : Sph) = pole from rfl, N17_2Ends.exchange_pole, N1_1.mirror_pole,
      N17_2Ends.exchange_pole, N1_1.mirror_pt]
    simp
  | coe w =>
    by_cases hw : w = 0
    · subst hw
      rw [show (0 : ℂ) = (0 : ℂ) from rfl, show ((0 : ℂ) : Sph) = pt 0 from rfl,
        N17_2Ends.exchange_pt_zero, N1_1.mirror_pole, N1_1.mirror_pt]
      simp [N17_2Ends.exchange_pt_zero]
    · have hmw : -(star w) ≠ 0 := neg_ne_zero.2 (star_ne_zero.2 hw)
      rw [show (w : Sph) = pt w from rfl, N6_3.exchange_pt hw, N1_1.mirror_pt,
        N1_1.mirror_pt, N6_3.exchange_pt hmw]
      congr 1
      simp [inv_neg]

theorem mirror_mapsTo_half : MapsTo mirror half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨-(star z), ?_, rfl⟩
  show 0 < (-(star z)).im
  change 0 < z.im at hz
  simpa using hz

theorem mirror_mapsTo_closure_half : MapsTo mirror (closure half) (closure half) :=
  mirror_mapsTo_half.closure N1_1.iso_mirror.continuous

theorem mirror_physicalRay (s : Side) : mirror '' s.physicalRay = s.opp.physicalRay := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mirror_realPt]
    refine ⟨-x, ?_, rfl⟩
    show 0 < s.opp.sign * (-x)
    rw [N6_6.opp_sign, neg_mul_neg]; exact hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨realPt (-x), ⟨-x, ?_, rfl⟩, by rw [mirror_realPt, neg_neg]⟩
    show 0 < s.sign * (-x)
    have h1 : 0 < s.opp.sign * x := hx
    rw [N6_6.opp_sign] at h1
    linarith

theorem changeEnds_mirror (c : Curve) :
    changeEnds (c.map mirror) = (changeEnds c).map mirror := by
  have hm := N1_1.iso_mirror.continuous
  have hex := N17_2Rev.continuous_exchange
  unfold changeEnds
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hm.continuousOn,
    N17_2Rev.rev_ofRaw,
    N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hex.continuousOn,
    N17_2Rev.rev_eq (c := c),
    N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hex.continuousOn,
    N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hm.continuousOn]
  congr 1
  ext u
  simp only [N17_2Chart.comp, N17_2Rev.revRaw, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
    Function.comp_apply]
  exact (mirror_exchange _).symm

theorem simple_map_mirror {c : Curve} (hs : c.Simple) : (c.map mirror).Simple := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) N1_1.iso_mirror.continuous.continuousOn]
  refine N4_5B.simple_ofRaw fun u v he => ?_
  have he' : c.rep u = c.rep v := by
    have he0 : mirror (c.rep u) = mirror (c.rep v) := he
    have := congrArg mirror he0
    simpa [N1_1.mirror_mirror] using this
  have hrun : c.run u = c.run v := by
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he'
  exact Subtype.ext (hs u.2 v.2 hrun)

theorem trace_map_mirror (c : Curve) : (c.map mirror).trace = mirror '' c.trace := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) N1_1.iso_mirror.continuous.continuousOn,
    N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
  · rintro ⟨_, h, rfl⟩
    rw [N19_2.trace_eq_range] at h
    obtain ⟨u, rfl⟩ := h
    exact ⟨u, rfl⟩

theorem halfChord_map_mirror {c : Curve} (hc : halfChord c) : halfChord (c.map mirror) := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) N1_1.iso_mirror.continuous.continuousOn]
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw]
    show mirror (c.rep 0) = pt 0
    rw [← N17_2Chart.run_coe, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      show c.run 0 = c.start from rfl, hc.1, N1_1.mirror_pt]; simp
  · rw [N4_3Rep.finish_ofRaw]
    show mirror (c.rep 1) = pole
    rw [← N17_2Chart.run_coe, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      show c.run 1 = c.finish from rfl, hc.2.1, N1_1.mirror_pole]
  · refine N17_2Comp.trace_ofRaw_subset isClosed_closure fun u => ?_
    exact mirror_mapsTo_closure_half (hc.2.2 (N17_2Chart.rep_mem_trace c u))

theorem map_mirror_mirror (c : Curve) : (c.map mirror).map mirror = c := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror, N1_1.map_eq_cmap N1_1.iso_mirror]
  exact N1_1.cmap_invol N1_1.iso_mirror N1_1.mirror_mirror c

/-! ### Mirror conjugation of holomorphic pocket charts -/

/-- `mirror ∘ p.chart ∘ mirror` is holomorphic on `ℍ` (anti-holomorphic ∘ holomorphic ∘ anti-holomorphic). -/
theorem differentiableAt_mirror_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (-(star z))) :
    DifferentiableAt ℂ (fun u => -(star (f (-(star u))))) z := by
  -- Use `Complex.hasDerivAt_conj_conj` / direct limit of difference quotients!
  have hd := hf.hasDerivAt
  set d := deriv f (-(star z))
  have h1 : HasDerivAt (fun u : ℂ => -(star (f (-(star u))))) (star d) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hstar : Tendsto (fun t : ℂ => -(star t)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => ?_⟩
      · have hc : Continuous fun t : ℂ => -(star t) := continuous_neg.comp Complex.continuous_conj
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · show -(star t) ≠ 0
        exact neg_ne_zero.2 (star_ne_zero.2 ht)
    have hcomp := (Complex.continuous_conj.tendsto d).comp (hd.comp hstar)
    refine hcomp.congr fun t => ?_
    simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_neg,
      map_sub, map_add, Complex.conj_conj]
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [ht]
      ring
  exact h1.differentiableAt

/-- For an incident pocket `p` of `c` at `x` and `q` of `c.map mirror` at `-x`,
`q.chart = mirror ∘ p.chart ∘ mirror` on `closure half`. -/
theorem mirror_ispec_chart {c : Curve} {x : ℝ} {p q : Pocket} (hp : N9_8.ispec c x p)
    (hq : N9_8.ispec (c.map mirror) (-x) q) :
    EqOn q.chart (mirror ∘ p.chart ∘ mirror) (closure half) := by
  have hm := N1_1.iso_mirror.continuous
  have htr := trace_map_mirror c
  have hside : q.side = p.side.opp := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    show 0 < p.side.opp.sign * (-x)
    rw [N6_6.opp_sign, neg_mul_neg]; exact N6_6.ispec_sign hp
  have hminj : Function.Injective mirror := fun a b h => by
    have := congrArg mirror h; simpa [N1_1.mirror_mirror] using this
  have hdom : mirror '' onSphere p.dom = onSphere q.dom := by
    have hopen : IsOpenMap mirror := by
      intro U hU
      have he : mirror '' U = mirror ⁻¹' U := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa [N1_1.mirror_mirror] using hw
        · intro hz; exact ⟨mirror z, hz, N1_1.mirror_mirror z⟩
      rw [he]; exact hU.preimage hm
    have hmapH : MapsTo mirror (half \ c.trace) (half \ (c.map mirror).trace) := by
      rintro z ⟨hz, hzn⟩
      refine ⟨mirror_mapsTo_half hz, fun h => hzn ?_⟩
      rw [htr] at h; obtain ⟨w, hw, hwz⟩ := h; rwa [hminj hwz] at hw
    have hcl : closure (mirror '' onSphere p.dom) = mirror '' closure (onSphere p.dom) := by
      refine Subset.antisymm ?_ (image_closure_subset_closure_image hm)
      intro z hz
      refine ⟨mirror z, ?_, N1_1.mirror_mirror z⟩
      have hmp : MapsTo mirror (mirror '' onSphere p.dom) (onSphere p.dom) := by
        rintro _ ⟨w, hw, rfl⟩; simpa [N1_1.mirror_mirror] using hw
      exact hmp.closure hm hz
    refine N6_6Region.region_at ⟨hopen _ (N6_6Region.dom_region hp.1).1,
      (N6_6Region.dom_region hp.1).2.image _ hm.continuousOn⟩
      (N6_6Region.dom_region hq.1)
      ((image_mono (N6_6Region.dom_in hp.1)).trans hmapH.image_subset)
      (N6_6Region.dom_in hq.1) ?_ (N6_6Region.dom_closed hq.1) (N6_6.not_mem_trace hq) ?_
      (N6_6Region.base_closure hq.1 hq.2.1)
    · rw [hcl]
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      refine mem_image_of_mem _ (N6_6Region.dom_closed hp.1 ⟨hz, ?_, ?_⟩)
      · simpa [N1_1.mirror_mirror] using mirror_mapsTo_half h.1
      · intro hzt; exact h.2 (htr ▸ mem_image_of_mem _ hzt)
    · rw [hcl, ← mirror_realPt x]
      exact mem_image_of_mem _ (N6_6Region.base_closure hp.1 hp.2.1)
  have hpU := hp.1.2.2.2.2.1.1.1
  have hcomp_ext : Extended (mirror ∘ p.chart ∘ mirror) half (onSphere q.dom) := by
    refine ⟨⟨hpU.1.1, N6_6Region.dom_region hq.1, ?_,
      hm.comp_continuousOn (hpU.1.2.2.2.1.comp hm.continuousOn mirror_mapsTo_half), ?_⟩,
      hm.comp_continuousOn (hpU.2.comp hm.continuousOn mirror_mapsTo_closure_half)⟩
    · rw [← hdom]
      refine ⟨fun z hz => mem_image_of_mem _ (hpU.1.2.2.1.mapsTo (mirror_mapsTo_half hz)),
        fun z hz w hw h => hminj (hpU.1.2.2.1.injOn (mirror_mapsTo_half hz)
          (mirror_mapsTo_half hw) (hminj h)),
        fun y hy => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨v, hv, rfl⟩ := hpU.1.2.2.1.surjOn hu
      exact ⟨mirror v, mirror_mapsTo_half hv, by simp [Function.comp_apply, N1_1.mirror_mirror]⟩
    · intro z hz hne
      have hmz : pt (-(star z)) ∈ half := mirror_mapsTo_half hz
      have hp_ne : p.chart (pt (-(star z))) ≠ pole := fun h => by
        apply hne
        simp only [Function.comp_apply, N1_1.mirror_pt, h, N1_1.mirror_pole]
      have hdiff := hpU.1.2.2.2.2 (-(star z)) hmz hp_ne
      have heq : localCoord (mirror ∘ p.chart ∘ mirror) =
          fun u => -(star (localCoord p.chart (-(star u)))) := by
        funext u
        show value (mirror (p.chart (mirror (pt u)))) = -(star (value (p.chart (pt (-(star u))))))
        rw [N1_1.mirror_pt]
        cases hval : p.chart (pt (-(star u))) using OnePoint.rec with
        | infty =>
          show value (mirror pole) = -(star (value pole))
          rw [N1_1.mirror_pole]; simp [value, pole]
        | coe w => rfl
      rw [heq]
      exact differentiableAt_mirror_conj hdiff
  have hqc := hq.1.2.2.2.2.1
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := q.side.sign) (T := (c.map mirror).trace)
    (N6_6.sign_mul_self _) hcomp_ext hqc.1.1 hqc.2
    (fun _ hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · intro t ht hmem
    rw [Function.comp_apply, Function.comp_apply, htr] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    rw [hminj hwz] at hw
    have hray : mirror (realPt t) ∈ p.side.physicalRay := by
      have hm1 : mirror (realPt t) ∈ q.side.opp.physicalRay :=
        (mirror_physicalRay q.side) ▸ mem_image_of_mem _ (N9_8.mem_physicalRay.2 ht)
      rwa [hside, show p.side.opp.opp = p.side by cases p.side <;> rfl] at hm1
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨mirror (realPt t), hray, rfl⟩ hw
  · intro t ht
    rw [Function.comp_apply, Function.comp_apply, htr]
    refine mem_image_of_mem _ ?_
    have h1 : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have h2 : mirror (realPt t) ∈ p.side.opp.physicalRay := by
      have hm1 : mirror (realPt t) ∈ q.side.opp.opp.physicalRay :=
        (mirror_physicalRay q.side.opp) ▸ mem_image_of_mem _ h1
      rwa [show q.side.opp.opp = q.side by cases q.side <;> rfl, hside] at hm1
    have hb : p.chart (mirror (realPt t)) ∈ bank p.chart p.side.opp := ⟨_, h2, rfl⟩
    rw [hp.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset c _ _ hb
  · intro t ht hmem
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hmem
  · intro t ht
    have hm1 : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : q.chart (realPt t) ∈ bank q.chart q.side.opp := ⟨_, hm1, rfl⟩
    rw [hq.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset _ _ _ hb
  · rw [hqc.1.2.1]; exact N9_8.run_mem_trace _ _
  · rw [Function.comp_apply, Function.comp_apply, hq.2.2.1, hside, N6_6.opp_sign, mirror_realPt,
      neg_neg, hp.2.2.1, mirror_realPt]

/-- **Mirror invariance of `sideD`**: `sideD (c.map mirror) (-x) = sideD c x`. -/
theorem sideD_mirror {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ}
    (hx : realPt x ∉ c.trace) :
    sideD (c.map mirror) (-x) = sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  have hmx : realPt (-x) ∉ (c.map mirror).trace := by
    rw [trace_map_mirror, ← mirror_realPt x]
    rintro ⟨w, hw, hwe⟩
    have := congrArg mirror hwe
    rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
    exact hx (this ▸ hw)
  have hsm := simple_map_mirror hs
  have hcm := halfChord_map_mirror hc
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hsm hcm.1 hcm.2.1 hcm.2.2 hmx
  have heq := mirror_ispec_chart hp hq
  have hside : q.side = p.side.opp := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    show 0 < p.side.opp.sign * (-x)
    rw [N6_6.opp_sign, neg_mul_neg]; exact N6_6.ispec_sign hp
  have hsign_ray : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
  obtain ⟨dp, hdp_pos, hdp_at, hdp_inv⟩ := N6_6.realDerivatives hp.1 hsign_ray hp.2.2.1
  have hqat : q.atReal = fun u => -(p.atReal (-u)) := by
    funext u
    unfold Pocket.atReal
    rw [heq (N9_8.realPt_mem_closure_half u), Function.comp_apply, Function.comp_apply,
      mirror_realPt]
    cases hval : p.chart (realPt (-u)) using OnePoint.rec with
    | infty =>
      show (value (mirror pole)).re = -(value pole).re
      rw [N1_1.mirror_pole]; simp [value, pole]
    | coe w =>
      show (value (mirror (pt w))).re = -w.re
      rw [N1_1.mirror_pt]
      show (-(star w)).re = -w.re
      simp
  have hqderiv : HasDerivAt q.atReal dp q.side.sign := by
    rw [hqat, hside, N6_6.opp_sign]
    have h0 : HasDerivAt p.atReal dp (-(-p.side.sign)) := by simpa only [neg_neg] using hdp_at
    have h1 : HasDerivAt (fun u : ℝ => p.atReal (-u)) (dp * (-1)) (-p.side.sign) :=
      h0.comp (-p.side.sign) (hasDerivAt_neg (-p.side.sign))
    have h2 : HasDerivAt (fun u : ℝ => -(p.atReal (-u))) (-(dp * (-1))) (-p.side.sign) :=
      h1.neg
    have h3 : -(dp * (-1)) = dp := by ring
    exact h3 ▸ h2
  obtain ⟨dq, hdq_pos, hdq_at, hdq_inv⟩ := N6_6.realDerivatives hq.1
    (by show 0 < q.side.sign * q.side.sign; rw [N6_6.sign_mul_self]; exact one_pos) hq.2.2.1
  have hdq_eq : dq = dp := hdq_at.unique hqderiv
  rw [N6_6.sideD_eq hp, N6_6.sideD_eq hq, N6_6.realInv_at hp, N6_6.realInv_at hq,
    hdp_inv.deriv, hdq_inv.deriv, hdq_eq]
  have habs_p : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
  have habs_q : |q.side.sign| = 1 := by cases q.side <;> norm_num [Side.sign]
  rw [abs_div, abs_div, habs_p, habs_q, div_one, div_one, abs_mul, abs_mul, abs_neg]

/-- `sideTilt` under `Word.swap` and `mirror`. -/
theorem sideTilt_swap {k : ℝ} {w : Word} (s : Side) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (hmiss : ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) :
    sideTilt k (w.swap.atSide s.opp) (c.map mirror) = sideTilt k (w.atSide s) c := by
  have hprod : ∀ (l : Marks) (d : Curve), sideTilt k l d =
      (l.map fun m => if m.1 = 0 then (1 : ℝ) else
        sideD d (-(m.1)⁻¹) ^ reversalExponent k (-m.2)).prod := fun l d => by
    unfold sideTilt
    simp only [List.get_eq_getElem]
    exact Fin.prod_univ_fun_getElem (M := ℝ) l
      (fun m => if m.1 = 0 then (1 : ℝ) else sideD d (-(m.1)⁻¹) ^ reversalExponent k (-m.2))
  rw [hprod, hprod]
  have hat : w.swap.atSide s.opp = (w.atSide s).map (fun m => (-m.1, m.2)) := by
    cases s <;> rfl
  rw [hat, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply]
  by_cases hm0 : m.1 = 0
  · simp [hm0]
  · have hnm0 : -m.1 ≠ 0 := neg_ne_zero.2 hm0
    rw [if_neg hnm0, if_neg hm0]
    have he : -((-m.1)⁻¹) = -(-(m.1)⁻¹) := by simp [inv_neg]
    rw [he, sideD_mirror hs hc (hmiss m hm hm0)]

/-! ### Mirror symmetry of `Holder`, `Pasted`, `HolderLaw`, and `n6_6` -/

theorem holder_mirror {c : Curve} {s : Side} {w : Word} (h : Holder c s w) :
    Holder (c.map mirror) s.opp w.swap := by
  refine ⟨simple_map_mirror h.1, halfChord_map_mirror h.2.1, ?_, ?_⟩
  · unfold noRealInterval
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    rw [mem_interior] at hy
    obtain ⟨U, hUsub, hUo, hyU⟩ := hy
    have hpre : (fun t : ℝ => -t) ⁻¹' U ⊆ c.realTrace ∩ s.ray := by
      intro t ht
      have h1 := hUsub ht
      refine ⟨?_, ?_⟩
      · change realPt t ∈ c.trace
        have h2 : realPt (-t) ∈ (c.map mirror).trace := h1.1
        rw [trace_map_mirror, ← mirror_realPt t] at h2
        obtain ⟨z, hz, hze⟩ := h2
        have := congrArg mirror hze
        rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
        rwa [← this]
      · have h2 : 0 < s.opp.sign * (-t) := h1.2
        rw [N6_6.opp_sign, neg_mul_neg] at h2
        exact h2
    have hmem : -y ∈ interior (c.realTrace ∩ s.ray) :=
      interior_maximal hpre (hUo.preimage continuous_neg) (by simpa using hyU)
    rw [show interior (c.realTrace ∩ s.ray) = ∅ from h.2.2.1] at hmem
    exact hmem
  · rw [Set.disjoint_left]
    rintro x ⟨⟨b, hm⟩, hx0⟩ htr
    have hat : w.swap.atSide s.opp = (w.atSide s).map (fun m => (-m.1, m.2)) := by
      cases s <;> rfl
    rw [hat, List.mem_map] at hm
    obtain ⟨m0, hm0, hmeq⟩ := hm
    have hx_eq : -m0.1 = x := congrArg Prod.fst hmeq
    have htr' : realPt m0.1 ∈ c.trace := by
      have h1 : realPt x ∈ (c.map mirror).trace := htr
      rw [← hx_eq, ← mirror_realPt m0.1, trace_map_mirror] at h1
      obtain ⟨z, hz, hze⟩ := h1
      have := congrArg mirror hze
      rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
      rwa [← this]
    exact Set.disjoint_left.1 h.2.2.2
      ⟨⟨m0.2, hm0⟩, fun h0 => hx0 (by rw [← hx_eq, Set.mem_singleton_iff.1 h0, neg_zero]; rfl)⟩ htr'

/-- Mirror of a `withinHolderD` value: `withinHolderD (C.map mirror) (Y.map mirror) (-x) = withinHolderD C Y x`. -/
theorem withinHolderD_mirror {C Y : Curve} {x : ℝ} (hCs : C.Simple) (hCh : halfChord C)
    (hYs : Y.Simple) {p : Pocket} (hp : N9_8.ispec C x p) (hf : p.follows Y)
    (hxY : realPt x ∉ Y.trace) :
    withinHolderD (C.map mirror) (Y.map mirror) (-x) = withinHolderD C Y x := by
  have hmx : realPt (-x) ∉ (C.map mirror).trace := by
    rw [trace_map_mirror, ← mirror_realPt x]
    rintro ⟨w, hw, hwe⟩
    have := congrArg mirror hwe
    rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
    exact N6_6.not_mem_trace hp (this ▸ hw)
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec (simple_map_mirror hCs) (halfChord_map_mirror hCh).1
    (halfChord_map_mirror hCh).2.1 (halfChord_map_mirror hCh).2.2 hmx
  have hchart := mirror_ispec_chart hp hq
  have hside : q.side = p.side.opp := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    show 0 < p.side.opp.sign * (-x)
    rw [N6_6.opp_sign, neg_mul_neg]; exact N6_6.ispec_sign hp
  -- Show `q.branch (Y.map mirror) = (p.branch Y).map mirror`.
  have hbr_eq : q.branch (Y.map mirror) = (p.branch Y).map mirror := by
    have hbp := N6_6Branch.branch_geometry hp.1 hYs hf
    have hq_entry : q.entry = mirror p.entry := by
      unfold Pocket.entry
      rw [hchart N6_6.pt_zero_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pt]
      simp [Pocket.entry]
    have hq_exit : q.exit = mirror p.exit := by
      unfold Pocket.exit
      rw [hchart N4_5.pole_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pole]
    have hdom_m : mirror '' onSphere p.dom = onSphere q.dom := by
      ext z
      rw [← N9_8.image_half hp.1, ← N9_8.image_half hq.1]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨mirror u, mirror_mapsTo_half hu, ?_⟩
        rw [hchart (subset_closure (mirror_mapsTo_half hu)), Function.comp_apply,
          Function.comp_apply, N1_1.mirror_mirror]
      · rintro ⟨u, hu, rfl⟩
        rw [hchart (subset_closure hu), Function.comp_apply, Function.comp_apply]
        exact ⟨p.chart (mirror u), ⟨mirror u, mirror_mapsTo_half hu, rfl⟩, rfl⟩
    -- Since `mirror` is an isometry, `Y.map mirror` has the exact same canonical clock!
    have hrun_m : ∀ t : unitInterval, (Y.map mirror).run t = mirror (Y.run t) := fun t => by
      rw [N1_1.map_eq_cmap N1_1.iso_mirror]
      exact N1_3.run_cmap N1_1.iso_mirror Y t
    have hft_m : ∀ z : Sph, z ∈ Y.trace →
        (Y.map mirror).firstTime {mirror z} = Y.firstTime {z} := by
      intro z hz
      obtain ⟨ht, he⟩ := N17_2Step.firstTime_spec hz
      have hmem : mirror z ∈ (Y.map mirror).trace := by
        rw [trace_map_mirror]; exact mem_image_of_mem _ hz
      obtain ⟨ht', he'⟩ := N17_2Step.firstTime_spec hmem
      have h1 : (Y.map mirror).run (Y.firstTime {z}) = mirror z := by
        simpa using (hrun_m ⟨Y.firstTime {z}, ht⟩).trans (congrArg mirror he)
      exact (simple_map_mirror hYs) ht' ht (he'.trans h1.symm)
    have hfq : q.follows (Y.map mirror) := by
      rw [Pocket.follows, hq_entry, hq_exit]
      refine ⟨⟨trace_map_mirror Y ▸ mem_image_of_mem _ hf.1.1,
        trace_map_mirror Y ▸ mem_image_of_mem _ hf.1.2.1, ?_⟩, ?_⟩
      · rw [hft_m _ hf.1.1, hft_m _ hf.1.2.1]; exact hf.1.2.2
      · unfold Curve.between
        rw [hft_m _ hf.1.1, hft_m _ hf.1.2.1]
        obtain ⟨u, _⟩ := N17_2Step.firstTime_spec hf.1.1
        obtain ⟨v, _⟩ := N17_2Step.firstTime_spec hf.1.2.1
        rw [N15_1.trace_part _ u.1 hf.1.2.2 v.2]
        have hsub : (Y.map mirror).run '' Icc (Y.firstTime {p.entry}) (Y.firstTime {p.exit}) =
            mirror '' (Y.between p.entry p.exit).trace := by
          unfold Curve.between
          rw [N15_1.trace_part _ u.1 hf.1.2.2 v.2]
          ext w
          constructor
          · rintro ⟨t, ht, rfl⟩
            have htI : t ∈ unitInterval := Icc_subset_Icc u.1 v.2 ht
            exact ⟨Y.run t, ⟨t, ht, rfl⟩, (hrun_m ⟨t, htI⟩).symm⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
            have htI : t ∈ unitInterval := Icc_subset_Icc u.1 v.2 ht
            exact ⟨t, ht, hrun_m ⟨t, htI⟩⟩
        rw [hsub, ← hdom_m]
        exact (image_mono hf.2).trans (image_closure_subset_closure_image N1_1.iso_mirror.continuous)
    have hbq := N6_6Branch.branch_geometry hq.1 (simple_map_mirror hYs) hfq
    have hbm_s : ((p.branch Y).map mirror).Simple := simple_map_mirror hbp.1
    have hbm_0 : ((p.branch Y).map mirror).start = pt 0 := by
      rw [N1_1.map_eq_cmap N1_1.iso_mirror]
      show (N1_1.cmap N1_1.iso_mirror (p.branch Y)).run 0 = pt 0
      rw [N1_3.run_cmap, show (p.branch Y).run 0 = (p.branch Y).start from rfl, hbp.2.1,
        N1_1.mirror_pt]; simp
    have hbm_1 : ((p.branch Y).map mirror).finish = pole := by
      rw [N1_1.map_eq_cmap N1_1.iso_mirror]
      show (N1_1.cmap N1_1.iso_mirror (p.branch Y)).run 1 = pole
      rw [N1_3.run_cmap, show (p.branch Y).run 1 = (p.branch Y).finish from rfl, hbp.2.2.1,
        N1_1.mirror_pole]
    refine N6_4.eq_of_trace hbq.1 hbm_s ?_ (hbq.2.1.trans hbm_0.symm)
      (hbq.2.2.1.trans hbm_1.symm)
    have hinj := hq.1.2.2.2.2.1.2
    have htr_r : ((p.branch Y).map mirror).trace ⊆ closure half := by
      rw [trace_map_mirror]
      rintro _ ⟨u, hu, rfl⟩; exact mirror_mapsTo_closure_half (hbp.2.2.2.1 hu)
    have htr_seg : ((Y.map mirror).between q.entry q.exit).trace =
        mirror '' (Y.between p.entry p.exit).trace := by
      rw [hq_entry, hq_exit]
      unfold Curve.between
      rw [hft_m _ hf.1.1, hft_m _ hf.1.2.1]
      obtain ⟨u, _⟩ := N17_2Step.firstTime_spec hf.1.1
      obtain ⟨v, _⟩ := N17_2Step.firstTime_spec hf.1.2.1
      rw [N15_1.trace_part _ u.1 hf.1.2.2 v.2, N15_1.trace_part _ u.1 hf.1.2.2 v.2]
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Y.run t, ⟨t, ht, rfl⟩, (hrun_m ⟨t, Icc_subset_Icc u.1 v.2 ht⟩).symm⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, hrun_m ⟨t, Icc_subset_Icc u.1 v.2 ht⟩⟩
    have himg : q.chart '' (q.branch (Y.map mirror)).trace =
        q.chart '' ((p.branch Y).map mirror).trace := by
      rw [hbq.2.2.2.2, htr_seg, trace_map_mirror, ← hbp.2.2.2.2]
      ext z
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨mirror u, ⟨u, hu, rfl⟩, ?_⟩
        rw [hchart (mirror_mapsTo_closure_half (hbp.2.2.2.1 hu)), Function.comp_apply,
          Function.comp_apply, N1_1.mirror_mirror]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [hchart (mirror_mapsTo_closure_half (hbp.2.2.2.1 hu)), Function.comp_apply,
          Function.comp_apply, N1_1.mirror_mirror]
        exact ⟨p.chart u, ⟨u, hu, rfl⟩, rfl⟩
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, hvu⟩ := himg ▸ mem_image_of_mem q.chart hu
      rwa [hinj (htr_r hv) (hbq.2.2.2.1 hu) hvu] at hv
    · intro hu
      obtain ⟨v, hv, hvu⟩ := himg.symm ▸ mem_image_of_mem q.chart hu
      rwa [hinj (hbq.2.2.2.1 hv) (htr_r hu) hvu] at hv
  rw [N6_6.withinHolderD_eq hq, N6_6.withinHolderD_eq hp, N6_6.realInv_at hq, N6_6.realInv_at hp,
    hside, N6_6.opp_sign, hbr_eq]
  have hbp := N6_6Branch.branch_geometry hp.1 hYs hf
  have hnot_br : realPt p.side.sign ∉ (p.branch Y).trace := by
    intro hm
    have hmem : p.chart (realPt p.side.sign) ∈ (Y.between p.entry p.exit).trace := by
      rw [← hbp.2.2.2.2]; exact mem_image_of_mem _ hm
    rw [hp.2.2.1] at hmem
    exact hxY (N5_3.pasted_branch_subset hf hmem)
  exact sideD_mirror hbp.1 ⟨hbp.2.1, hbp.2.2.1, hbp.2.2.2.1⟩ hnot_br

/-- `Pasted` is preserved under `mirror` (flipping the side). -/
theorem pasted_mirror {c y : Curve} {s : Side} (hc : c.Simple) (hch : halfChord c)
    (h : Pasted c y s) : Pasted (c.map mirror) (y.map mirror) s.opp := by
  have hrun_m : ∀ (d : Curve) (t : unitInterval), (d.map mirror).run t = mirror (d.run t) :=
    fun d t => by rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror d t
  have hft_m : ∀ (d : Curve), d.Simple → ∀ z ∈ d.trace,
      (d.map mirror).firstTime {mirror z} = d.firstTime {z} := by
    intro d hd z hz
    obtain ⟨ht, he⟩ := N17_2Step.firstTime_spec hz
    have hmem : mirror z ∈ (d.map mirror).trace := trace_map_mirror d ▸ mem_image_of_mem _ hz
    obtain ⟨ht', he'⟩ := N17_2Step.firstTime_spec hmem
    have h1 : (d.map mirror).run (d.firstTime {z}) = mirror z := by
      simpa using (hrun_m d ⟨d.firstTime {z}, ht⟩).trans (congrArg mirror he)
    exact (simple_map_mirror hd) ht' ht (he'.trans h1.symm)
  -- Helper: flip any pocket of `c.map mirror` back to `c` via `mirror`.
  have hflip_pocket : ∀ q : Pocket, q.ofChord (c.map mirror) →
      ∃ p : Pocket, p.ofChord c ∧ p.side = q.side.opp ∧
        mirror '' onSphere p.dom = onSphere q.dom ∧
        EqOn q.chart (mirror ∘ p.chart ∘ mirror) (closure half) ∧
        q.entry = mirror p.entry ∧ q.exit = mirror p.exit ∧
        p.first = q.first ∧ p.last = q.last := by
    intro q hq
    have hsign : q.side.sign ∈ q.side.ray := by
      show 0 < q.side.sign * q.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have hbase_mem : q.chart (realPt q.side.sign) ∈ q.base :=
      ⟨realPt q.side.sign, ⟨q.side.sign, hsign, rfl⟩, rfl⟩
    obtain ⟨x, hxray, hqx⟩ := hq.2.2.2.2.2.1 hbase_mem
    obtain ⟨q', hq'⟩ := N6_6Pocket.ispec_of_chart hq hsign hqx.symm
    obtain ⟨_, _, hchart_q'⟩ := ispec_eqOn_of_chart hq hxray hqx.symm hq'
    have hmx_not : realPt (-x) ∉ c.trace := by
      intro hmem
      have h1 : realPt x ∈ (c.map mirror).trace := by
        rw [trace_map_mirror, ← neg_neg x, ← mirror_realPt (-x)]
        exact mem_image_of_mem _ hmem
      exact Set.disjoint_left.1 hq.2.2.2.2.2.2.1 (hqx ▸ hbase_mem) h1
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc hch.1 hch.2.1 hch.2.2 hmx_not
    have hq'_m : N9_8.ispec (c.map mirror) (-(-x)) q' := by rwa [neg_neg]
    have hch_m := mirror_ispec_chart hp hq'_m
    have hside_p : p.side = q.side.opp := by
      refine N6_6.side_eq_of_sign (N6_6.ispec_sign hp) ?_
      show 0 < q.side.opp.sign * (-x)
      rw [N6_6.opp_sign, neg_mul_neg]; exact hxray
    have hch_eq : EqOn q.chart (mirror ∘ p.chart ∘ mirror) (closure half) := fun z hz =>
      (hchart_q' hz).symm.trans (hch_m hz)
    have hdom_m : mirror '' onSphere p.dom = onSphere q.dom := by
      ext z
      rw [← N9_8.image_half hp.1, ← N9_8.image_half hq]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨mirror u, mirror_mapsTo_half hu, ?_⟩
        rw [hch_eq (subset_closure (mirror_mapsTo_half hu)), Function.comp_apply,
          Function.comp_apply, N1_1.mirror_mirror]
      · rintro ⟨u, hu, rfl⟩
        rw [hch_eq (subset_closure hu), Function.comp_apply, Function.comp_apply]
        exact ⟨p.chart (mirror u), ⟨mirror u, mirror_mapsTo_half hu, rfl⟩, rfl⟩
    have hent : q.entry = mirror p.entry := by
      unfold Pocket.entry
      rw [hch_eq N6_6.pt_zero_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pt]; simp
    have hext : q.exit = mirror p.exit := by
      unfold Pocket.exit
      rw [hch_eq N4_5.pole_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pole]
    have hf_eq : p.first = q.first := by
      have hpI : p.first ∈ unitInterval := ⟨hp.1.1, hp.1.2.1.le.trans hp.1.2.2.1⟩
      have hqI : q.first ∈ unitInterval := ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩
      have hrun : (c.map mirror).run p.first = (c.map mirror).run q.first := by
        rw [hrun_m c ⟨p.first, hpI⟩, ← hp.1.2.2.2.2.1.1.2.1, show p.chart (pt 0) = p.entry from rfl,
          ← hent, show q.entry = q.chart (pt 0) from rfl, hq.2.2.2.2.1.1.2.1]
      exact (simple_map_mirror hc) hpI hqI hrun
    have hl_eq : p.last = q.last := by
      have hpI : p.last ∈ unitInterval := ⟨hp.1.1.trans hp.1.2.1.le, hp.1.2.2.1⟩
      have hqI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
      have hrun : (c.map mirror).run p.last = (c.map mirror).run q.last := by
        rw [hrun_m c ⟨p.last, hpI⟩, ← hp.1.2.2.2.2.1.1.2.2, show p.chart pole = p.exit from rfl,
          ← hext, show q.exit = q.chart pole from rfl, hq.2.2.2.2.1.1.2.2]
      exact (simple_map_mirror hc) hpI hqI hrun
    exact ⟨p, hp.1, hside_p, hdom_m, hch_eq, hent, hext, hf_eq, hl_eq⟩
  refine ⟨halfChord_map_mirror h.1, simple_map_mirror h.2.1, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hzc, hzr⟩
    rw [trace_map_mirror] at hzc ⊢
    obtain ⟨w, hw, rfl⟩ := hzc
    have hwr : w ∈ s.physicalRay := by
      have h1 : mirror (mirror w) ∈ s.opp.opp.physicalRay :=
        (mirror_physicalRay s.opp) ▸ mem_image_of_mem _ hzr
      rwa [N1_1.mirror_mirror, show s.opp.opp = s by cases s <;> rfl] at h1
    exact mem_image_of_mem _ (h.2.2.1 w ⟨hw, hwr⟩)
  · intro q hq hqs
    obtain ⟨p, hp, hps, hdom, -, hent, hext, -, -⟩ := hflip_pocket q hq
    have hps' : p.side = s := by rw [hps, hqs]; cases s <;> rfl
    have hfp := h.2.2.2.1 p hp hps'
    rw [Pocket.follows, hent, hext]
    refine ⟨⟨trace_map_mirror y ▸ mem_image_of_mem _ hfp.1.1,
      trace_map_mirror y ▸ mem_image_of_mem _ hfp.1.2.1, ?_⟩, ?_⟩
    · rw [hft_m y h.2.1 _ hfp.1.1, hft_m y h.2.1 _ hfp.1.2.1]; exact hfp.1.2.2
    · unfold Curve.between
      rw [hft_m y h.2.1 _ hfp.1.1, hft_m y h.2.1 _ hfp.1.2.1]
      obtain ⟨u, _⟩ := N17_2Step.firstTime_spec hfp.1.1
      obtain ⟨v, _⟩ := N17_2Step.firstTime_spec hfp.1.2.1
      rw [N15_1.trace_part _ u.1 hfp.1.2.2 v.2]
      have hsub : (y.map mirror).run '' Icc (y.firstTime {p.entry}) (y.firstTime {p.exit}) =
          mirror '' (y.between p.entry p.exit).trace := by
        unfold Curve.between
        rw [N15_1.trace_part _ u.1 hfp.1.2.2 v.2]
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨y.run t, ⟨t, ht, rfl⟩, (hrun_m y ⟨t, Icc_subset_Icc u.1 v.2 ht⟩).symm⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t, ht, hrun_m y ⟨t, Icc_subset_Icc u.1 v.2 ht⟩⟩
      rw [hsub, ← hdom]
      exact (image_mono hfp.2).trans (image_closure_subset_closure_image N1_1.iso_mirror.continuous)
  · intro q1 q2 hq1 hq1s hq2 hq2s hle
    obtain ⟨p1, hp1, hp1s, -, -, -, hext1, -, hl1⟩ := hflip_pocket q1 hq1
    obtain ⟨p2, hp2, hp2s, -, -, hent2, -, hf2, -⟩ := hflip_pocket q2 hq2
    have hprec := h.2.2.2.2.1 p1 p2 hp1 (by rw [hp1s, hq1s]; cases s <;> rfl)
      hp2 (by rw [hp2s, hq2s]; cases s <;> rfl) (by linarith)
    rw [hext1, hent2]
    refine ⟨trace_map_mirror y ▸ mem_image_of_mem _ hprec.1,
      trace_map_mirror y ▸ mem_image_of_mem _ hprec.2.1, ?_⟩
    rw [hft_m y h.2.1 _ hprec.1, hft_m y h.2.1 _ hprec.2.1]; exact hprec.2.2
  · rw [trace_map_mirror]
    refine (image_mono h.2.2.2.2.2).trans ?_
    refine (image_closure_subset_closure_image N1_1.iso_mirror.continuous).trans (closure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, ⟨hp, hps⟩, hzp⟩ := mem_iUnion₂.1 hz
    -- Construct the mirrored pocket `q` of `c.map mirror` directly via `exists_ispec`!
    have hsign : p.side.sign ∈ p.side.ray := by
      show 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have hbase_mem : p.chart (realPt p.side.sign) ∈ p.base :=
      ⟨realPt p.side.sign, ⟨p.side.sign, hsign, rfl⟩, rfl⟩
    obtain ⟨x, hxray, hpx⟩ := hp.2.2.2.2.2.1 hbase_mem
    have hmx_not : realPt (-x) ∉ (c.map mirror).trace := by
      rw [trace_map_mirror, ← mirror_realPt x]
      rintro ⟨w, hw, hwe⟩
      have := congrArg mirror hwe
      rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
      exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 (hpx ▸ hbase_mem) (this ▸ hw)
    obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec (simple_map_mirror hc) (halfChord_map_mirror hch).1
      (halfChord_map_mirror hch).2.1 (halfChord_map_mirror hch).2.2 hmx_not
    obtain ⟨p', hp'⟩ := N6_6Pocket.ispec_of_chart hp hsign hpx.symm
    have hch_m := mirror_ispec_chart hp' hq
    obtain ⟨_, _, hchart_p'⟩ := ispec_eqOn_of_chart hp hxray hpx.symm hp'
    have hside_q : q.side = s.opp := by
      refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
      show 0 < s.opp.sign * (-x)
      rw [N6_6.opp_sign, neg_mul_neg, ← hps]; exact hxray
    have hent : q.entry = mirror p.entry := by
      unfold Pocket.entry
      rw [hch_m N6_6.pt_zero_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pt, star_zero, neg_zero, hchart_p' N6_6.pt_zero_mem_closure_half]
    have hext : q.exit = mirror p.exit := by
      unfold Pocket.exit
      rw [hch_m N4_5.pole_mem_closure_half, Function.comp_apply, Function.comp_apply,
        N1_1.mirror_pole, hchart_p' N4_5.pole_mem_closure_half]
    have hfp := h.2.2.2.1 p hp hps
    refine mem_iUnion₂.2 ⟨q, ⟨hq.1, hside_q⟩, ?_⟩
    rw [hent, hext]
    unfold Curve.between at hzp ⊢
    rw [hft_m y h.2.1 _ hfp.1.1, hft_m y h.2.1 _ hfp.1.2.1]
    obtain ⟨u, _⟩ := N17_2Step.firstTime_spec hfp.1.1
    obtain ⟨v, _⟩ := N17_2Step.firstTime_spec hfp.1.2.1
    rw [N15_1.trace_part _ u.1 hfp.1.2.2 v.2] at hzp ⊢
    obtain ⟨t, ht, rfl⟩ := hzp
    exact ⟨t, ht, hrun_m y ⟨t, Icc_subset_Icc u.1 v.2 ht⟩⟩

/-- **Left-side `n6_6`**: the derivative quotient along a `.left` holder, obtained from
`N6_6Compose.witnesses` by mirror symmetry. -/
theorem componentProduct_left (k : ℝ) {w : Word} (hw : w.ordered) {C Y : Curve}
    (hc : Holder C .left w) (hp : Pasted C Y .left) (hy : Holder Y .left w) :
    componentProduct k (changeEnds C) (changeEnds Y) w.left =
      sideTilt k w.left (changeEnds Y) / sideTilt k w.left (changeEnds C) := by
  have hcm : Holder (C.map mirror) .right w.swap := holder_mirror hc
  have hym : Holder (Y.map mirror) .right w.swap := holder_mirror hy
  have hpm : Pasted (C.map mirror) (Y.map mirror) .right := pasted_mirror hc.1 hc.2.1 hp
  have h66 := N6_6.componentProduct_eq_of_witnesses k (changeEnds (C.map mirror))
    (changeEnds (Y.map mirror)) w.swap.right
    (N6_6Compose.witnesses (N15_3.ordered_swap hw) hcm hpm hym)
  have hC_miss : ∀ m ∈ w.atSide .left, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ (changeEnds C).trace := by
    intro m hm hm0 hmem
    rw [N6_6Pocket.trace_changeEnds] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have h1 : z = realPt m.1 := by
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange] at this
      rw [this, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))]
      simp
    exact Set.disjoint_left.1 hc.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (by show realPt m.1 ∈ C.trace; rwa [← h1])
  have hY_miss : ∀ m ∈ w.atSide .left, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ (changeEnds Y).trace := by
    intro m hm hm0 hmem
    rw [N6_6Pocket.trace_changeEnds] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have h1 : z = realPt m.1 := by
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange] at this
      rw [this, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))]
      simp
    exact Set.disjoint_left.1 hy.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ (by show realPt m.1 ∈ Y.trace; rwa [← h1])
  rw [changeEnds_mirror, changeEnds_mirror] at h66
  have hST_Y := sideTilt_swap (k := k) .left (N6_6Pocket.simple_changeEnds hy.1)
    (halfChord_changeEnds hy.2.1) hY_miss
  have hST_C := sideTilt_swap (k := k) .left (N6_6Pocket.simple_changeEnds hc.1)
    (halfChord_changeEnds hc.2.1) hC_miss
  -- Rewrite the LHS `componentProduct` using `withinHolderD_mirror`.
  have hCP : componentProduct k ((changeEnds C).map mirror) ((changeEnds Y).map mirror) w.swap.right =
      componentProduct k (changeEnds C) (changeEnds Y) w.left := by
    have hprod : ∀ (A B : Curve) (l : Marks), componentProduct k A B l =
        (l.map fun m => if m.1 = 0 then (1 : ℝ) else
          withinHolderD A B (-(m.1)⁻¹) ^ reversalExponent k (-m.2)).prod := fun A B l => by
      unfold componentProduct
      simp only [List.get_eq_getElem]
      exact Fin.prod_univ_fun_getElem (M := ℝ) l
        (fun m => if m.1 = 0 then (1 : ℝ) else
          withinHolderD A B (-(m.1)⁻¹) ^ reversalExponent k (-m.2))
    rw [hprod, hprod, show w.swap.right = w.left.map (fun m => (-m.1, m.2)) from rfl, List.map_map]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    simp only [Function.comp_apply]
    by_cases hm0 : m.1 = 0
    · simp [hm0]
    · have hnm0 : -m.1 ≠ 0 := neg_ne_zero.2 hm0
      rw [if_neg hnm0, if_neg hm0]
      have he : -((-m.1)⁻¹) = -(-(m.1)⁻¹) := by simp [inv_neg]
      rw [he]
      have hCx := hC_miss m hm hm0
      have hYx := hY_miss m hm hm0
      obtain ⟨pC, hpC⟩ := N6_6Pocket.exists_ispec (N6_6Pocket.simple_changeEnds hc.1)
        (halfChord_changeEnds hc.2.1).1 (halfChord_changeEnds hc.2.1).2.1
        (halfChord_changeEnds hc.2.1).2.2 hCx
      have hpC_side : pC.side = .right := by
        refine N6_6.side_eq_of_sign (N6_6.ispec_sign hpC) ?_
        have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw hm) hm0
        show 0 < (1 : ℝ) * (-(m.1)⁻¹)
        rw [one_mul, neg_pos, inv_lt_zero]; exact hlt
      have hpf := (pasted_changeEnds hc.1 hc.2.1 hp).2.2.2.1 pC hpC.1 hpC_side
      rw [withinHolderD_mirror (N6_6Pocket.simple_changeEnds hc.1) (halfChord_changeEnds hc.2.1)
        (N6_6Pocket.simple_changeEnds hy.1) hpC hpf hYx]
  rw [← hCP, h66]
  exact congrArg₂ (· / ·) hST_Y hST_C

end IGBlueprint.Lib.N6_5
