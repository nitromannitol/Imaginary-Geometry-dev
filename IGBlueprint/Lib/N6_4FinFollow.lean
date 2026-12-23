import IGBlueprint.Lib.N6_4FinCouple
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N3_2Subcurve

/-!
# Node 6.4: the common path until the far flank

`far j` is the closed far part `[j, ∞]` of the line. If the segments of two curves in all flared nests
of a lens agree (`N6_4FinCouple.exists_couple`), then the second curve follows the image of the first one
until the first visit of the far part (`follow`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint IGBlueprint.Lib.N4_6ReceiverIndex

/-- The closed far part of the line. -/
def far (j : ℝ) : Set Sph := insert pole (realPt '' Ici j)

theorem isClosed_far (j : ℝ) : IsClosed (far j) := by
  have h : IsClosed ((fun r : ℝ => (r : ℂ)) '' Ici j) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have h1 := N5_2Fin.isClosed_insert_pole h
  rwa [image_image] at h1

theorem pole_far (j : ℝ) : pole ∈ far j := mem_insert _ _

theorem real_far {j x : ℝ} : realPt x ∈ far j ↔ j ≤ x := by
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (pt_ne_pole _)
    · rw [← realPt_inj h]
      exact hy
  · exact fun h => Or.inr ⟨x, h, rfl⟩

theorem half_far {j : ℝ} {x : Sph} (hx : x ∈ half) : x ∉ far j := by
  rintro (h | ⟨y, -, h⟩)
  · exact pole_notMem (h ▸ hx)
  · exact real_notMem y (h ▸ hx)

/-! ### Curves -/

theorem trace_map_on {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hg : ContinuousOn g K) : (c.map g).trace = g '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hg, N15_3G1Cut.trace_ofRaw, N15_3G1Cut.trace_eq_range]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩

theorem cpt_half : IsCompact (closure half) := isClosed_closure.isCompact

theorem start_map_on {c : Curve} {g : SphereMap} (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) : (c.map g).start = g c.start := by
  rw [N17_2Chart.map_eq cpt_half hc hg, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
  exact congrArg g (N17_2Chart.run_coe c 0).symm

theorem finish_map_on {c : Curve} {g : SphereMap} (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) : (c.map g).finish = g c.finish := by
  rw [N17_2Chart.map_eq cpt_half hc hg, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg g (N17_2Chart.run_coe c 1).symm

theorem simple_map_on {c : Curve} {g : SphereMap} (hs : c.Simple) (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) (hi : InjOn g (closure half)) : (c.map g).Simple := by
  rw [N17_2Chart.map_eq cpt_half hc hg]
  refine N4_5B.simple_ofRaw fun u v h => ?_
  have h1 := hi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) h
  exact N7_1C.injective_rep hs h1

theorem le_firstTime {c : Curve} {A : Set Sph} (hA : IsClosed A) {t : ℝ} (ht : t ≤ 1)
    (h : ∀ u ∈ Icc 0 t, c.run u ∉ A) : t ≤ c.firstTime A := by
  by_cases hd : Disjoint c.trace A
  · rw [N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu]
    exact ht
  · by_contra hlt
    exact h _ ⟨N2_9.firstTime_nonneg c A, (not_le.1 hlt).le⟩ (N4_6ClosedHit.first_hits hA hd)

theorem inverseOn_eq {g : SphereMap} {U : Region} (hi : InjOn g U) {x : Sph} (hx : x ∈ U) :
    InverseOn g U (g x) = x := by
  have h := Classical.epsilon_spec (p := fun y => y ∈ U ∧ g y = g x) ⟨x, hx, rfl⟩
  exact hi h.1 hx h.2

variable {L G F : SphereMap} {a b q j : ℝ}

/-- Every inclusion has an argument of its derivative. -/
theorem incl_lift (I : Incl L a b) : ∃ A, Lift H (localCoord L) A := by
  obtain ⟨j, hj⟩ := I.gap
  have hj0 := gap_pos I hj
  obtain ⟨A, hA, -⟩ := kap_lift I hj
  exact ⟨_, lift_congr (lift_comp QuantumZipper.isOpen_H diff_mc (kap_diff I) (kap_maps I hj0)
    ⟨argDn_cont j, fun z hz => argDn_argOf hj0.ne' hz⟩ hA) fun z hz => (dn_kap I hj0 hz).symm⟩

theorem edge_half {N : Nest} (hN : N.valid) : N.inner.edge.trace ⊆ closure half := by
  refine Subset.trans ?_ (closure_mono (outer_half hN))
  refine Subset.trans ?_ (N4_1.closure_inner_subset hN)
  refine Subset.trans ?_ frontier_subset_closure
  rw [N4_1.frontier_of_valid hN.1]
  exact subset_union_left

/-- **The second curve passes through the images of the points of the first.** -/
theorem follow_point (IL : Incl L a q) (IG : Incl G a q) (hj : realPt j ∉ L '' closure half)
    {c₀ c : Curve} (h0 : c₀.start = pt 0) (hc0 : c₀.trace ⊆ closure half) (h0' : c.start = pt 0)
    (hc : c.trace ⊆ closure half)
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a → seg (nest i) L c₀ = seg (nest i) G c)
    {t : ℝ} (ht : t ∈ unitInterval)
    (hE : ∀ u ∈ Icc 0 t, c₀.run u ∈ L '' (closure half \ realPt '' Icc a q))
    (hfar : ∀ u ∈ Icc 0 t, c₀.run u ∉ far j) {x : Sph} (hx : x ∈ closure half)
    (hxt : L x ∈ c₀.run '' Icc 0 t) : G x ∈ c.trace := by
  set K' : Set Sph := closure half ∩ L ⁻¹' (c₀.run '' Icc 0 t) with hK'
  have hrun : IsCompact (c₀.run '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run c₀).mono (Icc_subset_Icc_right ht.2))
  have hK'c : IsCompact K' :=
    (IL.cont.preimage_isClosed_of_isClosed isClosed_closure hrun.isClosed).isCompact
  have hpole : pole ∉ K' := by
    rintro ⟨-, u, hu, h⟩
    exact hfar u hu (by rw [h, IL.top]; exact pole_far j)
  have hval : ContinuousOn value K' := fun y hy =>
    (N4_5.continuousAt_value fun h => hpole (h ▸ hy)).continuousWithinAt
  set K : Set ℂ := value '' K' with hKdef
  have hK : IsCompact K := hK'c.image_of_continuousOn hval
  have hKpt : ∀ z ∈ K, pt z ∈ K' := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [N4_5.pt_value' fun h => hpole (h ▸ hy)]
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨i, hi, hcov⟩ := N4_6IndexedCover.exists_indexed_cover hK
    (fun z hz => im_of_closure (hKpt z hz).1) (l := -(max M 0 + 1)) (r := a) (by linarith) IL.apos
    (fun z hz hz0 => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      have h1 : realPt z.re ∈ K' := by
        have := hKpt z hz
        rwa [hzr] at this
      constructor
      · have h2 := (Complex.abs_re_le_norm z).trans (hM z hz)
        have h3 := neg_le_of_abs_le h2
        linarith [le_max_left M 0]
      · obtain ⟨h1h, u, hu, h2⟩ := h1
        obtain ⟨y, hy, h3⟩ := hE u hu
        have h4 : realPt z.re = y := IL.inj h1h hy.1 (h2.symm.trans h3.symm)
        have h5 : z.re ∉ Icc a q := fun h => hy.2 ⟨_, h, h4⟩
        by_contra h6
        have h7 : q < z.re := by
          by_contra h7
          exact h5 ⟨not_lt.1 h6, not_lt.1 h7⟩
        refine hfar u hu ?_
        rw [h2, rl_spec IL h5]
        exact real_far.2 (rl_gt IL hj h7).le)
  set N := nest i with hNdef
  have hN : N.valid := nest_valid i
  have hflat : N.outer.flat ⊆ Iio a := hi.trans fun _ h => h.2
  obtain ⟨AL, hAL⟩ := incl_lift IL
  obtain ⟨AG, hAG⟩ := incl_lift IG
  have hready : Word.bare.ready := N5_2.ready_of_legal ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, fun s r _ => by
      rw [cum_cl]; cases s <;> simp [cl, Word.bare, Word.atSide, Side.select]⟩
  have hLv := launch_valid IL hN hflat hready hAL
  have hGv := launch_valid IG hN hflat hready hAG
  have hio := N4_1.closure_inner_subset hN
  have hoh := closure_mono (outer_half hN)
  -- the first curve has not reached the edge
  have hedge : ∀ u ∈ Icc 0 t, c₀.run u ∉ L '' N.inner.edge.trace := by
    rintro u hu ⟨e, he, h⟩
    have heK : e ∈ K' := ⟨edge_half hN he, u, hu, h.symm⟩
    have h1 := (hcov (value e) ⟨e, heK, rfl⟩).2
    rw [N4_5.pt_value' fun h => hpole (h ▸ heK)] at h1
    exact h1 he
  have hfirst := le_firstTime (N4_1.isClosed_E hN hLv) ht.2 hedge
  have hmem : L x ∈ (c₀.through (L '' N.inner.edge.trace)).trace := by
    rw [N6_3Fin.trace_through]
    obtain ⟨u, hu, h⟩ := hxt
    exact ⟨u, ⟨hu.1, hu.2.trans hfirst⟩, h⟩
  have hsL := N4_1.segment_trace_subset hN hLv h0 hc0
  have hsG := N4_1.segment_trace_subset hN hGv h0' hc
  have hxi : x ∈ closure (onSphere N.inner.inside) := by
    obtain ⟨y, hy, h⟩ := hsL hmem
    rwa [← IL.inj (hoh (hio hy)) hx h]
  have hx1 : x ∈ (seg N L c₀).trace := by
    show x ∈ ((c₀.through (L '' N.inner.edge.trace)).map _).trace
    rw [trace_map_on (N4_1.isCompact_F hN hLv) hsL (N4_1.continuousOn_inverseOn hN hLv)]
    exact ⟨L x, hmem, inverseOn_eq (IL.inj.mono hoh) (hio hxi)⟩
  rw [hseg i hflat] at hx1
  have hx2 : x ∈ ((c.through (G '' N.inner.edge.trace)).map
      (InverseOn G (closure (onSphere N.outer.inside)))).trace := hx1
  rw [trace_map_on (N4_1.isCompact_F hN hGv) hsG (N4_1.continuousOn_inverseOn hN hGv)] at hx2
  obtain ⟨y, hy, h⟩ := hx2
  obtain ⟨x', hx', rfl⟩ := hsG hy
  rw [inverseOn_eq (IG.inj.mono hoh) (hio hx')] at h
  rw [← h]
  rw [N6_3Fin.trace_through] at hy
  obtain ⟨u, hu, h'⟩ := hy
  exact ⟨u, ⟨hu.1, hu.2.trans (N2_9.firstTime_le_one _ _)⟩, h'⟩

/-- **The two paths agree until the far part.** -/
theorem follow {q : ℝ} {a₁ b₁ j' : ℝ} (IL : Incl L a q) (IG : Incl (F ∘ L) a q)
    (I : Incl F a₁ b₁) (hj : realPt j ∉ L '' closure half) (hj₁ : j ∈ Ioo a₁ b₁)
    (hj' : realPt j' ∉ F '' closure half) {c₀ c : Curve} (hs₀ : c₀.Simple) (hs : c.Simple)
    (hc₀ : halfChord c₀) (hc : halfChord c)
    (hmiss : ∀ x ∈ Icc a₁ b₁, realPt x ∉ c₀.trace)
    (hE : (c₀.through (far j)).trace ⊆ L '' (closure half \ realPt '' Icc a q))
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a →
      seg (nest i) L c₀ = seg (nest i) (F ∘ L) c) :
    (c₀.through (far j)).map F = c.through (far j') := by
  have hj0 : 0 < j := I.apos.trans hj₁.1
  have hr0 : c₀.run 0 = pt 0 := hc₀.1
  have hr1 : c₀.run 1 = pole := hc₀.2.1
  set T := c₀.firstTime (far j) with hT
  have hT0 : 0 ≤ T := N2_9.firstTime_nonneg _ _
  have hT1 : T ≤ 1 := N2_9.firstTime_le_one _ _
  have hTfar : c₀.run T ∈ far j := N4_6ClosedHit.first_hits (isClosed_far j)
    (not_disjoint_iff.2 ⟨pole, ⟨1, ⟨zero_le_one, le_rfl⟩, hr1⟩, pole_far j⟩)
  have hbefore : ∀ u ∈ Ico 0 T, c₀.run u ∉ far j := fun u hu h =>
    absurd (N15_3G1Cut.firstTime_le ⟨hu.1, hu.2.le.trans hT1⟩ h) (not_le.2 hu.2)
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT0 fun h => ?_
    rw [← h, hr0, show pt 0 = realPt 0 by simp [realPt]] at hTfar
    exact absurd (real_far.1 hTfar) (not_le.2 hj0)
  have htr : (c₀.through (far j)).trace = c₀.run '' Icc 0 T := N6_3Fin.trace_through _ _
  have hrt : ∀ u ∈ Icc 0 T, c₀.run u ∈ c₀.trace := fun u hu => ⟨u, ⟨hu.1, hu.2.trans hT1⟩, rfl⟩
  -- points before the far part
  have hpt : ∀ u ∈ Ico 0 T, F (c₀.run u) ∈ c.trace := by
    intro u hu
    have hE' : ∀ v ∈ Icc 0 T, c₀.run v ∈ L '' (closure half \ realPt '' Icc a q) := fun v hv =>
      hE (htr ▸ ⟨v, hv, rfl⟩)
    obtain ⟨x, hx, he⟩ := hE' u ⟨hu.1, hu.2.le⟩
    have h := follow_point (G := F ∘ L) IL IG hj hc₀.1 hc₀.2.2 hc.1 hc.2.2 hseg
      (t := u) ⟨hu.1, hu.2.le.trans hT1⟩ (fun v hv => hE' v ⟨hv.1, hv.2.trans hu.2.le⟩)
      (fun v hv => hbefore v ⟨hv.1, hv.2.trans_lt hu.2⟩) hx.1 ⟨u, ⟨hu.1, le_rfl⟩, he.symm⟩
    rw [Function.comp_apply, he] at h
    exact h
  have hcomp : ContinuousOn (fun u => F (c₀.run u)) (Icc 0 T) :=
    I.cont.comp ((N1_2.continuousOn_run c₀).mono (Icc_subset_Icc_right hT1))
      fun u hu => hc₀.2.2 (hrt u hu)
  have hctr : IsClosed c.trace := by
    rw [N15_3G1Cut.trace_eq_range]
    exact (isCompact_range c.rep.continuous).isClosed
  have hpt' : ∀ u ∈ Icc 0 T, F (c₀.run u) ∈ c.trace := by
    intro u hu
    rcases hu.2.lt_or_eq with h | rfl
    · exact hpt u ⟨hu.1, h⟩
    · have h1 : (T : ℝ) ∈ closure (Ico 0 T) := by
        rw [closure_Ico hTpos.ne]
        exact ⟨hT0, le_rfl⟩
      have h2 : ContinuousWithinAt (fun u => F (c₀.run u)) (Ico 0 T) T :=
        (hcomp T hu).mono Ico_subset_Icc_self
      have h3 : (fun u => F (c₀.run u)) '' Ico 0 T ⊆ c.trace := image_subset_iff.2 hpt
      exact closure_minimal h3 hctr (h2.mem_closure_image h1)
  -- the image curve
  set z := (c₀.through (far j)).map F with hz
  have hth : (c₀.through (far j)).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨u, hu, rfl⟩
    exact hc₀.2.2 (hrt u hu)
  have hsp : (c₀.through (far j)).Simple := N4_5B.simple_part hs₀ le_rfl hTpos hT1
  have hzs : z.Simple := simple_map_on hsp hth I.cont I.inj
  have hztr : z.trace = (fun u => F (c₀.run u)) '' Icc 0 T := by
    rw [hz, trace_map_on cpt_half hth I.cont, htr, image_image]
  have hzstart : z.start = pt 0 := by
    rw [hz, start_map_on hth I.cont]
    show F ((c₀.part 0 T).start) = _
    rw [N1_1J.part_start, hr0, I.zero]
  have hzfin : z.finish = F (c₀.run T) := by
    rw [hz, finish_map_on hth I.cont]
    show F ((c₀.part 0 T).finish) = _
    rw [N1_1J.part_finish]
  have hsub : z.trace ⊆ c.trace := by
    rw [hztr]
    rintro _ ⟨u, hu, rfl⟩
    exact hpt' u hu
  have h00 : c.firstTime {z.start} = 0 := by
    rw [hzstart]
    exact N14_1.firstTime_start hc.1
  have hfin : z.finish ∈ c.trace := by
    rw [hzfin]
    exact hpt' T ⟨hT0, le_rfl⟩
  obtain ⟨hτ, hτe⟩ := N17_2Step.firstTime_spec hfin
  have hbet := N3_2.between_simple hs hzs hsub ⟨by
    rw [hzstart]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, hc.1⟩, hfin, by rw [h00]; exact hτ.1⟩
  rw [Curve.between, h00] at hbet
  set τ := c.firstTime {z.finish} with hτd
  have hτtr : z.trace = c.run '' Icc 0 τ := by
    rw [← hbet]
    exact N15_1.trace_part c le_rfl hτ.1 hτ.2
  -- the first visit of the second curve
  have hgood : ∀ x : ℝ, realPt x ∈ c₀.trace → x ∉ Icc a₁ b₁ := fun x hx h => hmiss x h hx
  have hfar' : F (c₀.run T) ∈ far j' := by
    rcases hTfar with h | ⟨x, hx, h⟩
    · rw [h, I.top]
      exact pole_far j'
    · have hxi := hgood x (h ▸ hrt T ⟨hT0, le_rfl⟩)
      have hxb : b₁ < x := by
        by_contra h'
        exact hxi ⟨hj₁.1.le.trans hx, not_lt.1 h'⟩
      rw [← h, rl_spec I hxi]
      exact real_far.2 (rl_gt I hj' hxb).le
  have hnot : ∀ u ∈ Ico 0 τ, c.run u ∉ far j' := by
    intro u hu hf
    have h1 : c.run u ∈ z.trace := by
      rw [hτtr]
      exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    rw [hztr] at h1
    obtain ⟨v, hv, hve⟩ := h1
    simp only at hve
    rcases hv.2.lt_or_eq with h | rfl
    · have h2 := hbefore v ⟨hv.1, h⟩
      rw [← hve] at hf
      rcases N5_2Fin.closure_half_cases' (hc₀.2.2 (hrt v hv)) with h3 | h3 | ⟨x, h3⟩
      · exact half_far (I.maps h3) hf
      · exact h2 (h3 ▸ pole_far j)
      · have hxi := hgood x (h3 ▸ hrt v hv)
        have hxj : x < j := by
          by_contra h'
          exact h2 (h3 ▸ real_far.2 (not_lt.1 h'))
        have hxa : x < a₁ := by
          by_contra h'
          exact hxi ⟨not_lt.1 h', (hxj.trans hj₁.2).le⟩
        rw [h3, rl_spec I hxi] at hf
        exact absurd (real_far.1 hf) (not_le.2 (rl_lt I hj' hxa))
    · have h4 : u = τ := hs ⟨hu.1, hu.2.le.trans hτ.2⟩ hτ (by rw [← hve, hτe, hzfin])
      exact hu.2.ne h4
  have hτeq : c.firstTime (far j') = τ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hτ (by rw [hτe, hzfin]; exact hfar')) ?_
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    exact le_firstTime (isClosed_far j') (ht.le.trans hτ.2) fun u hu =>
      hnot u ⟨hu.1, hu.2.trans_lt ht⟩
  show z = c.part 0 (c.firstTime (far j'))
  rw [hτeq, hbet]

end IGBlueprint.Lib.N6_4Fin
