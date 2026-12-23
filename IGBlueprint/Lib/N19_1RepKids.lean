import IGBlueprint.Lib.N19_1RepLaw
import IGBlueprint.Lib.N19_1RepDiv

/-!
# Node 19.1, repaired: the laws of the pieces

`fit_of`: the past and the future of the joint law fit the arc. `kids`: the laws of the pieces of the physical curve
given the arc, and their independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (Front Meet Once parts tn mob_tn measurable_piece pieces_prod)
open IGBlueprint.Lib.N17_3Fin (chart_spec)

attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K : ℝ} {w : Word}

/-! ### The future in its domain -/

theorem gg_image {a : Curve} (h : landed a) : gg a '' cl = closure (dom a) := by
  have hg := gg_strip h
  have hb : BijOn (gg a) half (dom a) := hg.1.1.1.2.2.1
  rw [← hb.image_eq]
  exact Subset.antisymm hg.1.1.2.image_closure
    (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hg.1.1.2).isClosed)

theorem fut_sub {a d : Curve} (h : landed a) (hd : d ∈ Full) :
    (d.map (gg a)).trace ⊆ closure (dom a) ∧ frontier (dom a) ⊆ (d.map (gg a)).trace := by
  have hg := gg_strip h
  have hb : BijOn (gg a) half (dom a) := hg.1.1.1.2.2.1
  have hd2 := hd.1.2.2
  have ht : (d.map (gg a)).trace = gg a '' d.trace := N6_4Fin.trace_map_on isClosed_closure.isCompact hd2 hg.1.1.2
  have ho : IsOpen (dom a) := (comp_region (dom_comp h)).1
  refine ⟨by rw [ht, ← gg_image h]; exact image_mono hd2, fun z hz => ?_⟩
  rw [ho.frontier_eq, ← gg_image h] at hz
  obtain ⟨⟨u, hu, rfl⟩, hn⟩ := hz
  have hu' : u ∉ half := fun hh => hn (hb.mapsTo hh)
  rw [ht]
  refine mem_image_of_mem _ ?_
  have hfr : u ∈ frontier half := by rw [hopen.frontier_eq]; exact ⟨hu, hu'⟩
  rcases N17_2Far.frontier_half_cases hfr with rfl | ⟨r, rfl⟩
  · exact ⟨1, i1, hd.1.2.1⟩
  · exact N19_1Cor.real_of_rat hd.2 r

/-- **The past and the future fit the arc.** -/
theorem fit_of {a p q d : Curve} (h : Good3 w a p) (hd : d ∈ Full) (hq : q = d.map (gg a)) (hm : Meet p q)
    (ho : Once q (realPt (-1))) : Fit a p q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨f1, f2⟩ := fut_sub h1.land hd
  exact ⟨⟨h1.land, h3.order⟩, hm, h2.gap _ le_rfl (by norm_num), ho, hq ▸ f1, hq ▸ f2, ⟨_, gg_strip h1.land⟩⟩

/-- The cut of the chord. -/
theorem facts_cut {c : Curve} (h : N19_1Cor.Facts c) :
    Meet (parts c).1 (parts c).2 ∧ c.map tn = (parts c).1.join (parts c).2 ∧ Once (parts c).2 (realPt (-1)) := by
  obtain ⟨h1, h2⟩ := N17_1Fin.cut_facts ⟨h.half, h.nice, h.stop, h.real⟩
  refine ⟨h1, h2, ?_⟩
  obtain ⟨g1, g2, g3⟩ := N16_1Fin.tail_run h.half (h.real (-1))
  have hc := h.half
  set τ := c.firstTime {realPt (-1)} with hτ
  have hτI : τ ∈ unitInterval := N15_4Fin.ft_mem _ _
  have hlt : τ < 1 := lt_of_le_of_ne hτI.2 fun e => by
    rw [e, show c.run 1 = pole from hc.2.1] at g1
    exact OnePoint.coe_ne_infty _ g1.symm
  have e2 : (parts c).2 = (c.part τ 1).map tn := by rw [parts, g3]
  rw [e2, ← N17_1Fin.tn_pole]
  refine N17_1Fin.once_map mob_tn.cont mob_tn.bij.1 (fun t ht he => ?_) ?_
  · have hin : ∀ r ∈ unitInterval, τ + (1 - τ) * r ∈ unitInterval := fun r hr =>
      ⟨by nlinarith [hr.1, hτI.1], by nlinarith [hr.2]⟩
    obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (q := fun r => c.run (τ + (1 - τ) * r))
      ((N1_2.continuousOn_run c).comp (by fun_prop) hin)
    obtain ⟨r, hr, rfl⟩ := hφ.surj ht
    have h5 := h.stop _ (hin r hr) ((hφ.run r hr).symm.trans he)
    have h6 : (1 - τ) * (r - 1) = 0 := by linear_combination h5
    have h7 : r = 1 := by
      rcases mul_eq_zero.1 h6 with h7 | h7 <;> linarith
    obtain ⟨r', hr', he'⟩ := hφ.surj i1
    rw [h7]
    exact le_antisymm (hφ.maps i1).2 (he'.symm.le.trans (hφ.mono hr' i1 hr'.2))
  · rw [(N1_1J.part_start c τ 1), (N1_1J.part_finish c τ 1), g1, show c.run 1 = pole from hc.2.1]
    exact OnePoint.coe_ne_infty _

/-! ### Independence -/

/-- A family of which all but at most one member depend on the first coordinate. -/
theorem indep_mix {ι X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : ι → X × Y → E} {J : Set ι}
    {f : ι → X → E} {g : ι → Y → E}
    (hf : ∀ T : Finset ι, (∀ i ∈ T, i ∈ J) → ∀ s : ι → Set E, (∀ i ∈ T, MeasurableSet (s i)) →
      μ (⋂ i ∈ T, f i ⁻¹' s i) = ∏ i ∈ T, μ (f i ⁻¹' s i))
    (h1 : ∀ i ∈ J, ∀ᵐ z ∂μ.prod ν, F i z = f i z.1) (h2 : ∀ i ∉ J, ∀ᵐ z ∂μ.prod ν, F i z = g i z.2)
    (hone : ∀ i ∉ J, ∀ j ∉ J, i = j) : iIndepFun F (μ.prod ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T s hs
  set T₁ := T.filter fun i => i ∈ J with hT₁
  set T₂ := T.filter fun i => ¬ i ∈ J with hT₂
  have r1 : ∀ i ∈ T₁, (μ.prod ν) (F i ⁻¹' s i) = μ (f i ⁻¹' s i) := by
    intro i hi
    have e : F i ⁻¹' s i =ᵐ[μ.prod ν] ((f i ⁻¹' s i) ×ˢ (univ : Set Y)) := by
      filter_upwards [h1 i (Finset.mem_filter.1 hi).2] with z hz
      refine propext ⟨fun hx => ⟨?_, mem_univ _⟩, fun hx => ?_⟩
      · exact (hz ▸ hx : f i z.1 ∈ s i)
      · exact (hz.symm ▸ hx.1 : F i z ∈ s i)
    rw [measure_congr e, Measure.prod_prod, measure_univ, mul_one]
  have r2 : ∀ i ∈ T₂, (μ.prod ν) (F i ⁻¹' s i) = ν (g i ⁻¹' s i) := by
    intro i hi
    have e : F i ⁻¹' s i =ᵐ[μ.prod ν] ((univ : Set X) ×ˢ (g i ⁻¹' s i)) := by
      filter_upwards [h2 i (Finset.mem_filter.1 hi).2] with z hz
      refine propext ⟨fun hx => ⟨mem_univ _, ?_⟩, fun hx => ?_⟩
      · exact (hz ▸ hx : g i z.2 ∈ s i)
      · exact (hz.symm ▸ hx.2 : F i z ∈ s i)
    rw [measure_congr e, Measure.prod_prod, measure_univ, one_mul]
  have r3 : ∏ i ∈ T₂, ν (g i ⁻¹' s i) = ν (⋂ i ∈ T₂, g i ⁻¹' s i) := by
    rcases T₂.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h]; simp
    · have : T₂ = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj =>
        hone j (Finset.mem_filter.1 hj).2 i (Finset.mem_filter.1 hi).2⟩
      rw [this]; simp
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i ∈ J), Finset.prod_congr rfl r1, Finset.prod_congr rfl r2,
    r3, ← hf T₁ (fun i hi => (Finset.mem_filter.1 hi).2) s (fun i hi => hs i (Finset.mem_filter.1 hi).1),
    ← Measure.prod_prod]
  refine measure_congr ?_
  have k1 : ∀ᵐ z ∂μ.prod ν, ∀ i ∈ T₁, F i z = f i z.1 :=
    (Finset.eventually_all T₁).2 fun i hi => h1 i (Finset.mem_filter.1 hi).2
  have k2 : ∀ᵐ z ∂μ.prod ν, ∀ i ∈ T₂, F i z = g i z.2 :=
    (Finset.eventually_all T₂).2 fun i hi => h2 i (Finset.mem_filter.1 hi).2
  filter_upwards [k1, k2] with z k1 k2
  refine propext ⟨fun hx => ⟨mem_iInter₂.2 fun i hi => ?_, mem_iInter₂.2 fun i hi => ?_⟩, fun hx =>
    mem_iInter₂.2 fun i hi => ?_⟩
  · have h3 : F i z ∈ s i := mem_iInter₂.1 hx i (Finset.mem_filter.1 hi).1
    rw [k1 i hi] at h3; exact h3
  · have h3 : F i z ∈ s i := mem_iInter₂.1 hx i (Finset.mem_filter.1 hi).1
    rw [k2 i hi] at h3; exact h3
  · show F i z ∈ s i
    by_cases hp : i ∈ J
    · have hi' : i ∈ T₁ := Finset.mem_filter.2 ⟨hi, hp⟩
      rw [k1 i hi']; exact mem_iInter₂.1 hx.1 i hi'
    · have hi' : i ∈ T₂ := Finset.mem_filter.2 ⟨hi, hp⟩
      rw [k2 i hi']; exact mem_iInter₂.1 hx.2 i hi'

/-! ### The laws in the physical coordinate -/

variable {α : ℝ} (hα : 0 < α) {s : Side}

include hα in
theorem dense_phy {D : Set ℝ} (hD : Dense D) : Dense ((fun q => -s.sign * (α * und q)) '' D) := by
  have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hs0 : s.sign ≠ 0 := fun h => by rw [h] at hss; norm_num at hss
  refine dense_iff_inter_open.2 fun U hU ⟨y₀, hy₀⟩ => ?_
  obtain ⟨y, hyU, hy0⟩ : ∃ y ∈ U, y ≠ 0 := by
    obtain ⟨y, h1, h2⟩ := (dense_compl_singleton (0 : ℝ)).inter_open_nonempty U hU ⟨y₀, hy₀⟩
    exact ⟨y, h1, h2⟩
  have hr : s.sign * α * y⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hs0 hα.ne') (inv_ne_zero hy0)
  have hne : (s.sign * α * y⁻¹ - 1) + 1 ≠ 0 := by rwa [sub_add_cancel]
  have hval : -s.sign * (α * und (s.sign * α * y⁻¹ - 1)) = y := by
    unfold und
    rw [sub_add_cancel, mul_inv, mul_inv, inv_inv, inv_eq_of_mul_eq_one_left hss]
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
    linear_combination (s.sign * s.sign * y) * h1 + y * hss
  have hcont : ContinuousAt (fun q => -s.sign * (α * und q)) (s.sign * α * y⁻¹ - 1) := by
    unfold und
    exact continuousAt_const.mul (continuousAt_const.mul
      ((continuousAt_id.add continuousAt_const).inv₀ hne).neg)
  obtain ⟨q, hq, hqD⟩ := hD.inter_nhds_nonempty (hcont.preimage_mem_nhds (by
    show U ∈ 𝓝 (-s.sign * (α * und (s.sign * α * y⁻¹ - 1)))
    rw [hval]; exact hU.mem_nhds hyU))
  exact ⟨_, hqD, q, hq, rfl⟩

/-- The law of a piece in the physical coordinate. -/
theorem kid (hK : 0 < K) (hw : w.ordered) {C : Chamber} {f : SphereMap} (hC : C.marked) (hU : C.U ⊆ half) {past : Bool} {v : Word}
    (hf : StripChart f C.U C.enter C.leave)
    (h : Rd K (if past then crit K else 0) (wq (wph s α w)) (Dq K (wph s α w)) f v) :
    ∃ v', WideChildLaws.inherits' (C.image (phy s α hα)) K w v' past ∧
      chordIn (C.image (phy s α hα)).chart K v' = inChart (phy s α hα) (chordIn f K v) := by
  obtain ⟨v₁, h1, h2⟩ := conv hα hK hf hU (fun hm => (Dq_ne hm).2.1 rfl) h
  have hm := chart_spec (marked_image (s := s) hα hC hU)
  have hU' : (C.image (phy s α hα)).U ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact (phy_half hα z).2 (hU hz)
  obtain ⟨v', h3, h4⟩ := Rd.inherits hK (C := C.image (phy s α hα)) hm hU' h1 (dense_phy hα dense_Dq) hw
  exact ⟨v', h3, by rw [← h2, chordIn, chordIn, h4]⟩

/-- **The laws of the pieces given the arc.** -/
theorem kids (hK : 0 < K) (hw : w.ordered) {a : Curve} {μ ν : Measure Curve} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1 : PastLaw K (wph s α w) a μ) (h2 : FutLaw K (wph s α w) a ν)
    (h : ∀ᵐ z ∂μ.prod ν, Fit a z.1 z.2) :
    WideChildLaws.childLaws' (split (phy s α hα) a) w K
      ((μ.prod ν).map fun z => (z.1.join z.2).map (phy s α hα)) := by
  obtain ⟨z₀, hz₀⟩ := h.exists
  have g := hz₀.geo
  set S := phy s α hα with hS
  have hSm : Measurable fun c : Curve => c.map S := N61_1.measurable_cmap S.continuous
  have hG : Measurable fun z : Curve × Curve => (z.1.join z.2).map S := hSm.comp CurveMeas.measurable_join
  have k1 : ∀ C ∈ gaps a, ∀ᵐ z ∂μ.prod ν, (C.image S).piece ((z.1.join z.2).map S) = (C.piece z.1).map S :=
    fun C hC => h.mono fun z hz => hz.piece_past S hC
  have k2 : ∀ᵐ z ∂μ.prod ν, ((fc a).image S).piece ((z.1.join z.2).map S) = z.2.map S :=
    h.mono fun z hz => hz.piece_future S
  refine ⟨fun n hn => ?_, ?_⟩
  · have hn : Act a n := of_decide_eq_true hn
    show ∃ v, WideChildLaws.inherits' ((cel a n).image S) K w v (decide (¬ Ft a n)) ∧
      HasLawOn _ ((cel a n).image S).piece (chordIn ((cel a n).image S).chart K v)
    by_cases hf : Ft a n
    · rw [(ft_iff g hn).1 hf, show decide (¬ Ft a n) = false by simp [hf]]
      obtain ⟨v, hv, rfl⟩ := h2
      obtain ⟨v', h3, h4⟩ := kid (s := s) hα hK hw (C := fc a) (past := false) hz₀.mark (dom_half g.land)
        (gg_strip g.land) hv
      refine ⟨v', h3, (measurable_piece _).aemeasurable, ?_⟩
      have e : Measure.map (((fc a).image S).piece ∘ fun z : Curve × Curve => (z.1.join z.2).map S)
          (μ.prod (chordIn (gg a) K v)) = Measure.map ((fun c : Curve => c.map S) ∘ Prod.snd) _ := Measure.map_congr k2
      rw [h4, Measure.map_map (measurable_piece _) hG, e,
        ← Measure.map_map hSm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      rfl
    · have hC := (nft_iff g hn).1 hf
      rw [show decide (¬ Ft a n) = true by simp [hf]]
      obtain ⟨v, hv, hl⟩ := h1.1 _ hC
      obtain ⟨v', h3, h4⟩ := kid (s := s) hα hK hw (C := cel a n) (past := true) hC.1 (N17_1Fin.gap_half hC)
        (chart_spec hC.1) hv
      refine ⟨v', h3, (measurable_piece _).aemeasurable, ?_⟩
      have hm := measurable_piece (cel a n)
      have e : Measure.map (((cel a n).image S).piece ∘ fun z : Curve × Curve => (z.1.join z.2).map S) (μ.prod ν) =
          Measure.map (((fun c : Curve => c.map S) ∘ (cel a n).piece) ∘ Prod.fst) _ := Measure.map_congr (k1 _ hC)
      rw [h4, Measure.map_map (measurable_piece _) hG, e,
        ← Measure.map_map (hSm.comp hm) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
        ← Measure.map_map hSm hm, hl.2]
      rfl
  · have hu : ∀ i : (split S a).order.used, Act a i.1 := fun i => of_decide_eq_true i.2
    have h3 : iIndepFun (fun (i : (split S a).order.used) (z : Curve × Curve) =>
        ((cel a i.1).image S).piece ((z.1.join z.2).map S)) (μ.prod ν) := by
      refine indep_mix (J := {i | ¬ Ft a i.1}) (f := fun i c => ((cel a i.1).piece c).map S) (g := fun i c => c.map S)
        ?_ (fun i hi => k1 _ ((nft_iff g (hu i)).1 hi)) (fun i hi => ?_) fun i hi j hj => ?_
      · intro T hT t ht
        exact pieces_prod h1.2 T (fun i => cel a i.1)
          (fun i _ j _ he => Subtype.ext (cel_inj (hu i) (hu j) he))
          (fun i hi => (nft_iff g (hu i)).1 (hT i hi)) (fun i => (fun c : Curve => c.map S) ⁻¹' t i)
          fun i hi => hSm (ht i hi)
      · rw [(ft_iff g (hu i)).1 (not_not.1 hi)]; exact k2
      · exact Subtype.ext (cel_inj (hu i) (hu j)
          (((ft_iff g (hu i)).1 (not_not.1 hi)).trans ((ft_iff g (hu j)).1 (not_not.1 hj)).symm))
    show iIndepFun (fun i : (split S a).order.used => ((cel a i.1).image S).piece) _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h3 ⊢
    intro T t ht
    have hm : ∀ i ∈ T, MeasurableSet (((cel a i.1).image S).piece ⁻¹' t i) := fun i hi => measurable_piece _ (ht i hi)
    rw [Measure.map_apply hG (Finset.measurableSet_biInter T hm), Finset.prod_congr rfl fun i hi =>
      Measure.map_apply hG (hm i hi), preimage_iInter₂]
    exact h3 T ht

end IGBlueprint.Lib.N19_1Rep
