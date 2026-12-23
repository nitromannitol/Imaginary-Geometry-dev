import IGBlueprint.Lib.N60_4FinExp
import IGBlueprint.Lib.N39_2FinQ
import IGBlueprint.Lib.N47_2FinCov
import IGBlueprint.Lib.N43_4FinShp

/-!
# Node 60.4: the chart of a region between two arcs

* `strip_ends`: a Jordan disk has a chart between any two of its boundary points.
* `jordan_strip`: a region whose boundary lies on two simple arcs with the same ends and disjoint open parts has a chart whose two banks are
  the two arcs, in one of the two orders.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 strip_after strip_ne ray_sign sign_ray real_cl realPt_front trace_ends isOpen_comp)
open InteractingSLE.Foundations.ThetaCurve (isJordanCurve_arc_union IsArcFrom)

local notation "I" => unitInterval

variable {f h : SphereMap} {U : Region} {x y p q : Sph} {a b : Curve} {s : Side}

theorem slide_ne (r : ℝ) : ∃ t : ℝ, slide r 1 (realPt t) = pole := ⟨-1, by
  show translate (r : ℂ) (exchange (translate (1 : ℝ) (pt ((-1 : ℝ) : ℂ)))) = pole
  rw [show translate ((1 : ℝ) : ℂ) (pt ((-1 : ℝ) : ℂ)) = pt 0 from congrArg pt (by push_cast; ring), N59_2Fin.exchange_zero]; rfl⟩

/-- A chart between any two boundary points. -/
theorem strip_move (hf : StripChart h U x y) (hp : p ∈ frontier half) (hq : q ∈ frontier half) (hpq : p ≠ q) :
    ∃ f, StripChart f U (h p) (h q) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, realPt r ≠ p ∧ realPt r ≠ q := by
    have : ({p, q} : Set Sph).Finite := by simp
    obtain ⟨r, hr⟩ := (this.preimage (f := realPt) (fun a _ b _ e => N7_3Fin.realPt_inj e)).infinite_compl.nonempty
    exact ⟨r, fun e => hr (Or.inl e), fun e => hr (Or.inr e)⟩
  have get : ∀ v ∈ frontier half, realPt r ≠ v → ∃ t : ℝ, slide r 1 (realPt t) = v := fun v hv hne => by
    rcases N17_2Far.frontier_half_cases hv with rfl | ⟨c, rfl⟩
    · exact slide_ne r
    · have h1 : r - c ≠ 0 := fun h => hne (congrArg realPt (by linarith))
      refine ⟨(r - c)⁻¹ - 1, ?_⟩
      rw [slide_real _ _ (by rw [sub_add_cancel]; exact inv_ne_zero h1), sub_add_cancel, inv_inv, sub_sub_cancel]; rfl
  obtain ⟨t, rfl⟩ := get p hp hr.1
  obtain ⟨u, rfl⟩ := get q hq hr.2
  have h1 : u - t ≠ 0 := fun h => hpq (by rw [show u = t by linarith])
  have h2 := strip_slide (strip_slide hf r (b := 1) one_ne_zero) u (inv_ne_zero h1)
  rw [inv_inv, sub_sub_cancel] at h2
  exact ⟨_, h2⟩

/-- **A Jordan disk has a chart between any two boundary points.** -/
theorem strip_ends (hU : JordanDisk U) (hpU : pole ∉ U) (hp : p ∈ frontier U) (hq : q ∈ frontier U) (hpq : p ≠ q) :
    ∃ f, StripChart f U p q := by
  obtain ⟨F, hF, hFi⟩ := hU
  obtain ⟨g, a, b, hg⟩ := N43_4Fin.exists_strip
  have e : onSphere dWin = disc := by
    show pt '' (interior D) = pt '' D
    rw [show interior D = D from Metric.isOpen_ball.interior_eq]
  rw [e] at hg
  have h1 := strip_after hg (fun h => N47_2Fin.pole_cdisc (subset_closure h)) hF.2 hFi fun z hz => by
    have h2 : F (pt z) ≠ pole := fun h => hpU (h ▸ hF.1.2.2.1.mapsTo hz)
    exact ⟨h2, hF.1.2.2.2.2 z hz h2⟩
  rw [hF.1.2.2.1.image_eq] at h1
  have h2 := (N38_1Fin.frontier_strip h1).1
  rw [h2] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact strip_move h1 hp' hq' fun e => hpq (by rw [e])

theorem arc_from (ha : a.Simple) (hp : pole ∉ a.trace) : IsArcFrom (fun t => value (a.run t)) (value a.start) (value a.finish) := by
  have hne : ∀ t ∈ I, a.run t ≠ pole := fun t ht e => hp (e ▸ run_mem a ht)
  refine ⟨fun t ht => ?_, fun t ht u hu e => ha ht hu ?_, rfl, rfl⟩
  · exact (N8_2Fin.continuousAt_value_WS (hne t ht)).comp_continuousWithinAt (N17_2Window.continuous_run a).continuousWithinAt
  · rw [← N47_2Fin.pt_value (hne t ht), ← N47_2Fin.pt_value (hne u hu)]; exact congrArg pt e

theorem arc_image (hp : pole ∉ a.trace) : pt '' ((fun t => value (a.run t)) '' Icc 0 1) = a.trace := by
  rw [image_image]
  exact image_congr fun t ht => N47_2Fin.pt_value fun e => hp (e ▸ run_mem a ht)

theorem end_front (hU : IsOpen U) (hfr : frontier U ⊆ a.trace ∪ b.trace) : closure U ⊆ U ∪ (a.trace ∪ b.trace) := fun z hz => by
  by_cases h : z ∈ U
  · exact Or.inl h
  · exact Or.inr (hfr (hU.frontier_eq ▸ ⟨hz, h⟩))

/-- **The region between two arcs.** -/
theorem jordan_strip (ha : a.Simple) (hb : b.Simple) (h0 : a.start = b.start) (h1 : a.finish = b.finish)
    (hd : Disjoint a.openTrace b.openTrace) (hpa : pole ∉ a.trace) (hpb : pole ∉ b.trace) (hU : IsRegion U) (hp : pole ∉ U)
    (hfr : frontier U ⊆ a.trace ∪ b.trace) (hdis : Disjoint U (a.trace ∪ b.trace)) :
    frontier U = a.trace ∪ b.trace ∧ ∃ f, StripChart f U a.start a.finish ∧
      ((bank f .left = a.openTrace ∧ bank f .right = b.openTrace) ∨ (bank f .left = b.openTrace ∧ bank f .right = a.openTrace)) := by
  have h1' := h1
  have hse : a.start ≠ a.finish := fun e => zero_ne_one (ha mem0 mem1 e)
  have split : ∀ {c : Curve}, c.Simple → ∀ z, z ∈ c.openTrace ↔ z ∈ c.trace ∧ z ≠ c.start ∧ z ≠ c.finish := fun {c} hc z => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
      exact ⟨run_mem _ ht', fun e => ht.1.ne' (hc ht' mem0 e), fun e => ht.2.ne (hc ht' mem1 e)⟩
    · rintro ⟨h1, h2, h3⟩
      rw [trace_ends] at h1
      exact (h1.resolve_left h2).resolve_left h3
  have hmeet : a.trace ∩ b.trace ⊆ {a.start, a.finish} := by
    rintro z ⟨hz1, hz2⟩
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact disjoint_left.1 hd ((split ha z).2 ⟨hz1, hn⟩) ((split hb z).2 ⟨hz2, h0 ▸ hn.1, h1 ▸ hn.2⟩)
  set A : Set ℂ := (fun t => value (a.run t)) '' Icc 0 1 with hA
  set B : Set ℂ := (fun t => value (b.run t)) '' Icc 0 1 with hB
  have eA : pt '' A = a.trace := arc_image hpa
  have eB : pt '' B = b.trace := arc_image hpb
  have hJ := isJordanCurve_arc_union (arc_from ha hpa) (h0.symm ▸ h1.symm ▸ arc_from hb hpb) (by
    rintro z ⟨hz1, hz2⟩
    have h2 := hmeet ⟨eA ▸ mem_image_of_mem pt hz1, eB ▸ mem_image_of_mem pt hz2⟩
    rcases h2 with h2 | h2
    · left; rw [← h2]; rfl
    · right; rw [mem_singleton_iff] at h2 ⊢; rw [← h2]; rfl)
  have eJ : pt '' (A ∪ B) = a.trace ∪ b.trace := by rw [image_union, eA, eB]
  have hUr : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset fun z hz => ⟨value z, N47_2Fin.pt_value fun e => hp (e ▸ hz)⟩
  obtain ⟨z, hz⟩ := hU.2.nonempty
  obtain ⟨z, hz, rfl⟩ : z ∈ pt '' (pt ⁻¹' U) := hUr.symm ▸ hz
  have hzJ : z ∈ (A ∪ B)ᶜ := fun h => disjoint_left.1 hdis hz (eJ ▸ mem_image_of_mem pt h)
  have hJc := InteractingSLE.WangWu.isClosed_of_isJordanCurve hJ
  have hUp : IsPreconnected (pt ⁻¹' U) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    show IsPreconnected (pt '' (pt ⁻¹' U)); rw [hUr]; exact hU.2.isPreconnected
  have hcomp : pt ⁻¹' U = connectedComponentIn (A ∪ B)ᶜ z := by
    refine Subset.antisymm (hUp.subset_connectedComponentIn hz fun w hw h => disjoint_left.1 hdis hw (eJ ▸ mem_image_of_mem pt h)) ?_
    have h2 : pt '' connectedComponentIn (A ∪ B)ᶜ z ⊆ U :=
      N14_1.subset_of_frontier (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) hU.1
        (by
          rintro _ ⟨w, hw, rfl⟩ h3
          have h4 := hfr h3
          rw [← eJ] at h4
          obtain ⟨w', hw', e⟩ := h4
          exact connectedComponentIn_subset _ _ hw (OnePoint.coe_injective e ▸ hw')) ⟨pt z, ⟨z, mem_connectedComponentIn hzJ, rfl⟩, hz⟩
    exact fun w hw => h2 ⟨w, hw, rfl⟩
  have hpc : pole ∉ closure U := fun h => (end_front hU.1 hfr h).elim hp fun h => h.elim hpa hpb
  have hbd : IsBounded (connectedComponentIn (A ∪ B)ᶜ z) := by
    rw [← hcomp]
    have hc : IsCompact (pt ⁻¹' closure U) := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' isClosed_closure.isCompact
      fun z hz => ⟨value z, N47_2Fin.pt_value fun e => hpc (e ▸ hz)⟩
    exact hc.isBounded.subset fun w hw => subset_closure hw
  have hD := N39_2Fin.jordanDisk_of hJ hzJ hbd
  rw [← hcomp, hUr] at hD
  -- the whole curve is the frontier
  have hfull : frontier U = a.trace ∪ b.trace := by
    refine Subset.antisymm hfr ?_
    have h2 := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.2.1
    have h3 : pt ⁻¹' U = InteractingSLE.WangWu.jordanIn (A ∪ B) := by
      have hzin : z ∈ InteractingSLE.WangWu.jordanIn (A ∪ B) := ⟨hzJ, hbd⟩
      have h4 := (InteractingSLE.WangWu.JordanSides hJ)
      rw [hcomp]
      refine Subset.antisymm (fun w hw => ⟨connectedComponentIn_subset _ _ hw, by rwa [← connectedComponentIn_eq hw]⟩) ?_
      exact h4.2.1.subset_connectedComponentIn hzin fun w hw => hw.1
    rw [← eJ]
    rintro _ ⟨w, hw, rfl⟩
    rw [← h2, ← h3] at hw
    rw [hU.1.frontier_eq]
    have ho : IsOpen (pt ⁻¹' U) := hU.1.preimage OnePoint.continuous_coe
    rw [ho.frontier_eq] at hw
    refine ⟨?_, hw.2⟩
    exact OnePoint.continuous_coe.continuousAt.continuousWithinAt.mem_closure hw.1 fun v hv => hv
  refine ⟨hfull, ?_⟩
  have m0 : a.start ∈ frontier U := hfull ▸ Or.inl (run_mem a mem0)
  have m1 : a.finish ∈ frontier U := hfull ▸ Or.inl (run_mem a mem1)
  obtain ⟨f, hf⟩ := strip_ends hD hp m0 m1 hse
  refine ⟨f, hf, ?_⟩
  have hfs := N38_1Fin.frontier_strip hf
  -- the banks
  have hbf : ∀ s, bank f s ⊆ a.openTrace ∪ b.openTrace := fun s => by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h2 : f (realPt t) ∈ frontier U := hfs.1 ▸ mem_image_of_mem f (realPt_front t)
    have h3 : f (realPt t) ≠ a.start := fun e => by
      have := hf.2 (real_cl t) N17_2Chart.pt_zero_mem (e.trans hf.1.2.1.symm)
      rw [← N7_3Fin.realPt_zero] at this
      have h0 : t = 0 := N7_3Fin.realPt_inj this
      subst h0
      have h1 : 0 < s.sign * 0 := ht
      rw [mul_zero] at h1; exact lt_irrefl _ h1
    have h4 : f (realPt t) ≠ a.finish := fun e =>
      OnePoint.coe_ne_infty _ (hf.2 (real_cl t) N17_2Chart.pole_mem (e.trans hf.1.2.2.symm))
    rw [hfull] at h2
    exact h2.imp (fun h => (split ha _).2 ⟨h, h3, h4⟩) fun h => (split hb _).2 ⟨h, h0 ▸ h3, h1 ▸ h4⟩
  have hsur : ∀ w ∈ a.openTrace ∪ b.openTrace, w ∈ bank f .left ∨ w ∈ bank f .right := fun w hw => by
    have h2 : w ∈ frontier U ∧ w ≠ a.start ∧ w ≠ a.finish := by
      rcases hw with h | h
      · exact ⟨hfull ▸ Or.inl ((split ha w).1 h).1, ((split ha w).1 h).2⟩
      · exact ⟨hfull ▸ Or.inr ((split hb w).1 h).1, h0 ▸ ((split hb w).1 h).2.1, h1 ▸ ((split hb w).1 h).2.2⟩
    obtain ⟨h2, h3, h4⟩ := h2
    rw [hfs.1] at h2
    obtain ⟨v, hv, rfl⟩ := h2
    rcases N17_2Far.frontier_half_cases hv with rfl | ⟨t, rfl⟩
    · exact absurd hf.1.2.2 h4
    · by_cases ht : t = 0
      · subst ht
        exact absurd (by rw [← hf.1.2.1, ← N7_3Fin.realPt_zero]; rfl) h3
      · obtain ⟨s, h⟩ := N9_3Fin.sign_pos_or ht
        have h3 : f (pt (t : ℂ)) ∈ bank f s := ⟨_, ⟨t, h, rfl⟩, rfl⟩
        cases s; exacts [Or.inl h3, Or.inr h3]
  have hpre : ∀ s, IsPreconnected (bank f s) := fun s => by
    have h1 : bank f s = (fun t => f (realPt (s.sign * t))) '' Ioi 0 := by
      ext w; constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        obtain ⟨u, hu, rfl⟩ := ray_sign ht
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, sign_ray hu, rfl⟩, rfl⟩
    rw [h1]
    refine isPreconnected_Ioi.image _ (Continuous.continuousOn ?_)
    exact hf.1.1.2.comp_continuous (N14_1.isEmbedding_realPt.continuous.comp (by fun_prop)) fun _ => real_cl _
  have two : ∀ s, bank f s ⊆ a.openTrace ∨ bank f s ⊆ b.openTrace := fun s => by
    have h2 := isPreconnected_iff_subset_of_disjoint_closed.1 (hpre s) _ _ (N9_8.isClosed_trace a) (N9_8.isClosed_trace b)
      ((hbf s).trans (union_subset_union (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)))
      (eq_empty_of_forall_notMem (by
        rintro w ⟨h1, h2, h3⟩
        have h4 := hmeet ⟨h2, h3⟩
        rcases hbf s h1 with h | h
        · exact h4.elim ((split ha w).1 h).2.1 ((split ha w).1 h).2.2
        · exact h4.elim (fun e => ((split hb w).1 h).2.1 (e.trans h0)) fun e => ((split hb w).1 h).2.2 (Eq.trans e h1')))
    refine h2.imp (fun h w hw => (hbf s hw).resolve_right fun h3 => ?_) fun h w hw => (hbf s hw).resolve_left fun h3 => ?_
    · exact (hmeet ⟨h hw, ((split hb w).1 h3).1⟩).elim (h0 ▸ ((split hb w).1 h3).2.1) (h1 ▸ ((split hb w).1 h3).2.2)
    · exact (hmeet ⟨((split ha w).1 h3).1, h hw⟩).elim ((split ha w).1 h3).2.1 ((split ha w).1 h3).2.2
  have half_in : ∀ {c : Curve}, (c.run (1 / 2)) ∈ c.openTrace := fun {c} => ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have fin : ∀ {c d : Curve}, Disjoint c.openTrace d.openTrace → c.openTrace ⊆ a.openTrace ∪ b.openTrace →
      d.openTrace ⊆ a.openTrace ∪ b.openTrace → bank f .left ⊆ c.openTrace → bank f .right ⊆ d.openTrace →
      bank f .left = c.openTrace ∧ bank f .right = d.openTrace := fun {c d} hcd hc hd h2 h3 =>
    ⟨h2.antisymm fun w hw => (hsur w (hc hw)).resolve_right fun h => disjoint_left.1 hcd hw (h3 h),
      h3.antisymm fun w hw => (hsur w (hd hw)).resolve_left fun h => disjoint_left.1 hcd (h2 h) hw⟩
  rcases two .left with h2 | h2 <;> rcases two .right with h3 | h3
  · exfalso
    exact disjoint_left.1 hd ((hsur _ (Or.inr half_in)).elim (fun h => h2 h) fun h => h3 h) (half_in (c := b))
  · exact Or.inl (fin hd subset_union_left subset_union_right h2 h3)
  · exact Or.inr (fin hd.symm subset_union_right subset_union_left h2 h3)
  · exfalso
    exact disjoint_left.1 hd (half_in (c := a)) ((hsur _ (Or.inl half_in)).elim (fun h => h2 h) fun h => h3 h)

end IGBlueprint.Lib.N60_4Fin
