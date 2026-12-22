import IGBlueprint.Lib.N47_2FinBanFlo
import IGBlueprint.Lib.N47_2FinCovCls

/-!
# Node 47.2: a gap of the two walks has its edges on the right sides

`gap_fits`: the chart of a gap from the exit to the entrance sends the left ray to the arc of the left walk and the right ray to the arc of
the right walk. The component chart of 15.1 has its value at zero at the exit (pocket shape), and it is the chart of the gap up to a
dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

variable {c L R : Curve} {C : Chamber} {x y p : Sph}

theorem mem_arc (hc : c.Simple) (h : c.precedes x y) : p ∈ (c.between x y).trace ↔ c.precedes x p ∧ c.precedes p y := by
  rw [trace_between h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hI := N4_1.firstTime_mem c {x}
    have hI' := N4_1.firstTime_mem c {y}
    have ht' : t ∈ I := ⟨hI.1.trans ht.1, ht.2.trans hI'.2⟩
    refine ⟨⟨h.1, run_mem c ht', ?_⟩, ⟨run_mem c ht', h.2.1, ?_⟩⟩ <;> rw [N15_1.firstTime_run hc ht']
    exacts [ht.1, ht.2]
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1.2.2, h2.2.2⟩, first_run h1.2.1⟩

/-- The open part of an arc. -/
theorem arc_split (hc : c.Simple) (h : c.precedes x y) (hxy : x ≠ y) :
    (p ∈ (c.between x y).openTrace ↔ p ∈ (c.between x y).trace ∧ p ≠ x ∧ p ≠ y) := by
  have ha := between_arc hc h hxy
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    refine ⟨run_mem _ ht', fun e => ?_, fun e => ?_⟩
    · exact ht.1.ne' (ha.simple ht' mem0 (e.trans ha.start.symm))
    · exact ht.2.ne (ha.simple ht' mem1 (e.trans ha.finish.symm))
  · rintro ⟨h1, h2, h3⟩
    rw [trace_ends, ha.start, ha.finish] at h1
    exact (h1.resolve_left h2).resolve_left h3

theorem prec_eq (h : c.precedes x y) (h' : c.precedes y x) : x = y := by
  rw [← first_run h.1, ← first_run h.2.1, le_antisymm h.2.2 h'.2.2]

/-- The common points of the walks on the boundary of a gap. -/
theorem gap_contact (h : frontierOrder L R c) (hC : C.gap L R) (hne : C.leave ≠ C.enter) (hp : p ∈ frontier C.U) (hpL : p ∈ L.trace)
    (hpR : p ∈ R.trace) : p = C.leave ∨ p = C.enter := by
  obtain ⟨hL, hR, -, -, ho, -⟩ := h
  obtain ⟨-, -, h1, h2, hfr, hdis⟩ := hC
  have c1 : C.leave ∈ L.trace ∩ R.trace := ⟨h1.1, h2.1⟩
  have c2 : C.enter ∈ L.trace ∩ R.trace := ⟨h1.2.1, h2.2.1⟩
  have hL' : p ∈ (L.between C.leave C.enter).trace ↔ p ∈ (R.between C.leave C.enter).trace := by
    rw [mem_arc hL h1, mem_arc hR h2, ho _ c1 _ ⟨hpL, hpR⟩, ho _ ⟨hpL, hpR⟩ _ c2]
  by_contra hn
  push Not at hn
  have hb : p ∈ (L.between C.leave C.enter).trace ∧ p ∈ (R.between C.leave C.enter).trace := by
    rw [hfr] at hp
    exact hp.elim (fun h => ⟨h, hL'.1 h⟩) fun h => ⟨hL'.2 h, h⟩
  exact disjoint_left.1 hdis ((arc_split hL h1 hne).2 ⟨hb.1, hn⟩) ((arc_split hR h2 hne).2 ⟨hb.2, hn⟩)

/-- **The edges of a gap are on the right sides.** -/
theorem gap_fits (h : frontierOrder L R c) (hC : C.gap L R) : ∃ f, StripChart f C.U C.leave C.enter ∧
    bank f .left = (L.between C.leave C.enter).openTrace ∧ bank f .right = (R.between C.leave C.enter).openTrace := by
  obtain ⟨hshape, hori⟩ := pockets h
  have hC' := hC
  obtain ⟨⟨f₀, hf₀⟩, ⟨V, hV, hU⟩, hpL, hpR, hfr, hdis⟩ := hC'
  have h' := h
  obtain ⟨hL, hR, hhL, hhR, -⟩ := h'
  have hne : C.leave ≠ C.enter := (strip_ne hf₀).symm
  have hf := N15_7Fin.chart_exchange hf₀
  set f := f₀ ∘ exchange with hfdef
  have hfs := N38_1Fin.frontier_strip hf
  have hcon : ∀ {p}, p ∈ frontier C.U → p ∈ L.trace → p ∈ R.trace → p = C.leave ∨ p = C.enter := gap_contact h hC hne
  have rL := flow_range hL hhL
  have rR := flow_range hR hhR
  have hVo : IsOpen V := GW4Reg.isOpen_of_mem_betweenComponents (closed_fin R) (closed_fin L) hV
  have hVs : V ⊆ QH \ (R.finiteTrace ∪ L.finiteTrace) := by
    obtain ⟨z, -, -, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hCo : IsOpen C.U := hf.1.1.1.2.1.1
  have hfrV : ∀ {z}, z ∈ frontier V → pt z ∈ frontier C.U := fun {z} hz => by
    rw [hVo.frontier_eq] at hz
    rw [hCo.frontier_eq, hU]
    exact ⟨mem_closure_pt.2 hz.1, fun ⟨w, hw, e⟩ => hz.2 (OnePoint.coe_injective e ▸ hw)⟩
  have hfrV' : ∀ {z}, pt z ∈ frontier C.U → z ∈ frontier V := fun {z} hz => by
    rw [hCo.frontier_eq, hU] at hz
    rw [hVo.frontier_eq]
    exact ⟨mem_closure_pt.1 hz.1, fun h => hz.2 (mem_image_of_mem _ h)⟩
  have hlv : C.leave ∈ frontier C.U := hfs.1 ▸ ⟨pt 0, N7_3Fin.realPt_zero ▸ realPt_front 0, hf.1.2.1⟩
  obtain ⟨ch, hch⟩ := GW3.exists_isComponentChart_of_hasOrientedUniformizer (hori V hV)
  obtain ⟨hs1, hs2, -⟩ := hshape
  have hV' : V ∈ betweenComponents (range (flow R)) (range (flow L)) := by rw [rL, rR]; exact hV
  obtain ⟨s₁, t₁, s₂, t₂, hsh⟩ := hs1 V hV'
  have hlim := hch.2.2.2.2.1
  obtain ⟨p₀, hp₀, -, -⟩ := hlim 0
  rw [Complex.ofReal_zero] at hp₀
  have e0 : p₀ = flow R s₁ := hs2 V hV' s₁ t₁ s₂ t₂ hsh ch (by rw [rL, rR]; exact hch) p₀ hp₀
  -- the value at zero is the exit
  have hq : pt (flow R s₁) = C.leave := by
    have q1 : pt (flow R s₁) ∈ R.trace := flow_mem hR hhR s₁
    have q2 : pt (flow R s₁) ∈ L.trace := by rw [hsh.contact]; exact flow_mem hL hhL t₁
    have q3 : pt (flow R s₁) ∈ frontier C.U := hfrV (by
      rw [hVo.frontier_eq]; exact ⟨hsh.mem_closure_exit, fun h => (hVs h).2 (Or.inl q1)⟩)
    rcases hcon q3 q2 q1 with e | e
    · exact e
    exfalso
    have hlp : C.leave ≠ pole := fun e1 => by
      refine hne (prec_eq hpR ⟨hpR.2.1, hpR.1, ?_⟩)
      rw [e1, ← run_one hhR, N15_1.firstTime_run hR mem1]
      exact (N4_1.firstTime_mem R _).2
    obtain ⟨z, hz⟩ : ∃ z, pt z = C.leave := ⟨_, pt_value hlp⟩
    rcases hsh.frontier_subset (hfrV' (hz ▸ hlv)) with ⟨r, hr, e1⟩ | ⟨r, hr, e1⟩
    · refine hne (prec_eq hpR ?_)
      rw [← e, ← hz, ← e1, flow_prec hR hhR]; exact hr.1
    · refine hne (prec_eq hpL ?_)
      rw [← e, ← hz, ← e1, hsh.contact, flow_prec hL hhL]; exact hr.1
  have hins : ∀ {c : Curve}, halfChord c → ∀ {z}, z ∈ insert pole (pt '' c.finiteTrace) → z ∈ c.trace := by
    rintro c hh z (rfl | ⟨w, hw, rfl⟩)
    · exact run_one hh ▸ run_mem c mem1
    · exact hw
  obtain ⟨β, hβ, hsc⟩ := N17_1Fin.chart_scale (f := f) (x := C.leave) (y := C.enter) (hU ▸ hf) hVo (closed_fin R) (closed_fin L)
    (fun z hz h => (hVs hz).2 (Or.inl h)) (fun z h1 h2 h3 => hcon (hU ▸ h3) (hins hhL h2) (hins hhR h1)) hch hp₀ (e0 ▸ hq)
  have hval : ∀ (x : ℝ) (p : ℂ), Tendsto ch.2.1 (𝓝[QH] (x : ℂ)) (𝓝 p) → pt p = f (realPt (β * x)) := fun x p hp => by
    have := N6_6.neBot_real x
    have hm : Tendsto (fun z : ℂ => pt ((β : ℂ) * z)) (𝓝[QH] (x : ℂ)) (𝓝[closure half] (realPt (β * x))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Continuous fun z : ℂ => pt ((β : ℂ) * z) := OnePoint.continuous_coe.comp (by fun_prop)
        have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := QH))
        rwa [show pt ((β : ℂ) * (x : ℂ)) = realPt (β * x) from congrArg pt (by push_cast; rfl)] at h2
      · filter_upwards [self_mem_nhdsWithin] with z hz
        refine subset_closure ⟨_, ?_, rfl⟩
        have hz' : 0 < z.im := hz
        show 0 < ((β : ℂ) * z).im
        rw [Complex.im_ofReal_mul]; positivity
    refine tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto p).comp hp).congr' ?_) ((hf.1.1.2 _ (real_cl _)).tendsto.comp hm)
    filter_upwards [self_mem_nhdsWithin] with z hz using hsc z hz
  obtain ⟨p₁, hp₁, hp₁', -⟩ := hlim 1
  obtain ⟨p₂, hp₂, -, hp₂'⟩ := hlim (-1)
  have m1 : f (realPt (β * 1)) ∈ R.trace := by rw [← hval _ _ hp₁]; exact hp₁' one_pos
  have m2 : f (realPt (β * -1)) ∈ L.trace := by rw [← hval _ _ hp₂]; exact hp₂' (by norm_num)
  -- the banks
  have hbf : ∀ s, bank f s ⊆ frontier C.U ∧ C.leave ∉ bank f s ∧ C.enter ∉ bank f s := fun s => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hfs.1]; refine image_mono ?_
      rintro _ ⟨t, -, rfl⟩; exact realPt_front t
    · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
      have := hf.2 (real_cl t) N17_2Chart.pt_zero_mem (e.trans hf.1.2.1.symm)
      rw [← N7_3Fin.realPt_zero] at this
      have h0 : t = 0 := N7_3Fin.realPt_inj this
      subst h0
      have h1 : 0 < s.sign * 0 := ht
      rw [mul_zero] at h1; exact lt_irrefl _ h1
    · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
      exact OnePoint.coe_ne_infty _ (hf.2 (real_cl t) N17_2Chart.pole_mem (e.trans hf.1.2.2.symm))
  have two : ∀ s, bank f s ⊆ (L.between C.leave C.enter).trace ∨ bank f s ⊆ (R.between C.leave C.enter).trace := fun s => by
    have hpre : IsPreconnected (bank f s) := by
      have h1 : bank f s = (fun t => f (realPt (s.sign * t))) '' Ioi 0 := by
        ext w; constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          obtain ⟨u, hu, rfl⟩ := ray_sign ht
          exact ⟨u, hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, sign_ray hu, rfl⟩, rfl⟩
      rw [h1]
      refine isPreconnected_Ioi.image _ (Continuous.continuousOn ?_)
      exact hf.1.1.2.comp_continuous (N14_1.isEmbedding_realPt.continuous.comp (by fun_prop)) fun _ => real_cl _
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (N9_8.isClosed_trace _) (N9_8.isClosed_trace _)
      (hfr ▸ (hbf s).1) (eq_empty_of_forall_notMem ?_)
    rintro w ⟨h1, h2, h3⟩
    rcases hcon ((hbf s).1 h1) (between_sub hpL h2) (between_sub hpR h3) with rfl | rfl
    exacts [(hbf s).2.1 h1, (hbf s).2.2 h1]
  have endless : ∀ {s w}, w ∈ bank f s → w ∈ L.trace → w ∈ R.trace → False := fun {s w} h1 h2 h3 => by
    rcases hcon ((hbf s).1 h1) h2 h3 with rfl | rfl
    exacts [(hbf s).2.1 h1, (hbf s).2.2 h1]
  have b1 : f (realPt (β * 1)) ∈ bank f .right := ⟨_, ⟨_, by show 0 < (1 : ℝ) * _; linarith, rfl⟩, rfl⟩
  have b2 : f (realPt (β * -1)) ∈ bank f .left := ⟨_, ⟨_, by show 0 < (-1 : ℝ) * _; linarith, rfl⟩, rfl⟩
  have sR : bank f .right ⊆ (R.between C.leave C.enter).openTrace := fun w hw =>
    (arc_split hR hpR hne).2 ⟨(two .right).resolve_left (fun h => endless b1 (between_sub hpL (h b1)) m1) hw,
      fun e => (hbf .right).2.1 (e ▸ hw), fun e => (hbf .right).2.2 (e ▸ hw)⟩
  have sL : bank f .left ⊆ (L.between C.leave C.enter).openTrace := fun w hw =>
    (arc_split hL hpL hne).2 ⟨(two .left).resolve_right (fun h => endless b2 m2 (between_sub hpR (h b2))) hw,
      fun e => (hbf .left).2.1 (e ▸ hw), fun e => (hbf .left).2.2 (e ▸ hw)⟩
  have back : ∀ w ∈ frontier C.U, w ≠ C.leave → w ≠ C.enter → w ∈ bank f .left ∨ w ∈ bank f .right := fun w hw h1 h2 => by
    rw [hfs.1] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rcases N17_2Far.frontier_half_cases hv with rfl | ⟨t, rfl⟩
    · exact absurd hf.1.2.2 h2
    · by_cases ht : t = 0
      · subst ht
        exact absurd (by rw [← hf.1.2.1, ← N7_3Fin.realPt_zero]; rfl) h1
      · obtain ⟨s, h⟩ := N9_3Fin.sign_pos_or ht
        have h3 : f (pt (t : ℂ)) ∈ bank f s := ⟨_, ⟨t, h, rfl⟩, rfl⟩
        cases s; exacts [Or.inl h3, Or.inr h3]
  refine ⟨f, hf, sL.antisymm fun w hw => ?_, sR.antisymm fun w hw => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (arc_split hL hpL hne).1 hw
    exact (back w (hfr ▸ Or.inl h1) h2 h3).resolve_right fun h => disjoint_left.1 hdis hw (sR h)
  · obtain ⟨h1, h2, h3⟩ := (arc_split hR hpR hne).1 hw
    exact (back w (hfr ▸ Or.inr h1) h2 h3).resolve_left fun h => disjoint_left.1 hdis (sL h) hw

end IGBlueprint.Lib.N47_2Fin
