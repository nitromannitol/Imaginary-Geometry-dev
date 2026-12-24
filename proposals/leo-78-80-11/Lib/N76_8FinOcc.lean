import IGBlueprint.Lib.N76_8FinChd

/-!
# Node 76.8: the region between the reversed walls

`occ_between`: the chart of the one lens, exchanged, is a chart of the region between the two lines. `packed_uniq`: the packed line determines the
line up to a change of time. `hi_uniq`: the two packed lines determine the law of the chord between them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N48_4Fin (Str Chd exch_closure)
open IGBlueprint.Lib.N74_3Fin (crl fr tl crl_prob crl_half fr_half meas_fr)
open IGBlueprint.Lib.N77_2Fin (E nS ng bij_exchange inv_memH)

variable {K : ℝ} {a c a' c' : Passage} {l l' : Lens}

/-- The closed gap. -/
theorem Gap.closure_room (G : Gap a c l) : closure l.room = pt '' Adm a.pos c.pos := by
  have hr := G.room
  obtain ⟨e0,e1⟩ := N46_3Fin.ends_full G.str G.apart G.inc
  have hv := G.inc.1
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ ((N42_4Fin.isCompact_adm G.str.la G.str.lc).image OnePoint.continuous_coe).isClosed
    rw [hr,←N46_3Fin.packed_adm G.str.la G.str.lc]
    exact fun x ⟨z,hz,e⟩ => .inr (.inr ⟨z,⟨subset_closure hz.1,subset_closure hz.2⟩,e⟩)
  · rw [←N46_3Fin.packed_adm G.str.la G.str.lc]
    rintro _ (rfl | rfl | ⟨z,hz,rfl⟩)
    · rw [←e0]
      exact hv.2.2.2.1.mapsTo (by simpa [realPt] using N9_8.realPt_mem_closure_half 0)
    · rw [←e1]
      exact hv.2.2.2.1.mapsTo (N1_2.onAxis_mem_closure_half N1_2.onAxis_pole)
    · rw [hr]
      exact image_closure_subset_closure_image N46_3Fin.pack_cont (mem_image_of_mem _ (N46_3Fin.closed_sub G.str.la G.str.lc G.apart hz))

/-- **The boundary of the gap.** -/
theorem Gap.frontier_room (G : Gap a c l) : frontier l.room = a.packedLine.trace ∪ c.packedLine.trace := by
  have h1 := N46_3Fin.frontier_adm G.str.la G.str.lc G.str.h1
  refine Subset.antisymm ?_ ?_
  · rw [G.room_open.frontier_eq,G.closure_room]
    rintro _ ⟨⟨w,hw,rfl⟩,hn⟩
    rw [packed_trace G.str.la,packed_trace G.str.lc]
    rcases hw.1 with h | rfl | rfl
    · obtain ⟨z,rfl⟩ : w ∈ range pk := by rw [range_pk]; exact h
      have b1 : z ∉ upSet c.pos := fun h => hw.2.1 ⟨z,h,rfl⟩
      have b2 : z ∉ downSet a.pos := fun h => hw.2.2 ⟨z,h,rfl⟩
      by_cases b3 : z ∈ upSet a.pos
      · by_cases b4 : z ∈ downSet c.pos
        · exact absurd (by rw [G.room]; exact ⟨z,⟨b3,b4⟩,rfl⟩) hn
        · right
          have h2 : pk z ∈ lineArc c.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ (mem_range_of_notMem G.str.lc b1 b4)
          exact mem_image_of_mem _ (image_mono Ioo_subset_Icc_self h2)
      · left
        have h2 : pk z ∈ lineArc a.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ (mem_range_of_notMem G.str.la b3 b2)
        exact mem_image_of_mem _ (image_mono Ioo_subset_Icc_self h2)
    · exact .inl (mem_image_of_mem _ ⟨1,⟨zero_le_one,le_rfl⟩,lineArc_one⟩)
    · exact .inl (mem_image_of_mem _ ⟨0,⟨le_rfl,zero_le_one⟩,lineArc_zero⟩)
  · rw [←h1,←G.closure_room]; exact frontier_closure_subset

/-- **The exchanged chart of the one lens** is a chart of the region between the lines, with the ends in the order of the statement. -/
theorem occ_between (G : Gap a c l) : occupiedBetween (l.chart ∘ exchange) a.packedLine c.packedLine := by
  obtain ⟨e0,e1⟩ := N46_3Fin.ends_full G.str G.apart G.inc
  obtain ⟨⟨hH,hU,hbij,hcont,hdiff⟩,h2,h3,h4,-⟩ := G.inc.1
  have mh := N17_2Raw.mapsTo_exchange_half
  have e2 : exchange pole = pt 0 := by rw [←N17_2Ends.exchange_pt_zero,N3_2.exchange_exchange]
  have hon : pt '' (unpack '' l.room) = onSphere l.dom := by
    show pt '' (unpack '' (packed '' points l.dom)) = pt '' points l.dom
    rw [image_image unpack packed]
    simp only [unpack_packed,image_id']
  refine ⟨l.room,G.frontier_room,?_,?_,?_,h4.comp (bij_exchange fun _ hx => exch_closure hx),lch_cont G.inc⟩
  · rw [(packed_ends G.str.la).2,←e1]
    show l.chart (exchange (pt 0)) = _
    rw [N17_2Ends.exchange_pt_zero]; rfl
  · rw [(packed_ends G.str.la).1,←e0]
    show l.chart (exchange pole) = _
    rw [e2]; rfl
  · rw [hon]
    refine ⟨hH,hU,hbij.comp (bij_exchange mh),hcont.comp N17_2Rev.continuous_exchange.continuousOn mh,?_⟩
    rintro z ⟨z',hz',e⟩ -
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h0 := (N36_2Fin.H_sub hz').2
    have h6 : DifferentiableAt ℂ l.liftMap (-z'⁻¹) := hdiff _ ⟨_,inv_memH hz',rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : localCoord (pt ∘ unpack ∘ l.chart ∘ exchange) =ᶠ[𝓝 z'] fun w => l.liftMap (-w⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
      show unpack (l.chart (exchange (pt w))) = _
      rw [N6_3.exchange_pt (N36_2Fin.H_sub hw).2]; rfl
    have h8 : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z' := (differentiableAt_inv h0).neg
    have h9 : DifferentiableAt ℂ (fun w => l.liftMap (-w⁻¹)) z' := DifferentiableAt.comp (g := l.liftMap) z' h6 h8
    exact h9.congr_of_eventuallyEq h7

/-! ### Uniqueness -/

theorem range_deck_zero {f : ℝ → ℂ} (hf : ProperLine f) {n : ℤ} (h : range (deck n ∘ f) = range f) : n = 0 := by
  by_contra hn
  have h1 : ∀ k : ℕ, deck (n*k) (f 0) ∈ range f := fun k => by
    induction k with
    | zero => exact ⟨0,by simp [deck]⟩
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      rw [←h]
      refine ⟨t,?_⟩
      show deck n (f t) = _
      rw [ht]; unfold deck; push_cast; ring
  obtain ⟨A,hA⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (f 0).re)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop (f 0).re)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn hf.cont.continuousOn
  have h2 : ∀ k : ℕ, fullTurn*(k:ℝ) ≤ M + ‖f 0‖ := fun k => by
    obtain ⟨t,ht⟩ := h1 k
    have hr : (f t).re = (f 0).re := by rw [ht]; simp [deck]
    have ht' : t ∈ Icc A B := by
      constructor
      · by_contra! hc; exact (hA t hc.le).ne hr
      · by_contra! hc; exact (hB t hc.le).ne' hr
    have h3 := hM t ht'
    have hp : 0 < fullTurn := by unfold fullTurn; positivity
    have h4 : f t - f 0 = ((fullTurn*(n*k) : ℝ) : ℂ)*Complex.I := by rw [ht]; unfold deck; push_cast; ring
    have h5 : ‖f t - f 0‖ = fullTurn*(|(n:ℝ)| * k) := by
      rw [h4,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp,Nat.abs_cast]
    have h6 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h7 := norm_sub_le (f t) (f 0)
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    calc fullTurn*(k:ℝ) ≤ fullTurn*(|(n:ℝ)| * k) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hk h6) hp.le
      _ ≤ _ := by rw [←h5]; linarith
  have hp : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((M+‖f 0‖)/fullTurn)
  rw [div_lt_iff₀ hp] at hk
  linarith [h2 k]

/-- **The packed line determines the line.** -/
theorem packed_uniq (ha : a.line) (ha' : a'.line) (h : a.packedLine = a'.packedLine) : ∃ o : ℝ ≃o ℝ, a'.pos = a.pos ∘ o := by
  have pa := (N48_4Fin.line_iff.1 ha).2
  have pa' := (N48_4Fin.line_iff.1 ha').2
  obtain ⟨n,o,e⟩ := N77_2Fin.lift_unique (A := a.packedLine.map expPacked) ⟨ha,rfl⟩ ⟨ha',by rw [h]⟩
  have hr : ∀ {f g : ℝ → ℂ}, lineArc f '' Icc 0 1 = lineArc g '' Icc 0 1 → range f ⊆ range g := fun {f g} he => by
    rintro _ ⟨t,rfl⟩
    have h1 : pk (f t) ∈ lineArc g '' Icc 0 1 := by
      rw [←he]
      exact image_mono Ioo_subset_Icc_self (by rw [lineArc_range]; exact ⟨_,⟨t,rfl⟩,rfl⟩)
    obtain ⟨s,hs,e⟩ := h1
    have h2 : s ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hs (e ▸ pk_mem _)
    rw [lineArc_mid h2] at e
    exact ⟨_,pk_injective e⟩
  have h1 := congrArg Curve.trace h
  rw [packed_trace pa,packed_trace pa'] at h1
  have h2 := OnePoint.coe_injective.image_injective h1
  have h3 : range (deck n ∘ a.pos) = range a.pos := by
    have h4 : range a'.pos = range (deck n ∘ a.pos) := by rw [e,←Function.comp_assoc,N77_2Fin.range_time]
    rw [←h4]; exact (hr h2.symm).antisymm (hr h2)
  obtain rfl := range_deck_zero pa h3
  exact ⟨o,by rw [e,←Function.comp_assoc,deck_zero_comp]⟩

/-- **The law of the unweighted chord between two packed lines.** -/
def Hi (K : ℝ) (z : Curve × Curve) (ν : Measure Curve) : Prop :=
  ∃ a c l, Gap a c l ∧ z = (a.packedLine,c.packedLine) ∧ ν = (bar K).map (lch l)

/-- **The two lines determine this law.** -/
theorem hi_uniq (hK : 0 < K) {z : Curve × Curve} {ν ν' : Measure Curve} (h : Hi K z ν) (h' : Hi K z ν') : ν = ν' := by
  obtain ⟨a,c,l,G,rfl,rfl⟩ := h
  obtain ⟨a',c',l',G',e,rfl⟩ := h'
  obtain ⟨o,ea⟩ := packed_uniq G.la G'.la (congrArg Prod.fst e)
  obtain ⟨o',ec⟩ := packed_uniq G.lc G'.lc (congrArg Prod.snd e)
  have h1 : l.incident a' c' := N77_2Fin.incident_time G.str.la G.str.lc o o' ea ec G.inc
  have hd : points l.dom = points l'.dom := by
    rw [N46_3Fin.dom_full G.conn G.inc,N46_3Fin.dom_full G'.conn G'.inc,N74_3Fin.gap_time o o' ea ec]
  have h2 := N74_3Fin.chart_same G'.str h1 G.scl G'.inc G'.scl hd
  refine Measure.map_congr ((bar_half hK).mono fun b hb => N1_2.ofFun_congr fun t ht => ?_)
  exact h2 (fr_half hb t ht)

/-- **The form of the statement.** -/
theorem hi_occ {z : Curve × Curve} {ν : Measure Curve} (h : Hi K z ν) : ∃ f, occupiedBetween f z.1 z.2 ∧ ν = inChart f (chordal K .bare) := by
  obtain ⟨a,c,l,G,rfl,rfl⟩ := h
  exact ⟨_,occ_between G,rfl⟩

end IGBlueprint.Lib.N76_8Fin
