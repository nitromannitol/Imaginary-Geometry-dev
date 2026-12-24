import IGBlueprint.Lib.N11_4TrimAltParts
import IGBlueprint.Lib.N11_4TrimTails
import IGBlueprint.Lib.N11_4TrimCut
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N11_4ArcMiss

/-!
# 11.4, the region of the alternative chord: what lies behind the cuts

The tails of the flanks beyond the gates of an end, and everything which is added at that end to close
up the trimmed flanks, lie in the hull of that end.
-/

noncomputable section
open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2
  IGBlueprint.Lib.N11_4Tfg

/-- The end, turned to zero: a point of small norm lies in the closure of the levels near the end. -/
theorem turn_mem_closure_near (e : End) (d : ℝ) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-d)) :
    e.turn (pt w) ∈ closure (e.near d) := by
  have tt : ∀ z, e.turn (e.turn z) = z := fun z => by
    cases e
    · rw [turn_bottom]; rfl
    · rw [turn_top]; exact N3_2.exchange_exchange z
  set f : ℝ → Sph := fun s => e.turn (pt ((s : ℂ) * w)) with hf
  have hfc : Continuous f :=
    (turn_cont e).comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul_const w))
  have h1 : f 1 = e.turn (pt w) := by simp [hf]
  have ht : Tendsto f (𝓝[<] 1) (𝓝 (e.turn (pt w))) :=
    h1 ▸ hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with s hs hs0
  change low (-d) (e.turn (f s))
  rw [hf]
  dsimp only
  rw [tt]
  by_cases h0 : (s : ℂ) * w = 0
  · exact Or.inl (by rw [h0])
  refine Or.inr ⟨pt_ne_pole _, ?_⟩
  change Real.log ‖(s : ℂ) * w‖ < -d
  have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
  have hlt : ‖(s : ℂ) * w‖ < Real.exp (-d) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs0)]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_left (norm_pos_iff.2 hw0) hs) hw
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 hlt

/-- A point of the turned level circle. -/
theorem of_mem_level {e : End} {d : ℝ} {z : Sph} (h : z ∈ extendedLevel e d) :
    ∃ w : ℂ, e.turn z = pt w ∧ ‖w‖ = Real.exp (-d) := by
  have h' := (circle_turn e d z).1 h
  have key : ∀ q : Sph, q ∈ atLevel (-d) → ∃ w : ℂ, q = pt w ∧ ‖w‖ = Real.exp (-d) := by
    intro q hq
    induction q using OnePoint.rec with
    | infty =>
      refine absurd (hq.1 ?_) id
      exact Or.inl rfl
    | coe w =>
      refine ⟨w, rfl, ?_⟩
      have hw : w ≠ 0 := by
        rintro rfl
        exact hq.2 (Or.inl rfl)
      have h0 : pt w ≠ pt 0 := fun k => hw (OnePoint.coe_injective k)
      have h1 : ¬ (-d) < level (pt w) := fun k => hq.1 (Or.inr ⟨h0, k⟩)
      have h2 : ¬ level (pt w) < -d := fun k => hq.2 (Or.inr ⟨pt_ne_pole w, k⟩)
      have h3 : Real.log ‖w‖ = -d := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      rw [← h3, Real.exp_log (norm_pos_iff.2 hw)]
  exact key _ h'

theorem mem_level_of {e : End} {d : ℝ} {z : Sph} {w : ℂ} (h : e.turn z = pt w)
    (hw : ‖w‖ = Real.exp (-d)) : z ∈ extendedLevel e d := by
  refine (circle_turn e d z).2 ?_
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    exact (Real.exp_pos _).ne hw
  have hl : level (pt w) = -d := by
    change Real.log ‖w‖ = -d
    rw [hw, Real.log_exp]
  rw [h]
  refine ⟨?_, ?_⟩
  · rintro (k | ⟨-, k⟩)
    · exact pt_ne_pole w k
    · rw [hl] at k; exact lt_irrefl _ k
  · rintro (k | ⟨-, k⟩)
    · exact hw0 (OnePoint.coe_injective k)
    · rw [hl] at k; exact lt_irrefl _ k

/-- The reversed curve reaches `Z` first where the curve leaves it last. -/
theorem rev_first_of_last {b : Curve} (hb : b.Simple) {Z : Set Sph} (hZ : IsClosed Z) {l : ℝ}
    (hl : l ∈ unitInterval) (hit : b.run l ∈ Z) (last : ∀ u ∈ Ioc l 1, b.run u ∉ Z) :
    b.rev.run (b.rev.firstTime Z) = b.run l ∧
      ∀ s ∈ Icc (b.rev.firstTime Z) 1, ∃ u ∈ Icc 0 l, b.rev.run s = b.run u := by
  obtain ⟨ψ, hψ, -, hrun⟩ := rev_clock hb
  have hl' : (1 - l) ∈ unitInterval := ⟨sub_nonneg.2 hl.2, sub_le_self _ hl.1⟩
  obtain ⟨s, hs, es⟩ : ∃ s ∈ unitInterval, ψ s = 1 - l := by
    have h := intermediate_value_Icc zero_le_one hψ.cont
    rw [hψ.zero, hψ.one] at h
    exact h hl'
  have hsl : b.rev.run s = b.run l := by rw [hrun s hs, es, sub_sub_cancel]
  set τ := b.rev.firstTime Z with hτ
  have τI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have hm : (b.rev.trace ∩ Z).Nonempty := ⟨_, ⟨s, hs, rfl⟩, hsl ▸ hit⟩
  have hτZ : b.rev.run τ ∈ Z := run_firstTime_closed hZ hm
  have τs : τ ≤ s := by
    refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨hs, hsl ▸ hit⟩)
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1
  have le_l : ∀ t ∈ Icc τ 1, 1 - ψ t ≤ 1 - ψ τ := fun t ht =>
    sub_le_sub_left (hψ.mono.monotoneOn τI ⟨τI.1.trans ht.1, ht.2⟩ ht.1) _
  have hge : l ≤ 1 - ψ τ := by
    have := hψ.mono.monotoneOn τI hs τs
    rw [es] at this
    linarith
  have heq : 1 - ψ τ = l := by
    refine le_antisymm (not_lt.1 fun h => ?_) hge
    refine last (1 - ψ τ) ⟨h, sub_le_self _ (hψ.maps τI).1⟩ ?_
    rw [← hrun τ τI]
    exact hτZ
  refine ⟨by rw [hrun τ τI, heq], fun t ht => ?_⟩
  have tI : t ∈ unitInterval := ⟨τI.1.trans ht.1, ht.2⟩
  exact ⟨1 - ψ t, ⟨sub_nonneg.2 (hψ.maps tI).2, heq ▸ le_l t ht⟩, hrun t tI⟩

/-- The cut of a simple curve at the last visit of `Z`, seen from the end. -/
theorem cutTo_of_last {c : Curve} (hs : c.Simple) (e : End) {Z : Set Sph} (hZ : IsClosed Z) {θ : ℝ}
    (h : LastIn (e.outward c) Z θ) :
    (c.cutTo e Z).finish = (e.outward c).run θ ∧
      (c.cutTo e Z).trace ⊆ (e.outward c).run '' Icc 0 θ := by
  have ha : (e.outward c).Simple := by
    unfold End.outward
    split
    · exact hs
    · exact N14_1.simple_rev hs
  set a := e.outward c with had
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self h.mem
  have hb : a.rev.Simple := N14_1.simple_rev ha
  obtain ⟨h1, h2⟩ := rev_first_of_last ha hZ θI h.hit h.out
  set τ := a.rev.firstTime Z with hτ
  have τI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have e1 : c.cutTo e Z = (a.rev.part τ 1).rev := by
    show (a.rev.after (a.rev.through Z)).rev = _
    rw [N14_1.after_through_simple hb Z]
  rw [e1]
  refine ⟨?_, ?_⟩
  · calc (a.rev.part τ 1).rev.finish = (a.rev.part τ 1).start := Lib.N1_1J.part_finish _ 1 0
      _ = a.rev.run τ := Lib.N1_1J.part_start _ _ _
      _ = a.run θ := h1
  · rw [N14_1.trace_rev_eq, N15_1.trace_part a.rev τI.1 τI.2 le_rfl]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, eu⟩ := h2 s hs
    exact ⟨u, hu, eu.symm⟩

/-- A point of the box, moved to the height `d`, is not deeper than `d + L / 2`. -/
theorem gate_norm {A : ArcLabel} {L : ℝ} (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2))
    (e : End) (d : ℝ) {q : Sph} (hq : q ∈ A.B.area) :
    ∃ w : ℂ, e.turn (dilation (Real.exp (e.sign * d)) q) = pt w ∧ Real.exp (-d - L / 2) ≤ ‖w‖ := by
  have hd := depth_box e hB ha hq
  obtain ⟨v, hv, rfl⟩ := hB.2.2 hq
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hv
  have key : ∀ v₀ : ℂ, v₀ ≠ 0 → -(L / 2) ≤ Real.log ‖v₀‖ →
      Real.exp (-d - L / 2) ≤ ‖(Real.exp (-d) : ℂ) * v₀‖ := by
    intro v₀ h0 hl
    have h1 : Real.exp (-(L / 2)) ≤ ‖v₀‖ := by
      rw [← Real.exp_log (norm_pos_iff.2 h0)]
      exact Real.exp_le_exp.2 hl
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg,
      Real.exp_add]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [turn_dil]
  cases e
  · refine ⟨_, by rw [turn_bottom]; rfl, key v hv0 ?_⟩
    have h : (-1) * Real.log ‖v‖ ≤ L / 2 := hd.2
    linarith
  · refine ⟨_, by rw [turn_top, exch_pt hv0]; rfl, key _ (neg_ne_zero.2 (inv_ne_zero hv0)) ?_⟩
    have h : -(L / 2) ≤ 1 * Real.log ‖v‖ := hd.1
    have h' : (1 : ℝ) * Real.log ‖v‖ ≤ L / 2 := hd.2
    rw [norm_neg, norm_inv, Real.log_inv]
    linarith

/-- Under a label the flank is cut, at its gate, at a point of the middle of the gate. -/
theorem used_cut {A : ArcLabel} (hB : A.B.valid) {e : End} {d : ℝ} {c : Curve}
    (hc : halfChord c) (hs : c.Simple) (h : Uses A e (zoomEnd e d c)) :
    ∃ θ y, LastIn (e.outward c) (A.gate e d) θ ∧ |y| < 1 ∧
      (e.outward c).run θ = dilation (Real.exp (e.sign * d)) (A.B.F ⟨0, y⟩) := by
  set δ : SphereMap := dilation (Real.exp (-(e.sign * d))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have back : ∀ z, dilation (Real.exp (e.sign * d)) (δ z) = z := fun z => dil_cancel _ z
  have forth : ∀ z, δ (dilation (Real.exp (e.sign * d)) z) = z := fun z => dil_cancel' _ z
  have δi : Function.Injective δ := fun p q h => by rw [← back p, ← back q, h]
  have hrev : ∀ x : Curve, (x.map δ).rev = x.rev.map δ := fun x =>
    N3_2.rev_map isCompact_univ (subset_univ _) δc.continuousOn
  have hout : e.outward (zoomEnd e d c) = (e.outward c).map δ := by
    show e.outward (c.map δ) = _
    unfold End.outward
    split
    · rfl
    · exact hrev c
  have hA : (e.outward c).Simple := (outward_facts hs hc e).1
  set a := e.outward c with had
  obtain ⟨κ, hκ, haδ, hrun⟩ := map_clock hA δc δi
  rw [← hout] at haδ hrun
  set a' := e.outward (zoomEnd e d c) with ha'
  have hκI : ∀ u ∈ unitInterval, κ u ∈ unitInterval := fun u hu => hκ.maps hu
  have end0 : ∀ u : ℝ, e.turn (a.run u) = pt 0 ∨ e.turn (a.run u) = pole → a'.run u ∈ half →
      (κ u = u) → u ∈ unitInterval → False := by
    intro u hz hh hk hu
    rw [hrun u hu, hk] at hh
    refine end_not_half e hz ?_
    obtain ⟨w, hw, e'⟩ := hh
    have : a.run u = pt ((Real.exp (e.sign * d) : ℂ) * w) := by
      rw [← back (a.run u), ← e']
      rfl
    rw [this]
    exact ⟨_, (show 0 < ((Real.exp (e.sign * d) : ℂ) * w).im by
      rw [Complex.im_ofReal_mul]; exact mul_pos (Real.exp_pos _) hw), rfl⟩
  have h0 : a'.run 0 ∉ half := fun hh =>
    end0 0 (Or.inl (outward_facts hs hc e).2.1) hh hκ.zero unitInterval.zero_mem
  have h1 : a'.run 1 ∉ half := fun hh =>
    end0 1 (Or.inr (outward_facts hs hc e).2.2) hh hκ.one unitInterval.one_mem
  have hp : A.B.passes a' := h.2.2.1
  obtain ⟨l, hlast, -⟩ := passes_last hB haδ h0 h1 hp
  have lI : l ∈ unitInterval := Ioo_subset_Icc_self hlast.mem
  -- the crossing starts at the last visit
  obtain ⟨-, hac, -, hdis⟩ := hp
  have vc : IsClosed A.B.v := (line_compact hB).isClosed
  set σ := a'.firstTime A.B.w with hσ
  have σI : σ ∈ unitInterval := N15_3G1Cut.firstTime_mem a' A.B.w
  have hf : A.B.fromW a' = a'.part σ 1 := by
    show a'.after (a'.part 0 σ) = _
    exact after_of_simple haδ σI
  have out : ∀ u ∈ Icc σ 1, a'.run u ∉ A.B.v := by
    intro u hu hv
    rw [hf] at hdis
    refine hdis.le_bot ⟨?_, hv⟩
    rw [N15_1.trace_part a' σI.1 σI.2 le_rfl]
    exact ⟨u, hu, rfl⟩
  have lσ : l < σ := not_le.1 fun k => out l ⟨k, lI.2⟩ hlast.hit
  have σ0 : 0 < σ := hlast.mem.1.trans lσ
  obtain ⟨α, hα, a0, a1⟩ := along_part haδ unitInterval.zero_mem σI σ0
  set b := a'.part 0 σ with hb
  have hbs : b.Simple := by
    intro u hu v hv e'
    rw [hα.run u hu, hα.run v hv] at e'
    exact hα.mono.injOn hu hv (haδ (hα.maps u hu) (hα.maps v hv) e')
  obtain ⟨θ, hθ, eθ⟩ : ∃ θ ∈ unitInterval, α θ = l := by
    have k := intermediate_value_Icc zero_le_one hα.cont
    rw [a0, a1] at k
    exact k ⟨lI.1, lσ.le⟩
  have hbθ : b.run θ = a'.run l := by rw [hα.run θ hθ, eθ]
  have hbl : ∀ u ∈ Ioc θ 1, b.run u ∉ A.B.v := by
    intro u hu
    have uI : u ∈ unitInterval := ⟨hθ.1.trans hu.1.le, hu.2⟩
    rw [hα.run u uI]
    exact hlast.out (α u) ⟨eθ ▸ hα.mono hθ uI hu.1, (hα.maps u uI).2⟩
  have hst : (A.B.crossing a').start = a'.run l := by
    have k := (rev_first_of_last hbs vc hθ (hbθ ▸ hlast.hit) hbl).1
    have e2 : (A.B.crossing a').start = b.rev.run (b.rev.firstTime A.B.v) := by
      show (b.rev.through A.B.v).rev.start = _
      calc (b.rev.through A.B.v).rev.start = (b.rev.through A.B.v).finish :=
            Lib.N1_1J.part_start _ 1 0
        _ = _ := Lib.N1_1J.part_finish _ _ _
    rw [e2, k, hbθ]
  obtain ⟨z, ⟨⟨hzf, hz1⟩, -⟩, ez⟩ := hac.2.2.2.1 (show (A.B.crossing a').start ∈
    (A.B.crossing a').trace from ⟨0, unitInterval.zero_mem, rfl⟩)
  obtain ⟨z', ⟨hz'f, hz'0⟩, ez'⟩ := hst ▸ hlast.hit
  have ezz : z = z' := hB.2.1 hzf hz'f (by rw [ez, ez', hst])
  have hz0 : z = ⟨0, z.im⟩ := Complex.ext (by rw [ezz]; exact hz'0) rfl
  have hF : A.B.F ⟨0, z.im⟩ = a'.run l := by rw [← hz0, ez, hst]
  have hm : a'.run l = δ (a.run (κ l)) := hrun l lI
  refine ⟨κ l, z.im, ⟨?_, ?_, ?_⟩, hz1, ?_⟩
  · have k0 := hκ.mono unitInterval.zero_mem lI hlast.mem.1
    have k1 := hκ.mono lI unitInterval.one_mem hlast.mem.2
    rw [hκ.zero] at k0
    rw [hκ.one] at k1
    exact ⟨k0, k1⟩
  · refine ⟨_, hm ▸ hlast.hit, back _⟩
  · intro u hu hv
    obtain ⟨s, hs', es⟩ : ∃ s ∈ unitInterval, κ s = u := by
      have k := intermediate_value_Icc zero_le_one hκ.cont
      rw [hκ.zero, hκ.one] at k
      exact k ⟨(hκI l lI).1.trans hu.1.le, hu.2⟩
    have hls : l < s := (hκ.mono.lt_iff_lt lI hs').1 (es ▸ hu.1)
    refine hlast.out s ⟨hls, hs'.2⟩ ?_
    obtain ⟨q, hq, eq⟩ := hv
    rw [hrun s hs', es, ← eq, forth]
    exact hq
  · rw [hF, hm, back]

/-- The tail of a flank beyond the cut of the first gates lies in the hull. -/
theorem tail_hull {J : Junction} (hJ : J.OK) {κ : Shape} (hB : FlankBoxes J κ) {D h : ℝ}
    (hh : h ≤ J.deep D) {t : Side} {c : Curve} (hc : halfChord c) (hs : c.Simple)
    (f : J.flankOK (J.flank κ t) t D h c) :
    (c.cutTo J.e (cutOf J κ t D)).trace ⊆ hull J κ D := by
  have hbeh : (c.cutTo J.e (cutOf J κ t D)).trace ⊆ behind J κ t D →
      (c.cutTo J.e (cutOf J κ t D)).trace ⊆ hull J κ D := fun k p hp =>
    Or.inr (mem_iUnion.2 ⟨t, k hp⟩)
  refine hbeh ?_
  unfold behind cutOf
  rcases hP : J.flank κ t with _ | P
  swap
  · rw [hP] at f
    intro p hp
    obtain ⟨q, hq, rfl⟩ := tail_label (hB t P hP) hc hs f.1 hp
    exact ⟨q, Or.inr hq, rfl⟩
  rw [hP] at f
  change c.trace ∩ J.e.near (h - 20 * J.L) ⊆ closure t.physicalRay at f
  set d := J.deep D with hd
  set a := J.e.outward c with had
  obtain ⟨ha, a0, a1⟩ := outward_facts hs hc J.e
  have hZ : IsClosed (extendedLevel J.e d) := circle_closed _
  have hm : ∃ u ∈ unitInterval, a.run u ∈ extendedLevel J.e d := meets_circle a0 a1 d
  have off : ∀ z : Sph, (J.e.turn z = pt 0 ∨ J.e.turn z = pole) → z ∉ extendedLevel J.e d := by
    intro z hz hm'
    obtain ⟨w, ew, hw⟩ := of_mem_level hm'
    rcases hz with hz | hz
    · rw [ew] at hz
      rw [OnePoint.coe_injective hz, norm_zero] at hw
      exact (Real.exp_pos _).ne hw
    · rw [ew] at hz
      exact pt_ne_pole w hz
  obtain ⟨θ, hθ⟩ := exists_lastIn hZ hm (off _ (Or.inl a0)) (off _ (Or.inr a1))
  refine (cutTo_of_last hs J.e hZ hθ).2.trans ?_
  rintro _ ⟨u, hu, rfl⟩
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  have tr : a.trace = c.trace := by
    rw [had]
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq c
  set g : ℝ → ℝ := fun v => ‖value (turned J.e c v)‖ with hg
  have np : ∀ v ∈ unitInterval, v < 1 → turned J.e c v ≠ pole := fun v hv h1 k =>
    h1.ne (turned_inj hs hc J.e hv unitInterval.one_mem (k.trans a1.symm))
  have ept : ∀ v ∈ unitInterval, v < 1 → turned J.e c v = pt (value (turned J.e c v)) := by
    intro v hv h1
    have k := np v hv h1
    revert k
    induction turned J.e c v using OnePoint.rec with
    | infty => exact fun k => absurd rfl k
    | coe w => exact fun _ => rfl
  have gc : ContinuousOn g (Icc 0 θ) := by
    refine (ContinuousOn.norm ?_)
    intro v hv
    have vI : v ∈ unitInterval := ⟨hv.1, hv.2.trans θI.2⟩
    have v1 : v < 1 := hv.2.trans_lt hθ.mem.2
    have hcont : ContinuousOn (turned J.e c) (Icc 0 θ) :=
      (turn_cont J.e).comp_continuousOn
        ((N1_2.continuousOn_run a).mono (Icc_subset_Icc_right θI.2))
    have hva : ContinuousAt value (turned J.e c v) := by
      rw [ept v vI v1]
      exact N1_1.continuousAt_value _
    exact hva.comp_continuousWithinAt (hcont v hv)
  have g0 : g 0 = 0 := by
    have : turned J.e c 0 = pt 0 := a0
    rw [hg]
    dsimp only
    rw [this]
    exact norm_zero
  have gθ : g θ = Real.exp (-d) := by
    obtain ⟨w, ew, hw⟩ := of_mem_level hθ.hit
    change ‖value (J.e.turn (a.run θ))‖ = _
    rw [ew]
    exact hw
  set R : ℝ := Real.exp (-(h - 20 * J.L)) with hR
  have rR : Real.exp (-d) < R := by
    refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
    have := hJ.pos
    linarith
  obtain ⟨s', hs', hray⟩ := turned_ray hs hc J.e t
  have onray : ∀ v ∈ unitInterval, v < 1 → g v < R → a.run v ∈ closure t.physicalRay := by
    intro v vI v1 hv
    refine f ⟨tr ▸ ⟨v, vI, rfl⟩, ?_⟩
    change low (-(h - 20 * J.L)) (turned J.e c v)
    rw [ept v vI v1]
    by_cases h0 : value (turned J.e c v) = 0
    · exact Or.inl (by rw [h0])
    refine Or.inr ⟨pt_ne_pole _, ?_⟩
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 hv
  have ginj : ∀ v ∈ unitInterval, v < 1 → ∀ w ∈ unitInterval, w < 1 → g v < R → g w = g v →
      w = v := by
    intro v vI v1 w wI w1 hv e'
    obtain ⟨y1, e1, p1⟩ := hray v vI v1 (onray v vI v1 hv)
    obtain ⟨y2, e2, p2⟩ := hray w wI w1 (onray w wI w1 (e' ▸ hv))
    have hy : |y2| = |y1| := by
      have k1 : g v = |y1| := by
        change ‖value (turned J.e c v)‖ = _
        rw [e1]
        exact (Complex.norm_real y1).trans (Real.norm_eq_abs _)
      have k2 : g w = |y2| := by
        change ‖value (turned J.e c w)‖ = _
        rw [e2]
        exact (Complex.norm_real y2).trans (Real.norm_eq_abs _)
      rw [← k1, ← k2, e']
    have hy' : y2 = y1 := by
      have habs : ∀ y : ℝ, 0 ≤ s' * y → s' * y = |y| := by
        intro y hy0
        have : |s' * y| = |y| := by
          rcases hs' with k | k <;> rw [k] <;> simp
        rw [← this, abs_of_nonneg hy0]
      have k := (habs y2 p2).trans (hy.trans (habs y1 p1).symm)
      refine mul_left_cancel₀ ?_ k
      rcases hs' with k | k <;> rw [k] <;> norm_num
    exact turned_inj hs hc J.e wI vI (by rw [e1, e2, hy'])
  have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans θI.2⟩
  have u1 : u < 1 := hu.2.trans_lt hθ.mem.2
  have gu : g u ≤ Real.exp (-d) := by
    refine not_lt.1 fun k => ?_
    have uθ : u < θ := lt_of_le_of_ne hu.2 fun e' => by
      rw [e', gθ] at k
      exact lt_irrefl _ k
    obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hu.1 (gc.mono (Icc_subset_Icc_right hu.2))
      (show Real.exp (-d) ∈ Icc (g 0) (g u) from ⟨by rw [g0]; exact (Real.exp_pos _).le, k.le⟩)
    have wI : w ∈ unitInterval := ⟨hw.1, hw.2.trans uI.2⟩
    have w1 : w < 1 := hw.2.trans_lt u1
    have := ginj w wI w1 θ θI hθ.mem.2 (ew ▸ rR) (gθ.trans ew.symm)
    rw [this] at uθ
    exact absurd hw.2 (not_le.2 uθ)
  refine ⟨onray u uI u1 (gu.trans_lt rR), ?_⟩
  have k := turn_mem_closure_near J.e d (w := value (turned J.e c u)) gu
  rw [← ept u uI u1] at k
  have tt : J.e.turn (turned J.e c u) = a.run u := by
    change J.e.turn (J.e.turn (a.run u)) = a.run u
    cases J.e
    · rw [turn_bottom]; rfl
    · rw [turn_top]; exact N3_2.exchange_exchange _
  rwa [tt] at k

/-- What is added to close up a trimmed flank lies in the hull. -/
theorem closing_hull {J : Junction} (hJ : J.OK) {κ : Shape} (hB : FlankBoxes J κ) {t : Side}
    (har : ∀ P, J.flank κ t = some P → P.X.B.area ⊆ band 0 (J.L / 2) ∧ 0 ≤ P.off)
    {c₀ c' c : Curve} {D₀ H D H' : ℝ}
    (hc₀ : halfChord c₀) (hs₀ : c₀.Simple) (f₀ : J.flankOK (J.flank κ t) t D₀ H c₀)
    (hc' : halfChord c') (hs' : c'.Simple) (f : J.flankOK (J.flank κ t) t D H' c')
    (hcp : cutPoint J.e c = (c'.cutTo J.e (cutOf J κ t D)).finish) :
    closing J κ c₀ D₀ D t c ⊆ hull J κ D := by
  have hL := hJ.pos
  unfold closing
  rcases hP : J.flank κ t with _ | P
  · exact empty_subset _
  dsimp only
  obtain ⟨harea, hoff⟩ := har P hP
  have hPB : P.X.B.valid := hB t P hP
  have hcut : ∀ D' : ℝ, cutOf J κ t D' = P.X.gate J.e (D' + P.off) := fun D' => by
    unfold cutOf; rw [hP]
  have hbeh : behind J κ t D = dilation (Real.exp (J.e.sign * (D + P.off))) ''
      (P.X.B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} ∪
        closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace)) := by
    unfold behind; rw [hP]
  have inbeh : behind J κ t D ⊆ hull J κ D := fun p hp => Or.inr (mem_iUnion.2 ⟨t, hp⟩)
  rw [hcut D₀]
  rw [hcut D] at hcp
  rw [hP] at f₀ f
  set m : Sph → Sph := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
  have mdil : ∀ q : Sph, m (dilation (Real.exp (J.e.sign * (D₀ + P.off))) q)
      = dilation (Real.exp (J.e.sign * (D + P.off))) q := fun q => by
    rw [hm, dil_dil, ← Real.exp_add, ← mul_add]
    congr 3
    ring
  -- the two cut points
  have cp : ∀ (c₁ : Curve) (d : ℝ), halfChord c₁ → c₁.Simple → Uses P.X J.e (zoomEnd J.e d c₁) →
      ∃ y : ℝ, |y| < 1 ∧ (c₁.cutTo J.e (P.X.gate J.e d)).finish
        = dilation (Real.exp (J.e.sign * d)) (P.X.B.F ⟨0, y⟩) := by
    intro c₁ d h1 h2 h3
    obtain ⟨θ, y, hθ, hy, e⟩ := used_cut hPB h1 h2 h3
    exact ⟨y, hy, (cutTo_of_last h2 J.e (isClosed_gate hPB _ _) hθ).1.trans e⟩
  obtain ⟨y₀, hy₀, e₀⟩ := cp c₀ _ hc₀ hs₀ f₀.1
  obtain ⟨y₁, hy₁, e₁⟩ := cp c' _ hc' hs' f.1
  refine union_subset ?_ ?_
  swap
  -- the link along the gate
  · refine Subset.trans ?_ inbeh
    rw [hbeh, hcp, e₁, e₀, mdil]
    have mem : ∀ y : ℝ, |y| ≤ 1 → (⟨0, y⟩ : ℂ) ∈ EndBox.frame := fun y hy =>
      ⟨⟨by norm_num, by norm_num⟩, hy.trans (by norm_num)⟩
    have hgh : ∀ y : ℝ, |y| < 1 → gateHeight P.X.B J.e (D + P.off)
        (dilation (Real.exp (J.e.sign * (D + P.off))) (P.X.B.F ⟨0, y⟩)) = y := by
      intro y hy
      unfold gateHeight
      rw [dil_cancel']
      have hz := mem y hy.le
      have hA : P.X.B.F ⟨0, y⟩ ∈ P.X.B.area := mem_image_of_mem _ hz
      unfold vHeight
      rw [if_pos hA, hPB.2.1.leftInvOn_invFunOn hz]
    rintro _ ⟨u, hu, rfl⟩
    unfold linkPoint
    rw [hgh _ hy₀, hgh _ hy₁]
    refine mem_image_of_mem _ (Or.inl ?_)
    unfold vPoint
    have hv : |(1 - u) * y₀ + u * y₁| ≤ 1 := by
      have a := abs_lt.1 hy₀
      have b := abs_lt.1 hy₁
      have u1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1.le u1,
        mul_le_mul_of_nonneg_left a.2.le u1, mul_le_mul_of_nonneg_left b.1.le hu.1,
        mul_le_mul_of_nonneg_left b.2.le hu.1]
    have hv' := abs_le.1 hv
    have clamp : max (-4) (min 4 ((1 - u) * y₀ + u * y₁)) = (1 - u) * y₀ + u * y₁ := by
      rw [min_eq_right (by linarith [hv'.2]), max_eq_right (by linarith [hv'.1])]
    rw [clamp]
    exact ⟨_, ⟨mem _ hv, rfl, hv⟩, rfl⟩
  -- the tail of the fixed flank
  set a := c₀.cutTo J.e (P.X.gate J.e (D₀ + P.off)) with had
  have htail : a.trace ⊆ dilation (Real.exp (J.e.sign * (D₀ + P.off))) ''
      closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace) := tail_label hPB hc₀ hs₀ f₀.1
  set d' : ℝ := D₀ + P.off + 10 * J.L with hd'
  have hZ : IsClosed (extendedLevel J.e d') := circle_closed _
  have hfar : farTail J κ c₀ D₀ t P = a.rev.through (extendedLevel J.e d') := by
    unfold farTail
    rw [hcut D₀]
  have arsub : a.rev.trace ⊆ a.trace := (N14_1.trace_rev_eq a).le
  have fsub : (farTail J κ c₀ D₀ t P).trace ⊆ a.trace := by
    rw [hfar]
    exact (N30_1Subparts.trace_part_subset le_rfl (N15_3G1Cut.firstTime_mem _ _).1
      (N15_3G1Cut.firstTime_mem _ _).2).trans arsub
  -- the tail reaches the level
  obtain ⟨ha, a0, a1⟩ := outward_facts hs₀ hc₀ J.e
  set b := J.e.outward c₀ with hbd
  obtain ⟨θ, y, hθ, hy, eθ⟩ := used_cut hPB hc₀ hs₀ f₀.1
  rw [← hbd] at hθ eθ
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  have atr : a.trace ⊆ b.run '' Icc 0 θ :=
    (cutTo_of_last hs₀ J.e (isClosed_gate hPB _ _) hθ).2
  have hfin : a.finish = b.run θ := (cutTo_of_last hs₀ J.e (isClosed_gate hPB _ _) hθ).1
  have hstart : a.start = b.start := start_cutTo _ _ _
  have npole : pole ∉ (a.rev.map J.e.turn).trace := by
    rw [N30_2Trace.trace_map _ (turn_cont J.e)]
    rintro ⟨p, hp, k⟩
    obtain ⟨u, hu, rfl⟩ := atr (arsub hp)
    have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans θI.2⟩
    have := turned_inj hs₀ hc₀ J.e uI unitInterval.one_mem (k.trans a1.symm)
    exact (hu.2.trans_lt hθ.mem.2).ne this
  set g : ℝ → ℝ := fun s => ‖value (J.e.turn (a.rev.run s))‖ with hg
  have gc : ContinuousOn g unitInterval := by
    refine ContinuousOn.norm fun s hs => ?_
    have hne : J.e.turn (a.rev.run s) ≠ pole := by
      intro k
      refine npole ?_
      rw [N30_2Trace.trace_map _ (turn_cont J.e)]
      exact ⟨_, ⟨s, hs, rfl⟩, k⟩
    have hva : ContinuousAt value (J.e.turn (a.rev.run s)) := by
      revert hne
      induction J.e.turn (a.rev.run s) using OnePoint.rec with
      | infty => exact fun k => absurd rfl k
      | coe w => exact fun _ => N1_1.continuousAt_value _
    have hc : ContinuousWithinAt (fun s => J.e.turn (a.rev.run s)) unitInterval s :=
      ((turn_cont J.e).comp_continuousOn (N1_2.continuousOn_run a.rev)) s hs
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => J.e.turn (a.rev.run s)) (x := s) hva hc
  have r1 : a.rev.run 1 = b.run 0 := by
    have : a.rev.finish = a.start := Lib.N1_1J.part_finish _ 1 0
    exact this.trans hstart
  have r0 : a.rev.run 0 = b.run θ := by
    have : a.rev.start = a.finish := Lib.N1_1J.part_start _ 1 0
    exact this.trans hfin
  have g1 : g 1 = 0 := by
    rw [hg]
    dsimp only
    rw [r1, a0]
    exact norm_zero
  have g0 : Real.exp (-d') ≤ g 0 := by
    have harea' : P.X.B.F ⟨0, y⟩ ∈ P.X.B.area :=
      mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, hy.le.trans (by norm_num)⟩
    obtain ⟨w, ew, hw⟩ := gate_norm hPB harea J.e (D₀ + P.off) harea'
    rw [hg]
    dsimp only
    rw [r0, eθ, ew]
    refine le_trans (Real.exp_le_exp.2 ?_) hw
    rw [hd']
    linarith
  have hmeet : (a.rev.trace ∩ extendedLevel J.e d').Nonempty := by
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc' zero_le_one gc
      (show Real.exp (-d') ∈ Icc (g 1) (g 0) from ⟨by rw [g1]; exact (Real.exp_pos _).le, g0⟩)
    refine ⟨a.rev.run s, ⟨s, hs, rfl⟩, ?_⟩
    have hne : J.e.turn (a.rev.run s) ≠ pole := by
      intro k
      refine npole ?_
      rw [N30_2Trace.trace_map _ (turn_cont J.e)]
      exact ⟨_, ⟨s, hs, rfl⟩, k⟩
    change ‖value (J.e.turn (a.rev.run s))‖ = _ at es
    have ept : ∃ w, J.e.turn (a.rev.run s) = pt w := by
      revert hne
      induction J.e.turn (a.rev.run s) using OnePoint.rec with
      | infty => exact fun k => absurd rfl k
      | coe w => exact fun _ => ⟨w, rfl⟩
    obtain ⟨w, hq⟩ := ept
    rw [hq] at es
    exact mem_level_of hq es
  have hf : (farTail J κ c₀ D₀ t P).finish ∈ extendedLevel J.e d' := by
    rw [hfar]
    have : (a.rev.through (extendedLevel J.e d')).finish
        = a.rev.run (a.rev.firstTime (extendedLevel J.e d')) := Lib.N1_1J.part_finish _ _ _
    rw [this]
    exact run_firstTime_closed hZ hmeet
  obtain ⟨w, ew, hw⟩ := of_mem_level hf
  unfold tailSet
  rw [image_union]
  refine union_subset ?_ ?_
  · refine Subset.trans ?_ inbeh
    rw [hbeh]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := htail (fsub hp)
    rw [mdil]
    exact ⟨q, Or.inr hq, rfl⟩
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    refine Or.inl ?_
    dsimp only
    rw [ew]
    have tt : ∀ z, J.e.turn (J.e.turn z) = z := fun z => by
      cases J.e
      · rw [turn_bottom]; rfl
      · rw [turn_top]; exact N3_2.exchange_exchange z
    set X : Sph := m (J.e.turn (dilation (r : ℝ) (pt w))) with hX
    have eX : J.e.turn X
        = pt ((Real.exp (-(D - D₀)) : ℂ) * ((r : ℝ) * w)) := by
      rw [hX, hm, turn_dil, tt]
      rfl
    have hn : ‖(Real.exp (-(D - D₀)) : ℂ) * ((r : ℝ) * w)‖ ≤ Real.exp (-(D + 8 * J.L)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg r.2.1, hw]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le r.2.2)
        (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, Real.exp_le_exp, hd']
      linarith
    have k := turn_mem_closure_near J.e (D + 8 * J.L) hn
    rwa [← eX, tt] at k

/-- In a redrawing the flanks with a label have the edge boxes. -/
theorem redraw_flank_facts {J : Junction} (hJ : J.OK) {t : Side} {P : Piece}
    (h : J.flank .redraw t = some P) :
    P.X.B.area ⊆ band 0 (J.L / 2) ∧ 0 ≤ P.off := by
  change (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P at h
  split_ifs at h with hw
  · have e : J.edgePiece t = P := Option.some.inj h
    subst e
    obtain ⟨-, -, -, -, harea, -, -, -⟩ := box_facts hJ (κ := .walk t) hw
    exact ⟨harea, mul_nonneg (Nat.cast_nonneg _) hJ.pos.le⟩

end IGBlueprint.Lib.N11_4
