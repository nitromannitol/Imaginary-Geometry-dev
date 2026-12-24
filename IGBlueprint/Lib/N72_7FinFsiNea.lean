import IGBlueprint.Lib.N72_7FinFsiPic

/-!
# Node 72.7, `SideStep`: near the last new point

`Pic.front`: before the time of `q'` the curve `L` has only smaller points of the line.
`Pic.near`: the end of the edge `A` is the image of a stretch of `L` with one end at the time of `q'`; the domain of the edge is off the closed band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- A lift through an injective map of a compact set is continuous. -/
theorem lift_cont {M : ℝ → Sph} {a : ℝ → Sph} {ψ : ℝ → ℝ} {S : Set ℝ} (hM : ContinuousOn M (Icc 0 1)) (hi : InjOn M (Icc 0 1))
    (hψ : ∀ s ∈ S, ψ s ∈ Icc (0 : ℝ) 1) (ha : ContinuousOn a S) (he : ∀ s ∈ S, M (ψ s) = a s) : ContinuousOn ψ S := by
  have h1 : Continuous fun t : Icc (0 : ℝ) 1 => M t := continuousOn_iff_continuous_domRestrict.1 hM
  have h2 := (h1.isClosedEmbedding fun a b e => Subtype.ext (hi a.2 b.2 e)).isEmbedding
  rw [continuousOn_iff_continuous_domRestrict] at ha ⊢
  have h3 : Continuous fun s : S => (⟨ψ s, hψ s s.2⟩ : Icc (0 : ℝ) 1) := by
    rw [h2.continuous_iff]
    exact ha.congr fun s => (he s s.2).symm
  exact continuous_subtype_val.comp h3

/-- The time at which `L` is at the foot. -/
structure Hit (L : Curve) (x c₀ q c q' : ℝ) : Prop where
  mem : c ∈ Ioo c₀ 1
  pos : 0 < q'
  pos' : 0 < q' + x
  run : L.run c = realPt q'
  img : fr x (realPt q') = realPt q

theorem Hit.eq {L : Curve} {x c₀ q c q' : ℝ} (h : Hit L x c₀ q c q') : q = -(q' + x)⁻¹ :=
  (N7_3Fin.realPt_inj ((fr_real h.pos'.ne').symm.trans h.img)).symm

/-- The stretch of `L` over the end of `A`, and the domain. -/
structure Close (L A : Curve) (Z : BankPair) (x c₀ v₁ q c r₀ : ℝ) (X : Curve) (D : Region) (ψ : ℝ → ℝ) : Prop where
  mem : r₀ ∈ Ico (0 : ℝ) 1
  cont : ContinuousOn ψ (Icc r₀ 1)
  inj : InjOn ψ (Icc r₀ 1)
  one : ψ 1 = c
  maps : MapsTo ψ (Icc r₀ 1) (Icc c₀ 1)
  run : ∀ s ∈ Icc r₀ 1, fr x (L.run (ψ s)) = A.run s
  half : D ⊆ half
  conn : IsPreconnected D
  offX : Disjoint D (X.run '' Icc 0 v₁)
  offZ : Disjoint D Z.closed
  edge : A.trace ⊆ closure D
  line : ∃ ε > 0, realPt '' Ioo (q - ε) q ⊆ closure D
  up : ∀ s ∈ Ico r₀ 1, A.run s ∈ IGBlueprint.half

namespace Pic

variable {X L A : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ q c q' : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ q)
include h

theorem exists_hit : ∃ c q', Hit L x c₀ q c q' := by
  obtain ⟨c, h1, q', h2, h3, h4, h5⟩ := h.hit
  exact ⟨c, q', h1, h2, h3, h4, h5⟩

theorem right_sub {t : ℝ} (ht : t ∈ Icc c₀ 1) : fr x (L.run t) ∈ (Z .right).trace := by
  rw [h.sid]; exact mem_image_of_mem _ (mem_image_of_mem _ ht)

/-- Points of `L` on the line before the time of `q'`. -/
theorem le_of_real (hc : Hit L x c₀ q c q') {t : ℝ} (ht : t ∈ Ico (0 : ℝ) c) {y : ℝ} (hy : L.run t = realPt y) : y < q' := by
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.mem.1.le, hc.mem.2.le⟩
  have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans hcI.2⟩
  by_contra hn
  push Not at hn
  have h0 : 0 < y := hc.pos.trans_le hn
  have h1 := h.inc .right t htI c hcI ht.2.le y (by show 0 < (1 : ℝ) * y; linarith) q' (by show 0 < (1 : ℝ) * q'; linarith [hc.pos]) hy hc.run
  rw [abs_of_pos h0, abs_of_pos hc.pos] at h1
  exact ht.2.ne (h.smp htI hcI (by rw [hy, hc.run, le_antisymm h1 hn]))

/-- **Before the foot.** -/
theorem front (hc : Hit L x c₀ q c q') : ∃ m₀ : ℝ, 0 < m₀ ∧ 0 < m₀ + x ∧ m₀ < q' ∧
    ∀ t ∈ Ico (0 : ℝ) c, L.run t ≠ pole ∧ ∀ y : ℝ, L.run t = realPt y → y < m₀ := by
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.mem.1.le, hc.mem.2.le⟩
  have h1 : IsClosed (L.run '' Icc 0 c₀) := (isCompact_Icc.image (N17_2Window.continuous_run L)).isClosed
  have h2 : realPt q' ∉ L.run '' Icc 0 c₀ := by
    rintro ⟨t, ht, e⟩
    exact (ht.2.trans_lt hc.mem.1).ne (h.smp ⟨ht.1, ht.2.trans h.mem.2.le⟩ hcI (e.trans hc.run.symm))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (h1.isOpen_compl.preimage realPt_cont) q' h2
  refine ⟨max (q' - ε / 2) (max (q' / 2) ((q' - x) / 2)), ?_, ?_, ?_, fun t ht => ⟨fun e => ?_, fun y hy => ?_⟩⟩
  · exact lt_max_of_lt_right (lt_max_of_lt_left (by linarith [hc.pos]))
  · have : (q' - x) / 2 ≤ max (q' - ε / 2) (max (q' / 2) ((q' - x) / 2)) := (le_max_right _ _).trans (le_max_right _ _)
    linarith [hc.pos']
  · exact max_lt (by linarith) (max_lt (by linarith [hc.pos]) (by linarith [hc.pos']))
  · have := h.smp ⟨ht.1, ht.2.le.trans hcI.2⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h.fin.symm)
    linarith [ht.2, hc.mem.2]
  · have h3 := h.le_of_real hc ht hy
    rcases le_total t c₀ with h4 | h4
    · refine lt_max_of_lt_left ?_
      by_contra h5
      push Not at h5
      exact hb (show y ∈ Metric.ball q' ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨t, ⟨ht.1, h4⟩, hy⟩
    · exfalso
      have h5 : t ∈ Icc c₀ 1 := ⟨h4, ht.2.le.trans hcI.2⟩
      have h6 := h.rgt t h5 y hy
      obtain ⟨o, ho, e⟩ := h.rim_sub (Or.inr (h.right_sub h5))
      have ho' : o ∈ Icc (0 : ℝ) v₁ := ⟨ho.1, ho.2.trans h.tau.2.le⟩
      rw [hy] at e
      have h7 : y + x ≠ 0 := fun h7 => h.ext.fin o ho' (e.trans (fr_zero h7))
      have h8 : 0 < y + x := h6.1.lt_of_ne h7.symm
      have h9 := h.ext.last o ho' _ (e.trans (fr_real h7))
      rw [hc.eq, neg_le_neg_iff, inv_le_inv₀ h8 hc.pos'] at h9
      linarith

/-- **The end of the edge.** -/
theorem near (hc : Hit L x c₀ q c q') (hA : Outer X q v₁ A) : ∃ D r₀ ψ, Close L A Z x c₀ v₁ q c r₀ X D ψ := by
  obtain ⟨a1, a2, a3, D, ⟨z, hz, hD⟩, a4, a5⟩ := hA
  have hv : v₁ ∈ Icc (0 : ℝ) 1 := ⟨(h.ext.mem.1.trans h.ext.mem.2.1).le, h.ext.mem.2.2.le⟩
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.mem.1.le, hc.mem.2.le⟩
  have hS : (X.part 0 v₁).trace = X.run '' Icc 0 v₁ := N15_1.trace_part X le_rfl hv.1 hv.2
  have hO : IsOpen (half \ (X.part 0 v₁).trace) := N1_1.isOpen_half.sdiff (N9_8.isClosed_trace _)
  have hDs : D ⊆ half \ (X.part 0 v₁).trace := hD ▸ connectedComponentIn_subset _ _
  have hDc : IsPreconnected D := hD ▸ isPreconnected_connectedComponentIn
  have hoX : Disjoint D (X.run '' Icc 0 v₁) := disjoint_left.2 fun w hw hw' => (hDs hw).2 (hS ▸ hw')
  have hp : ∀ {w : Sph}, w ∈ X.run '' Icc 0 τ → w ∈ X.run '' Icc 0 v₁ := fun hw => image_mono (Icc_subset_Icc_right h.tau.2.le) hw
  -- the domain is off the closed band
  have hoZ : D ⊆ Z.closedᶜ := by
    obtain ⟨ε, hε, hl⟩ := a4
    refine N14_1.subset_of_frontier hDc h.closed.isOpen_compl (fun w hw hw' => ?_) ?_
    · rw [frontier_compl, h.edge] at hw'
      exact disjoint_left.1 hoX hw (hp (h.rim_sub hw'))
    · have h1 : realPt (q - ε / 2) ∈ closure D := hl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
      have h2 : realPt (q - ε / 2) ∈ Z.closedᶜ := fun h2 => by
        obtain ⟨o, ho, e⟩ := h.rim_sub (h.real_rim h2 (N7_3Fin.realPt_not_half _))
        have := h.ext.last o ⟨ho.1, ho.2.trans h.tau.2.le⟩ _ e
        linarith
      obtain ⟨w, h3, h4⟩ := mem_closure_iff.1 h1 _ h.closed.isOpen_compl h2
      exact ⟨w, h4, h3⟩
  have hAD : A.trace ⊆ closure D := a5.trans frontier_subset_closure
  -- the times near the end
  have hA1 : A.run 1 = realPt q := a2
  have hU : IsOpen ((X.run '' Icc τ v₁) ∪ (Z .left).trace)ᶜ :=
    ((isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed.union (N9_8.isClosed_trace _)).isOpen_compl
  have hqU : A.run 1 ∈ ((X.run '' Icc τ v₁) ∪ (Z .left).trace)ᶜ := by
    rw [hA1]
    rintro (⟨o, ho, e⟩ | h1)
    · exact h.ext.once o ⟨h.tau.1.trans_le ho.1, ho.2⟩ e
    · exact h.not_left h1
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hU.preimage (N17_2Window.continuous_run A)) 1 hqU
  set r₀ := max 0 (1 - δ / 2) with hr
  have hr0 : r₀ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have hup : ∀ s ∈ Ico r₀ 1, A.run s ∈ half := fun s hs => a3 ⟨N9_8.run_mem_trace A s, fun e =>
    hs.2.ne (a1 ⟨hr0.1.trans hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hA1.symm))⟩
  have hnr : ∀ s ∈ Icc r₀ 1, A.run s ∈ (Z .right).trace := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    swap
    · rw [h1, hA1, ← hc.img, ← hc.run]; exact h.right_sub ⟨hc.mem.1.le, hc.mem.2.le⟩
    have h2 : A.run s ∈ ((X.run '' Icc τ v₁) ∪ (Z .left).trace)ᶜ := hb (by
      have := (le_max_right 0 (1 - δ / 2)).trans hs.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h3 : A.run s ∈ (X.part 0 v₁).trace := by
      by_contra h3
      refine N47_2Fin.frontier_comp hO (z := z) (w := A.run s) ?_ ⟨hup s ⟨hs.1, h1⟩, h3⟩
      rw [← hD]; exact a5 (N9_8.run_mem_trace A s)
    rw [hS] at h3
    obtain ⟨o, ho, e⟩ := h3
    have h4 : A.run s ∈ Z.closed := h.sub_closed ⟨o, ⟨ho.1, by
      by_contra h5
      push Not at h5
      exact h2 (Or.inl ⟨o, ⟨h5.le, ho.2⟩, e⟩)⟩, e⟩
    have h5 : A.run s ∈ frontier Z.closed := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure h4, closure_mono hoZ (hAD (N9_8.run_mem_trace A s))⟩
    rw [h.edge] at h5
    exact h5.resolve_left fun h6 => h2 (Or.inr h6)
  -- the clock
  have hM : ContinuousOn (fun t => fr x (L.run t)) (Icc 0 1) := ((turn_fr x).cont.comp (N17_2Window.continuous_run L)).continuousOn
  have hMi : InjOn (fun t => fr x (L.run t)) (Icc 0 1) := fun a ha b hb e => h.smp ha hb ((turn_fr x).inj e)
  have hex : ∀ s, ∃ t, s ∈ Icc r₀ 1 → t ∈ Icc c₀ 1 ∧ fr x (L.run t) = A.run s := fun s => by
    by_cases hs : s ∈ Icc r₀ 1
    · have h1 := hnr s hs
      rw [h.sid] at h1
      obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨0, fun h1 => absurd h1 hs⟩
  choose ψ hψ using hex
  have hI : ∀ s ∈ Icc r₀ 1, ψ s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨h.mem.1.trans (hψ s hs).1.1, (hψ s hs).1.2⟩
  refine ⟨D, r₀, ψ, hr0, ?_, fun a ha b hb e => ?_, ?_, fun s hs => (hψ s hs).1, fun s hs => (hψ s hs).2, hDs.trans sdiff_subset, hDc, hoX,
    disjoint_left.2 fun w hw => hoZ hw, hAD, a4, hup⟩
  · exact lift_cont hM hMi hI (N17_2Window.continuous_run A).continuousOn fun s hs => (hψ s hs).2
  · refine a1 ⟨hr0.1.trans ha.1, ha.2⟩ ⟨hr0.1.trans hb.1, hb.2⟩ ?_
    rw [← (hψ a ha).2, ← (hψ b hb).2, e]
  · refine hMi (hI 1 ⟨hr0.2.le, le_rfl⟩) hcI ?_
    show fr x (L.run (ψ 1)) = fr x (L.run c)
    rw [(hψ 1 ⟨hr0.2.le, le_rfl⟩).2, hA1, hc.run, hc.img]

end Pic

end IGBlueprint.Lib.N72_7Fin.Fot
