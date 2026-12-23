import IGBlueprint.Lib.N72_7FinKsiPic
import IGBlueprint.Lib.N72_7FinFdeCrv

/-!
# Node 72.7, `SideP`: near the last new point

`Pic.near`: the end of the edge `A` is the image of a stretch of `L` which ends at the time of `Q`. `Pic.line`: after this time `L` is the segment of the line from `Q` to the root.
`Pic.before`: the stretch is before this time, so it is run in the direction of `L`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)
open IGBlueprint.Lib.N72_7Fin.Fkr (OuterP)
open IGBlueprint.Lib.N72_7Fin.Fot (fr_real fr_zero fr_pole lift_cont)

/-- The time at which `L` is at the last new point. -/
structure Hit (L : Curve) (x c₀ Q c q' : ℝ) : Prop where
  mem : c ∈ Ioo c₀ 1
  neg : q' < 0
  neg' : q' + x < 0
  run : L.run c = realPt q'
  eq : Q = -(q' + x)⁻¹

theorem Hit.img {L : Curve} {x c₀ Q c q' : ℝ} (h : Hit L x c₀ Q c q') : fr x (realPt q') = realPt Q := by rw [fr_real h.neg'.ne, h.eq]

/-- The stretch of `L` over the end of `A`. -/
structure Close (L A : Curve) (x c₀ c r₀ : ℝ) (ψ : ℝ → ℝ) : Prop where
  mem : r₀ ∈ Ico (0 : ℝ) 1
  cont : ContinuousOn ψ (Icc r₀ 1)
  inj : InjOn ψ (Icc r₀ 1)
  one : ψ 1 = c
  maps : MapsTo ψ (Icc r₀ 1) (Icc c₀ 1)
  run : ∀ s ∈ Icc r₀ 1, fr x (L.run (ψ s)) = A.run s
  up : ∀ s ∈ Ico r₀ 1, A.run s ∈ IGBlueprint.half

namespace Pic

variable {X L A : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ Q c q' : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ Q)
include h

theorem exists_hit : ∃ c q', Hit L x c₀ Q c q' := by
  obtain ⟨c, h1, q', h2, h3, h4, h5⟩ := h.hit
  exact ⟨c, q', h1, h2, h3, h4, h5⟩

theorem left_sub {t : ℝ} (ht : t ∈ Icc c₀ 1) : fr x (L.run t) ∈ (Z .left).trace := by
  rw [h.sid]; exact mem_image_of_mem _ (mem_image_of_mem _ ht)

/-- **The end of the edge.** -/
theorem near (hc : Hit L x c₀ Q c q') (hA : OuterP X Q v₁ A) : ∃ r₀ ψ, Close L A x c₀ c r₀ ψ := by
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
    · have h1 : realPt (Q + ε / 2) ∈ closure D := hl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
      have h2 : realPt (Q + ε / 2) ∈ Z.closedᶜ := fun h2 => by
        obtain ⟨o, ho, e⟩ := h.rim_sub (h.real_rim h2 (N7_3Fin.realPt_not_half _))
        have := h.ext.last o ⟨ho.1, ho.2.trans h.tau.2.le⟩ _ e
        linarith
      obtain ⟨w, h3, h4⟩ := mem_closure_iff.1 h1 _ h.closed.isOpen_compl h2
      exact ⟨w, h4, h3⟩
  have hAD : A.trace ⊆ closure D := a5.trans frontier_subset_closure
  -- the times near the end
  have hA1 : A.run 1 = realPt Q := a2
  have hU : IsOpen ((X.run '' Icc τ v₁) ∪ (Z .right).trace)ᶜ :=
    ((isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed.union (N9_8.isClosed_trace _)).isOpen_compl
  have hqU : A.run 1 ∈ ((X.run '' Icc τ v₁) ∪ (Z .right).trace)ᶜ := by
    rw [hA1]
    rintro (⟨o, ho, e⟩ | h1)
    · exact h.ext.once o ⟨h.tau.1.trans_le ho.1, ho.2⟩ e
    · exact h.not_right h1
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hU.preimage (N17_2Window.continuous_run A)) 1 hqU
  set r₀ := max 0 (1 - δ / 2) with hr
  have hr0 : r₀ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have hup : ∀ s ∈ Ico r₀ 1, A.run s ∈ half := fun s hs => a3 ⟨N9_8.run_mem_trace A s, fun e =>
    hs.2.ne (a1 ⟨hr0.1.trans hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hA1.symm))⟩
  have hnr : ∀ s ∈ Icc r₀ 1, A.run s ∈ (Z .left).trace := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    swap
    · rw [h1, hA1, ← hc.img, ← hc.run]; exact h.left_sub ⟨hc.mem.1.le, hc.mem.2.le⟩
    have h2 : A.run s ∈ ((X.run '' Icc τ v₁) ∪ (Z .right).trace)ᶜ := hb (by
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
    exact h5.resolve_right fun h6 => h2 (Or.inr h6)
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
  refine ⟨r₀, ψ, hr0, ?_, fun a ha b hb e => ?_, ?_, fun s hs => (hψ s hs).1, fun s hs => (hψ s hs).2, hup⟩
  · exact lift_cont hM hMi hI (N17_2Window.continuous_run A).continuousOn fun s hs => (hψ s hs).2
  · refine a1 ⟨hr0.1.trans ha.1, ha.2⟩ ⟨hr0.1.trans hb.1, hb.2⟩ ?_
    rw [← (hψ a ha).2, ← (hψ b hb).2, e]
  · refine hMi (hI 1 ⟨hr0.2.le, le_rfl⟩) hcI ?_
    show fr x (L.run (ψ 1)) = fr x (L.run c)
    rw [(hψ 1 ⟨hr0.2.le, le_rfl⟩).2, hA1, hc.run, hc.img]

/-- After the landing `L` is on the line, between the root and `Q`. -/
theorem after (hc : Hit L x c₀ Q c q') {t : ℝ} (ht : t ∈ Icc c 1) : fr x (L.run t) ∈ realPt '' uIcc Q 0 := by
  rcases h.runs c hc.mem q' hc.neg hc.neg' hc.run t ht with e | ⟨y, hy, e⟩
  · rw [e, fr_pole]; exact ⟨0, right_mem_uIcc, by simp [realPt]⟩
  · have h1 : y + x < 0 := by linarith [hc.neg']
    rw [e, fr_real h1.ne]
    refine ⟨_, ?_, rfl⟩
    rw [uIcc_of_ge h.ext.pos.le, hc.eq]
    refine ⟨neg_nonneg.2 (inv_nonpos.2 h1.le), neg_le_neg ?_⟩
    exact (inv_le_inv_of_neg hc.neg' h1).2 (by linarith)

/-- **After the landing `L` is the segment from `Q` to the root.** -/
theorem line (hc : Hit L x c₀ Q c q') : (L.part c 1).map (fr x) = linePiece Q 0 := by
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.mem.1.le, hc.mem.2.le⟩
  have hcF : Continuous (fr x) := (turn_fr x).cont
  obtain ⟨m1, m2, m3⟩ := N7_4Fin.map_facts' (c := L.part c 1) (f := fr x) hcF.continuousOn
  have hsm : (L.part c 1).Simple := N4_5B.simple_part h.smp hcI.1 hc.mem.2 le_rfl
  have e0 : (L.part c 1).run 0 = L.run c := N60_4Fin.part_start L c 1
  have e1 : (L.part c 1).run 1 = L.run 1 := N60_4Fin.part_finish L c 1
  refine Fot.Tu.Fde.seg_eq ?_ h.ext.pos.ne' ?_ ?_ ?_
  · exact N7_4Fin.simple_map' hsm hcF.continuousOn (turn_fr x).inj.injOn
  · exact m1.trans (by rw [e0, hc.run, hc.img])
  · exact m2.trans (by rw [e1, h.fin, fr_pole]; simp [realPt])
  · rw [m3, N15_1.trace_part L hcI.1 hcI.2 le_rfl]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact h.after hc ht

/-- **The stretch is before the landing.** -/
theorem before (hc : Hit L x c₀ Q c q') {r₀ : ℝ} {ψ : ℝ → ℝ} (hN : Close L A x c₀ c r₀ ψ) {s : ℝ} (hs : s ∈ Ico r₀ 1) : ψ s < c := by
  by_contra h1
  have h2 := h.after hc (t := ψ s) ⟨not_lt.1 h1, (hN.maps ⟨hs.1, hs.2.le⟩).2⟩
  rw [hN.run s ⟨hs.1, hs.2.le⟩] at h2
  obtain ⟨y, -, e⟩ := h2
  exact N7_3Fin.realPt_not_half y (e ▸ hN.up s hs)

end Pic

end IGBlueprint.Lib.N72_7Fin.Ksi
