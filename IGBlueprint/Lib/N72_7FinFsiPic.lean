import IGBlueprint.Lib.N72_7FinFsiFac
import IGBlueprint.Lib.N72_5FinBnd

/-!
# Node 72.7, `SideStep`: the picture at the last new point of the line

`Pic`: the facts about the chord `X`, the band `Z` of its prefix up to `τ` and the curve `L` of the right program which are used below.
`pic_of_fac`: they follow from the facts of the candidate. `Pic.hit`: the right side goes through `q`. `Pic.front`: before this time the curve `L` has only
smaller points of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests lc fr turn_fr tp sd)

variable {K : ℝ} {d : Candidate} {S : WalkTests} {g : HField}

theorem fr_real {x y : ℝ} (h : y + x ≠ 0) : fr x (realPt y) = realPt (-(y + x)⁻¹) := by
  show exchange (translate (x : ℂ) (realPt y)) = _
  rw [N7_3Fin.translate_realPt]
  show exchange (pt ((y + x : ℝ) : ℂ)) = pt ((-(y + x)⁻¹ : ℝ) : ℂ)
  rw [N33_1Fin.exchange_pt (by exact_mod_cast h)]
  push_cast; rfl

theorem fr_zero {x y : ℝ} (h : y + x = 0) : fr x (realPt y) = pole := by
  show exchange (translate (x : ℂ) (realPt y)) = _
  rw [N7_3Fin.translate_realPt, h, show realPt 0 = pt 0 by simp [realPt], N7_1C.exchange_zero]

theorem fr_pole (x : ℝ) : fr x pole = pt 0 := by
  show exchange (translate (x : ℂ) pole) = _
  rw [N59_2Fin.translate_pole, N59_2Fin.exchange_pole]

/-- A preimage of a finite point of the line, not `0`. -/
theorem fr_inv {x q : ℝ} (hq : q ≠ 0) {z : Sph} (hz : z ∈ closure half) (h : fr x z = realPt q) :
    ∃ y : ℝ, z = realPt y ∧ y + x ≠ 0 ∧ q = -(y + x)⁻¹ := by
  have h1 : z ∉ half := fun h1 => N7_3Fin.realPt_not_half q (h ▸ (turn_fr x).maps h1)
  by_cases h2 : z = pole
  · rw [h2, fr_pole] at h
    exact absurd (N7_3Fin.realPt_inj (h.symm.trans (show pt 0 = realPt 0 by simp [realPt]))) hq
  obtain ⟨y, rfl⟩ := N4_5B.frontier_real ⟨hz, h1⟩ h2
  have h3 : y + x ≠ 0 := fun h3 => N42_1Fin.realPt_ne_pole q (by rw [← h, fr_zero h3])
  exact ⟨y, rfl, h3, by rw [fr_real h3] at h; exact (N7_3Fin.realPt_inj h).symm⟩

/-- The walk of a side does not touch the line of the other side. -/
theorem Fac.off (h : Fac K S g d) (s : Side) {y : ℝ} (hy : realPt y ∈ (d.slit K .bare g).state.chart '' (d.walks K .bare g s).trace) : y ∉ far d s := by
  obtain ⟨w, hw, e⟩ := hy
  have hw' := h.toChd.walk_sub s hw
  have h1 : w ∉ half := fun h1 => N7_3Fin.realPt_not_half y (e ▸ (h.slt.geo.up h1).1)
  by_cases h2 : w = pole
  · rw [h2, h.slt.geo.inf] at e; exact absurd e.symm (N42_1Fin.realPt_ne_pole y)
  obtain ⟨z, rfl⟩ := N4_5B.frontier_real ⟨hw', h1⟩ h2
  have h3 : z ≠ 0 := by
    rintro rfl
    have h4 := h.slt.tip
    rw [← h.slt.geo.tip, show pt 0 = realPt 0 by simp [realPt], e] at h4
    exact N7_3Fin.realPt_not_half y h4
  exact fun h5 => h.miss s z h3 hw (e ▸ mem_image_of_mem _ h5)

/-- **The picture.** -/
structure Pic (X L : Curve) (Z : BankPair) (x c₀ τ v₀ v₁ q : ℝ) : Prop where
  sub : X.trace ⊆ closure half
  ext : Extreme X q v₀ v₁
  tau : τ ∈ Ioo v₀ v₁
  ord : Z.ordered (X.part 0 τ)
  clo : Z.closed ⊆ closure half
  dsk : ∀ C ∈ Z.disks, C.U ⊆ half
  smp : L.Simple
  beg : L.run 0 = pt 0
  fin : L.run 1 = pole
  upp : L.trace ⊆ closure half
  inc : Inc L.run
  mem : c₀ ∈ Ico (0 : ℝ) 1
  tip : L.run c₀ ∈ half
  sid : (Z .right).trace = fr x '' (L.run '' Icc c₀ 1)
  lft : ∀ y : ℝ, fr x (realPt y) ∈ (Z .left).trace → ¬ 0 < y + x
  rgt : ∀ t ∈ Icc c₀ 1, ∀ y : ℝ, L.run t = realPt y → 0 ≤ y + x ∧ 0 ≤ y

theorem pic_of_fac (h : Fac K S g d) (hY : (graphPath K .bare g).trace ⊆ closure half) {q v₀ v₁ : ℝ} (hE : Extreme (bp K g) q v₀ v₁)
    (hτ : (graphPath K .bare g).firstTime {tp d K .bare g} ∈ Ioo v₀ v₁) :
    ∃ c₀, Pic (bp K g) (lc d K .bare g .right) (sd d K .bare g) d.x c₀ ((graphPath K .bare g).firstTime {tp d K .bare g}) v₀ v₁ q ∧
      (lc d K .bare g .right).part 0 c₀ = (d.slit K .bare g).state.past := by
  have hwc := fun s => h.slt.geo.cont.mono (h.toChd.walk_sub s)
  have hcl : ∀ s, ((d.walks K .bare g s).map (d.slit K .bare g).state.chart).trace ⊆ closure half := fun s => by
    rw [(N7_4Fin.map_facts' (hwc s)).2.2]
    exact image_subset_iff.2 fun y hy => ((h.slt.geo.up.mono_right sdiff_subset).closure_of_continuousOn h.slt.geo.cont) (h.toChd.walk_sub s hy)
  have hsd : ∀ s, (sd d K .bare g s).trace = fr d.x '' ((d.slit K .bare g).state.chart '' (d.walks K .bare g s).trace) := fun s => by
    show (((d.walks K .bare g s).map (d.slit K .bare g).state.chart).map (fr d.x)).trace = _
    rw [(N7_4Fin.map_facts' (turn_fr d.x).cont.continuousOn).2.2, (N7_4Fin.map_facts' (hwc s)).2.2]
  have hj : (d.slit K .bare g).state.past.finish = ((d.walks K .bare g .right).map (d.slit K .bare g).state.chart).start := by
    refine Eq.trans ?_ (N7_4Fin.map_facts' (hwc .right)).1.symm
    have h1 : (d.walks K .bare g .right).run 0 = pt 0 := by
      obtain ⟨-, -, h1, h2, -⟩ := h.cmp.2.1
      exact h2.1
    rw [h1, h.slt.geo.tip]
  obtain ⟨c₀, hc, a1, a2⟩ := N60_4Fin.join_split hj
  rw [← h.res .right] at a1 a2
  have e0 : (lc d K .bare g .right).run c₀ = (d.slit K .bare g).state.past.finish := by
    rw [← a1]
    have := N17_1Fin.part_run (lc d K .bare g .right) hc (u := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at this; exact this.symm
  have hc1 : c₀ < 1 := hc.2.lt_of_ne fun e1 => by
    have h1 := h.slt.tip
    rw [← e0, e1, show (lc d K .bare g .right).run 1 = pole from h.fin .right] at h1
    exact N17_2Comp.pole_not_mem_half h1
  have ht : (d.slit K .bare g).state.chart '' (d.walks K .bare g .right).trace = (lc d K .bare g .right).run '' Icc c₀ 1 := by
    rw [← N15_1.trace_part _ hc.1 hc.2 le_rfl, a2, (N7_4Fin.map_facts' (hwc .right)).2.2]
  obtain ⟨b1, b2, b3⟩ := h.toChd.band hY
  refine ⟨c₀, ⟨hY, hE, hτ, b1, b2, b3, h.smp .right, h.beg .right, h.fin .right, h.sub .right, h.inc .right, ⟨hc.1, hc1⟩, ?_, ?_, fun y hy hp => ?_, fun t ht' y hy => ?_⟩, a1⟩
  · rw [e0]; exact h.slt.tip
  · rw [hsd, ht]
  · rw [hsd] at hy
    obtain ⟨z, hz, e⟩ := hy
    rw [(turn_fr d.x).inj e] at hz
    refine h.off .left hz (Or.inl ?_)
    show (-1 : ℝ) * (y + d.x) < 0
    linarith
  · have h1 := h.off .right (y := y) (by rw [ht, ← hy]; exact mem_image_of_mem _ ht')
    refine ⟨not_lt.1 fun h2 => h1 (Or.inl ?_), not_lt.1 fun h2 => h1 (Or.inr ?_)⟩
    · show (1 : ℝ) * (y + d.x) < 0; linarith
    · show (1 : ℝ) * y < 0; linarith

namespace Pic

variable {X L : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ q : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ q)
include h

theorem tauI : τ ∈ Icc (0 : ℝ) 1 := ⟨(h.ext.mem.1.trans h.tau.1).le, (h.tau.2.trans h.ext.mem.2.2).le⟩

theorem pre : (X.part 0 τ).trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl h.tauI.1 h.tauI.2

theorem rim_sub : Z.rim ⊆ X.run '' Icc 0 τ := by
  rw [← h.pre]
  have h1 := h.ord.2.2.2.2.2.2.1
  exact union_subset (h1 .left).1 (h1 .right).1

theorem closed : IsClosed Z.closed := h.ord.2.2.2.2.2.2.2.2.2.2.1

theorem edge : frontier Z.closed = Z.rim := h.ord.2.2.2.2.2.2.2.2.2.2.2.2

omit h in
theorem occ {C : Chamber} (hC : C ∈ Z.disks) : C.U ⊆ Z.closed := fun _ hz => Or.inl (mem_iUnion₂.2 ⟨C, hC, hz⟩)

theorem sub_closed : X.run '' Icc 0 τ ⊆ Z.closed := by
  rw [← h.pre]
  intro z hz
  by_cases h1 : z ∈ Z.contacts
  · exact Or.inr (Or.inl h1.1)
  · obtain ⟨C, ⟨hC, h2, -⟩, -⟩ := h.ord.2.2.2.2.2.2.2.2.2.1 z ⟨hz, h1⟩
    exact closure_minimal (occ hC) h.closed h2

/-- The points of the closed band on the line are on the edge. -/
theorem real_rim {z : Sph} (hz : z ∈ Z.closed) (hn : z ∉ half) : z ∈ Z.rim := by
  refine hz.resolve_left fun h1 => ?_
  obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
  exact hn (h.dsk C hC h2)

theorem not_left : realPt q ∉ (Z .left).trace := by
  intro h1
  have h3 : -q⁻¹ - x + x ≠ 0 := by simpa using h.ext.neg.ne
  have h4 : fr x (realPt (-q⁻¹ - x)) = realPt q := by rw [fr_real h3]; congr 1; simp
  refine h.lft _ (h4 ▸ h1) ?_
  have := inv_lt_zero.2 h.ext.neg
  linarith

/-- **The right side goes through `q`.** -/
theorem hit : ∃ c ∈ Ioo c₀ 1, ∃ q' : ℝ, 0 < q' ∧ 0 < q' + x ∧ L.run c = realPt q' ∧ fr x (realPt q') = realPt q := by
  have h1 : realPt q ∈ Z.rim := h.real_rim (h.sub_closed ⟨v₀, ⟨h.ext.mem.1.le, h.tau.1.le⟩, h.ext.hit⟩) (N7_3Fin.realPt_not_half q)
  have h2 := h1.resolve_left h.not_left
  rw [h.sid] at h2
  obtain ⟨_, ⟨c, hc, rfl⟩, e⟩ := h2
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.1, hc.2⟩
  obtain ⟨y, h3, h4, h5⟩ := fr_inv h.ext.neg.ne (h.upp (N9_8.run_mem_trace L c)) e
  obtain ⟨h6, h7⟩ := h.rgt c hc y h3
  have hc0 : c₀ < c := hc.1.lt_of_ne fun h8 => N7_3Fin.realPt_not_half y (by rw [← h3, ← h8]; exact h.tip)
  refine ⟨c, ⟨hc0, hc.2.lt_of_ne fun h8 => ?_⟩, y, h7.lt_of_ne fun h8 => ?_, h6.lt_of_ne h4.symm, h3, by rw [← h3, e]⟩
  · rw [h8, h.fin] at h3; exact N42_1Fin.realPt_ne_pole y h3.symm
  · have := h.smp hcI ⟨le_rfl, zero_le_one⟩ (by rw [h3, ← h8, h.beg]; simp [realPt])
    linarith [h.mem.1]

end Pic

end IGBlueprint.Lib.N72_7Fin.Fot
