import IGBlueprint.Lib.N72_7FinKsiFac
import IGBlueprint.Lib.N72_7FinFsiNea

/-!
# Node 72.7, `SideP`: the picture at the last new point of the line

`Pic`: the facts about the chord `X`, the band `Z` of its prefix up to `τ` and the curve `L` of the left program which are used below. `Pic.on_left`: all points of `(0, Q]` are in the
band and on the line, so they are on a side; the right side contains no segment, so `Q` is on the left side. `Pic.not_right`: `Q` is not on the right side (`CutP`). `Pic.hit`: the
curve `L` is at `Q`, after its slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests lc fr turn_fr tp sd)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp ExtremeP)
open IGBlueprint.Lib.N72_7Fin.Fot (far fr_real fr_zero fr_pole fr_inv)

variable {K : ℝ} {d : Candidate} {S : WalkTests} {g : HField}

/-- **The picture.** -/
structure Pic (X L : Curve) (Z : BankPair) (x c₀ τ v₀ v₁ Q : ℝ) : Prop where
  sub : X.trace ⊆ closure half
  ext : ExtremeP X Q v₀ v₁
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
  sid : (Z .left).trace = fr x '' (L.run '' Icc c₀ 1)
  lne : ∀ t ∈ Icc c₀ 1, ∀ y : ℝ, L.run t = realPt y → y + x ≤ 0 ∧ y ≤ 0
  thin : ∀ a b : ℝ, 0 < a → a < b → ¬ realPt '' Icc a b ⊆ (Z .right).trace
  fil : ∀ y ∈ Ioo 0 Q, ∃ t ∈ Icc (0 : ℝ) v₀, X.run t = realPt y
  cut : (∀ s ∈ Ico (0 : ℝ) v₀, X.run s ≠ realPt Q) → ∃ s ∈ Ico (0 : ℝ) v₀, ∃ t ∈ Ioc v₀ τ, X.run s = X.run t
  runs : Runs L x c₀

theorem fr_neg {x y Q : ℝ} (hQ : 0 < Q) (h : y + x ≠ 0) (e : Q = -(y + x)⁻¹) : y + x < 0 := by
  by_contra h1
  have h2 : 0 < y + x := lt_of_le_of_ne (not_lt.1 h1) h.symm
  have := inv_pos.2 h2
  linarith

theorem pic_of_fac (h : Fac K S g d) (hY : (graphPath K (Wc K) g).trace ⊆ closure half) {Q v₀ v₁ : ℝ} (hE : ExtremeP (cp K g) Q v₀ v₁)
    (hτ : (graphPath K (Wc K) g).firstTime {tp d K (Wc K) g} ∈ Ioo v₀ v₁) (hfil : ∀ y ∈ Ioo 0 Q, ∃ t ∈ Icc (0 : ℝ) v₀, (cp K g).run t = realPt y)
    (hcut : ∀ v₁ : ℝ, ExtremeP (cp K g) Q v₀ v₁ → (∀ s ∈ Ico (0 : ℝ) v₀, (cp K g).run s ≠ realPt Q) → ∃ s ∈ Ico (0 : ℝ) v₀, ∃ t ∈ Ioc v₀ v₁, (cp K g).run s = (cp K g).run t) :
    ∃ c₀, Pic (cp K g) (lc d K (Wc K) g .left) (sd d K (Wc K) g) d.x c₀ ((graphPath K (Wc K) g).firstTime {tp d K (Wc K) g}) v₀ v₁ Q ∧
      (lc d K (Wc K) g .left).part 0 c₀ = (d.slit K (Wc K) g).state.past := by
  have hwc := fun s => h.slt.geo.cont.mono (h.toChd.walk_sub s)
  have hcl : ∀ s, ((d.walks K (Wc K) g s).map (d.slit K (Wc K) g).state.chart).trace ⊆ closure half := fun s => by
    rw [(N7_4Fin.map_facts' (hwc s)).2.2]
    exact image_subset_iff.2 fun y hy => ((h.slt.geo.up.mono_right sdiff_subset).closure_of_continuousOn h.slt.geo.cont) (h.toChd.walk_sub s hy)
  have hsd : ∀ s, (sd d K (Wc K) g s).trace = fr d.x '' ((d.slit K (Wc K) g).state.chart '' (d.walks K (Wc K) g s).trace) := fun s => by
    show (((d.walks K (Wc K) g s).map (d.slit K (Wc K) g).state.chart).map (fr d.x)).trace = _
    rw [(N7_4Fin.map_facts' (turn_fr d.x).cont.continuousOn).2.2, (N7_4Fin.map_facts' (hwc s)).2.2]
  have hj : (d.slit K (Wc K) g).state.past.finish = ((d.walks K (Wc K) g .left).map (d.slit K (Wc K) g).state.chart).start := by
    refine Eq.trans ?_ (N7_4Fin.map_facts' (hwc .left)).1.symm
    have h1 : (d.walks K (Wc K) g .left).run 0 = pt 0 := by
      obtain ⟨-, -, h1, h2, -⟩ := h.cmp.2.1
      exact h1.1
    rw [h1, h.slt.geo.tip]
  obtain ⟨c₀, hc, a1, a2⟩ := N60_4Fin.join_split hj
  rw [← h.res .left] at a1 a2
  have e0 : (lc d K (Wc K) g .left).run c₀ = (d.slit K (Wc K) g).state.past.finish := by
    rw [← a1]
    have := N17_1Fin.part_run (lc d K (Wc K) g .left) hc (u := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at this; exact this.symm
  have hc1 : c₀ < 1 := hc.2.lt_of_ne fun e1 => by
    have h1 := h.slt.tip
    rw [← e0, e1, show (lc d K (Wc K) g .left).run 1 = pole from h.fin .left] at h1
    exact N17_2Comp.pole_not_mem_half h1
  have ht : (d.slit K (Wc K) g).state.chart '' (d.walks K (Wc K) g .left).trace = (lc d K (Wc K) g .left).run '' Icc c₀ 1 := by
    rw [← N15_1.trace_part _ hc.1 hc.2 le_rfl, a2, (N7_4Fin.map_facts' (hwc .left)).2.2]
  obtain ⟨b1, b2, b3⟩ := h.toChd.band hY
  have hoff : ∀ y : ℝ, realPt y ∈ (d.slit K (Wc K) g).state.chart '' (d.walks K (Wc K) g .left).trace → y ∉ far d .left := fun y hy => by
    obtain ⟨w, hw, e⟩ := hy
    have hw' := h.toChd.walk_sub .left hw
    have h1 : w ∉ half := fun h1 => N7_3Fin.realPt_not_half y (e ▸ (h.slt.geo.up h1).1)
    by_cases h2 : w = pole
    · rw [h2, h.slt.geo.inf] at e; exact absurd e.symm (N42_1Fin.realPt_ne_pole y)
    obtain ⟨z, rfl⟩ := N4_5B.frontier_real ⟨hw', h1⟩ h2
    have h3 : z ≠ 0 := by
      rintro rfl
      have h4 := h.slt.tip
      rw [← h.slt.geo.tip, show pt 0 = realPt 0 by simp [realPt], e] at h4
      exact N7_3Fin.realPt_not_half y h4
    exact fun h5 => h.miss z h3 hw (e ▸ mem_image_of_mem _ h5)
  refine ⟨c₀, ⟨hY, hE, hτ, b1, b2, b3, h.smp .left, h.beg .left, h.fin .left, h.sub .left, h.inc, ⟨hc.1, hc1⟩, ?_, ?_, fun t ht' y hy => ?_, fun a b ha hab hs => ?_, hfil,
    hcut _ ⟨hE.pos, ⟨hE.mem.1, hτ.1, hτ.2.trans hE.mem.2.2⟩, hE.hit, fun t ht => hE.last t ⟨ht.1, ht.2.trans hτ.2.le⟩, fun t ht => hE.once t ⟨ht.1, ht.2.trans hτ.2.le⟩,
      fun t ht => hE.fin t ⟨ht.1, ht.2.trans hτ.2.le⟩⟩, h.runs c₀ ⟨hc.1, hc1⟩ a1⟩, a1⟩
  · rw [e0]; exact h.slt.tip
  · rw [hsd, ht]
  · have h1 := hoff y (by rw [ht, ← hy]; exact mem_image_of_mem _ ht')
    refine ⟨not_lt.1 fun h2 => h1 (Or.inl ?_), not_lt.1 fun h2 => h1 (Or.inr ?_)⟩
    · show (-1 : ℝ) * (y + d.x) < 0; linarith
    · show (-1 : ℝ) * y < 0; linarith
  · have hb : 0 < b := ha.trans hab
    have hneg : ∀ y ∈ Icc (-a⁻¹ - d.x) (-b⁻¹ - d.x), y + d.x < 0 := fun y hy => by linarith [hy.2, inv_pos.2 hb]
    refine h.thin (-a⁻¹ - d.x) (-b⁻¹ - d.x) (by linarith [(inv_lt_inv₀ hb ha).2 hab]) hneg ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hneg y hy
    have h2 : realPt (-(y + d.x)⁻¹) ∈ (sd d K (Wc K) g .right).trace := by
      refine hs ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [← inv_neg, le_inv_comm₀ ha (by linarith)]; linarith [hy.1]
      · rw [← inv_neg, inv_le_comm₀ (by linarith) hb]; linarith [hy.2]
    rw [hsd, ← fr_real h1.ne] at h2
    obtain ⟨z, hz, e⟩ := h2
    rwa [(turn_fr d.x).inj e] at hz

namespace Pic

variable {X L : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ Q : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ Q)
include h

theorem tauI : τ ∈ Icc (0 : ℝ) 1 := ⟨(h.ext.mem.1.trans h.tau.1).le, (h.tau.2.trans h.ext.mem.2.2).le⟩

theorem pre : (X.part 0 τ).trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl h.tauI.1 h.tauI.2

theorem rim_sub : Z.rim ⊆ X.run '' Icc 0 τ := by
  rw [← h.pre]
  have h1 := h.ord.2.2.2.2.2.2.1
  exact union_subset (h1 .left).1 (h1 .right).1

theorem closed : IsClosed Z.closed := h.ord.2.2.2.2.2.2.2.2.2.2.1

theorem edge : frontier Z.closed = Z.rim := h.ord.2.2.2.2.2.2.2.2.2.2.2.2

theorem sub_closed : X.run '' Icc 0 τ ⊆ Z.closed := by
  rw [← h.pre]
  intro z hz
  by_cases h1 : z ∈ Z.contacts
  · exact Or.inr (Or.inl h1.1)
  · obtain ⟨C, ⟨hC, h2, -⟩, -⟩ := h.ord.2.2.2.2.2.2.2.2.2.1 z ⟨hz, h1⟩
    exact closure_minimal (Fot.Pic.occ hC) h.closed h2

/-- The points of the closed band on the line are on the edge. -/
theorem real_rim {z : Sph} (hz : z ∈ Z.closed) (hn : z ∉ half) : z ∈ Z.rim := by
  refine hz.resolve_left fun h1 => ?_
  obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
  exact hn (h.dsk C hC h2)

/-- **`Q` is on the left side.** -/
theorem on_left : realPt Q ∈ (Z .left).trace := by
  by_contra hn
  have h1 : IsOpen {y : ℝ | realPt y ∉ (Z .left).trace} := (N9_8.isClosed_trace _).isOpen_compl.preimage realPt_cont
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1 Q hn
  have hQ := h.ext.pos
  have ha : 0 < max (Q / 2) (Q - ε / 2) := lt_max_of_lt_left (by linarith)
  have hab : max (Q / 2) (Q - ε / 2) < Q := max_lt (by linarith) (by linarith)
  refine h.thin _ Q ha hab ?_
  rintro _ ⟨y, hy, rfl⟩
  have h2 : y ∈ Metric.ball Q ε := by
    have := (le_max_right (Q / 2) (Q - ε / 2)).trans hy.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2]
  have h3 : realPt y ∈ X.run '' Icc 0 τ := by
    rcases hy.2.eq_or_lt with h4 | h4
    · exact ⟨v₀, ⟨h.ext.mem.1.le, h.tau.1.le⟩, h4 ▸ h.ext.hit⟩
    · obtain ⟨t, ht, e⟩ := h.fil y ⟨ha.trans_le hy.1, h4⟩
      exact ⟨t, ⟨ht.1, ht.2.trans h.tau.1.le⟩, e⟩
  exact (h.real_rim (h.sub_closed h3) (N7_3Fin.realPt_not_half y)).resolve_left (hb h2)

/-- **`Q` is not on the right side.** -/
theorem not_right : realPt Q ∉ (Z .right).trace := by
  intro hr
  have hc : realPt Q ∈ Z.contacts := ⟨h.on_left, hr⟩
  have hτ0 : 0 < τ := h.ext.mem.1.trans h.tau.1
  have hdiv : ∀ t ∈ Icc (0 : ℝ) τ, t / τ ∈ unitInterval ∧ (X.part 0 τ).run (t / τ) = X.run t := fun t ht => by
    have h1 : t / τ ∈ unitInterval := ⟨div_nonneg ht.1 hτ0.le, (div_le_one hτ0).2 ht.2⟩
    exact ⟨h1, by rw [N17_1Fin.part_run X h.tauI h1, mul_div_cancel₀ _ hτ0.ne']⟩
  have hv := hdiv v₀ ⟨h.ext.mem.1.le, h.tau.1.le⟩
  have hvis := h.ord.2.2.2.2.2.2.2.2.1 _ hc
  have huni := N47_2Fin.once hvis hv.1 (hv.2.trans h.ext.hit)
  obtain ⟨s, hs, t, ht, e⟩ := h.cut fun s hs e => by
    have h1 := hdiv s ⟨hs.1, hs.2.le.trans h.tau.1.le⟩
    have h2 := huni _ h1.1 (h1.2.trans e)
    rw [div_left_inj' hτ0.ne'] at h2
    exact hs.2.ne h2
  have h1 := hdiv s ⟨hs.1, hs.2.le.trans h.tau.1.le⟩
  have h2 := hdiv t ⟨h.ext.mem.1.le.trans ht.1.le, ht.2⟩
  have h3 := N47_2Fin.cut_split h.ord hc hv.1 (hv.2.trans h.ext.hit) h1.1 h2.1 (div_le_div_of_nonneg_right hs.2.le hτ0.le) (div_le_div_of_nonneg_right ht.1.le hτ0.le)
    (by rw [h1.2, h2.2, e])
  have h4 := huni _ h1.1 h3
  rw [div_left_inj' hτ0.ne'] at h4
  exact hs.2.ne h4

/-- **The left side goes through `Q`.** -/
theorem hit : ∃ c ∈ Ioo c₀ 1, ∃ q' : ℝ, q' < 0 ∧ q' + x < 0 ∧ L.run c = realPt q' ∧ Q = -(q' + x)⁻¹ := by
  have h2 := h.on_left
  rw [h.sid] at h2
  obtain ⟨_, ⟨c, hc, rfl⟩, e⟩ := h2
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.1, hc.2⟩
  obtain ⟨y, h3, h4, h5⟩ := fr_inv h.ext.pos.ne' (h.upp (N9_8.run_mem_trace L c)) e
  obtain ⟨h6, h7⟩ := h.lne c hc y h3
  have hc0 : c₀ < c := hc.1.lt_of_ne fun h8 => N7_3Fin.realPt_not_half y (by rw [← h3, ← h8]; exact h.tip)
  refine ⟨c, ⟨hc0, hc.2.lt_of_ne fun h8 => ?_⟩, y, h7.lt_of_ne fun h8 => ?_, h6.lt_of_ne h4, h3, h5⟩
  · rw [h8, h.fin] at h3; exact N42_1Fin.realPt_ne_pole y h3.symm
  · have := h.smp hcI ⟨le_rfl, zero_le_one⟩ (by rw [h3, h8, h.beg]; simp [realPt])
    linarith [h.mem.1]

end Pic

end IGBlueprint.Lib.N72_7Fin.Ksi
