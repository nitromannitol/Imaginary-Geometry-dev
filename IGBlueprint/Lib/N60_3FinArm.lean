import IGBlueprint.Lib.N60_3FinDefs
import IGBlueprint.Lib.N60_1FinPlc
import IGBlueprint.Lib.N42_1FinGeo
import IGBlueprint.Lib.N47_2FinEdg

/-!
# Node 60.3: the two arms of a late comparison

`arm_clock`: the arm is the walk of the slit, carried by the chart `slitMap` which is injective on it; it is a simple curve from the tip to
the opening. `arms_order`: common points of the two arms are visited in the same order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

variable {d : Fusion} {c : Candidate} {t : NNReal}

/-- The chart of the slit in the parent half-plane. -/
def slitMap (d : Fusion) (c : Candidate) : SphereMap := c.frame ∘ (c.slit d.K d.w d.g).state.chart

/-- The walks of the slit. -/
abbrev wal (d : Fusion) (c : Candidate) : BankPair := c.walks d.K d.w d.g

theorem wal_facts (h : Late d c t) (s : Side) : (wal d c s).Simple ∧ halfChord (wal d c s) := by
  have := h.comp.2.1
  cases s; exacts [⟨this.1, this.2.2.1⟩, ⟨this.2.1, this.2.2.2.1⟩]

theorem slitMap_cont (h : Late d c t) : ContinuousOn (slitMap d c) (closure half) :=
  (N47_2Fin.turn_frame h.valid.1 h.valid.2.1).cont.comp_continuousOn h.slit.geo.cont

theorem wal_seen (h : Late d c t) (s : Side) :
    (wal d c s).trace ⊆ N42_1Fin.Seen (c.slit d.K d.w d.g).state.chart (c.slit d.K d.w d.g).state.past :=
  N42_1Fin.Geo.seen_of (wal_facts h s).2.2.2 fun s' x hx hxZ => h.slit.off s x (by
    rintro rfl; have : 0 < s'.sign * (0 : ℝ) := hx; simp at this) hxZ

theorem slitMap_inj (h : Late d c t) :
    InjOn (slitMap d c) (N42_1Fin.Seen (c.slit d.K d.w d.g).state.chart (c.slit d.K d.w d.g).state.past) := fun a ha b hb e =>
  h.slit.geo.inj_seen ha hb ((N47_2Fin.turn_frame h.valid.1 h.valid.2.1).inj e)

theorem arm_eq (h : Late d c t) (s : Side) : arm d c s = (wal d c s).map (slitMap d c) := by
  show ((wal d c s).map ((exchange ∘ c.frame) ∘ (c.slit d.K d.w d.g).state.chart)).map exchange = _
  refine (N17_2Chart.map_map (h := (exchange ∘ c.frame) ∘ (c.slit d.K d.w d.g).state.chart) isClosed_closure.isCompact isCompact_univ
    (wal_facts h s).2.2.2 (N17_2Rev.continuous_exchange.comp_continuousOn (slitMap_cont h)) (mapsTo_univ _ _)
    N17_2Rev.continuous_exchange.continuousOn).trans ?_
  congr 1
  funext w
  exact N3_2.exchange_exchange _

/-- The clock of the arm. -/
theorem arm_clock (h : Late d c t) (s : Side) : ∃ χ, Clocked (slitMap d c ∘ (wal d c s).run) χ ∧ StrictMonoOn χ (Icc 0 1) ∧
    arm d c s = Curve.ofFun (slitMap d c ∘ (wal d c s).run) ∧ (arm d c s).Simple := by
  have hc : ContinuousOn (slitMap d c ∘ (wal d c s).run) (Icc 0 1) :=
    (slitMap_cont h).comp (N17_2Window.continuous_run _).continuousOn fun u hu => (wal_facts h s).2.2.2 (mem_image_of_mem _ hu)
  have hi : InjOn (slitMap d c ∘ (wal d c s).run) (Icc 0 1) := fun a ha b hb e =>
    (wal_facts h s).1 ha hb (slitMap_inj h (wal_seen h s (mem_image_of_mem _ ha)) (wal_seen h s (mem_image_of_mem _ hb)) e)
  obtain ⟨χ, hχ⟩ := exists_clocked hc
  have e : arm d c s = Curve.ofFun (slitMap d c ∘ (wal d c s).run) := arm_eq h s
  refine ⟨χ, hχ, hχ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun he => ?_⟩, e, e ▸ hχ.simple hi⟩
  exact hab.ne' (hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ he)

theorem arm_simple (h : Late d c t) (s : Side) : (arm d c s).Simple := by obtain ⟨-, -, -, -, h1⟩ := arm_clock h s; exact h1

/-- The arm ends at the opening. -/
theorem arm_finish (h : Late d c t) (s : Side) : (arm d c s).run 1 = pt 0 := by
  obtain ⟨χ, hχ, -, e, -⟩ := arm_clock h s
  have h1 := hχ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hχ.one] at h1
  rw [e, h1]
  show c.frame ((c.slit d.K d.w d.g).state.chart ((wal d c s).run 1)) = _
  rw [show (wal d c s).run 1 = pole from (wal_facts h s).2.2.1, h.slit.geo.inf, N47_2Fin.frame_pole h.valid.1 h.valid.2.1]

/-- Common points of the arms are visited in the same order. -/
theorem arms_order (h : Late d c t) {a a' b b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hb' : b' ∈ Icc (0 : ℝ) 1) (e : (arm d c .left).run a = (arm d c .right).run b)
    (e' : (arm d c .left).run a' = (arm d c .right).run b') : a ≤ a' ↔ b ≤ b' := by
  obtain ⟨χ, hχ, hχs, eL, -⟩ := arm_clock h .left
  obtain ⟨ρ, hρ, hρs, eR, -⟩ := arm_clock h .right
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, (arm d c .left).run a = (arm d c .right).run b →
      ∃ v ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (0 : ℝ) 1, χ v = a ∧ ρ w = b ∧ (wal d c .left).run v = (wal d c .right).run w := by
    intro a ha b hb e
    obtain ⟨v, hv, rfl⟩ := hχ.surj ha
    obtain ⟨w, hw, rfl⟩ := hρ.surj hb
    refine ⟨v, hv, w, hw, rfl, rfl, ?_⟩
    rw [eL, eR, hχ.run v hv, hρ.run w hw] at e
    exact slitMap_inj h (wal_seen h _ (mem_image_of_mem _ hv)) (wal_seen h _ (mem_image_of_mem _ hw)) e
  obtain ⟨v, hv, w, hw, rfl, rfl, k⟩ := key a ha b hb e
  obtain ⟨v', hv', w', hw', rfl, rfl, k'⟩ := key a' ha' b' hb' e'
  have h1 := h.comp.2.1.2.2.2.2.1 _ ⟨mem_image_of_mem _ hv, k ▸ mem_image_of_mem _ hw⟩ _ ⟨mem_image_of_mem _ hv', k' ▸ mem_image_of_mem _ hw'⟩
  rw [N47_2Fin.prec_iff (wal_facts h .left).1 hv hv'] at h1
  rw [hχs.le_iff_le hv hv', hρs.le_iff_le hw hw', h1]
  rw [show (c.walks d.K d.w d.g .left).run v = _ from k, show (c.walks d.K d.w d.g .left).run v' = _ from k',
    N47_2Fin.prec_iff (wal_facts h .right).1 hw hw']

end IGBlueprint.Lib.N60_3Fin
