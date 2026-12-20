import IGBlueprint.Lib.N4_5PointMean
import IGBlueprint.Lib.N4_5ZR

/-! Each eligible pocket has a closing time determined by the stage and any point of its
interior. Taking the limits at these pointwise closing times produces a single mean on all
eligible pockets of the same stage. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ClosingMean

open IGBlueprint IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZQ
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5J

/-- The swallowing time, censored at the lifetime. -/
def closing (a : Stage) (z : ℂ) : ℝ≥0∞ :=
  min a.life (QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z)

/-- The closing time of an eligible pocket equals the censored swallowing time at every point
of that pocket. -/
theorem closing_eq {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hl : w.legal → a.life = ⊤)
    (hp : p.eligible w a.path) (hF : N4_5ZL.Frozen k w a p) {z : ℂ}
    (hz : z ∈ points p.dom) : closing a z = closeTime a p := by
  have hH : z ∈ QuantumZipper.H := (pocket_sub_offTr hp.1 hz).1
  have hs₁ : closeTime a p ≤ QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hd := N4_5ZM.disjoint_hull hp.1 hF ht
    have hn : z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (t : ℝ) :=
      fun h => Set.disjoint_left.1 hd hz h
    have hi : ENNReal.ofReal (t : ℝ) < QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z :=
      lt_of_not_ge fun h => hn ⟨hH, h⟩
    rw [ENNReal.ofReal_coe_nnreal] at hi
    exact hi.le
  refine le_antisymm ?_ (le_min hF.1 hs₁)
  rcases hF.1.eq_or_lt with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · have h := (pocket_sub_hull ha hs hp.1 (good_of_eligible hl hp) he hz).2
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt he)] at h
    exact (min_le_right _ _).trans h

/-- Closing a pocket occurs at positive time. -/
theorem closeTime_pos {a : Stage} {p : Pocket} (ha : a.generated) (hs : N2_8.SimpleStage a)
    (hp : p.ofChord a.path) (hG : N4_5ZF.Good a p) : 0 < closeTime a p := by
  obtain ⟨t, ht, _⟩ := N4_5ZF.opp_time hp ha hG hs (R := 0) le_rfl
  exact lt_of_le_of_lt bot_le ht

/-- A sequence approaching a positive, possibly infinite, closing time strictly from below. -/
def approach (T : ℝ≥0∞) (n : ℕ) : ℝ≥0 :=
  if T = ⊤ then n else StageLaw.dB n T.toNNReal

theorem approach_lt {T : ℝ≥0∞} (hT : 0 < T) (n : ℕ) : (approach T n : ℝ≥0∞) < T := by
  by_cases ht : T = ⊤
  · simp [approach, ht]
  · rw [approach, if_neg ht]
    exact StageLaw.dB_lt_of_ne hT.ne' n

theorem approach_tendsto {T : ℝ≥0∞} (hT : 0 < T) :
    Tendsto (fun n => approach T n) atTop
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] T)) := by
  rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (approach_lt hT)⟩
  by_cases ht : T = ⊤
  · rw [ht]
    simp only [Function.comp_apply, approach, if_pos rfl]
    exact ENNReal.tendsto_coe_nhds_top.2 tendsto_natCast_atTop_atTop
  · have h := (StageLaw.tendsto_dB (ENNReal.toNNReal_pos hT.ne' ht)).mono_right nhdsWithin_le_nhds
    have hc := ENNReal.continuous_coe.tendsto T.toNNReal |>.comp h
    rw [ENNReal.coe_toNNReal ht] at hc
    simpa only [Function.comp_apply, approach, ht, if_false] using hc

/-- The stage's common pointwise mean obtained from its censored swallowing times. -/
def closingMean (k : ℝ) (w : Word) (a : Stage) (z : ℂ) : ℝ :=
  limsup (fun n => N4_5W.stageMean k w a (approach (closing a z) n) z) atTop

/-- The canonical mean agrees with every point mean on an eligible pocket. -/
theorem eqOn_closingMean {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hl : w.legal → a.life = ⊤)
    (hp : p.eligible w a.path) (hF : N4_5ZL.Frozen k w a p) {m : ℂ → ℝ}
    (hm : PointMean k w p m) : EqOn (closingMean k w a) m (points p.dom) := by
  intro z hz
  have hclose := closing_eq ha hs hl hp hF hz
  have hpos := closeTime_pos ha hs hp.1 (good_of_eligible hl hp)
  obtain ⟨u, hu, hconv⟩ := hF.2.2
  obtain ⟨u', hu', hm'⟩ := hm
  have hEq := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (changes_finite hp.1 w) hu hu'
  rw [← (pocket_facts hp.1).2.2.2.1] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [closingMean, hclose]
  have hlim : Tendsto (fun n => N4_5W.stageMean k w a (approach (closeTime a p) n)
      (localCoord p.chart y)) atTop (𝓝 (u y + chi k * p.arg y)) :=
    (hconv.tendsto_at hy).comp (approach_tendsto hpos)
  rw [hlim.limsup_eq, hm' y hy, hEq hy]

/-- The common mean is continuous on the eligible union and has every required point mean. -/
theorem closingMean_spec {k : ℝ} {w : Word} {a : Stage}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hl : w.legal → a.life = ⊤)
    (hF : ∀ p : Pocket, p.eligible w a.path → N4_5ZL.Frozen k w a p) :
    ContinuousOn (closingMean k w a) (Vs w a.path) ∧
      ∀ p : Pocket, p.eligible w a.path → PointMean k w p (closingMean k w a) := by
  have hpmean : ∀ p : Pocket, p.eligible w a.path → PointMean k w p (closingMean k w a) := by
    intro p hp
    obtain ⟨m, hm⟩ := N4_5PointMean.exists_pointMean hp.1 k w
    have he := eqOn_closingMean ha hs hl hp (hF p hp) hm
    obtain ⟨u, hu, h⟩ := hm
    refine ⟨u, hu, fun y hy => ?_⟩
    have hy' : localCoord p.chart y ∈ points p.dom := by
      rw [← (pocket_facts hp.1).2.2.2.1]
      exact mem_image_of_mem _ hy
    exact (he hy').trans (h y hy)
  refine ⟨?_, hpmean⟩
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
  exact ((N4_5PointMean.continuousOn_pointMean hp.1 (hpmean p hp) z hzp).continuousAt
    (p.dom.isOpen.mem_nhds hzp)).continuousWithinAt

end IGBlueprint.Lib.N4_5ClosingMean
