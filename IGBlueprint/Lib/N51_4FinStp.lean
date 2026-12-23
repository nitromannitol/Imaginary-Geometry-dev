import IGBlueprint.Lib.N51_4FinMid
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N28_1FinKnown

/-!
# Node 51.4: the cut after the full fusion

`after_ae`: after the first full fusion all marks stay at one angle, and this angle is `π` at some later time (`same_mid`, `hits_mid` at the word of the
fusion, by the third clause of 21.1). `hit`: the first such time. `stop_hit`: it is a stop. `mid_ae`: at this time the word has all marks at `π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N51_1Fin (Ctx Rcd cut_pack cut_gaps cut_offs full_at Tame)
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod wd_cod ae_pair)
open IGBlueprint.Lib.N36_2Fin.Rad (ds)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N35_2Fin (visitEv exists_visitEv mem_visitEv obs_gap)

variable {K C ε : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

/-- The marks of the rest are together, and the mark `k` is on both sides of the angle `π`. -/
def Tog (a : CircleWord) (k : a.Idx) : Set Radial := {r | r ∈ Cset ∧ (∀ (i j : a.Idx) (n : ℕ), r.V i (ds n) = r.V j (ds n)) ∧
  (∃ n, r.V k (ds n) - r.W (ds n) < π) ∧ ∃ n, π < r.V k (ds n) - r.W (ds n)}

theorem meas_tog (a : CircleWord) (k : a.Idx) : MeasurableSet (Tog a k) := by
  have hV := fun (i : ℕ) (t : ℝ≥0) => N35_2Fin.measurable_V i t
  have hg : ∀ n, Measurable fun r : Radial => r.V k (ds n) - r.W (ds n) := fun n => (hV _ _).sub (N35_2Fin.measurable_W _)
  have e : Tog a k = Cset ∩ ((⋂ (i : a.Idx) (j : a.Idx) (n : ℕ), {r | r.V i (ds n) = r.V j (ds n)}) ∩
      ((⋃ n, {r | r.V k (ds n) - r.W (ds n) < π}) ∩ ⋃ n, {r | π < r.V k (ds n) - r.W (ds n)})) := by
    ext r; simp only [Tog, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
  rw [e]
  exact measurableSet_Cset.inter ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
    measurableSet_eq_fun (hV _ _) (hV _ _)).inter ((MeasurableSet.iUnion fun n => measurableSet_lt (hg n) measurable_const).inter
      (MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hg n))))

theorem tog_mid (hK : narrow K) {d : CircleWord} (hs : N35_2Fin.Sib a d) {x : ℝ} (h : Mid K x d) (k : a.Idx) :
    ∀ᵐ r ∂radial K (0 / √K) d, r ∈ Tog a k := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hp := Real.pi_pos
  have e : ∀ (r : Radial) (i : a.Idx) t, r.gap d (hs.lab i) t = r.V i t - r.W t := fun r i t => by
    show r.V (hs.lab i) t + d.offset _ - r.W t = _
    rw [h.off, add_zero]; rfl
  filter_upwards [same_mid (μ := 0 / √K) hK0 hK h, hits_mid hK h (hs.lab k) (ℓ := π/2) ⟨by linarith, by linarith⟩,
    hits_mid hK h (hs.lab k) (ℓ := 3*π/2) ⟨by linarith, by linarith⟩] with r ⟨h1, _, h2⟩ ⟨t1, h3⟩ ⟨t2, h4⟩
  rw [e] at h3 h4
  have hc : Continuous fun t => r.V k t - r.W t := (h1.2 _).sub h1.1
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  refine ⟨h1, fun i j n => ?_, ?_, ?_⟩
  · have := h2 (hs.lab i) (hs.lab j) (ds n)
    rw [e, e] at this; linarith
  · obtain ⟨n, hn⟩ := hd.exists_mem_open (isOpen_lt hc continuous_const) ⟨t1, show _ < π by rw [h3]; linarith⟩
    exact ⟨n, hn⟩
  · obtain ⟨n, hn⟩ := hd.exists_mem_open (isOpen_lt continuous_const hc) ⟨t2, show π < _ by rw [h4]; linarith⟩
    exact ⟨n, hn⟩

/-- What is used of a path. -/
structure Aft (a : CircleWord) (k : a.Idx) (r : Radial) : Prop where
  cs : r ∈ Cset
  full : r.allFused a (r.firstFull a)
  ex : ∃ t, r.firstFull a < t ∧ r.gap a k t = π
  same : ∀ (i j : a.Idx) (t : ℝ≥0), r.firstFull a ≤ t → r.gap a i t = r.gap a j t

/-- **After the first full fusion.** -/
theorem after_ae (hK : narrow K) (h : Ctx K C a ε M) (k : a.Idx) : ∀ᵐ x ∂diskK K 0 C a, Aft a k x.1 := by
  have hK0 : 0 < K := h.pos
  have hP := h.data.prob
  obtain ⟨Z, hZ, hZe, -, hG⟩ := cut_pack h.pos h.data h.legal h.strength h.life h.stop
  have hE : MeasurableSet {p : Rcd × DiskPair | p.2.1 ∈ Tog a k} := (measurable_snd.fst) (meas_tog a k)
  have key := N49_1Fin.giv_ae hG hZ (S := univ) MeasurableSet.univ hE (by
    filter_upwards [h.pair, hZe] with x h2 h3 _
    obtain ⟨ht, hr, hgd⟩ := h2
    have hcut := hgd.cut (x.1.firstFull a)
    have e1 : (decodeRadial (Z x).2).atCut a (Z x).1 = x.1.atCut a (x.1.firstFull a) := by rw [h3]; exact wd_cod ht.cset ht.life a _
    show ∀ᵐ y ∂diskK K 0 C ((decodeRadial (Z x).2).atCut a (Z x).1), (Z x, y) ∈ {p : Rcd × DiskPair | p.2.1 ∈ Tog a k}
    rw [e1]
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ Icc 0 (2*π), ∀ i, x.1.gap a i (x.1.firstFull a) = z := by
      have := Real.pi_pos
      rcases full_at hr with h4 | h4
      · exact ⟨0, ⟨le_rfl, by linarith⟩, h4⟩
      · exact ⟨2*π, ⟨by linarith, le_rfl⟩, h4⟩
    have hm : Mid K z (x.1.atCut a (x.1.firstFull a)) :=
      ⟨hz, cut_offs hcut h.off, by rw [hcut.sib.total_eq, h.total], fun i => cut_gaps hcut hz' i⟩
    exact ae_pair (p := fun r => r ∈ Tog a k) ((N35_2Fin.diskK_spec K 0 C hK0).2 _ hcut.ord).1.1 (tog_mid hK hcut.sib hm k))
  filter_upwards [key, h.pair] with x h1 ⟨ht, hr, _⟩
  obtain ⟨-, h3, ⟨n1, h4⟩, n2, h5⟩ := h1 trivial
  set T := x.1.firstFull a
  have eg : ∀ (i : a.Idx) t, x.1.gap a i t = x.1.V i t - x.1.W t := fun i t => by
    show x.1.V i t + a.offset i - x.1.W t = _
    rw [h.off, add_zero]
  have hc : ∀ i : ℕ, Continuous fun t : ℝ≥0 => x.1.V i (T + t) := fun i => (ht.cset.2 i).comp (continuous_const.add continuous_id)
  have hc' : Continuous fun t : ℝ≥0 => x.1.V k (T + t) - x.1.W (T + t) := (hc k).sub (ht.cset.1.comp (continuous_const.add continuous_id))
  refine ⟨ht.cset, full_at hr, ?_, fun i j t hT => ?_⟩
  · obtain ⟨s, hs⟩ := intermediate_value_univ₂ hc' continuous_const (a := ds n1) (b := ds n2) (g := fun _ => π) (le_of_lt h4) (le_of_lt h5)
    have hs : x.1.V k (T + s) - x.1.W (T + s) = π := hs
    refine ⟨T + s, lt_add_of_pos_right _ (pos_iff_ne_zero.2 fun h0 => ?_), by rw [eg]; exact hs⟩
    rw [h0, add_zero, ← eg] at hs
    have := Real.pi_pos
    rcases full_at hr with h6 | h6
    · rw [h6 k] at hs; linarith
    · rw [h6 k] at hs; unfold fullTurn at hs; linarith
  · obtain ⟨s, rfl⟩ := exists_add_of_le hT
    have h6 := congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hc i) (hc j) (by rintro _ ⟨n, rfl⟩; exact h3 i j n)) s
    have h6 : x.1.V i (T + s) = x.1.V j (T + s) := h6
    rw [eg, eg, h6]

/-! ### The time of the cut -/

/-- **The first time after the full fusion at which the mark `k` is at the angle `π`.** -/
def hit (a : CircleWord) (k : a.Idx) (r : Radial) : ℝ≥0 := sInf {t | r.firstFull a < t ∧ r.gap a k t = π}

variable {k : a.Idx} {r : Radial}

theorem Aft.gc (h : Aft a k r) (i : a.Idx) : Continuous (r.gap a i) := ((h.cs.2 _).add continuous_const).sub h.cs.1

theorem Aft.ne (h : Aft a k r) : r.gap a k (r.firstFull a) ≠ π := fun e => by
  have := Real.pi_pos
  rcases h.full with h6 | h6
  · rw [h6 k] at e; linarith
  · rw [h6 k] at e; unfold fullTurn at e; linarith

theorem Aft.set_eq (h : Aft a k r) : {t | r.firstFull a < t ∧ r.gap a k t = π} = {t | r.firstFull a ≤ t} ∩ {t | r.gap a k t = π} := by
  ext t
  exact ⟨fun h1 => ⟨h1.1.le, h1.2⟩, fun h1 => ⟨lt_of_le_of_ne h1.1 fun e => h.ne (e ▸ h1.2), h1.2⟩⟩

theorem Aft.hit_mem (h : Aft a k r) : r.firstFull a < hit a k r ∧ r.gap a k (hit a k r) = π := by
  have hc : IsClosed {t | r.firstFull a < t ∧ r.gap a k t = π} := by
    rw [h.set_eq]; exact isClosed_Ici.inter (isClosed_eq (h.gc k) continuous_const)
  exact hc.csInf_mem h.ex (OrderBot.bddBelow _)

theorem Aft.le_iff (h : Aft a k r) (t : ℝ≥0) : hit a k r ≤ t ↔ ∃ n : ℕ, ds n ≤ t ∧ r.firstFull a ≤ ds n ∧ r ∈ visitEv (fun r => r.gap a k) π (ds n) t := by
  constructor
  · intro h1
    obtain ⟨q, h2, h3⟩ : ∃ n : ℕ, r.firstFull a < ds n ∧ ds n < hit a k r :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h.hit_mem.1)
    exact ⟨q, h3.le.trans h1, h2.le, (mem_visitEv (h.gc k) (h3.le.trans h1)).2 ⟨_, ⟨h3.le, h1⟩, h.hit_mem.2⟩⟩
  · rintro ⟨q, h1, h2, h3⟩
    obtain ⟨u, hu, h4⟩ := (mem_visitEv (h.gc k) h1).1 h3
    have : u ∈ {t | r.firstFull a < t ∧ r.gap a k t = π} := by rw [h.set_eq]; exact ⟨h2.trans hu.1, h4⟩
    exact (csInf_le (OrderBot.bddBelow _) this).trans hu.2

/-- **The time of the cut is a stop.** -/
theorem stop_hit {ρ : Measure Radial} (h1 : RecordStop ρ Radial.past fun r => r.firstFull a) (h2 : ∀ᵐ r ∂ρ, Aft a k r) :
    RecordStop ρ Radial.past (hit a k) := by
  refine N51_1Fin.stop_of_known fun t => ?_
  have h3 : ∀ q : {n : ℕ // ds n ≤ t}, Known ρ (observed fun r : Radial => r.past t)
      ({r | r.firstFull a ≤ (ds q.1)} ∩ visitEv (fun r => r.gap a k) π (ds q.1) t) := fun q => by
    refine N28_1Fin.known_inter (N28_1Fin.known_mono (N21_2Fin.observed_radPast_mono q.2) (h1.2 _)) ?_
    obtain ⟨A, hA, e⟩ := exists_visitEv (obs_gap a k) π (ds q.1) t
    exact ⟨_, ⟨A, hA, e.symm⟩, ae_of_all _ fun _ => Iff.rfl⟩
  obtain ⟨B, hB, he⟩ := N28_1Fin.known_iUnion h3
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, h2] with r h4 h5
  rw [← h4]
  show hit a k r ≤ t ↔ _
  rw [h5.le_iff]
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Subtype.exists, exists_prop]

end IGBlueprint.Lib.N51_4Fin
