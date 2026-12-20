import IGBlueprint.Lib.N20_2Ref
import IGBlueprint.Lib.N20_2Land
import QuantumZipper.Proofs.Thm11.NonSwallowing
import QuantumZipper.Proofs.Loewner.Algebra

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! # Node 20.2: the flow screen as an event of killed histories

The flow screen `FlowScreen` of node 15.1 (file `N20_2Ref`) quantifies over all points of a
half-disc and all forward solutions. Here it is made an event of the killed history:

* `fwdSol_shorten`, `mem_fwdHull_of_noSol`, `noSol_of_mem_fwdHull`: a point without a forward
  solution up to `v` is in the hull at `v`; a point in the hull at `v' < v` has none up to `v`;
* `HullScreen`: the same screen with rational times, the points of a dense sequence, and hulls;
  `hullScreen_of_flowScreen` and `flowScreen_of_hullScreen` (the hull complement is open);
* `measurableSet_mem_fwdHull`: hull membership is measurable in a driving process with continuous
  paths (the tamed characterization of QuantumZipper);
* `ScreenSet w`: the histories whose stage satisfies `HullScreen`; it is measurable
  (`measurableSet_screenSet`), it has full mass under the stage law of `.one .right 0 ρ` for
  `-2 < ρ < q/2 - 2` (proved on the canonical code law in `N20_2Restart`), and on a history it gives the flow screen
  of every continuous driver read off it (`flowScreen_of_mem_screenSet`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.LawUnique QuantumZipper

/-! ### Solutions and hulls -/

theorem fwdSol_shorten {W : ℝ → ℝ} {z : ℂ} {T T' : ℝ} {u : ℝ → ℂ}
    (h : IsForwardSol W z T u) (hT : T' ≤ T) : IsForwardSol W z T' u :=
  ⟨h.1.mono (Icc_subset_Icc_right hT), fun t ht => h.2 t ⟨ht.1, ht.2.trans hT⟩⟩

theorem mem_fwdHull_of_noSol {W : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : 0 < z.im)
    (h : ¬ ∃ U, IsForwardSol W z v U) : z ∈ fwdHull W v :=
  (LoewnerAlgebra.mem_fwdHull_iff hv z).2 ⟨hz, fun T _ ⟨U, hU⟩ =>
    le_of_not_gt fun hvT => h ⟨U, fwdSol_shorten hU hvT.le⟩⟩

theorem noSol_of_mem_fwdHull {W : ℝ → ℝ} {v' v : ℝ} (hv' : 0 ≤ v') (hlt : v' < v) {z : ℂ}
    (h : z ∈ fwdHull W v') : ¬ ∃ U, IsForwardSol W z v U := fun ⟨U, hU⟩ =>
  absurd (((LoewnerAlgebra.mem_fwdHull_iff hv' z).1 h).2 v (hv'.trans hlt.le) ⟨U, hU⟩)
    (not_le.2 hlt)

/-- Two continuous drivers that agree on `[0, T]` have the same hull at `T`. -/
theorem mem_fwdHull_congr {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ r ∈ Icc (0 : ℝ) T, W r = W' r) (a : ℂ) :
    a ∈ fwdHull W T ↔ a ∈ fwdHull W' T := by
  rw [NonSwallow.mem_fwdHull_iff_tamed hW hT, NonSwallow.mem_fwdHull_iff_tamed hW' hT]
  have hz : ∀ (k : ℕ) (q : ℚ), 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      tamedZ W (1 / ((k : ℝ) + 1)) a q = tamedZ W' (1 / ((k : ℝ) + 1)) a q :=
    fun k q hq0 hqT => tamedZ_congr_drive hW hW' (by positivity) hq0 a
      fun r hr => h r ⟨hr.1, hr.2.trans hqT⟩
  constructor
  · rintro ⟨ha, hk⟩
    refine ⟨ha, fun k => ?_⟩
    obtain ⟨q, hq0, hqT, hlt⟩ := hk k
    exact ⟨q, hq0, hqT, by rwa [← hz k q hq0 hqT]⟩
  · rintro ⟨ha, hk⟩
    refine ⟨ha, fun k => ?_⟩
    obtain ⟨q, hq0, hqT, hlt⟩ := hk k
    exact ⟨q, hq0, hqT, by rwa [hz k q hq0 hqT]⟩

/-! ### The screen with countably many tests -/

/-- A dense sequence of points of the plane. -/
def hullPts : ℕ → ℂ := TopologicalSpace.denseSeq ℂ

/-- If the points of the dense sequence in a half-disc are in the hull, the half-disc is. -/
theorem halfDisc_subset_hull {W : ℝ → ℝ} (hW : Continuous W) {v : ℝ} (hv : 0 ≤ v) {ε : ℝ}
    (h : ∀ k, 0 < (hullPts k).im → ‖hullPts k‖ < ε → hullPts k ∈ fwdHull W v) {z : ℂ}
    (hz : 0 < z.im) (hzε : ‖z‖ < ε) : z ∈ fwdHull W v := by
  by_contra hzK
  set O : Set ℂ := (H \ fwdHull W v) ∩ {y | ‖y‖ < ε} with hO
  have hOo : IsOpen O :=
    (FwdHolo.isOpen_compl_fwdHull hW hv).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hOo
    ⟨z, ⟨hz, hzK⟩, hzε⟩
  exact hk.1.2 (h k hk.1.1 hk.2)

/-- **The hull screen**: at every positive rational time before the lifetime, the points of the
dense sequence in some half-disc around `0` are in the hull. -/
def HullScreen (W : ℝ≥0 → ℝ) (life : ℝ≥0∞) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < life → ∃ n : ℕ, ∀ k : ℕ,
    0 < (hullPts k).im → ‖hullPts k‖ < 1 / ((n : ℝ) + 1) →
      hullPts k ∈ fwdHull (fun s : ℝ => W s.toNNReal) q

theorem hullScreen_of_flowScreen {W : ℝ≥0 → ℝ} {life : ℝ≥0∞} (h : FlowScreen W life) :
    HullScreen W life := by
  intro q hq hql
  have hq' : (0 : ℝ≥0) < (q : ℝ).toNNReal := Real.toNNReal_pos.2 hq
  obtain ⟨ε, hε, hscr⟩ := h _ hq' hql
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, fun k hk hkε => ?_⟩
  have hv : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq.le
  have := hscr (hullPts k) hk (hkε.trans hn)
  rw [hv] at this
  exact mem_fwdHull_of_noSol hq.le hk this

theorem flowScreen_of_hullScreen {W : ℝ≥0 → ℝ} (hW : Continuous W) {life : ℝ≥0∞}
    (h : HullScreen W life) : FlowScreen W life := by
  intro v hv hvl
  obtain ⟨q, hq0, hqv⟩ := exists_rat_btwn (show (0 : ℝ) < v from hv)
  have hql : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < life := by
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hvl
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0.le]; exact hqv.le
  obtain ⟨n, hn⟩ := h q hq0 hql
  have hWc : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun ζ hζ hζε => ?_⟩
  exact noSol_of_mem_fwdHull hq0.le hqv (halfDisc_subset_hull hWc hq0.le hn hζ hζε)

/-! ### Measurability -/

theorem drive_unit_eq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    drive 1 B ω = fun s : ℝ => B s.toNNReal ω := by
  funext s; simp [drive]

/-- **Hull membership is measurable** in a driving process with continuous paths. -/
theorem measurableSet_mem_fwdHull {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ)
    (hBc : ∀ ω, Continuous fun t => B t ω) (hBm : ∀ t, Measurable (B t)) {T : ℝ} (hT : 0 ≤ T)
    (a : ℂ) : MeasurableSet {ω | a ∈ fwdHull (fun s : ℝ => B s.toNNReal ω) T} := by
  have hWc : ∀ ω, Continuous fun s : ℝ => B s.toNNReal ω := fun ω =>
    (hBc ω).comp continuous_real_toNNReal
  have e : {ω | a ∈ fwdHull (fun s : ℝ => B s.toNNReal ω) T} =
      {_ω | 0 < a.im} ∩ ⋂ k : ℕ, ⋃ q : ℚ, {ω | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧
        (tamedZ (drive 1 B ω) (1 / ((k : ℝ) + 1)) a q).im < 2 * (1 / ((k : ℝ) + 1))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, drive_unit_eq]
    exact NonSwallow.mem_fwdHull_iff_tamed (hWc ω) hT
  rw [e]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun q => ?_)
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T
  · have hc : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hm := (measurable_tamed_drive 1 hc B hBc hq.1 fun r _ => hBm r).1
    have hm' : Measurable fun ω => (tamedZ (drive 1 B ω) (1 / ((k : ℝ) + 1)) a q).im :=
      Complex.measurable_im.comp (hm.comp (measurable_const.prodMk measurable_id))
    have e2 : {ω | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧
        (tamedZ (drive 1 B ω) (1 / ((k : ℝ) + 1)) a q).im < 2 * (1 / ((k : ℝ) + 1))} =
        {ω | (tamedZ (drive 1 B ω) (1 / ((k : ℝ) + 1)) a q).im < 2 * (1 / ((k : ℝ) + 1))} := by
      ext ω; simp only [mem_ofPred_eq, hq.1, hq.2, true_and]
    rw [e2]
    exact measurableSet_lt hm' measurable_const
  · have e2 : {ω | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧
        (tamedZ (drive 1 B ω) (1 / ((k : ℝ) + 1)) a q).im < 2 * (1 / ((k : ℝ) + 1))} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω h => hq ⟨h.1, h.2.1⟩
    rw [e2]; exact MeasurableSet.empty

/-! ### The screen event of histories -/

variable {w : Word}

/-- **The screen event**: the stage read off the history has the hull screen. -/
def ScreenSet (w : Word) : Set (HistorySpace w.left.length w.right.length) :=
  {γ | HullScreen (N2_3.stageOfHist w γ).W γ.1}

theorem measurableSet_screenSet : MeasurableSet (ScreenSet w) := by
  set B : ℝ≥0 → HistorySpace w.left.length w.right.length → ℝ :=
    fun t γ => (N2_3.stageOfHist w γ).W t with hB
  have hBc : ∀ γ, Continuous fun t => B t γ := fun γ =>
    (N2_3.continuous_stageOfPaths _).1.1
  have hBm : ∀ t, Measurable (B t) := fun t =>
    (N2_3.measurable_drive_W_at t).comp measurable_stageOfHist_toDrive
  have e : ScreenSet w = ⋂ q : ℚ, ({_γ | ¬ 0 < (q : ℝ)} ∪
      {γ : HistorySpace w.left.length w.right.length |
        ¬ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < γ.1} ∪
      ⋃ n : ℕ, ⋂ k : ℕ, ({_γ | ¬ (0 < (hullPts k).im ∧ ‖hullPts k‖ < 1 / ((n : ℝ) + 1))} ∪
        {γ | hullPts k ∈ fwdHull (fun s : ℝ => B s.toNNReal γ) q})) := by
    ext γ
    simp only [ScreenSet, HullScreen, mem_ofPred_eq, mem_iInter, mem_union, mem_iUnion, hB]
    constructor
    · intro h q
      by_cases h1 : 0 < (q : ℝ)
      · by_cases h2 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < γ.1
        · obtain ⟨n, hn⟩ := h q h1 h2
          refine Or.inr ⟨n, fun k => ?_⟩
          by_cases h3 : 0 < (hullPts k).im ∧ ‖hullPts k‖ < 1 / ((n : ℝ) + 1)
          · exact Or.inr (hn k h3.1 h3.2)
          · exact Or.inl h3
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    · intro h q h1 h2
      rcases h q with (h' | h') | ⟨n, hn⟩
      · exact absurd h1 h'
      · exact absurd h2 h'
      · refine ⟨n, fun k hk hkε => ?_⟩
        rcases hn k with h3 | h3
        · exact absurd ⟨hk, hkε⟩ h3
        · exact h3
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : 0 < (q : ℝ)
  · exact ((MeasurableSet.const _).union
      (measurableSet_lt measurable_const measurable_fst).compl).union
      (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
        (MeasurableSet.const _).union (measurableSet_mem_fwdHull B hBc hBm hq.le _))
  · have hu : ({_γ | ¬ 0 < (q : ℝ)} : Set (HistorySpace w.left.length w.right.length)) = univ :=
      eq_univ_of_forall fun _ => hq
    rw [hu, univ_union, univ_union]
    exact MeasurableSet.univ

/-- Hull screens transfer between continuous drivers that agree before the lifetime. -/
theorem hullScreen_congr {W W' : ℝ≥0 → ℝ} (hW : Continuous W) (hW' : Continuous W')
    {life : ℝ≥0∞} (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < life → W t = W' t) (hH : HullScreen W life) :
    HullScreen W' life := by
  intro q hq hql
  obtain ⟨n, hn⟩ := hH q hq hql
  refine ⟨n, fun k hk hkε => ?_⟩
  refine (mem_fwdHull_congr (hW.comp continuous_real_toNNReal)
    (hW'.comp continuous_real_toNNReal) hq.le (fun r hr => h _ ?_) _).1 (hn k hk hkε)
  exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hr.2)) hql

/-- The stage driver read from a killed history is the path's driver before the lifetime. -/
theorem stageOfHist_W_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {V : Ω → ℝ≥0∞} {ω : Ω} {gW : ℝ≥0 → ℝ} (hgW : Continuous gW) (hgW0 : gW 0 = 0)
    (hWg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → W t ω = gW t) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < V ω) :
    (N2_3.stageOfHist w (killedHistory W VL VR V ω)).W t = gW t := by
  set γ := killedHistory W VL VR V ω with hγ
  have hcoord : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω →
      N2_3.histCoord (fun v : DrivingValue w.left.length w.right.length => v.1) γ t = gW t := by
    intro t ht
    refine N2_3.histCoord_eq hgW.continuousAt fun n => ?_
    have hd : ((dyadicTime (lowerDyadic t n) : ℝ≥0) : ℝ≥0∞) < V ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyadicTime_lowerDyadic_le t n)) ht
    simp only [hγ, killedHistory]
    rw [if_pos hd]
    exact hWg _ hd
  exact frzPath_eq_of_lt hgW hgW0 hcoord ht

/-- **Reading the screen event on a path**: if the killed history of a path lies in the screen
event, every continuous driver from `0` that agrees with the path before the lifetime has the flow
screen. -/
theorem flowScreen_of_mem_screenSet {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {V : Ω → ℝ≥0∞} {ω : Ω} (hmem : killedHistory W VL VR V ω ∈ ScreenSet w)
    {gW : ℝ≥0 → ℝ} (hgW : Continuous gW) (hgW0 : gW 0 = 0)
    (hWg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → W t ω = gW t) : FlowScreen gW (V ω) :=
  flowScreen_of_hullScreen hgW (hullScreen_congr
    (N2_3.continuous_stageOfPaths _).1.1 hgW (fun _ ht => stageOfHist_W_eq hgW hgW0 hWg ht) hmem)

/-- **Writing the screen event on a path**: the converse of `flowScreen_of_mem_screenSet`. -/
theorem mem_screenSet_of_flowScreen {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {V : Ω → ℝ≥0∞} {ω : Ω} {gW : ℝ≥0 → ℝ} (hgW : Continuous gW) (hgW0 : gW 0 = 0)
    (hWg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → W t ω = gW t) (hscr : FlowScreen gW (V ω)) :
    killedHistory W VL VR V ω ∈ ScreenSet w :=
  hullScreen_congr hgW (N2_3.continuous_stageOfPaths _).1.1
    (fun _ ht => (stageOfHist_W_eq hgW hgW0 hWg ht).symm) (hullScreen_of_flowScreen hscr)

end IGBlueprint.Lib.N20_2
