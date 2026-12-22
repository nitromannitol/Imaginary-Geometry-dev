import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N7_4WallAlgebra

/-!
# Node 7.4, Module 3 (board draft): Conditional pocket fields on the survival event `{c.finish = pole}`

For any ordinary `k` and any `ready` (not necessarily `legal`) word `w`:
1. If a generated stage `a` has `a.path.finish = pole`, then `a.life = ⊤` (`life_top_of_finish_pole`).
2. Whenever `a.life = ⊤`, EVERY pocket `q` with `q.ofChord a.path` satisfies `N4_5ZF.Good a q`
   (`Or.inl (Or.inl htop)`), hence `N4_5ZL.Frozen k w a q` (`frozen_good`) and the exact closing-time
   mean identification (`closing_eq_of_life_top`, `eqOn_meanObs_of_life_top`).
3. Combining with `N4_5ConditionalAll`'s unconditional `hchar` and `N4_5KernelMean`'s compact mean
   transfer yields `survive_pocketFields`: for `(paired k w).map Prod.fst`-a.e. `c` with
   `c.finish = pole`, the conditional kernel `(paired k w).condKernel c` gives the exact GFF
   boundary law on EVERY pocket `q.ofChord c` AND independence (`Across`) across distinct pockets!
4. Restricting `paired k (p.actual k)` to `{z | p.avoids z.1}` and normalizing gives `μ_pair` with
   first marginal `p.ordinaryLaw k` and the exact conditional pocket-field law on the full-ray
   side pockets `incident M s.sign` (`restrict_avoids_given`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5ZS
open IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve
open IGBlueprint.Lib.N4_5KernelMean IGBlueprint.Lib.N4_5KernelUnion
open IGBlueprint.Lib.N4_5MeanAtTime

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "BallCode" => ℚ × ℚ × ℚ

/-! ### Survival implies infinite stage lifetime -/

theorem life_top_of_finish_pole {a : Stage} (hg : a.generated) (hpole : a.path.finish = pole) :
    a.life = ⊤ := by
  by_contra hlt
  have hfin : a.life < ⊤ := lt_top_iff_ne_top.2 hlt
  have hgood := PathMeasurable.good_of_generated hg
  have heq : a.path.finish = PathMeasurable.raw a 1 := by
    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw]
  rw [PathMeasurable.raw_apply, if_pos hgood] at heq
  have hraw1 : Stage.fromTime a (1 : unitInterval) = pt (a.η a.life.toNNReal) := by
    unfold Stage.fromTime Stage.endPoint
    rw [if_neg (show ¬ ((1 : unitInterval) : ℝ) < 1 from lt_irrefl 1), if_neg hlt]
  rw [hraw1] at heq
  exact OnePoint.coe_ne_infty _ (heq.symm.trans hpole)

/-! ### All-pockets closing time and mean at infinite lifetime -/

theorem closing_eq_of_life_top {k : ℝ} {w : Word} {a : Stage} {q : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (htop : a.life = ⊤)
    (hq : q.ofChord a.path) (hF : N4_5ZL.Frozen k w a q) {z : ℂ}
    (hz : z ∈ points q.dom) : closing a z = closeTime a q := by
  have hH : z ∈ QuantumZipper.H := (pocket_sub_offTr hq hz).1
  have hs₁ : closeTime a q ≤ QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hd := N4_5ZM.disjoint_hull hq hF ht
    have hn : z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (t : ℝ) :=
      fun h => Set.disjoint_left.1 hd hz h
    have hi : ENNReal.ofReal (t : ℝ) < QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z :=
      lt_of_not_ge fun h => hn ⟨hH, h⟩
    rw [ENNReal.ofReal_coe_nnreal] at hi
    exact hi.le
  refine le_antisymm ?_ (le_min hF.1 hs₁)
  rcases hF.1.eq_or_lt with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · have h := (pocket_sub_hull ha hs hq (Or.inl (Or.inl htop)) he hz).2
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt he)] at h
    exact (min_le_right _ _).trans h

theorem eqOn_meanObs_of_life_top {k : ℝ} {w : Word} {a : Stage} (ha : a.generated)
    (hf : a.toDrive.frozen w) (hs : N2_8.SimpleStage a) (htr : a.toDrive.transports w)
    (htop : a.life = ⊤) {q : Pocket} (hq : q.ofChord a.path) (hF : N4_5ZL.Frozen k w a q) :
    EqOn (fun z => meanObs k w (z, a)) (closingMean k w a) (points q.dom) := by
  intro z hz
  have hzH := (pocket_sub_offTr hq hz).1
  have hclose := closing_eq_of_life_top ha hs htop hq hF hz
  have hpos := closeTime_pos ha hs hq (Or.inl (Or.inl htop))
  have hT : 0 < closing a z := hclose.symm ▸ hpos
  have hle : closing a z ≤ a.life := min_le_left _ _
  have he : (fun n => meanStep k w n (z, a)) =
      (fun n => N4_5W.stageMean k w a (approach (closing a z) n) z) := by
    funext n
    rw [meanStep_eq, closeObs_eq hf.1 hzH]
    have ht := approach_lt hT n
    have ht' := ht.trans_le hle
    have hz' : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal)
        (approach (closing a z) n : ℝ) := ⟨hzH, fun h => Set.disjoint_left.1
          (N4_5ZM.disjoint_hull hq hF (hclose ▸ ht)) hz h⟩
    exact stageMeanObs_eq hf.1 ht' hz' (N4_5MeanObserveCorrect.mark_order htr ht').1
      (N4_5MeanObserveCorrect.mark_order htr ht').2
  unfold meanObs closingMean
  change limsup (fun n => meanStep k w n (z, a)) atTop =
    limsup (fun n => N4_5W.stageMean k w a (approach (closing a z) n) z) atTop
  rw [he]

/-- Union of all pockets of a chord `c` (without the `eligible` filter). -/
def VsAll (c : Curve) : Set ℂ := ⋃ (q : Pocket) (_ : q.ofChord c), points q.dom

theorem isOpen_VsAll (c : Curve) : IsOpen (VsAll c) :=
  isOpen_iUnion fun q => isOpen_iUnion fun _ => q.dom.isOpen

def VsAllO (c : Curve) : TopologicalSpace.Opens ℂ := ⟨VsAll c, isOpen_VsAll c⟩

theorem VsAll_sub (c : Curve) : VsAll c ⊆ H \ c.finiteTrace :=
  iUnion₂_subset fun _ hq => pocket_sub_offTr hq

theorem isOpen_offTr_diff_VsAll (c : Curve) : IsOpen ((H \ c.finiteTrace) \ VsAll c) := by
  set A := H \ c.finiteTrace
  have hAo : IsOpen A := (offTr c).isOpen
  refine isOpen_iff_mem_nhds.2 fun z hz => Filter.mem_of_superset
    ((hAo.connectedComponentIn).mem_nhds (mem_connectedComponentIn hz.1)) fun y hy =>
      ⟨connectedComponentIn_subset _ _ hy, fun hyV => hz.2 ?_⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hyV
  obtain ⟨z₀, -, e⟩ := hq.2.2.2.1
  rw [e] at hyq
  refine mem_iUnion₂.2 ⟨q, hq, ?_⟩
  rw [e, connectedComponentIn_eq hyq, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hz.1

theorem isOpen_VsAll_diff {c : Curve} {q : Pocket} (hq : q.ofChord c) :
    IsOpen (VsAll c \ points q.dom) := by
  have e : VsAll c \ points q.dom = VsAll c ∩ ((H \ c.finiteTrace) \ points q.dom) := by
    ext z; exact ⟨fun h => ⟨h.1, VsAll_sub c h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (isOpen_VsAll c).inter (isOpen_diff_comp (offTr c).isOpen hq.2.2.2.1)

/-- Deterministic all-pocket version of `N4_5ZR.pocketFields_on` (for any open `U` containing
all `q.ofChord c` and splitting off each of them). -/
theorem allPocketFields_on {k : ℝ} {w : Word} {c : Curve} {μ : Measure HField}
    (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (hUH : U ≤ hWin)
    (hdU : ∀ q : Pocket, q.ofChord c → points q.dom ⊆ U)
    (hsplit : ∀ q : Pocket, q.ofChord c → IsOpen ((U : Set ℂ) \ points q.dom))
    (hG : LQGMetric.IsZBGFFProcess U (offProc U m) μ)
    (hM : ∀ q : Pocket, q.ofChord c → PocketMean k w q m) :
    (∀ q : Pocket, q.ofChord c →
      InteractingSLE.IsGFFWithBoundaryData μ (q.inPocket k) (q.pocketHeights w k) (q.changes w)) ∧
    Across μ (fun q => q.ofChord c) (fun q => q.inPocket k) := by
  have hdU' : ∀ q : Pocket, q.ofChord c → (pc q).dom ≤ U := fun q hq z hz =>
    hdU q hq (by rw [← coe_pc_dom hq]; exact hz)
  have hsplit' : ∀ q : Pocket, q.ofChord c → IsOpen ((U : Set ℂ) \ (pc q).dom) := fun q hq => by
    rw [coe_pc_dom hq]
    exact hsplit q hq
  refine ⟨fun q hq => ⟨?_, fun u₀ hu₀ => ?_⟩, fun n q hq hinj => ?_⟩
  · have hc := pc_conformal hq
    have e : q.inPocket k = InteractingSLE.Chart.chartTransport hc 1 0 (-chi k) := funext fun h =>
      pullAdd_eq_pchart hc (pocket_facts hq).2.2.1 (pocket_facts hq).2.2.2.2 (chi k) h
    rw [e]
    exact InteractingSLE.Chart.measurable_chartTransport hc 1 0 (-chi k)
  · have hc := pc_conformal hq
    have hz := zbgff_pull hc (hdU' q hq) (hsplit' q hq) hG
    convert hz using 2 with φ
    funext h
    rw [inPocket_eq, pull_apply hc (pocket_facts hq).2.2.1 (pocket_facts hq).2.2.2.2
      (hdU' q hq) hUH (chi k) m h φ, hM q hq u₀ hu₀ φ]
    ring
  · have hdisj : Pairwise fun i j => Disjoint ((pc (q i)).dom : Set ℂ) ((pc (q j)).dom) := by
      intro i j hij
      rw [coe_pc_dom (hq i), coe_pc_dom (hq j)]
      refine disjoint_comp (hq i).2.2.2.1 (hq j).2.2.2.1 fun he => hij (hinj ?_)
      exact TopologicalSpace.Opens.ext he
    exact indep_pull (fun i => localCoord (q i).chart) (fun i => (q i).arg)
      (fun i => pc_conformal (hq i)) (fun i => (pocket_facts (hq i)).2.2.1)
      (fun i => (pocket_facts (hq i)).2.2.2.2) (fun i => hdU' (q i) (hq i)) hUH
      (fun i => hsplit' (q i) (hq i)) hdisj (chi k) hG

/-- Splitting a test supported in `ob s ⊆ VsAll c` into a finite sum of cuts, each supported
in a single pocket `q.ofChord c` (all-pocket version of `N4_5ZS.exists_sum_cut`). -/
theorem exists_sum_cut_all {c : Curve} {s : Finset BallCode} (Φ : HTest)
    (hΦ : tsupport Φ ⊆ ob s) (hs : ob s ⊆ VsAll c) :
    ∃ d : Finset (Finset BallCode),
      (∀ U ∈ d, ∃ q : Pocket, q.ofChord c ∧ tsupport (cut Φ U) ⊆ points q.dom) ∧
      Φ = ∑ U ∈ d, cut Φ U := by
  let A := H \ c.finiteTrace
  let D := connectedComponentIn A
  let d := (s.filter fun q => 0 < (q.2.2 : ℝ)).image (D ∘ ctr)
  let t := fun U => s.filter fun q => 0 < (q.2.2 : ℝ) ∧ D (ctr q) = U
  have hsA : ob s ⊆ A := hs.trans (VsAll_sub c)
  have hctr : ∀ q ∈ s, 0 < (q.2.2 : ℝ) → ctr q ∈ ob s :=
    fun q hq hr => mem_iUnion₂.2 ⟨q, hq, Metric.mem_ball_self hr⟩
  have hpocket : ∀ U ∈ d, ∃ q : Pocket, q.ofChord c ∧ points q.dom = U := by
    intro U hU
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hqs, hqr⟩ := Finset.mem_filter.1 hq₀
    obtain ⟨q, hq, hqq⟩ := mem_iUnion₂.1 (hs (hctr q₀ hqs hqr))
    obtain ⟨x, -, hx⟩ := hq.2.2.2.1
    rw [hx] at hqq
    exact ⟨q, hq, hx.trans (connectedComponentIn_eq hqq)⟩
  have hcluster : ∀ x : ℂ, ob (t (D x)) = ob s ∩ D x := fun x => by
    ext z
    constructor
    · intro hz
      obtain ⟨q₀, hq₀, hzq⟩ := mem_iUnion₂.1 hz
      obtain ⟨hqs, hqr, hqx⟩ := Finset.mem_filter.1 hq₀
      have hb : Metric.ball (ctr q₀) (q₀.2.2 : ℝ) ⊆ ob s :=
        fun _ hy => mem_iUnion₂.2 ⟨q₀, hqs, hy⟩
      have hcomp := Metric.isPreconnected_ball.subset_connectedComponentIn
        (Metric.mem_ball_self hqr) (hb.trans hsA)
      exact ⟨hb hzq, hqx ▸ hcomp hzq⟩
    · rintro ⟨hz, hzx⟩
      obtain ⟨q₀, hq₀, hzq⟩ := mem_iUnion₂.1 hz
      have hqr := dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)
      have hb : Metric.ball (ctr q₀) (q₀.2.2 : ℝ) ⊆ ob s :=
        fun _ hy => mem_iUnion₂.2 ⟨q₀, hq₀, hy⟩
      have hzq' := Metric.isPreconnected_ball.subset_connectedComponentIn
        (Metric.mem_ball_self hqr) (hb.trans hsA) hzq
      exact mem_iUnion₂.2 ⟨q₀, Finset.mem_filter.2 ⟨hq₀, hqr,
        (connectedComponentIn_eq hzq').trans (connectedComponentIn_eq hzx).symm⟩, hzq⟩
  have he : ∀ U ∈ d, ob (t U) = ob s ∩ U := fun U hU => by
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hU
    exact hcluster (ctr q₀)
  have hcut : ∀ U ∈ d, (cut Φ (t U) : ℂ → ℝ) = (ob s ∩ U).indicator Φ := fun U hU => by
    obtain ⟨q, hq, hqU⟩ := hpocket U hU
    rw [← he U hU]
    refine cut_eq_indicator Φ ?_ hΦ
    rw [he U hU, ← hqU]
    have hdiff : ob s \ (ob s ∩ points q.dom) = ob s ∩ ((H \ c.finiteTrace) \ points q.dom) := by
      ext z; exact ⟨fun h => ⟨h.1, hsA h.1, fun hq' => h.2 ⟨h.1, hq'⟩⟩,
        fun h => ⟨h.1, fun h' => h.2.2 h'.2⟩⟩
    rw [hdiff]
    exact (isOpen_ob s).inter (isOpen_diff_comp (offTr c).isOpen hq.2.2.2.1)
  have hts : ∀ U ∈ d, tsupport (cut Φ (t U) : ℂ → ℝ) ⊆ U := fun U hU z hz => by
    obtain ⟨q, hq, hqU⟩ := hpocket U hU
    rw [hcut U hU] at hz
    have h1 : z ∈ tsupport Φ :=
      closure_mono (fun w hw => by
        by_contra h
        rw [Function.notMem_support] at h
        exact hw (by simp [Set.indicator, h])) hz
    have h2 : z ∈ ob s := hΦ h1
    have h3 : z ∈ closure (ob s ∩ U) :=
      closure_mono (fun w hw => by by_contra h; exact hw (by simp [Set.indicator, h])) hz
    by_contra hnotU
    have hdiff_open : IsOpen (ob s \ (ob s ∩ U)) := by
      rw [← hqU]
      have hdiff : ob s \ (ob s ∩ points q.dom) = ob s ∩ ((H \ c.finiteTrace) \ points q.dom) := by
        ext w; exact ⟨fun h => ⟨h.1, hsA h.1, fun hq' => h.2 ⟨h.1, hq'⟩⟩,
          fun h => ⟨h.1, fun h' => h.2.2 h'.2⟩⟩
      rw [hdiff]
      exact (isOpen_ob s).inter (isOpen_diff_comp (offTr c).isOpen hq.2.2.2.1)
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h3 _ hdiff_open ⟨h2, fun h => hnotU h.2⟩
    exact hw1.2 hw2
  refine ⟨d.image t, fun V hV => ?_, ?_⟩
  · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hV
    obtain ⟨q, hq, hqU⟩ := hpocket U hU
    exact ⟨q, hq, hqU ▸ hts U hU⟩
  · ext z
    have hsum : (∑ V ∈ d.image t, cut Φ V : HTest) z = ∑ V ∈ d.image t, (cut Φ V : ℂ → ℝ) z := by
      refine Finset.induction_on (d.image t) (by simp) fun a s' ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change cut Φ a z + (∑ V ∈ s', cut Φ V : HTest) z = _
      rw [ih]
    rw [hsum]
    by_cases hzs : z ∈ ob s
    · have hDz_mem : D z ∈ d := by
        obtain ⟨q₀, hq₀, hzq⟩ := mem_iUnion₂.1 hzs
        have hqr := dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)
        have hb : Metric.ball (ctr q₀) (q₀.2.2 : ℝ) ⊆ ob s :=
          fun _ hy => mem_iUnion₂.2 ⟨q₀, hq₀, hy⟩
        have hcomp := Metric.isPreconnected_ball.subset_connectedComponentIn
          (Metric.mem_ball_self hqr) (hb.trans hsA) hzq
        exact Finset.mem_image.2 ⟨q₀, Finset.mem_filter.2 ⟨hq₀, hqr⟩,
          connectedComponentIn_eq hcomp⟩
      have hinj : Set.InjOn t d := fun U₁ hU₁ U₂ hU₂ heq => by
        obtain ⟨q₁, hq₁, hU₁e⟩ := Finset.mem_image.1 hU₁
        obtain ⟨hqs₁, hqr₁⟩ := Finset.mem_filter.1 hq₁
        have hmem1 : ctr q₁ ∈ ob s ∩ U₁ := ⟨hctr q₁ hqs₁ hqr₁, hU₁e ▸ mem_connectedComponentIn (hsA (hctr q₁ hqs₁ hqr₁))⟩
        rw [← he U₁ hU₁, heq, he U₂ hU₂] at hmem1
        obtain ⟨q₂, hq₂, hU₂e⟩ := Finset.mem_image.1 hU₂
        have h1 : ctr q₁ ∈ D (ctr q₂) := by
          change ctr q₁ ∈ (D ∘ ctr) q₂
          rw [hU₂e]
          exact hmem1.2
        have h2 : D (ctr q₂) = D (ctr q₁) := connectedComponentIn_eq h1
        exact hU₁e.symm.trans (h2.symm.trans hU₂e)
      rw [Finset.sum_image (f := fun V => (cut Φ V : ℂ → ℝ) z) (fun U₁ hU₁ U₂ hU₂ h => hinj hU₁ hU₂ h),
        Finset.sum_eq_single (D z)]
      · rw [hcut (D z) hDz_mem]
        exact (indicator_of_mem (s := ob s ∩ D z) ⟨hzs, mem_connectedComponentIn (hsA hzs)⟩ _).symm
      · intro U hU hne
        rw [hcut U hU, indicator_of_notMem]
        rintro ⟨_, hzU⟩
        obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.1 hU
        exact hne (connectedComponentIn_eq hzU)
      · intro hnot; exact (hnot hDz_mem).elim
    · have hΦ0 : Φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzs (hΦ h)
      rw [hΦ0]
      symm
      refine Finset.sum_eq_zero fun V hV => ?_
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hV
      rw [hcut U hU, indicator_of_notMem (fun h => hzs h.1)]

/-- **Conditional pocket fields on the survival event `{c.finish = pole}`**:
for any ordinary `k` and any `ready` (not necessarily `legal`) word `w`, almost every chord
reaching `pole` has the exact GFF boundary law on EVERY pocket `q.ofChord c` and independence
across distinct pockets under `(paired k w).condKernel c`. -/
theorem survive_pocketFields {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
    ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole →
      (∀ q : Pocket, q.ofChord c →
        InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c)
          (q.inPocket k) (q.pocketHeights w k) (q.changes w)) ∧
      Across ((paired k w).condKernel c) (fun q => q.ofChord c) (fun q => q.inPocket k) := by
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  haveI : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  let S := runMax R
  have hS := runMax_stop hR
  have hmono := runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    rw [show (fun n => S n ω) = fun n => R n ω from funext (runMax_eq hω.1)]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (S n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hSC hXm hfg r S hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    exact Measure.map_congr (hZe.mono fun _ hω => by simp only [Function.comp_apply, hω])
  have hZlaw : e.law.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]; rfl
  obtain ⟨G, hGm, hGmap, hGa⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  rw [← N4_5ZT.paired_fst hk.1 hw.1] at hGa
  have hGsample := ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hGa)
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hw
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hSC.1, hSC.2.1.1⟩
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple,
      htr, hZe, hSl 0] with ω hGω hfgω hinit hs htr he hpos
    obtain ⟨hp, hf, hg, hsG, hW0, htrG, -⟩ := hGω
    have he' : (X ω).path = (G (Z ω)).path := he.symm.trans hp.symm
    have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hs.1 hsG.1 hfgω.1.1 hf.1
      hinit.1 hW0 he').1
    have hposG : (0 : ℝ≥0∞) < (G (Z ω)).life := hlife ▸ (bot_le.trans_lt hpos)
    have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hregG : N2_3.Regular w (G (Z ω)) := by
      refine ⟨hf, hg, hW0, ?_, ?_⟩
      · intro i; obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsLeftForceImage.apply_zero hv)
      · intro j; obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsRightForceImage.apply_zero hv)
    exact N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hs hsG htr.2 htrG he'
  let M : Curve → ℂ → ℝ := fun c z => meanObs k w (z, G c)
  have hMall : ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole →
      LocallyIntegrableOn (M c) (VsAll c) ∧ ∀ q : Pocket, q.ofChord c → PointMean k w q (M c) := by
    filter_upwards [hGa] with c hc hpole
    obtain ⟨hpath, hf, hg, hs, hW0, htr, -⟩ := hc
    have htop : (G c).life = ⊤ := life_top_of_finish_pole hg (by rw [hpath, hpole])
    have hF : ∀ q : Pocket, q.ofChord (G c).path → N4_5ZL.Frozen k w (G c) q := fun q hq =>
      N4_5ZL.frozen_good k w hg hf hs hW0 htr hq (Or.inl (Or.inl htop))
    have hpt : ∀ q : Pocket, q.ofChord c → PointMean k w q (M c) := fun q hq => by
      have hq' : q.ofChord (G c).path := by rwa [hpath]
      have hFq := hF q hq'
      obtain ⟨u, hu, hlu⟩ := hFq.2.2
      refine ⟨u, hu, fun z hz => ?_⟩
      have hzp : localCoord q.chart z ∈ points q.dom := by
        rw [← (pocket_facts hq').2.2.2.1]; exact mem_image_of_mem _ hz
      have hmeq := eqOn_meanObs_of_life_top hg hf hs htr htop hq' hFq hzp
      dsimp only [M] at hmeq ⊢
      rw [hmeq]
      have hclose := closing_eq_of_life_top hg hs htop hq' hFq hzp
      have hpos := closeTime_pos hg hs hq' (Or.inl (Or.inl htop))
      have hseq := approach_tendsto (hclose.symm ▸ hpos)
      rw [hclose] at hseq
      have htend := (hlu.tendsto_at hz).comp hseq
      exact htend.limsup_eq.symm.trans (by unfold closingMean; rw [hclose]; rfl) |>.symm
    have hloc : LocallyIntegrableOn (M c) (VsAll c) := by
      have hcont : ContinuousOn (M c) (VsAll c) := fun z hz => by
        obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
        have hq' : q.ofChord (G c).path := by rwa [hpath]
        exact ((N4_5PointMean.continuousOn_pointMean hq' (hpt q hq) z hzq).continuousAt
          (q.dom.isOpen.mem_nhds hzq)).continuousWithinAt
      exact hcont.locallyIntegrableOn (isOpen_VsAll c).measurableSet
    exact ⟨hloc, hpt⟩
  -- For each fixed test `Φ`, kernel mean agrees with `∫ M c * Φ` on every pocket `q.ofChord c` when `c.finish = pole`
  have hmean_single : ∀ Φ : HTest, ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole →
      ∀ q : Pocket, q.ofChord c → tsupport Φ ⊆ points q.dom →
        kernelMean k w Φ c = ∫ z, M c z * Φ z := fun Φ => by
    have hall : ∀ s : Finset BallCode, ∀ᵐ c ∂(paired k w).map Prod.fst,
        tsupport Φ ⊆ Kc s → Kc s ⊆ H → IsPreconnected (Kc s) → (Kc s).Nonempty →
        c.finish = pole → ∀ q : Pocket, q.ofChord c → Kc s ⊆ points q.dom →
          kernelMean k w Φ c = ∫ z, M c z * Φ z := fun s => by
      by_cases hs : tsupport Φ ⊆ Kc s ∧ Kc s ⊆ H ∧ IsPreconnected (Kc s) ∧ (Kc s).Nonempty
      · obtain ⟨hΦs, hKH, hKp, ⟨z₀, hz₀⟩⟩ := hs
        have hK : IsCompact (Kc s) := isCompact_Kc s
        have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
        obtain ⟨τ, hτ, hτlim, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hw hSC hXm hfg r
          hS hmono hSl hSt Φ hK hKp hKH hz₀ hΦs
        choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
        choose Tτ hTτ hTτe using fun n => N4_5StopRead.exists_stop_read hFD (hτ n)
        let C : Curve → ℝ≥0∞ := fun c => closeObs (z₀, G c)
        have hCm : Measurable C := measurable_closeObs.comp (measurable_const.prodMk hGm)
        let U : ℕ → Curve → ℝ≥0∞ := fun n c => if C c < (G c).life then Tτ n c else TS n c
        have hUm (n : ℕ) : Measurable (U n) := Measurable.ite
          (measurableSet_lt hCm ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm))
          (hTτ n) (hTS n)
        let A : ℕ → Curve → ℝ := fun n c => pairAtTime k w Φ (G c, (U n c).toNNReal)
        have hAm (n : ℕ) : Measurable (A n) := (measurable_pairAtTime k w Φ).comp
          (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hUm n)))
        have hUae : ∀ᵐ ω ∂e.law, C (Z ω) = closing (X ω) z₀ ∧ ∀ n, U n (Z ω) =
            if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω := by
          filter_upwards [hfg, hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hTτe] with ω hf he hs' ht'
          change X ω = G (Z ω) at he
          have hCeq : C (Z ω) = closing (X ω) z₀ := by
            change closeObs (z₀, G (Z ω)) = _; rw [← he, closeObs_eq hf.1.1 (hKH hz₀)]
          exact ⟨hCeq, fun n => by simp only [U, hCeq, ← he, hs' n, ht' n, S]⟩
        have hULim : ∀ᵐ c ∂(paired k w).map Prod.fst,
            (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c)) := by
          rw [← hZlaw]
          have hm : MeasurableSet {c | (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c))} := by
            rw [setOf_and, setOf_forall]
            exact (MeasurableSet.iInter fun n => measurableSet_lt (hUm n) hCm).inter
              (measurableSet_tendsto_fun (l := atTop) hUm hCm)
          refine (ae_map_iff hZm.aemeasurable hm).2 ?_
          filter_upwards [hUae, hτlim, ae_all_iff.2 hSl, hSt] with ω hU hτ hSlt hSlimit
          by_cases hc : closing (X ω) z₀ < (X ω).life
          · simpa only [hU.1, hU.2, if_pos hc] using hτ
          · have he : closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
            simpa only [hU.1, hU.2, if_neg hc, he, lt_irrefl, if_false] using And.intro hSlt hSlimit
        have hi := N4_5T.integrable_eval hSC Φ
        have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
          (condExp_kernelMean hZm hhm hPair Φ hi)
        have hALim : ∀ᵐ c ∂(paired k w).map Prod.fst, Kc s ⊆ (offTr c : Set ℂ) →
            Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c)) := by
          rw [← hZlaw]
          have hm : MeasurableSet {c : Curve | Kc s ⊆ (offTr c : Set ℂ) →
              Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
            have e : {c : Curve | Kc s ⊆ (offTr c : Set ℂ) → Tendsto (fun n => A n c) atTop
                (𝓝 (kernelMean k w Φ c))} = {c | Kc s ⊆ (offTr c : Set ℂ)}ᶜ ∪
                {c | Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
              ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
            rw [e]
            exact (N4_5ZV.measurableSet_compact_subset_offTr hK).compl.union
              (measurableSet_tendsto_fun (l := atTop) hAm (measurable_kernelMean Φ))
          refine (ae_map_iff hZm.aemeasurable hm).2 ?_
          filter_upwards [hlimit, hZe, hGZ, hUae, hJ] with ω hl he hg hU hj hKT
          have hKT' : Kc s ⊆ H \ (X ω).path.finiteTrace := by rwa [← he]
          have h := hl hKT'; rw [hj] at h
          exact h.congr fun n => by change X ω = G (Z ω) at hg; simp only [A, hU.2, ← hg, S]
        filter_upwards [hGa, hMall, hULim, hALim] with c hGa hm hU hA _ _ _ _ hpole q hq hKp'
        obtain ⟨hpath, hf, hg, hs', hW0, htr, -⟩ := hGa
        have htop : (G c).life = ⊤ := life_top_of_finish_pole hg (by rw [hpath, hpole])
        have hq' : q.ofChord (G c).path := by rwa [hpath]
        have hF := N4_5ZL.frozen_good k w hg hf hs' hW0 htr hq' (Or.inl (Or.inl htop))
        have hc : C c = closeTime (G c) q := by
          change closeObs (z₀, G c) = _
          rw [closeObs_eq hf.1 (hKH hz₀), closing_eq_of_life_top hg hs' htop hq' hF (hKp' hz₀)]
        have hU' (n : ℕ) : U n c < closeTime (G c) q := hc ▸ hU.1 n
        have hseq : Tendsto (fun n => (U n c).toNNReal) atTop
            (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime (G c) q)) := by
          rw [tendsto_comap_iff]
          have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (U n c).toNNReal) = fun n => U n c :=
            funext fun n => ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))
          rw [e]; exact tendsto_nhdsWithin_iff.2 ⟨hc ▸ hU.2, Eventually.of_forall hU'⟩
        have hlim := N4_5ZM.tendsto_pair_frozen k w (hf.1.comp continuous_real_toNNReal)
          hW0 hq' hF ((hm hpole).2 q hq) Φ (hΦs.trans hKp')
        have hfin : Tendsto (fun n => A n c) atTop (𝓝 (∫ z, M c z * Φ z)) := by
          refine (hlim.comp hseq).congr fun n => ?_
          have ht : ((U n c).toNNReal : ℝ≥0∞) < closeTime (G c) q := by
            rw [ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))]; exact hU' n
          have hd := (N4_5ZM.disjoint_hull hq' hF ht).mono_left (hΦs.trans hKp')
          exact (pairAtTime_eq hf htr (ht.trans_le hF.1) Φ hd).symm
        exact tendsto_nhds_unique (hA (hKp'.trans (pocket_sub_offTr hq))) hfin
      · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
    filter_upwards [ae_all_iff.2 hall] with c hc hpole q hq hΦ
    obtain ⟨z, hz, e⟩ := hq.2.2.2.1
    have hpo : IsOpen (points q.dom) := q.dom.isOpen
    have hpc : IsPreconnected (points q.dom) := e ▸ isPreconnected_connectedComponentIn
    have hzp : z ∈ points q.dom := e ▸ mem_connectedComponentIn hz
    have hqH : points q.dom ⊆ H := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
    obtain ⟨s, hKs, hsp, hsc, hzs⟩ := exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦ
    exact hc s hKs (hsp.trans hqH) hsc ⟨z, hzs⟩ hpole q hq hsp
  have hint (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      Integrable (fun u : HField => u Φ) ((paired k w).condKernel c) := by
    have hm : Measurable (fun p : Curve × HField => p.2 Φ) :=
      (LQGMetric.measurable_distOn_apply Φ).comp measurable_snd
    have hi : Integrable (fun p : Curve × HField => p.2 Φ) (paired k w) := by
      rw [← hPair, integrable_map_measure hm.aestronglyMeasurable (hZm.prodMk hhm).aemeasurable]
      exact N4_5T.integrable_eval hSC Φ
    exact hi.condKernel_ae
  have hchar (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∫ u, cis (u Φ) ∂(paired k w).condKernel c =
        charGaussian (kernelMean k w Φ c) (QuantumZipper.zeroGFFTestCov (offTr c) Φ Φ) := by
    let f : HField → ℂ := fun u => cis (u Φ)
    have hf : Measurable f := by convert measurable_cexp Φ using 1; funext u; simp [f, cis, mul_comm]
    have hfi : Integrable (f ∘ h) e.law := Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le (h ω Φ))
    have hi := N4_5T.integrable_eval hSC Φ
    have hce := N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hfi
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
      (condExp_kernelMean hZm hhm hPair Φ hi)
    have hK := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable hf.stronglyMeasurable hfi
    have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : μ = ν) :
        μ.condKernel = ν.condKernel := by subst ν; rfl
    have heK : condDistrib h Z e.law = (paired k w).condKernel := by rw [condDistrib]; exact hKD _ _ hPair
    rw [heK] at hK
    have hχ := condChar_end hSC hfg r hS hmono hSl hSt hG Φ
    rw [← hZlaw]
    refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := (paired k w).condKernel)).measurable
      (continuous_charGaussian.measurable.comp ((measurable_kernelMean Φ).prodMk
        (N4_5M.measurable_cov_offTr Φ Φ))))).2 ?_
    filter_upwards [hce.trans hK, hχ, hJ, hZe] with ω h1 h2 h3 he
    exact h1.symm.trans (h2.trans (by rw [h3, ← he]; rfl))
  -- Combine for the countable family `ψt s j`
  have hchar_all : ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole →
      ∀ s j, ob s ⊆ VsAll c →
        ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          gCF (offTr c) (M c) (ψt s j) := by
    have hall : ∀ s j, ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole → ob s ⊆ VsAll c →
        ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          gCF (offTr c) (M c) (ψt s j) := fun s j => by
      let Φ := ψt s j
      filter_upwards [hchar Φ, hMall, ae_all_iff.2 fun t => hint (cut Φ t),
        ae_all_iff.2 fun t => hmean_single (cut Φ t)] with c hc hMc hic hmc hpole hcover
      obtain ⟨d, hd, he⟩ := exists_sum_cut_all Φ (tsupport_ψt s j) hcover
      have hkm : kernelMean k w Φ c = ∫ z, M c z * Φ z := by
        calc kernelMean k w Φ c
            = ∑ t ∈ d, kernelMean k w (cut Φ t) c := by
              conv_lhs => rw [he]; unfold kernelMean; simp only [map_sum]
              exact integral_finsetSum d fun t _ => hic t
          _ = ∑ t ∈ d, ∫ z, M c z * cut Φ t z := by
              refine Finset.sum_congr rfl fun t ht => ?_
              obtain ⟨q, hq, hsub⟩ := hd t ht
              exact hmc t hpole q hq hsub
          _ = ∫ z, M c z * Φ z := by
              rw [← integral_finsetSum d fun t ht => ?_]
              · congr 1; funext z; rw [← Finset.mul_sum]; congr 1
                have hev (e : Finset (Finset BallCode)) :
                    (∑ t ∈ e, (cut Φ t : ℂ → ℝ) z) = (∑ t ∈ e, cut Φ t : HTest) z := by
                  refine Finset.induction_on e (by simp) fun t f ht ih => ?_
                  rw [Finset.sum_insert ht, Finset.sum_insert ht]
                  change _ + _ = cut Φ t z + (∑ u ∈ f, cut Φ u : HTest) z
                  rw [ih]
                rw [hev d, ← he]
              · obtain ⟨q, hq, hsub⟩ := hd t ht
                have hloc := (hMc hpole).1
                have hqV : points q.dom ⊆ VsAll c := fun _ hz => mem_iUnion₂.2 ⟨q, hq, hz⟩
                have hmK := hloc.integrableOn_compact_subset (hsub.trans hqV) (cut Φ t).hasCompactSupport
                have hΦK := (cut Φ t).continuous.memLp_top_of_hasCompactSupport
                  (cut Φ t).hasCompactSupport (volume.restrict (tsupport (cut Φ t : ℂ → ℝ)))
                have hK : IntegrableOn (fun z => M c z * cut Φ t z) (tsupport (cut Φ t : ℂ → ℝ)) := by
                  change Integrable (M c * (cut Φ t : ℂ → ℝ)) (volume.restrict _)
                  simpa only [mul_comm] using hmK.mul_of_top_right hΦK
                refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 hK
                by_contra hn
                exact hz (by show M c z * cut Φ t z = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
      rw [gCF_eq, ← hkm]
      simpa only [cis, mul_comm] using hc
    filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => hall s j] with c hc hpole s j hsub
    exact hc s j hpole hsub
  filter_upwards [hMall, hchar_all] with c hMc hc hpole
  have hG := zbgff_of_char (U := offTr c) (W := VsAllO c) (offTr_sub c) (VsAll_sub c)
    (isOpen_offTr_diff_VsAll c) (hMc hpole).1 (hc hpole)
  exact allPocketFields_on (VsAllO c) (M c) (fun z hz => offTr_sub c (VsAll_sub c hz))
    (fun q hq _ hz => mem_iUnion₂.2 ⟨q, hq, hz⟩) (fun q hq => isOpen_VsAll_diff hq) hG
    (fun q hq => pocketMean_of_point hq ((hMc hpole).2 q hq))

/-! ### Normalized restriction of `paired k (p.actual k)` to `{z | p.avoids z.1}` -/

theorem measurableSet_avoids (p : Profile) : MeasurableSet {c : Curve | p.avoids c} := by
  have hfin : MeasurableSet {c : Curve | c.finish = pole} :=
    isClosed_singleton.measurableSet.preimage (N1_1.measurable_run 1)
  have hdisj : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.trace s.physicalRay} := fun s => by
    have heq : {c : Curve | Disjoint c.trace s.physicalRay} =
        (⋃ M : ℕ, {c : Curve | ∃ x ∈ Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1),
          s.sign * x ∈ c.realTrace})ᶜ := by
      ext c
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, Set.disjoint_left, not_exists, not_and]
      constructor
      · intro h M x hxI hmem
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxI.1
        have hray : s.sign * x ∈ s.ray := by
          show 0 < s.sign * (s.sign * x)
          rw [← mul_assoc]
          cases s <;> simp [Side.sign, hx0]
        exact h hmem (mem_image_of_mem realPt hray)
      · intro h z hz hy
        obtain ⟨y, hyr, hye⟩ := hy
        subst hye
        have hy0 : 0 < s.sign * y := hyr
        obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hy0
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt (s.sign * y)
        have hM1 : 1 / ((max M₁ M₂ : ℕ) + 1 : ℝ) ≤ s.sign * y :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left M₁ M₂) 1)).trans hM₁.le
        have hM2 : s.sign * y ≤ (max M₁ M₂ : ℕ) + 1 := by
          have : (M₂ : ℝ) ≤ (max M₁ M₂ : ℕ) := by exact_mod_cast le_max_right M₁ M₂
          linarith
        have hsy : s.sign * (s.sign * y) = y := by
          rw [← mul_assoc]; cases s <;> simp [Side.sign]
        exact h (max M₁ M₂) (s.sign * y) ⟨hM1, hM2⟩ (by rwa [hsy])
    rw [heq]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun M => ?_)
    have hK : IsClosed (realPt '' ((fun x : ℝ => s.sign * x) ''
        Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1))) :=
      ((isCompact_Icc.image (continuous_const.mul continuous_id)).image
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    have heq2 : {c : Curve | ∃ x ∈ Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1),
        s.sign * x ∈ c.realTrace} =
        {c : Curve | ∃ t ∈ unitInterval,
          c.run t ∈ realPt '' ((fun x : ℝ => s.sign * x) ''
            Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1)) ∧ c.run '' Icc 0 t ⊆ univ} := by
      ext c
      simp only [mem_setOf_eq, subset_univ, and_true, Curve.realTrace, mem_preimage,
        Curve.trace, mem_image]
      constructor
      · rintro ⟨x, hx, t, ht, hct⟩; exact ⟨t, ht, s.sign * x, ⟨x, hx, rfl⟩, hct.symm⟩
      · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, hct⟩; exact ⟨x, hx, t, ht, hct.symm⟩
    rw [heq2]
    exact N15_4.measurable_hit_prefix hK isClosed_univ
  have heq : {c : Curve | p.avoids c} =
      {c : Curve | c.finish = pole} ∩
      (if p.required .left then {c | Disjoint c.trace Side.left.physicalRay} else univ) ∩
      (if p.required .right then {c | Disjoint c.trace Side.right.physicalRay} else univ) := by
    ext c
    simp only [Profile.avoids, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨hf, ha⟩
      refine ⟨⟨hf, ?_⟩, ?_⟩ <;> split_ifs with h <;> first | exact ha _ h | exact trivial
    · rintro ⟨⟨hf, hL⟩, hR⟩
      refine ⟨hf, fun s hs => ?_⟩
      cases s
      · simpa [hs] using hL
      · simpa [hs] using hR
  rw [heq]
  exact (hfin.inter (by split_ifs <;> first | exact hdisj .left | exact MeasurableSet.univ)).inter
    (by split_ifs <;> first | exact hdisj .right | exact MeasurableSet.univ)

/-- The normalized survival-restricted paired law of `p.actual k` has first marginal
`p.ordinaryLaw k`, preserves the conditional kernel `(paired k (p.actual k)).condKernel`, and
a.s. satisfies the all-pockets GFF and `Across` independence property. -/
theorem restrict_avoids_given {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (he : p.endsOK) (hpos : 0 < p.mass k) (hfin : p.mass k < ⊤) :
    let w := p.actual k
    letI : IsProbabilityMeasure (paired k w) := isProb_paired hk (Profile.actual_ready hk hp he)
    let E : Set (Curve × HField) := {z | p.avoids z.1}
    let μ := normalize ((paired k w).restrict E)
    IsProbabilityMeasure μ ∧
    μ.map Prod.fst = p.ordinaryLaw k ∧
    Given μ Prod.fst Prod.snd ((paired k w).condKernel) ∧
    (∀ᵐ c ∂p.ordinaryLaw k,
      (∀ q : Pocket, q.ofChord c →
        InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c)
          (q.inPocket k) (q.pocketHeights w k) (q.changes w)) ∧
      Across ((paired k w).condKernel c) (fun q => q.ofChord c) (fun q => q.inPocket k)) := by
  intro w
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk (Profile.actual_ready hk hp he)
  intro E μ
  have hw : w.ready := Profile.actual_ready hk hp he
  have hAv : MeasurableSet {c : Curve | p.avoids c} := measurableSet_avoids p
  have hE : MeasurableSet E := measurable_fst hAv
  have hfst_pair : (paired k w).map Prod.fst = chordal k w := N4_5ZT.paired_fst hk.1 hw.1
  have hE_mass : ((paired k w).restrict E) univ = p.mass k := by
    rw [Measure.restrict_apply_univ]
    change paired k w (Prod.fst ⁻¹' {c | p.avoids c}) = (chordal k w).restrict {c | p.avoids c} univ
    rw [← Measure.map_apply measurable_fst hAv, hfst_pair, Measure.restrict_apply_univ]
  have hμP : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    unfold μ normalize
    rw [Measure.smul_apply, smul_eq_mul, hE_mass]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hμfst : μ.map Prod.fst = p.ordinaryLaw k := by
    unfold μ Profile.ordinaryLaw Profile.restricted normalize
    rw [hE_mass, Measure.map_smul]
    · congr 1
      ext A hA
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
        Measure.restrict_apply hA, ← hfst_pair, Measure.map_apply measurable_fst (hA.inter hAv)]
      rfl
    · exact measurable_fst.aemeasurable
  have hG : Given μ Prod.fst Prod.snd ((paired k w).condKernel) := by
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      (paired k w).condKernel.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance,
      fun A B hA hB => ?_⟩
    have h1 : μ {z : Curve × HField | z.1 ∈ A ∧ z.2 ∈ B} =
        (p.mass k)⁻¹ * paired k w {z : Curve × HField | z.1 ∈ A ∩ {c | p.avoids c} ∧ z.2 ∈ B} := by
      unfold μ normalize
      have hAB : MeasurableSet {z : Curve × HField | z.1 ∈ A ∧ z.2 ∈ B} :=
        (measurable_fst hA).inter (measurable_snd hB)
      rw [hE_mass, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hAB]
      congr 2; ext z; simp [E]; tauto
    have h2 : paired k w {z : Curve × HField | z.1 ∈ A ∩ {c | p.avoids c} ∧ z.2 ∈ B} =
        ∫⁻ z in Prod.fst ⁻¹' (A ∩ {c | p.avoids c}), (paired k w).condKernel z.1 B ∂paired k w :=
      given_condKernel.2.2.2.2 (A ∩ {c | p.avoids c}) B (hA.inter hAv) hB
    rw [h1, h2]
    unfold μ normalize
    rw [hE_mass, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [Measure.restrict_restrict (measurable_fst hA)]
    rfl
  have hac : p.ordinaryLaw k ≪ (paired k w).map Prod.fst := by
    rw [hfst_pair]
    unfold Profile.ordinaryLaw Profile.restricted normalize
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hsurv := hac.ae_le (survive_pocketFields hk hw)
  have hav_ae : ∀ᵐ c ∂p.ordinaryLaw k, p.avoids c := by
    unfold Profile.ordinaryLaw Profile.restricted normalize
    exact Measure.ae_smul_measure (ae_restrict_mem hAv) _
  refine ⟨hμP, hμfst, hG, ?_⟩
  filter_upwards [hsurv, hav_ae] with c hc hav
  exact hc hav.1

end IGBlueprint.Lib.N7_4
