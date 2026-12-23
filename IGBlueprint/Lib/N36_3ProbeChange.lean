import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N36_3BranchMeas
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.RadTransfer

/-!
# Node 36.3, piece 2 of the cut transport: the change of probes

`PairAgree` is a property of the pair of branches which is analytic in a Polish code of the two
paths. So its almost sure truth for every fixed pair of probes passes to probes which are random
and independent of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local instance : MeasurableSpace C(ℝ≥0, ℂ) := borel _
local instance : BorelSpace C(ℝ≥0, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ≥0, ℝ) := borel _
local instance : BorelSpace C(ℝ≥0, ℝ) := ⟨rfl⟩
local instance (t : ℝ≥0) : MeasurableSpace C(Icc (0 : ℝ≥0) t, ℝ≥0) := borel _
local instance (t : ℝ≥0) : BorelSpace C(Icc (0 : ℝ≥0) t, ℝ≥0) := ⟨rfl⟩

theorem isOpenH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem polishC (X E : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] :
    PolishSpace C(X, E) := by
  have h1 : SecondCountableTopology C(X, E) := inferInstance
  letI := UniformSpace.metricSpace C(X, E)
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(X, E) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance

local instance : PolishSpace C(ℝ≥0, ℂ) := polishC _ _
local instance : PolishSpace C(ℝ≥0, ℝ) := polishC _ _
local instance (t : ℝ≥0) : PolishSpace C(Icc (0 : ℝ≥0) t, ℝ≥0) := polishC _ _

/-- The code of one branch: the probe, the tip path and the gap path. -/
abbrev Code := H × C(ℝ≥0, ℂ) × C(ℝ≥0, ℝ)

/-- The part of the half plane which the branch coded by `F` has not visited by time `t`. -/
def freeSet (u : ℂ) (F : C(ℝ≥0, ℂ)) (t : ℝ≥0) : Set ℂ :=
  H ∩ {z | ∀ s ≤ t, u - F s * star u ≠ z * (1 - F s)}

def Conn (x : Code × Code) (t : ℝ≥0) : Prop :=
  JoinedIn (freeSet x.1.1.1 x.1.2.1 t) x.1.1.1 x.2.1.1

def Rel (t : ℝ≥0) (x : Code × Code) (σ : C(Icc (0 : ℝ≥0) t, ℝ≥0)) : Prop :=
  Monotone σ ∧ σ ⟨0, le_rfl, zero_le⟩ = 0 ∧
    (∀ s : Icc (0 : ℝ≥0) t,
      (x.1.1.1 - x.1.2.1 s.1 * star x.1.1.1) * (1 - x.2.2.1 (σ s)) =
        (x.2.1.1 - x.2.2.1 (σ s) * star x.2.1.1) * (1 - x.1.2.1 s.1)) ∧
    (∀ s : Icc (0 : ℝ≥0) t, x.1.2.2 s.1 = 0 ↔ x.2.2.2 (σ s) = 0) ∧
    (∀ s : Icc (0 : ℝ≥0) t, x.1.2.2 s.1 = fullTurn ↔ x.2.2.2 (σ s) = fullTurn)

/-- The analytic form of `PairAgree`. -/
def PA (x : Code × Code) : Prop :=
  ∀ q : ℚ, Conn x (q : ℝ).toNNReal →
    ∃ σ : C(Icc (0 : ℝ≥0) (q : ℝ).toNNReal, ℝ≥0), Rel _ x σ

theorem denseRange_ratNN : DenseRange fun q : ℚ => (q : ℝ).toNNReal := by
  have h1 : DenseRange Real.toNNReal :=
    Function.Surjective.denseRange fun x => ⟨x, Real.toNNReal_coe⟩
  exact h1.comp Rat.denseRange_cast continuous_real_toNNReal

theorem isClosed_exists_compact {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    [CompactSpace T] {s : Set (Y × T)} (hs : IsClosed s) : IsClosed {y | ∃ t, (y, t) ∈ s} := by
  have e : {y | ∃ t, (y, t) ∈ s} = Prod.fst '' s := by
    ext y; simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace s hs

theorem isOpen_freeSet (u : ℂ) (F : C(ℝ≥0, ℂ)) (t : ℝ≥0) : IsOpen (freeSet u F t) := by
  refine isOpenH.inter ?_
  have hc : IsClosed {z : ℂ | ∃ s : Icc (0 : ℝ≥0) t,
      (z, s) ∈ {p : ℂ × Icc (0 : ℝ≥0) t | u - F p.2.1 * star u = p.1 * (1 - F p.2.1)}} := by
    refine isClosed_exists_compact (isClosed_eq ?_ ?_)
    · fun_prop
    · fun_prop
  convert hc.isOpen_compl using 1
  ext z
  simp only [mem_compl_iff, mem_setOf_eq, not_exists]
  exact ⟨fun h s => h s.1 s.2.2, fun h s hs => h ⟨s, zero_le, hs⟩⟩

theorem isOpen_conn : IsOpen {p : (Code × Code) × ℝ≥0 | Conn p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x0, t0⟩ (h0 : Conn x0 t0)
  obtain ⟨γ, hγ⟩ := h0
  set K := range γ with hK
  have hKc : IsCompact K := isCompact_range γ.continuous
  have hKU : K ⊆ freeSet x0.1.1.1 x0.1.2.1 t0 := range_subset_iff.2 hγ
  obtain ⟨δ, hδ, hN⟩ := hKc.exists_cthickening_subset_open (isOpen_freeSet _ _ _) hKU
  set N := cthickening δ K with hNdef
  have hNc : IsCompact N := hKc.cthickening
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
  set T := t0 + 1 with hT
  set bad : Set ((Code × Code) × ℝ≥0) := {p | ∃ w : Icc (0 : ℝ≥0) T × N,
    (p, w) ∈ {q : ((Code × Code) × ℝ≥0) × (Icc (0 : ℝ≥0) T × N) | q.2.1.1 ≤ q.1.2 ∧
      q.1.1.1.1.1 - q.1.1.1.2.1 q.2.1.1 * star q.1.1.1.1.1 =
        q.2.2.1 * (1 - q.1.1.1.2.1 q.2.1.1)}} with hbad
  have hbc : IsClosed bad := by
    refine isClosed_exists_compact ((isClosed_le (by fun_prop) (by fun_prop)).inter ?_)
    have h1 : Continuous fun q : ((Code × Code) × ℝ≥0) × (Icc (0 : ℝ≥0) T × N) =>
        q.1.1.1.2.1 q.2.1.1 :=
      continuous_eval.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have h00 : (x0, t0) ∉ bad := by
    rintro ⟨⟨s, z⟩, hs, he⟩
    exact (hN z.2).2 s.1 hs he
  have huv : Continuous fun p : (Code × Code) × ℝ≥0 => (p.1.1.1.1, p.1.2.1.1) := by fun_prop
  have e1 : ∀ᶠ p in 𝓝 (x0, t0), p ∉ bad := hbc.isOpen_compl.mem_nhds h00
  have e2 : ∀ᶠ p : (Code × Code) × ℝ≥0 in 𝓝 (x0, t0), p.2 < T :=
    continuous_snd.continuousAt.eventually (Iio_mem_nhds (lt_add_one t0))
  have e3 : ∀ᶠ p : (Code × Code) × ℝ≥0 in 𝓝 (x0, t0), dist p.1.1.1.1 x0.1.1.1 < δ :=
    (huv.fst.continuousAt (x := (x0, t0))).eventually (ball_mem_nhds _ hδ)
  have e4 : ∀ᶠ p : (Code × Code) × ℝ≥0 in 𝓝 (x0, t0), dist p.1.2.1.1 x0.2.1.1 < δ :=
    (huv.snd.continuousAt (x := (x0, t0))).eventually (ball_mem_nhds _ hδ)
  filter_upwards [e1, e2, e3, e4] with p h1 h2 h3 h4
  show JoinedIn (freeSet p.1.1.1.1 p.1.1.2.1 p.2) p.1.1.1.1 p.1.2.1.1
  have hsub : N ⊆ freeSet p.1.1.1.1 p.1.1.2.1 p.2 := fun z hz =>
    ⟨(hN hz).1, fun s hs he => h1 ⟨(⟨s, zero_le, hs.trans h2.le⟩, ⟨z, hz⟩), hs, he⟩⟩
  have hu0 : x0.1.1.1 ∈ K := ⟨0, γ.source⟩
  have hv0 : x0.2.1.1 ∈ K := ⟨1, γ.target⟩
  have hball (c : ℂ) (hc : c ∈ K) (y : ℂ) (hy : dist y c < δ) : JoinedIn N y c := by
    have hs : closedBall c δ ⊆ N := closedBall_subset_cthickening hc δ
    exact (((convex_closedBall c δ).isPathConnected ⟨c, mem_closedBall_self hδ.le⟩).joinedIn
      y (mem_closedBall.2 hy.le) c (mem_closedBall_self hδ.le)).mono hs
  have hγN : JoinedIn N x0.1.1.1 x0.2.1.1 :=
    ⟨γ, fun τ => self_subset_cthickening K (mem_range_self τ)⟩
  exact (((hball _ hu0 _ h3).trans hγN).trans (hball _ hv0 _ h4).symm).mono hsub

abbrev RelSp (t : ℝ≥0) := (Code × Code) × C(Icc (0 : ℝ≥0) t, ℝ≥0)

theorem measurableSet_rel (t : ℝ≥0) :
    MeasurableSet {p : (Code × Code) × C(Icc (0 : ℝ≥0) t, ℝ≥0) | Rel t p.1 p.2} := by
  have hσ (s : Icc (0 : ℝ≥0) t) : Continuous fun p : RelSp t => p.2 s :=
    (continuous_eval_const s).comp continuous_snd
  have hF1 : Continuous fun q : RelSp t × Icc (0 : ℝ≥0) t => q.1.1.1.2.1 q.2.1 :=
    continuous_eval.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have hg1 : Continuous fun q : RelSp t × Icc (0 : ℝ≥0) t => q.1.1.1.2.2 q.2.1 :=
    continuous_eval.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have hs : Continuous fun q : RelSp t × Icc (0 : ℝ≥0) t => q.1.2 q.2 :=
    continuous_eval.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have hF2 : Continuous fun q : RelSp t × Icc (0 : ℝ≥0) t => q.1.1.2.2.1 (q.1.2 q.2) :=
    continuous_eval.comp (Continuous.prodMk (by fun_prop) hs)
  have hg2 : Continuous fun q : RelSp t × Icc (0 : ℝ≥0) t => q.1.1.2.2.2 (q.1.2 q.2) :=
    continuous_eval.comp (Continuous.prodMk (by fun_prop) hs)
  have hmono : MeasurableSet {p : RelSp t | Monotone p.2} := by
    have e : {p : RelSp t | Monotone p.2} = ⋂ (a : Icc (0 : ℝ≥0) t) (b : Icc (0 : ℝ≥0) t)
        (_ : a ≤ b), {p : RelSp t | p.2 a ≤ p.2 b} := by
      ext p; simp [Monotone]
    rw [e]
    exact (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (hσ a) (hσ b)).measurableSet
  have h0 : MeasurableSet {p : RelSp t | p.2 ⟨0, le_rfl, zero_le⟩ = 0} :=
    (isClosed_eq (hσ _) continuous_const).measurableSet
  have heq : MeasurableSet {p : RelSp t | ∀ s : Icc (0 : ℝ≥0) t,
      (p.1.1.1.1 - p.1.1.2.1 s.1 * star p.1.1.1.1) * (1 - p.1.2.2.1 (p.2 s)) =
        (p.1.2.1.1 - p.1.2.2.1 (p.2 s) * star p.1.2.1.1) * (1 - p.1.1.2.1 s.1)} := by
    rw [setOf_forall]
    refine (isClosed_iInter fun s => isClosed_eq ?_ ?_).measurableSet
    · have a : Continuous fun p : RelSp t => p.1.1.2.1 s.1 := hF1.comp (.prodMk continuous_id continuous_const)
      have b : Continuous fun p : RelSp t => p.1.2.2.1 (p.2 s) := hF2.comp (.prodMk continuous_id continuous_const)
      fun_prop
    · have a : Continuous fun p : RelSp t => p.1.1.2.1 s.1 := hF1.comp (.prodMk continuous_id continuous_const)
      have b : Continuous fun p : RelSp t => p.1.2.2.1 (p.2 s) := hF2.comp (.prodMk continuous_id continuous_const)
      fun_prop
  -- an implication between two level conditions
  have himp (f g : RelSp t × Icc (0 : ℝ≥0) t → ℝ) (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
      MeasurableSet {p : RelSp t | ∀ s, f (p, s) = c → g (p, s) = c} := by
    have e : {p : RelSp t | ∀ s, f (p, s) = c → g (p, s) = c} =
        (⋃ n : ℕ, {p : RelSp t | ∃ s, (p, s) ∈ {q | f q = c ∧ (n + 1 : ℝ)⁻¹ ≤ |g q - c|}})ᶜ := by
      ext p
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h n s ⟨h1, h2⟩
        rw [h s h1, sub_self, abs_zero] at h2
        exact absurd h2 (not_le.2 (by positivity))
      · intro h s h1
        by_contra h2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 h2))
        rw [one_div] at hn
        exact h n s ⟨h1, hn.le⟩
    rw [e]
    exact (MeasurableSet.iUnion fun n => (isClosed_exists_compact
      ((isClosed_eq hf continuous_const).inter
        (isClosed_le continuous_const (hg.sub continuous_const).abs))).measurableSet).compl
  have hiff (c : ℝ) : MeasurableSet {p : RelSp t | ∀ s : Icc (0 : ℝ≥0) t,
      p.1.1.2.2 s.1 = c ↔ p.1.2.2.2 (p.2 s) = c} := by
    have e : {p : RelSp t | ∀ s : Icc (0 : ℝ≥0) t, p.1.1.2.2 s.1 = c ↔ p.1.2.2.2 (p.2 s) = c} =
        {p : RelSp t | ∀ s : Icc (0 : ℝ≥0) t, p.1.1.2.2 s.1 = c → p.1.2.2.2 (p.2 s) = c} ∩
          {p : RelSp t | ∀ s : Icc (0 : ℝ≥0) t, p.1.2.2.2 (p.2 s) = c → p.1.1.2.2 s.1 = c} := by
      ext p
      exact ⟨fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩, fun h s => ⟨h.1 s, h.2 s⟩⟩
    rw [e]
    exact (himp _ _ hg1 hg2 c).inter (himp _ _ hg2 hg1 c)
  exact hmono.inter (h0.inter (heq.inter ((hiff 0).inter (hiff fullTurn))))

theorem analytic_pa : AnalyticSet {x : Code × Code | x.1.1.1 ≠ x.2.1.1 → PA x} := by
  have : PolishSpace H := isOpenH.polishSpace
  have hu {A B : Set (Code × Code)} (hA : AnalyticSet A) (hB : AnalyticSet B) :
      AnalyticSet (A ∪ B) := by
    rw [union_eq_iUnion]
    exact AnalyticSet.iUnion fun b => by cases b <;> assumption
  have e : {x : Code × Code | x.1.1.1 ≠ x.2.1.1 → PA x} = {x | x.1.1.1 = x.2.1.1} ∪
      ⋂ q : ℚ, ({x | Conn x (q : ℝ).toNNReal}ᶜ ∪ Prod.fst ''
        {p : (Code × Code) × C(Icc (0 : ℝ≥0) (q : ℝ).toNNReal, ℝ≥0) | Rel _ p.1 p.2}) := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_iInter, mem_compl_iff, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, ne_eq, PA, ← imp_iff_not_or]
    exact or_iff_not_imp_left.symm
  rw [e]
  refine hu (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.analyticSet
    (AnalyticSet.iInter fun q => hu ?_ ?_)
  · exact (isOpen_conn.preimage (Continuous.prodMk_left (q : ℝ).toNNReal)).measurableSet.compl.analyticSet
  · exact (measurableSet_rel _).analyticSet.image_of_continuous continuous_fst

theorem diskToHalf_eq_pt_iff {u a z : ℂ} (hu : u ∈ H) :
    diskToHalf u (pt a) = pt z ↔ u - a * star u = z * (1 - a) := by
  by_cases ha : a = 1
  · subst ha
    have h1 : diskToHalf u (pt 1) = pole := by
      show (if (1 : ℂ) = 1 then pole else _) = pole
      rw [if_pos rfl]
    rw [h1]
    refine iff_of_false (fun h => OnePoint.infty_ne_coe z h) fun h => ?_
    rw [one_mul, sub_self, mul_zero] at h
    exact N33_1Fin.sub_star_ne hu h
  · have h1 : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    rw [N33_1Fin.diskToHalf_pt ha]
    unfold N33_1Fin.dh
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (div_eq_iff h1).1 (OnePoint.coe_injective h)
    · exact congrArg _ ((div_eq_iff h1).2 h)

theorem diskToHalf_eq_iff {u v a b : ℂ} (hu : u ∈ H) (hv : v ∈ H) :
    diskToHalf u (pt a) = diskToHalf v (pt b) ↔
      (u - a * star u) * (1 - b) = (v - b * star v) * (1 - a) := by
  by_cases hb : b = 1
  · subst hb
    by_cases ha : a = 1
    · subst ha
      have h1 (w : ℂ) : diskToHalf w (pt 1) = pole := by
        show (if (1 : ℂ) = 1 then pole else _) = pole
        rw [if_pos rfl]
      simp [h1]
    · have h1 : diskToHalf v (pt 1) = pole := by
        show (if (1 : ℂ) = 1 then pole else _) = pole
        rw [if_pos rfl]
      rw [h1, N33_1Fin.diskToHalf_pt ha]
      refine iff_of_false (fun h => OnePoint.coe_ne_infty _ h) fun h => ?_
      rw [sub_self, mul_zero, one_mul] at h
      exact mul_ne_zero (N33_1Fin.sub_star_ne hv) (sub_ne_zero.2 (Ne.symm ha)) h.symm
  · have h1 : (1 : ℂ) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    rw [N33_1Fin.diskToHalf_pt hb, diskToHalf_eq_pt_iff hu]
    unfold N33_1Fin.dh
    rw [div_mul_eq_mul_div, eq_div_iff h1]

theorem mem_component_iff {U : Set ℂ} (hU : IsOpen U) {u v : ℂ} (hu : u ∈ U) :
    pt v ∈ connectedComponentIn (pt '' U) (pt u) ↔ JoinedIn U u v := by
  have hi : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
  have hinj : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  constructor
  · intro h
    set C := connectedComponentIn (pt '' U) (pt u) with hC
    have hCU : C ⊆ pt '' U := connectedComponentIn_subset _ _
    have hr : pt '' (pt ⁻¹' C) = C :=
      image_preimage_eq_of_subset (hCU.trans (image_subset_range _ _))
    have hpre : IsPreconnected (pt ⁻¹' C) := by
      rw [← hi.isPreconnected_image, hr]
      exact isPreconnected_connectedComponentIn
    have hsub : pt ⁻¹' C ⊆ U := fun z hz => hinj.mem_set_image.1 (hCU hz)
    have hv : v ∈ connectedComponentIn U u :=
      hpre.subset_connectedComponentIn
        (show pt u ∈ C from mem_connectedComponentIn (mem_image_of_mem _ hu)) hsub h
    have hpc : IsPathConnected (connectedComponentIn U u) :=
      (hU.connectedComponentIn.isConnected_iff_isPathConnected).1
        (isConnected_connectedComponentIn_iff.2 hu)
    exact (hpc.joinedIn u (mem_connectedComponentIn hu) v hv).mono (connectedComponentIn_subset _ _)
  · rintro ⟨γ, hγ⟩
    have h1 : IsPreconnected (pt '' range γ) :=
      (isPreconnected_range γ.continuous).image _ hi.continuous.continuousOn
    exact h1.subset_connectedComponentIn (mem_image_of_mem _ ⟨0, γ.source⟩)
      (image_mono (range_subset_iff.2 hγ)) (mem_image_of_mem _ ⟨1, γ.target⟩)

/-- The paths which the code of one branch records. -/
def Codes (K : ℝ) (h : HField) (u : ℂ) (x : Code) : Prop :=
  x.1.1 = u ∧ ⇑x.2.1 = (radialTarget K .bare u h).tip ∧
    ⇑x.2.2 = (fun s => gapAt (radialTarget K .bare u h) 1 s) ∧
    ∀ s, gapAt (radialTarget K .bare u h) 1 s ∈ Icc 0 fullTurn

theorem conn_iff {K : ℝ} {h : HField} {u v : ℂ} (hu : u ∈ H) {x y : Code} (hx : Codes K h u x)
    (hy : Codes K h v y) (t : ℝ≥0) :
    Conn (x, y) t ↔
      pt v ∈ connectedComponentIn (half \ pos K .bare h u '' Icc 0 t) (pt u) := by
  have e : half \ pos K .bare h u '' Icc 0 t = pt '' freeSet u x.2.1 t := by
    have key (s : ℝ≥0) (z : ℂ) : pos K .bare h u s = pt z ↔
        u - x.2.1 s * star u = z * (1 - x.2.1 s) := by
      rw [show x.2.1 s = (radialTarget K .bare u h).tip s from congrFun hx.2.1 s]
      exact diskToHalf_eq_pt_iff hu
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, fun s hs he => hn ⟨s, ⟨zero_le, hs⟩, (key s z).2 he⟩⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hf⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hz, ?_⟩
      rintro ⟨s, hs, he⟩
      exact hf s hs.2 ((key s z).1 he)
  unfold Conn
  simp only [hx.1, hy.1]
  refine ⟨fun hJ => ?_, fun hm => ?_⟩
  · rw [e, mem_component_iff (isOpen_freeSet _ _ _) hJ.source_mem]
    exact hJ
  · rw [e] at hm
    have h1 : pt u ∈ pt '' freeSet u x.2.1 t := by
      by_contra hc
      rw [connectedComponentIn_eq_empty hc] at hm
      exact hm
    exact (mem_component_iff (isOpen_freeSet _ _ _) (OnePoint.coe_injective.mem_set_image.1 h1)).1 hm

theorem pairAgree_of_PA {K : ℝ} {h : HField} {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) {x y : Code}
    (hx : Codes K h u x) (hy : Codes K h v y) (hP : PA (x, y)) : PairAgree K .bare 1 h u v := by
  intro t ht
  have hC : Conn (x, y) t := (conn_iff hu hx hy t).2 ht
  -- a rational time just after `t`
  have hq : ∃ q : ℚ, t ≤ (q : ℝ).toNNReal ∧ Conn (x, y) (q : ℝ).toNNReal := by
    have h1 : ∀ᶠ s in 𝓝 t, Conn (x, y) s :=
      (isOpen_conn.preimage (Continuous.prodMk_right (x, y))).mem_nhds hC
    obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds h1 (exists_gt t)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hb)
    have h2 : t < (q : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hq1
    have h3 : (q : ℝ).toNNReal < b := by
      rw [Real.toNNReal_lt_iff_lt_coe (t.coe_nonneg.trans hq1.le)]
      exact hq2
    exact ⟨q, h2.le, hsub ⟨h2.le, h3⟩⟩
  obtain ⟨q, htq, hCq⟩ := hq
  have hex := hP q hCq
  generalize (q : ℝ).toNNReal = T at htq hex
  obtain ⟨σ, hm, h0, he, hz, hf⟩ := hex
  set τ : ℝ≥0 → ℝ≥0 := fun s => σ (projIcc 0 T (zero_le) s) with hτ
  have hτc : Continuous τ := σ.continuous.comp continuous_projIcc
  refine ⟨τ, hτc.continuousOn, (hm.comp (monotone_projIcc _)).monotoneOn _, ?_, fun s hs => ?_⟩
  · show σ (projIcc 0 T _ 0) = 0
    rw [projIcc_left]
    exact h0
  have hsm : s ∈ Icc 0 T := ⟨zero_le, hs.trans htq⟩
  have eτ : τ s = σ ⟨s, hsm⟩ := by rw [hτ]; exact congrArg σ (projIcc_of_mem _ hsm)
  rw [eτ]
  have hgx : x.2.2 s = gapAt (radialTarget K .bare u h) 1 s := congrFun hx.2.2.1 s
  have hz' := hz ⟨s, hsm⟩
  have hf' := hf ⟨s, hsm⟩
  have he' := he ⟨s, hsm⟩
  dsimp only at hz' hf' he'
  generalize σ ⟨s, hsm⟩ = r at hz' hf' he' ⊢
  have hgy : y.2.2 r = gapAt (radialTarget K .bare v h) 1 r := congrFun hy.2.2.1 r
  rw [hgx, hgy] at hz' hf'
  rw [hx.1, hy.1, congrFun hx.2.1 s, congrFun hy.2.1 r] at he'
  refine ⟨(diskToHalf_eq_iff hu hv).2 he', hz', hf', ?_⟩
  have hI (g : ℝ) (hg : g ∈ Icc 0 fullTurn) : g ∈ Ioo 0 fullTurn ↔ ¬g = 0 ∧ ¬g = fullTurn :=
    ⟨fun h => ⟨h.1.ne', h.2.ne⟩, fun h => ⟨lt_of_le_of_ne hg.1 (Ne.symm h.1), lt_of_le_of_ne hg.2 h.2⟩⟩
  rw [hI _ (hx.2.2.2 s), hI _ (hy.2.2.2 r), hz', hf']

theorem PA_of_pairAgree {K : ℝ} {h : HField} {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) {x y : Code}
    (hx : Codes K h u x) (hy : Codes K h v y) (hP : PairAgree K .bare 1 h u v) : PA (x, y) := by
  intro q hC
  obtain ⟨σ, hσc, hσm, h0, hs⟩ := hP _ ((conn_iff hu hx hy _).1 hC)
  obtain ⟨σ', hσ'⟩ : ∃ σ' : C(Icc (0 : ℝ≥0) (q : ℝ).toNNReal, ℝ≥0), ∀ s, σ' s = σ s.1 :=
    ⟨⟨(Icc 0 (q : ℝ).toNNReal).restrict σ, hσc.restrict⟩, fun _ => rfl⟩
  refine ⟨σ', fun a b hab => ?_, ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [hσ', hσ']
    exact hσm a.2 b.2 hab
  · rw [hσ']
    exact h0
  · obtain ⟨h1, -, -, -⟩ := hs s.1 s.2.2
    have h2 := (diskToHalf_eq_iff hu hv).1 h1
    show (x.1.1 - x.2.1 s.1 * star (x.1.1 : ℂ)) * (1 - y.2.1 (σ' s)) =
      (y.1.1 - y.2.1 (σ' s) * star (y.1.1 : ℂ)) * (1 - x.2.1 s.1)
    rw [hσ', hx.1, hy.1, congrFun hx.2.1 s.1, congrFun hy.2.1 (σ s.1)]
    exact h2
  · obtain ⟨-, h2, -, -⟩ := hs s.1 s.2.2
    show x.2.2 s.1 = 0 ↔ y.2.2 (σ' s) = 0
    rw [hσ', congrFun hx.2.2.1 s.1, congrFun hy.2.2.1 (σ s.1)]
    exact h2
  · obtain ⟨-, -, h3, -⟩ := hs s.1 s.2.2
    show x.2.2 s.1 = fullTurn ↔ y.2.2 (σ' s) = fullTurn
    rw [hσ', congrFun hx.2.2.1 s.1, congrFun hy.2.2.1 (σ s.1)]
    exact h3

/-- A measurable continuous version of a process. -/
theorem exists_measurable_path {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [Nonempty E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C(ℝ≥0, E)] [BorelSpace C(ℝ≥0, E)] [PolishSpace C(ℝ≥0, E)]
    (v : Ω → ℝ≥0 → E) (hv : ∀ s, Measurable fun ω => v ω s) :
    ∃ Φ : Ω → C(ℝ≥0, E), Measurable Φ ∧ ∀ ω, Continuous (v ω) → ⇑(Φ ω) = v ω := by
  set D : Set ℝ≥0 := range fun q : ℚ => (q : ℝ).toNNReal with hD
  have : Countable D := (countable_range _).to_subtype
  set e : C(ℝ≥0, E) → (D → E) := fun f d => f d.1 with he
  have hec : Continuous e := continuous_pi fun d => continuous_eval_const d.1
  have hei : Function.Injective e := fun f g hfg => by
    refine DFunLike.coe_injective (Continuous.ext_on (s := D) denseRange_ratNN f.continuous
      g.continuous fun x hx => ?_)
    exact congrFun hfg ⟨x, hx⟩
  have hem : MeasurableEmbedding e := hec.measurableEmbedding hei
  obtain ⟨c⟩ : Nonempty E := inferInstance
  set g : (D → E) → C(ℝ≥0, E) := Function.extend e id fun _ => ContinuousMap.const _ c with hg
  have hgm : Measurable g := hem.measurable_extend measurable_id measurable_const
  refine ⟨fun ω => g fun d => v ω d.1, hgm.comp (Measurable.of_eval fun d => hv _), fun ω h => ?_⟩
  have h1 : (fun d : D => v ω d.1) = e ⟨v ω, h⟩ := rfl
  show ⇑(g fun d => v ω d.1) = v ω
  rw [h1, hg, hei.extend_apply]
  rfl

/-- The measurable set of regular force paths. -/
def gapSet : Set Radial :=
  {r | (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧
    ∀ q : ℚ, gapAt r 1 (q : ℝ).toNNReal ∈ Icc 0 fullTurn}

theorem measurableSet_gapSet : MeasurableSet gapSet := by
  have hm : Measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := comap_measurable _
  have h1 : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have h := hm.snd.snd.snd (measurableSet_singleton true)
    convert h using 1
    ext r
    simp
  refine h1.inter ?_
  have e : {r : Radial | ∀ q : ℚ, gapAt r 1 (q : ℝ).toNNReal ∈ Icc 0 fullTurn} =
      ⋂ q : ℚ, (fun r : Radial => gapAt r 1 (q : ℝ).toNNReal) ⁻¹' Icc 0 fullTurn := by
    ext r
    simp
  show MeasurableSet {r : Radial | ∀ q : ℚ, gapAt r 1 (q : ℝ).toNNReal ∈ Icc 0 fullTurn}
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  have hg : Measurable fun r : Radial => gapAt r 1 (q : ℝ).toNNReal :=
    (((measurable_pi_apply _).comp N20_1T.measurable_W).add measurable_const).sub
      (RadTransfer.measurable_V 1 _)
  exact hg measurableSet_Icc

theorem gap_regular {r : Radial} (hr : r ∈ gapSet) :
    Continuous (fun s => gapAt r 1 s) ∧ ∀ s, gapAt r 1 s ∈ Icc 0 fullTurn := by
  have hc : Continuous fun s => gapAt r 1 s :=
    (hr.1.1.add continuous_const).sub (hr.1.2 1)
  refine ⟨hc, fun s => ?_⟩
  have h1 : IsClosed {s | gapAt r 1 s ∈ Icc 0 fullTurn} := isClosed_Icc.preimage hc
  exact denseRange_ratNN.induction_on s h1 hr.2

/-- Almost surely the branch toward a fixed point is regular. -/
theorem ae_code_bare {K : ℝ} (hK : 4 < K) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ h ∂Word.bare.field K, (radialTarget K .bare u h).life = ⊤ ∧
      (radialTarget K .bare u h).valid ∧ radialTarget K .bare u h ∈ gapSet := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ha, -, -, -, hlaw, hfull⟩ :=
    N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu
  have h1 : (diskK K 0 (Word.bare.diskConstant K u) (Word.bare.circular K u)).map Prod.fst
      = radial K (0 / Real.sqrt K) (Word.bare.circular K u) :=
    ((Classical.epsilon_spec (p := DiskKernels K 0 (Word.bare.diskConstant K u))
      (N21_1Pair.exists_diskKernels_all K 0 _ hK0)).2 _ ha.1).1.1
  have h2 := hlaw.1.fst
  have h3 : (Word.bare.field K).map (fun h => radialTarget K .bare u h)
      = radial K (0 / Real.sqrt K) (Word.bare.circular K u) := by
    rw [← h1, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have h4 := N24_1.ae_radial_solves_all (μ := 0 / Real.sqrt K) hK0 ha
  rw [← h3] at h4
  filter_upwards [ae_of_ae_map h2 h4, hfull] with h hh hf
  obtain ⟨-, hW, hV, -, -, hgap⟩ := hh
  refine ⟨hf.1, hf.2.1, ⟨hW, hV⟩, fun q => ?_⟩
  set r := radialTarget K .bare u h with hr
  set a := Word.bare.circular K u with haa
  have h1a : 1 < a.data.length := by
    show 1 < 3
    norm_num
  have hoff : a.offset ⟨1, h1a⟩ = 0 := by
    show 2 * π * (((0 : ℤ)) : ℝ) = 0
    simp
  have hg := (hgap ⟨1, h1a⟩ (q : ℝ).toNNReal (by rw [hf.1]; exact le_top)).range
    ((q : ℝ).toNNReal : ℝ)
  simp only [Radial.gap, Real.toNNReal_coe, hoff, add_zero] at hg
  change r.V 1 (q : ℝ).toNNReal - r.W (q : ℝ).toNNReal ∈ Icc 0 (2 * π) at hg
  unfold gapAt fullTurn
  exact ⟨by linarith [hg.2], by linarith [hg.1]⟩

/-- **Piece 2 of the cut transport**, from the agreement of fixed pairs: for probes which are
independent of the field, every excursion at them is matched by an excursion at the fixed
probes. -/
theorem probe_change_of_pairs (K : ℝ) (hK : 4 < K) (z : SeedList) (hz : inHalf z)
    (hpair : ∀ u v : ℂ, u ∈ H → v ∈ H → u ≠ v →
      ∀ᵐ h ∂Word.bare.field K, PairAgree K .bare 1 h u v)
    {R : Type} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ] (Y : R → SeedList)
    (hY : Measurable Y) (hμ : ∀ᵐ r ∂μ, inHalf (Y r)) :
    ∀ᵐ p ∂μ.prod (Word.bare.field K),
      (∀ q, (radialTarget K .bare (Y p.1 q) p.2).life = ⊤ ∧
        (radialTarget K .bare (Y p.1 q) p.2).valid) →
      ∀ a, occursAt K .bare 1 (Y p.1) p.2 a → ∃ b, occursAt K .bare 1 z p.2 b ∧
        ∀ l, completesAt K .bare 1 z p.2 b l → completesAt K .bare 1 (Y p.1) p.2 a l := by
  have hK0 : 0 < K := by linarith
  have : IsProbabilityMeasure (Word.bare.field K) :=
    N7_3Base.isProbabilityMeasure_word_field hK0 _
  have : PolishSpace H := isOpenH.polishSpace
  set ν := Word.bare.field K with hν
  -- the codes of the branches
  have hbm := measurable_branch_bare K hK0
  obtain ⟨Φt, hΦtm, hΦt⟩ := exists_measurable_path (E := ℂ)
    (fun p : H × HField => fun s => N20_1T.tipM s (radialTarget K .bare p.1.1 p.2).W)
    (fun s => (N20_1T.measurable_tipM s).comp (N20_1T.measurable_W.comp hbm))
  obtain ⟨Φg, hΦgm, hΦg⟩ := exists_measurable_path (E := ℝ)
    (fun p : H × HField => fun s => gapAt (radialTarget K .bare p.1.1 p.2) 1 s)
    (fun s => ((((measurable_pi_apply _).comp N20_1T.measurable_W).add measurable_const).sub
      (RadTransfer.measurable_V 1 _)).comp hbm)
  set Φ : H × HField → Code := fun p => (p.1, Φt p, Φg p) with hΦ
  have hΦm : Measurable Φ := measurable_fst.prodMk (hΦtm.prodMk hΦgm)
  have hcodes (u : H) (h : HField) (hl : (radialTarget K .bare u.1 h).life = ⊤)
      (hv : (radialTarget K .bare u.1 h).valid) (hg : radialTarget K .bare u.1 h ∈ gapSet) :
      Codes K h u.1 (Φ (u, h)) := by
    set r := radialTarget K .bare u.1 h with hr
    have htip : (fun s => N20_1T.tipM s r.W) = r.tip := by
      funext s
      exact N20_1T.tipM_eq hg.1.1 (hv.2 s (by rw [hl]; exact ENNReal.coe_lt_top))
    refine ⟨rfl, ?_, hΦg (u, h) (gap_regular hg).1, (gap_regular hg).2⟩
    show ⇑(Φt (u, h)) = r.tip
    have h1 := hΦt (u, h) (show Continuous (fun s => N20_1T.tipM s r.W) from
      htip ▸ continuous_tip hl hv)
    exact h1.trans htip
  -- one random pair of probes
  have main (a b : R → H) (ha : Measurable a) (hb : Measurable b) :
      ∀ᵐ p ∂μ.prod ν, radialTarget K .bare (a p.1).1 p.2 ∈ gapSet ∧
        radialTarget K .bare (b p.1).1 p.2 ∈ gapSet ∧
        ((a p.1).1 ≠ (b p.1).1 → PA (Φ (a p.1, p.2), Φ (b p.1, p.2))) := by
    have hg (c : R → H) (hc : Measurable c) :
        ∀ᵐ p ∂μ.prod ν, radialTarget K .bare (c p.1).1 p.2 ∈ gapSet := by
      have hm : MeasurableSet {p : R × HField | radialTarget K .bare (c p.1).1 p.2 ∈ gapSet} :=
        (hbm.comp ((hc.comp measurable_fst).prodMk measurable_snd)) measurableSet_gapSet
      refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun r => ?_)
      filter_upwards [ae_code_bare hK (c r).2] with h hh using hh.2.2
    set Ψ : R × HField → Code × Code := fun p => (Φ (a p.1, p.2), Φ (b p.1, p.2)) with hΨ
    have hΨm : Measurable Ψ :=
      (hΦm.comp ((ha.comp measurable_fst).prodMk measurable_snd)).prodMk
        (hΦm.comp ((hb.comp measurable_fst).prodMk measurable_snd))
    set S : Set (Code × Code) := {x | x.1.1.1 ≠ x.2.1.1 → PA x} with hS
    set ρ := (μ.prod ν).map Ψ with hρ
    have hSn : NullMeasurableSet Sᶜ ρ := (nullMeasurableSet_of_analytic ρ analytic_pa).compl
    obtain ⟨T, hTS, hTm, hTe⟩ := hSn.exists_measurable_subset_ae_eq
    have h0 : ρ T = 0 := by
      rw [hρ, Measure.map_apply hΨm hTm, Measure.measure_prod_null (hΨm hTm)]
      refine Eventually.of_forall fun r => ?_
      have hp : ∀ᵐ h ∂ν, (a r).1 ≠ (b r).1 → PairAgree K .bare 1 h (a r).1 (b r).1 := by
        by_cases hne : (a r).1 = (b r).1
        · exact Eventually.of_forall fun h hc => absurd hne hc
        · filter_upwards [hpair _ _ (a r).2 (b r).2 hne] with h hh _ using hh
      have hae : ∀ᵐ h ∂ν, Ψ (r, h) ∈ S := by
        filter_upwards [ae_code_bare hK (a r).2, ae_code_bare hK (b r).2, hp]
          with h h1 h2 h3 hne
        exact PA_of_pairAgree (a r).2 (b r).2 (hcodes _ h h1.1 h1.2.1 h1.2.2)
          (hcodes _ h h2.1 h2.2.1 h2.2.2) (h3 hne)
      exact measure_mono_null (fun h hh => hTS hh) (ae_iff.1 hae)
    have h1 : ∀ᵐ x ∂ρ, x ∈ S := by
      rw [ae_iff]
      exact (measure_congr hTe).symm.trans h0
    filter_upwards [hg a ha, hg b hb, ae_of_ae_map hΨm.aemeasurable h1] with p h2 h3 h4
    exact ⟨h2, h3, h4⟩
  -- the probes as points of the half plane
  have hI : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
  set c : ℕ → R → H := fun n r => if h : Y r n ∈ H then ⟨Y r n, h⟩ else ⟨Complex.I, hI⟩ with hc
  have hcm (n : ℕ) : Measurable (c n) := by
    have h1 : Measurable fun r => if Y r n ∈ H then Y r n else Complex.I :=
      Measurable.ite (((measurable_pi_apply n).comp hY)
        isOpenH.measurableSet)
        ((measurable_pi_apply n).comp hY) measurable_const
    have e : c n = fun r => ⟨if Y r n ∈ H then Y r n else Complex.I, by
        split_ifs with h
        exacts [h, hI]⟩ := by
      funext r
      by_cases h : Y r n ∈ H
      · simp [hc, h]
      · simp [hc, h]
    rw [e]
    exact h1.subtype_mk
  set d : ℕ → R → H := fun n _ => ⟨z n, hz.1.1 (mem_range_self n)⟩ with hd
  have hdm (n : ℕ) : Measurable (d n) := measurable_const
  have hyy := ae_all_iff.2 fun n => ae_all_iff.2 fun m => main (c n) (c m) (hcm n) (hcm m)
  have hyz := ae_all_iff.2 fun n => ae_all_iff.2 fun m => main (c n) (d m) (hcm n) (hdm m)
  have hzy := ae_all_iff.2 fun n => ae_all_iff.2 fun m => main (d n) (c m) (hdm n) (hcm m)
  have hzz : ∀ᵐ h ∂ν, ∀ n m, z n ≠ z m → PairAgree K .bare 1 h (z n) (z m) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hne : z n = z m
    · exact Eventually.of_forall fun h hc => absurd hne hc
    · filter_upwards [hpair _ _ (hz.1.1 (mem_range_self n)) (hz.1.1 (mem_range_self m)) hne]
        with h hh _ using hh
  have hzc : ∀ᵐ h ∂ν, ∀ n, (radialTarget K .bare (z n) h).life = ⊤ ∧
      (radialTarget K .bare (z n) h).valid ∧ radialTarget K .bare (z n) h ∈ gapSet :=
    ae_all_iff.2 fun n => ae_code_bare hK (hz.1.1 (mem_range_self n))
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (μ.prod ν) ν :=
    Measure.quasiMeasurePreserving_snd
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (μ.prod ν) μ :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hyy, hyz, hzy, hsnd.ae hzz, hsnd.ae hzc, hfst.ae hμ] with p h1 h2 h3 h4 h5 h6
  intro hval a ha
  obtain ⟨r, h⟩ := p
  dsimp only at h1 h2 h3 h4 h5 h6 hval ha ⊢
  have ec (n : ℕ) : (c n r).1 = Y r n := by
    have hm : Y r n ∈ H := h6.1.1 (mem_range_self n)
    simp [hc, hm]
  have hgy (n : ℕ) : radialTarget K .bare (Y r n) h ∈ gapSet := ec n ▸ (h1 n n).1
  have cy (n : ℕ) : Codes K h (Y r n) (Φ (c n r, h)) := by
    have := hcodes (c n r) h (by rw [ec]; exact (hval n).1) (by rw [ec]; exact (hval n).2)
      (by rw [ec]; exact hgy n)
    rwa [ec] at this
  have cz (n : ℕ) : Codes K h (z n) (Φ (d n r, h)) :=
    hcodes (d n r) h (h5 n).1 (h5 n).2.1 (h5 n).2.2
  have hr : ∀ u ∈ range (Y r) ∪ range z,
      (radialTarget K .bare u h).life = ⊤ ∧ (radialTarget K .bare u h).valid := by
    rintro u (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact hval n
    · exact ⟨(h5 n).1, (h5 n).2.1⟩
  have hQ : ∀ u ∈ range (Y r) ∪ range z, ∀ v ∈ range (Y r) ∪ range z, u ≠ v →
      PairAgree K .bare 1 h u v := by
    have hYH (n : ℕ) : Y r n ∈ H := h6.1.1 (mem_range_self n)
    have hzH (n : ℕ) : z n ∈ H := hz.1.1 (mem_range_self n)
    rintro u (⟨n, rfl⟩ | ⟨n, rfl⟩) v (⟨m, rfl⟩ | ⟨m, rfl⟩) hne
    · exact pairAgree_of_PA (hYH n) (hYH m) (cy n) (cy m)
        ((h1 n m).2.2 (by rw [ec, ec]; exact hne))
    · exact pairAgree_of_PA (hYH n) (hzH m) (cy n) (cz m)
        ((h2 n m).2.2 (by rw [ec]; exact hne))
    · exact pairAgree_of_PA (hzH n) (hYH m) (cz n) (cy m)
        ((h3 n m).2.2 (by rw [ec]; exact hne))
    · exact h4 n m hne
  exact probes_agree K .bare 1 h (Y r) z h6 hz hr hQ a ha

end IGBlueprint.Lib.N36_3
