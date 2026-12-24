import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.S29BanksData
import IGBlueprint.S29ConesData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N15_3Return

/-!
# Node 81.2: the crossing event of a marked cut is a Borel set of pairs of curves, part 1 (sections 1 to 4)

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 730 to 1681), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false

noncomputable section CrossingEvent

namespace IGBlueprint.CrossBorel

open MeasureTheory Set Filter Topology Metric Function IGBlueprint IGBlueprint.Lib
open scoped Real

-- curves are compared in the metric of `CurveBorel`
attribute [-instance] IGBlueprint.curveTopology

/-! #### 1. Closed sets given by countably many measurable points -/

section Points

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι] [Nonempty ι]

def F (e : ι → X → ℂ) (x : X) : Set ℂ := closure (range fun i => e i x)

lemma F_closed (e : ι → X → ℂ) (x : X) : IsClosed (F e x) := isClosed_closure

lemma F_nonempty (e : ι → X → ℂ) (x : X) : (F e x).Nonempty :=
  (range_nonempty _).closure

lemma infDist_F (e : ι → X → ℂ) (x : X) (z : ℂ) : infDist z (F e x) = ⨅ i, dist z (e i x) := by
  have hb : BddBelow (range fun i => dist z (e i x)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_ciInf fun i => infDist_le_dist_of_mem (subset_closure ⟨i, rfl⟩)) ?_
  refine (le_infDist (F_nonempty e x)).2 fun y hy => ?_
  have h : F e x ⊆ {y | (⨅ i, dist z (e i x)) ≤ dist z y} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact ciInf_le hb i)
      (isClosed_le continuous_const (continuous_const.dist continuous_id))
  exact h hy

variable {e : ι → X → ℂ} (he : ∀ i, Measurable (e i))
include he

lemma meas_infDist : Measurable fun p : X × ℂ => infDist p.2 (F e p.1) := by
  simp only [infDist_F]
  exact Measurable.iInf fun i => measurable_snd.dist ((he i).comp measurable_fst)

lemma meas_seg {p q : X → ℂ} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | Disjoint (segment ℝ (p x) (q x)) (F e x)} := by
  have key : ∀ x, Disjoint (segment ℝ (p x) (q x)) (F e x) ↔
      ∃ n : ℕ, ∀ τ : ℚ, (τ : ℝ) ∈ Icc (0:ℝ) 1 →
        1/((n:ℝ)+1) ≤ infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x) := by
    intro x
    set g : ℝ → ℝ := fun t => infDist (p x + (t:ℂ)*(q x - p x)) (F e x) with hg
    have hgc : Continuous g := (continuous_infDist_pt _).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hseg : segment ℝ (p x) (q x) = (fun t : ℝ => p x + (t:ℂ)*(q x - p x)) '' Icc 0 1 := by
      rw [segment_eq_image']
      simp only [Complex.real_smul]
    constructor
    · intro h
      have hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < g t := fun t ht => by
        refine ((F_closed e x).notMem_iff_infDist_pos (F_nonempty e x)).1 ?_
        exact disjoint_left.1 h (hseg ▸ ⟨t, ht, rfl⟩)
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        hgc.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos t ht)
      exact ⟨n, fun τ hτ => hn.le.trans (hmin hτ)⟩
    · rintro ⟨n, hn⟩
      have hc : IsClosed {t | 1/((n:ℝ)+1) ≤ g t} := isClosed_le continuous_const hgc
      have h1 : Ioo (0:ℝ) 1 ∩ range (Rat.cast : ℚ → ℝ) ⊆ {t | 1/((n:ℝ)+1) ≤ g t} := by
        rintro _ ⟨h, τ, rfl⟩
        exact hn τ (Ioo_subset_Icc_self h)
      have h2 : Icc (0:ℝ) 1 ⊆ {t | 1/((n:ℝ)+1) ≤ g t} := by
        rw [← closure_Ioo (zero_ne_one' ℝ)]
        refine closure_minimal ?_ hc
        exact (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
          (closure_minimal h1 hc)
      rw [hseg, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hmem
      have h3 : 1/((n:ℝ)+1) ≤ g t := h2 ht
      rw [hg] at h3
      simp only [infDist_zero_of_mem hmem] at h3
      exact absurd h3 (not_le.2 (by positivity))
  have e1 : {x | Disjoint (segment ℝ (p x) (q x)) (F e x)} =
      ⋃ n : ℕ, ⋂ τ : ℚ, ⋂ _ : (τ : ℝ) ∈ Icc (0:ℝ) 1,
        {x | 1/((n:ℝ)+1) ≤ infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact key x
  rw [e1]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun τ => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable fun x => p x + ((τ:ℝ):ℂ)*(q x - p x) :=
    hp.add (measurable_const.mul (hq.sub hp))
  have h2 : Measurable fun x => infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x) := by
    simp only [infDist_F]
    exact Measurable.iInf fun i => hm.dist (he i)
  exact measurableSet_le measurable_const h2

end Points

/-! #### 2. Components of the complement through rational polygons -/

def Q (r : ℚ × ℚ) : ℂ := ((r.1 : ℝ) : ℂ) + ((r.2 : ℝ) : ℂ) * Complex.I

lemma denseRange_Q : DenseRange Q := by
  have h1 : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1
    Complex.equivRealProdCLM.symm.continuous
  have e : Complex.equivRealProdCLM.symm ∘ Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ) = Q := by
    funext r
    apply Complex.ext <;> simp [Q]
  rwa [e] at h2

def Path (G : Set ℂ) : ℂ → List (ℚ × ℚ) → ℂ → Prop
  | a, [], b => Disjoint (segment ℝ a b) G
  | a, c :: l, b => Disjoint (segment ℝ a (Q c)) G ∧ Path G (Q c) l b

lemma path_snoc (G : Set ℂ) (c : ℚ × ℚ) (b : ℂ) (h2 : Disjoint (segment ℝ (Q c) b) G) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l (Q c) → Path G a (l ++ [c]) b
  | [], _, h => ⟨h, h2⟩
  | d :: l, _, h => ⟨h.1, path_snoc G c b h2 l (Q d) h.2⟩

lemma seg_nbhd {G : Set ℂ} (hG : IsClosed G) {a b : ℂ} (h : Disjoint (segment ℝ a b) G) :
    ∃ ε > 0, ∀ b' ∈ ball b ε, Disjoint (segment ℝ a b') G := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hG.isOpen_compl h.subset_compl_right
  refine ⟨δ, hδ, fun b' hb' => disjoint_left.2 fun z hz => hsub ?_⟩
  exact ((convex_segment a b).thickening δ).segment_subset
    (self_subset_thickening hδ _ (left_mem_segment _ _ _))
    (mem_thickening_iff.2 ⟨b, right_mem_segment _ _ _, hb'⟩) hz

lemma path_nbhd {G : Set ℂ} (hG : IsClosed G) (b : ℂ) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l b → ∃ ε > 0, ∀ b' ∈ ball b ε, Path G a l b'
  | [], _, h => seg_nbhd hG h
  | c :: l, _, h => by
    obtain ⟨ε, hε, h'⟩ := path_nbhd hG b l (Q c) h.2
    exact ⟨ε, hε, fun b' hb' => ⟨h.1, h' b' hb'⟩⟩

lemma path_comp {G : Set ℂ} (b : ℂ) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l b → b ∈ connectedComponentIn Gᶜ a := by
  have step : ∀ a b : ℂ, Disjoint (segment ℝ a b) G → b ∈ connectedComponentIn Gᶜ a :=
    fun a b h => (convex_segment a b).isPreconnected.subset_connectedComponentIn
      (left_mem_segment _ _ _) h.subset_compl_right (right_mem_segment _ _ _)
  intro l
  induction l with
  | nil => exact fun a h => step a b h
  | cons c l ih =>
    intro a h
    have h1 := step a (Q c) h.1
    have h2 := ih (Q c) h.2
    rwa [← connectedComponentIn_eq h1] at h2

lemma comp_iff {G : Set ℂ} (hG : IsClosed G) (z w : ℂ) :
    w ∈ connectedComponentIn Gᶜ z ↔ ∃ l, Path G z l w := by
  refine ⟨fun h => ?_, fun ⟨l, hl⟩ => path_comp w l z hl⟩
  have hz : z ∈ Gᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, h⟩
  set U := connectedComponentIn Gᶜ z with hU
  have hUo : IsOpen U := hG.isOpen_compl.connectedComponentIn
  set S : Set ℂ := {v | ∃ l, Path G z l v} with hS
  have hSo : IsOpen S := isOpen_iff.2 fun v ⟨l, hl⟩ => by
    obtain ⟨ε, hε, h'⟩ := path_nbhd hG v l z hl
    exact ⟨ε, hε, fun v' hv' => ⟨l, h' v' hv'⟩⟩
  have hzS : z ∈ S := ⟨[], by
    show Disjoint (segment ℝ z z) G
    rw [segment_same]
    exact disjoint_singleton_left.2 hz⟩
  have hsub : U ⊆ S := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
      ⟨z, mem_connectedComponentIn hz, hzS⟩ ?_
    rintro v ⟨hv, hvU⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hUo v hvU
    obtain ⟨y, hy, hyS⟩ := Metric.mem_closure_iff.1 hv ε hε
    obtain ⟨c, hc⟩ := denseRange_Q.exists_mem_open (hSo.inter isOpen_ball)
      ⟨y, hy, mem_ball'.2 hyS⟩
    obtain ⟨l, hl⟩ := hc.1
    refine ⟨l ++ [c], path_snoc G c v ?_ l z hl⟩
    refine disjoint_left.2 fun t ht => ?_
    have h1 : t ∈ U := hb ((convex_ball v ε).segment_subset hc.2 (mem_ball_self hε) ht)
    exact connectedComponentIn_subset _ _ h1
  exact hsub h

section Tails

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι] [Nonempty ι]

/-- The component of the complement that holds the far end of the ray `t ↦ σ t i`. -/
def tail (G : Set ℂ) (σ : ℝ) : Set ℂ :=
  {z | ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn Gᶜ (((σ*t : ℝ) : ℂ)*Complex.I)}

lemma ray_seg (σ a b : ℝ) (hab : a ≤ b) :
    segment ℝ (((σ*a : ℝ) : ℂ)*Complex.I) (((σ*b : ℝ) : ℂ)*Complex.I) =
      (fun t : ℝ => ((σ*t : ℝ) : ℂ)*Complex.I) '' Icc a b := by
  set L : ℝ →ₗ[ℝ] ℂ := LinearMap.toSpanSingleton ℝ ℂ ((σ:ℂ)*Complex.I) with hL
  have hLt : ∀ t : ℝ, L t = ((σ*t : ℝ) : ℂ)*Complex.I := fun t => by
    rw [hL, LinearMap.toSpanSingleton_apply, Complex.real_smul]
    push_cast; ring
  have h := image_segment ℝ L.toAffineMap a b
  rw [LinearMap.coe_toAffineMap, segment_eq_Icc hab] at h
  rw [← hLt, ← hLt, ← h]
  exact image_congr fun t _ => hLt t

lemma tail_iff (G : Set ℂ) (σ : ℝ) (z : ℂ) : z ∈ tail G σ ↔
    ∃ N : ℕ, (∀ m : ℕ, Disjoint (segment ℝ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)
        (((σ*((N:ℝ)+m) : ℝ) : ℂ)*Complex.I)) G) ∧
      z ∈ connectedComponentIn Gᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge a
    refine ⟨N, fun m => ?_, ha N hN⟩
    rw [ray_seg σ _ _ (le_add_of_nonneg_right (Nat.cast_nonneg m)), disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact connectedComponentIn_nonempty_iff.1 ⟨z, ha t (hN.trans ht.1)⟩
  · rintro ⟨N, hd, hz⟩
    refine eventually_atTop.2 ⟨N, fun t ht => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (t - N)
    have hNm : (N:ℝ) ≤ N+m := le_add_of_nonneg_right (Nat.cast_nonneg m)
    have h1 : (((σ*t : ℝ) : ℂ)*Complex.I) ∈
        connectedComponentIn Gᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I) := by
      refine (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment _ _ _) (hd m).subset_compl_right ?_
      rw [ray_seg σ _ _ hNm]
      exact ⟨t, ⟨ht, by linarith⟩, rfl⟩
    rwa [← connectedComponentIn_eq h1]

lemma tail_eq {G : Set ℂ} {σ : ℝ} {z : ℂ} (hz : z ∈ tail G σ) :
    tail G σ = connectedComponentIn Gᶜ z := by
  ext w
  constructor
  · intro hw
    obtain ⟨t, h1, h2⟩ := (hz.and hw).exists
    rwa [connectedComponentIn_eq h1] at h2
  · intro hw
    filter_upwards [hz] with t ht
    rwa [connectedComponentIn_eq ht]

lemma tail_open {G : Set ℂ} (hG : IsClosed G) (σ : ℝ) : IsOpen (tail G σ) :=
  isOpen_iff_forall_mem_open.2 fun z hz => ⟨tail G σ, subset_rfl, by
    rw [tail_eq hz]; exact hG.isOpen_compl.connectedComponentIn, hz⟩

lemma tail_compl {G : Set ℂ} {σ : ℝ} : tail G σ ⊆ Gᶜ := fun z hz => by
  obtain ⟨t, ht⟩ := Eventually.exists hz
  exact connectedComponentIn_subset _ _ ht

lemma incl_iff {G H s : Set ℂ} (hG : IsClosed G) (hsH : s ⊆ H) (hHs : H ⊆ closure s) (σ : ℝ) :
    tail G σ ⊆ tail H σ ↔
      (∀ g ∈ s, g ∉ tail G σ) ∧ (∀ d, Q d ∈ tail G σ → Q d ∈ tail H σ) := by
  constructor
  · exact fun h => ⟨fun g hg hgt => tail_compl (h hgt) (hsH hg), fun d hd => h hd⟩
  · rintro ⟨h1, h2⟩ v hv
    have hUo : IsOpen (tail G σ) := tail_open hG σ
    have hUc : IsPreconnected (tail G σ) := by
      rw [tail_eq hv]; exact isPreconnected_connectedComponentIn
    have hUH : tail G σ ⊆ Hᶜ := fun w hw hwH => by
      obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.1 (hHs hwH) _ hUo hw
      exact h1 g hg2 hg1
    obtain ⟨d, hd⟩ := denseRange_Q.exists_mem_open hUo ⟨v, hv⟩
    have h3 := h2 d hd
    rw [tail_eq h3]
    exact hUc.subset_connectedComponentIn hd hUH hv

variable {e : ι → X → ℂ} (he : ∀ i, Measurable (e i))
include he

lemma meas_path : ∀ (l : List (ℚ × ℚ)) (a b : X → ℂ), Measurable a → Measurable b →
    MeasurableSet {x | Path (F e x) (a x) l (b x)}
  | [], _, _, ha, hb => meas_seg he ha hb
  | c :: l, _, b, ha, hb =>
    (meas_seg he ha measurable_const).inter (meas_path l (fun _ => Q c) b measurable_const hb)

lemma meas_comp {z w : X → ℂ} (hz : Measurable z) (hw : Measurable w) :
    MeasurableSet {x | w x ∈ connectedComponentIn (F e x)ᶜ (z x)} := by
  have e1 : {x | w x ∈ connectedComponentIn (F e x)ᶜ (z x)} =
      ⋃ l : List (ℚ × ℚ), {x | Path (F e x) (z x) l (w x)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    exact comp_iff (F_closed e x) _ _
  rw [e1]
  exact MeasurableSet.iUnion fun l => meas_path he l z w hz hw

lemma meas_tail (σ : ℝ) {z : X → ℂ} (hz : Measurable z) :
    MeasurableSet {x | z x ∈ tail (F e x) σ} := by
  have e1 : {x | z x ∈ tail (F e x) σ} = ⋃ N : ℕ,
      (⋂ m : ℕ, {x | Disjoint (segment ℝ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)
        (((σ*((N:ℝ)+m) : ℝ) : ℂ)*Complex.I)) (F e x)}) ∩
      {x | z x ∈ connectedComponentIn (F e x)ᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_setOf_eq]
    exact tail_iff _ _ _
  rw [e1]
  exact MeasurableSet.iUnion fun N =>
    (MeasurableSet.iInter fun m => meas_seg he measurable_const measurable_const).inter
      (meas_comp he measurable_const hz)

lemma meas_closure_tail (σ : ℝ) {z : X → ℂ} (hz : Measurable z) :
    MeasurableSet {x | z x ∈ closure (tail (F e x) σ)} := by
  have e1 : {x | z x ∈ closure (tail (F e x) σ)} = ⋂ n : ℕ, ⋃ d : ℚ × ℚ,
      {x | Q d ∈ tail (F e x) σ} ∩ {x | dist (z x) (Q d) < 1/((n:ℝ)+1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h n
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h (1/((n:ℝ)+1)) (by positivity)
      obtain ⟨d, hd⟩ := denseRange_Q.exists_mem_open
        ((tail_open (F_closed e x) σ).inter (isOpen_ball (x := z x) (ε := 1/((n:ℝ)+1))))
        ⟨y, hy, mem_ball'.2 hyd⟩
      exact ⟨d, hd.1, mem_ball'.1 hd.2⟩
    · intro h
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨d, hd1, hd2⟩ := h n
      exact ⟨Q d, hd1, hd2.trans hn⟩
  rw [e1]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d =>
    (meas_tail he σ measurable_const).inter
      (measurableSet_lt (hz.dist measurable_const) measurable_const)

lemma meas_incl {e' : ι → X → ℂ} (he' : ∀ i, Measurable (e' i)) (σ : ℝ) :
    MeasurableSet {x | tail (F e x) σ ⊆ tail (F e' x) σ} := by
  have e1 : {x | tail (F e x) σ ⊆ tail (F e' x) σ} =
      (⋂ i, {x | e' i x ∈ tail (F e x) σ}ᶜ) ∩
      ⋂ d : ℚ × ℚ, ({x | Q d ∈ tail (F e x) σ}ᶜ ∪ {x | Q d ∈ tail (F e' x) σ}) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    have h := incl_iff (G := F e x) (H := F e' x) (F_closed e x) (s := range fun i => e' i x)
      subset_closure subset_rfl σ
    rw [forall_mem_range] at h
    exact h.trans (and_congr Iff.rfl (forall_congr' fun d => imp_iff_not_or))
  rw [e1]
  exact (MeasurableSet.iInter fun i => (meas_tail he σ (he' i)).compl).inter
    (MeasurableSet.iInter fun d => (meas_tail he σ measurable_const).compl.union
      (meas_tail he' σ measurable_const))

lemma meas_range_closure {e' : ι → X → ℂ} (he' : ∀ i, Measurable (e' i)) (σ : ℝ) :
    MeasurableSet {x | F e' x ⊆ closure (tail (F e x) σ)} := by
  have e1 : {x | F e' x ⊆ closure (tail (F e x) σ)} =
      ⋂ i, {x | e' i x ∈ closure (tail (F e x) σ)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h i => h (subset_closure ⟨i, rfl⟩),
      fun h => closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i) isClosed_closure⟩
  rw [e1]
  exact MeasurableSet.iInter fun i => meas_closure_tail he σ (he' i)

end Tails

/-! #### 3. The extended line of a curve with finite ends -/

def pos (c : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value c.start+t else if t ≤ 1 then value (c.run t)
    else value c.finish+(t-1 : ℝ)

lemma run_low (c : Curve) {t : ℝ} (ht : t < 0) : c.run t = c.start := by
  unfold Curve.start Curve.run
  rw [dif_neg (fun h : t ∈ unitInterval => absurd h.1 (not_le.2 ht)), if_pos ht,
    dif_pos (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)]
  rfl

lemma run_high (c : Curve) {t : ℝ} (ht : 1 < t) : c.run t = c.finish := by
  unfold Curve.finish Curve.run
  rw [dif_neg (fun h : t ∈ unitInterval => absurd h.2 (not_le.2 ht)),
    if_neg (not_lt.2 (zero_le_one.trans ht.le)),
    dif_pos (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)]
  rfl

lemma pos_eq (c : Curve) (t : ℝ) :
    pos c t = value (c.run t) + ((min t 0 + max (t-1) 0 : ℝ) : ℂ) := by
  unfold pos
  split_ifs with h0 h1
  · rw [run_low c h0, min_eq_left h0.le, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right (not_lt.1 h0), max_eq_right (by linarith), add_zero, Complex.ofReal_zero,
      add_zero]
  · rw [run_high c (not_le.1 h1), min_eq_right (not_lt.1 h0),
      max_eq_left (by linarith [not_le.1 h1]), zero_add]

/-- Both ends of the curve are points of the plane. -/
def Fin2 (c : Curve) : Prop := c.start ≠ pole ∧ c.finish ≠ pole

lemma pole_time {c : Curve} (hc : Fin2 c) {t : ℝ} (ht : c.run t = pole) : t ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · rcases h.lt_or_eq with h | rfl
    · exact hc.1 (run_low c h ▸ ht)
    · exact hc.1 ht
  · rcases h.lt_or_eq with h | rfl
    · exact hc.2 (run_high c h ▸ ht)
    · exact hc.2 ht

lemma pole_trace {c : Curve} (hc : Fin2 c) {t : ℝ} (ht : c.run t = pole) : pole ∈ c.trace :=
  ⟨t, Ioo_subset_Icc_self (pole_time hc ht), ht⟩

lemma pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  cases x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe w => rfl

lemma value_contAt {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  cases x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

lemma run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

lemma pos_contAt {c : Curve} {t : ℝ} (ht : c.run t ≠ pole) : ContinuousAt (pos c) t := by
  have e : pos c = fun t => value (c.run t) + ((min t 0 + max (t-1) 0 : ℝ) : ℂ) :=
    funext (pos_eq c)
  rw [e]
  refine ((value_contAt ht).comp (run_cont c).continuousAt).add (Continuous.continuousAt ?_)
  fun_prop

lemma ray_closed (a : ℂ) {S : Set ℝ} (hS : IsClosed S) : IsClosed ((fun t : ℝ => a + t) '' S) := by
  have h := (Homeomorph.addLeft a).isClosedMap _
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hS)
  rwa [image_image] at h

lemma pos_range_closed {c : Curve} (hc : Fin2 c) : IsClosed (range (pos c)) := by
  have h1 : range (pos c) = pt ⁻¹' c.trace ∪ (fun t : ℝ => value c.start + t) '' Iic 0 ∪
      (fun t : ℝ => value c.finish + t) '' Ici 0 ∪ {z | pole ∈ c.trace ∧ z = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      unfold pos
      split_ifs with h0 h1
      · exact Or.inl (Or.inl (Or.inr ⟨t, h0.le, rfl⟩))
      · have ht : t ∈ unitInterval := ⟨not_lt.1 h0, h1⟩
        by_cases hp : c.run t = pole
        · exact Or.inr ⟨⟨t, ht, hp⟩, by rw [hp]; rfl⟩
        · refine Or.inl (Or.inl (Or.inl ?_))
          show pt (value (c.run t)) ∈ c.trace
          rw [pt_value hp]
          exact ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inr ⟨t-1, (sub_pos.2 (not_le.1 h1)).le, rfl⟩)
    · rintro z (((hz | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hp, rfl⟩)
      · obtain ⟨t, ht, e⟩ := hz
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
      · rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
        · exact ⟨t, if_pos h⟩
        · refine ⟨0, ?_⟩
          unfold pos
          rw [if_neg (lt_irrefl _), if_pos zero_le_one]
          simp only [Complex.ofReal_zero, add_zero]
          rfl
      · rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
        · refine ⟨1+t, ?_⟩
          unfold pos
          rw [if_neg (by linarith), if_neg (by linarith), add_sub_cancel_left]
        · refine ⟨1, ?_⟩
          unfold pos
          rw [if_neg (by norm_num), if_pos le_rfl]
          simp only [Complex.ofReal_zero, add_zero]
          rfl
      · obtain ⟨t, ht, e⟩ := hp
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
  rw [h1]
  have h2 : IsClosed c.trace := (isCompact_Icc.image (run_cont c)).isClosed
  refine ((((h2.preimage OnePoint.continuous_coe).union (ray_closed _ isClosed_Iic)).union
    (ray_closed _ isClosed_Ici)).union ?_)
  by_cases hp : pole ∈ c.trace
  · have e : {z : ℂ | pole ∈ c.trace ∧ z = 0} = {0} := by ext z; simp [hp]
    rw [e]; exact isClosed_singleton
  · have e : {z : ℂ | pole ∈ c.trace ∧ z = 0} = ∅ := by ext z; simp [hp]
    rw [e]; exact isClosed_empty

/-- Countably many points that are dense in the line. -/
def pts (c : Curve) : Option ℚ → ℂ
  | none => open Classical in if pole ∈ c.trace then 0 else pos c 0
  | some r => pos c r

lemma closure_pts {c : Curve} (hc : Fin2 c) : closure (range (pts c)) = range (pos c) := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (pos_range_closed hc)
    rintro _ ⟨_ | r, rfl⟩
    · simp only [pts]
      split_ifs with h
      · obtain ⟨t, ht, e⟩ := h
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
      · exact mem_range_self _
    · exact mem_range_self _
  · rintro _ ⟨t, rfl⟩
    by_cases hp : c.run t = pole
    · refine subset_closure ⟨none, ?_⟩
      have h0 : pos c t = 0 := by
        have h1 := pole_time hc hp
        unfold pos
        rw [if_neg (not_lt.2 h1.1.le), if_pos h1.2.le, hp]
        rfl
      simp only [pts, if_pos (pole_trace hc hp), h0]
    · refine closure_mono (s := pos c '' range (Rat.cast : ℚ → ℝ)) ?_ ?_
      · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨some r, rfl⟩
      · exact mem_closure_image (pos_contAt hp) (Rat.denseRange_cast t)

section Meas

variable {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c)
include hc

lemma meas_run (t : ℝ) : Measurable fun x => (c x).run t := (N1_1.measurable_run t).comp hc

lemma meas_pos (t : ℝ) : Measurable fun x => pos (c x) t := by
  simp only [pos_eq]
  exact (N1_1.measurable_value.comp (meas_run hc t)).add measurable_const

lemma meas_poleTrace : MeasurableSet {x | pole ∈ (c x).trace} := by
  have h := N27_4.measurableSet_curve_Icc_inter_isClosed hc (T := fun _ => (1:ℝ)) measurable_const
    (fun _ => zero_le_one) (S := {pole}) isClosed_singleton
  have e : {x | pole ∈ (c x).trace} = {x | ((c x).run '' Icc 0 1 ∩ {pole}).Nonempty} := by
    ext x
    exact ⟨fun hx => ⟨pole, hx, rfl⟩, fun ⟨y, hy, e⟩ => (mem_singleton_iff.1 e) ▸ hy⟩
  rw [e]; exact h

lemma meas_pts (i : Option ℚ) : Measurable fun x => pts (c x) i := by
  classical
  cases i with
  | none => exact Measurable.ite (meas_poleTrace hc) measurable_const (meas_pos hc 0)
  | some r => exact meas_pos hc r

end Meas

/-- Points of the translated line. -/
def tpts {X : Type*} (c : X → Curve) (j : ℤ) (i : Option ℚ) (x : X) : ℂ := deck j (pts (c x) i)

lemma F_tpts {X : Type*} (c : X → Curve) (j : ℤ) (x : X) (hx : Fin2 (c x)) :
    F (tpts c j) x = range (deck j ∘ pos (c x)) := by
  have h : range (fun i => tpts c j i x) = deck j '' range (pts (c x)) := by
    rw [← range_comp]; rfl
  have h2 : closure (deck j '' range (pts (c x))) = deck j '' closure (range (pts (c x))) :=
    ((Homeomorph.addRight ((fullTurn : ℂ)*j*Complex.I)).image_closure _).symm
  unfold F
  rw [h, h2, closure_pts hx, ← range_comp]

lemma meas_tpts {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c) (j : ℤ)
    (i : Option ℚ) : Measurable (tpts c j i) :=
  (meas_pts hc i).add measurable_const

/-! #### 4. Shared arcs -/

def lpiece (c : Curve) (j : ℤ) (s u : ℝ) : Curve :=
  Curve.ofFun fun w => pt (deck j (pos c (s+(u-s)*w)))

def Shared (c : Curve) (j : ℤ) (d : Curve) (k : ℤ) : Prop :=
  ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ lpiece c j s u = lpiece d k t v

def Bad (c : Curve) (s u : ℝ) : Prop := ∃ τ ∈ uIcc s u, c.run τ = pole

def J0 : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

lemma mem_uIcc_of {s u w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : s+(u-s)*w ∈ uIcc s u := by
  rcases le_total s u with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hw.1, hw.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hw.1, hw.2]

lemma piece_bad {c : Curve} (hc : Fin2 c) (hs : c.Simple) (j : ℤ) {s u : ℝ} (hsu : s ≠ u)
    (hb : Bad c s u) : lpiece c j s u = J0 := by
  obtain ⟨τ0, hτ0, hp⟩ := hb
  have h01 := pole_time hc hp
  set f : ℝ → Sph := fun w => pt (deck j (pos c (s+(u-s)*w))) with hf
  have hno : ¬ ∃ p : RawCurve, ∀ w : unitInterval, p w = f w := by
    rintro ⟨p, hpf⟩
    have hus : u - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsu)
    set w0 : ℝ := (τ0 - s)/(u - s) with hw0
    have hτ : s+(u-s)*w0 = τ0 := by rw [hw0]; field_simp; ring
    have hw0m : w0 ∈ Icc (0:ℝ) 1 := by
      rcases lt_or_gt_of_ne hsu with h | h
      · rw [uIcc_of_le h.le] at hτ0
        have h' : 0 < u - s := sub_pos.2 h
        exact ⟨div_nonneg (by linarith [hτ0.1]) h'.le, (div_le_one h').2 (by linarith [hτ0.2])⟩
      · rw [uIcc_of_ge h.le] at hτ0
        have h' : u - s < 0 := sub_neg.2 h
        exact ⟨div_nonneg_of_nonpos (by linarith [hτ0.2]) h'.le,
          (div_le_one_of_neg h').2 (by linarith [hτ0.1])⟩
    obtain ⟨d, hd0, hdm, hdl⟩ : ∃ d : ℕ → ℝ, (∀ n, d n ≠ 0) ∧ (∀ n, w0 + d n ∈ Icc (0:ℝ) 1) ∧
        Tendsto d atTop (𝓝 0) := by
      have hl : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h0 : ∀ n : ℕ, 0 < 1/((n:ℝ)+2) := fun n => by positivity
      have h2 : ∀ n : ℕ, 1/((n:ℝ)+2) ≤ 1/2 := fun n =>
        one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))
      rcases le_total w0 (1/2) with h | h
      · exact ⟨fun n => 1/((n:ℝ)+2), fun n => (h0 n).ne',
          fun n => ⟨by linarith [hw0m.1, h0 n], by linarith [h2 n]⟩, hl⟩
      · exact ⟨fun n => -(1/((n:ℝ)+2)), fun n => (neg_lt_zero.2 (h0 n)).ne,
          fun n => ⟨by linarith [h2 n], by linarith [hw0m.2, h0 n]⟩, by simpa using hl.neg⟩
    set w : ℕ → unitInterval := fun n => ⟨w0 + d n, hdm n⟩ with hw
    have hwl : Tendsto w atTop (𝓝 ⟨w0, hw0m⟩) := by
      rw [tendsto_subtype_rng]
      simpa [hw] using hdl.const_add w0
    set τ : ℕ → ℝ := fun n => s+(u-s)*(w0 + d n) with hτn
    have hτl : Tendsto τ atTop (𝓝 τ0) := by
      have h := ((hdl.const_add w0).const_mul (u-s)).const_add s
      rwa [add_zero, hτ] at h
    have hτne : ∀ n, τ n ≠ τ0 := fun n e => by
      have h1 : (u-s) * d n = 0 := by
        have : s+(u-s)*(w0 + d n) = s+(u-s)*w0 := e.trans hτ.symm
        linear_combination this
      exact (mul_ne_zero hus (hd0 n)) h1
    have hτm : ∀ᶠ n in atTop, τ n ∈ Ioo (0:ℝ) 1 := hτl (isOpen_Ioo.mem_nhds h01)
    have hrun : Tendsto (fun n => c.run (τ n)) atTop (𝓝 pole) :=
      hp ▸ ((run_cont c).tendsto τ0).comp hτl
    set H : Sph ≃ₜ Sph := (Homeomorph.addRight ((fullTurn : ℂ)*j*Complex.I)).onePointCongr with hH
    have hfw : ∀ᶠ n in atTop, H (c.run (τ n)) = p (w n) := by
      filter_upwards [hτm] with n hn
      have hrn : c.run (τ n) ≠ pole := fun e => hτne n
        (hs (Ioo_subset_Icc_self hn) (Ioo_subset_Icc_self h01) (e.trans hp.symm))
      have hpos : pos c (τ n) = value (c.run (τ n)) := by
        unfold pos
        rw [if_neg (not_lt.2 hn.1.le), if_pos hn.2.le]
      rw [hpf]
      show H (c.run (τ n)) = pt (deck j (pos c (τ n)))
      rw [hpos]
      conv_lhs => rw [← pt_value hrn]
      rfl
    have h1 : Tendsto (fun n => p (w n)) atTop (𝓝 (H pole)) :=
      ((H.continuous.tendsto pole).comp hrun).congr' hfw
    have h2 : Tendsto (fun n => p (w n)) atTop (𝓝 (p ⟨w0, hw0m⟩)) :=
      (p.continuous.tendsto _).comp hwl
    have h3 := tendsto_nhds_unique h1 h2
    rw [hpf] at h3
    exact OnePoint.infty_ne_coe _ h3
  unfold lpiece Curve.ofFun J0
  refine congrArg Curve.ofRaw (congrArg Classical.epsilon (funext fun p => propext ?_))
  exact ⟨fun h => hno ⟨p, h⟩, False.elim⟩

lemma good_cont {c : Curve} (j : ℤ) {p q : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole) :
    ContinuousOn (fun τ => pt (deck j (pos c τ))) (Icc p q) := fun τ hτ => by
  have h1 : Continuous (deck j) := by
    show Continuous fun w : ℂ => w + (fullTurn : ℂ)*j*Complex.I
    fun_prop
  exact ((OnePoint.continuous_coe.comp h1).continuousAt.comp
    (pos_contAt (h τ hτ))).continuousWithinAt

lemma arg_mem {p q s u w : ℝ} (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) (hw : w ∈ Icc (0:ℝ) 1) :
    s+(u-s)*w ∈ Icc p q :=
  (convex_Icc p q).ordConnected.uIcc_subset hs hu (mem_uIcc_of hw)

/-- The piece as a continuous path, when `[p,q]` holds no time at infinity. -/
def raw (c : Curve) (j : ℤ) {p q s u : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole)
    (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) : RawCurve :=
  ⟨fun w => pt (deck j (pos c (s+(u-s)*(w:ℝ)))),
    (good_cont j h).comp_continuous (by fun_prop) fun w => arg_mem hs hu w.2⟩

lemma piece_good {c : Curve} (j : ℤ) {p q s u : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole)
    (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) : lpiece c j s u = Curve.ofRaw (raw c j h hs hu) := by
  have hex : ∃ r : RawCurve, ∀ w : unitInterval, r w = pt (deck j (pos c (s+(u-s)*(w:ℝ)))) :=
    ⟨raw c j h hs hu, fun _ => rfl⟩
  unfold lpiece Curve.ofFun
  exact congrArg Curve.ofRaw (ContinuousMap.ext fun w => Classical.epsilon_spec hex w)

lemma good_interval {c : Curve} {s u : ℝ} (h : ¬ Bad c s u) :
    ∃ p q : ℚ, (∀ τ ∈ Icc (p:ℝ) q, c.run τ ≠ pole) ∧ s ∈ Icc (p:ℝ) q ∧ u ∈ Icc (p:ℝ) q := by
  have ho : IsOpen {τ | c.run τ ≠ pole} := isOpen_ne.preimage (run_cont c)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := s) (b := u)).exists_thickening_subset_open ho
    fun τ hτ e => h ⟨τ, hτ, e⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show min s u - δ < min s u by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s u < max s u + δ by linarith)
  refine ⟨p, q, fun τ hτ => ?_, ⟨hp2.le.trans (min_le_left _ _), (le_max_left _ _).trans hq1.le⟩,
    ⟨hp2.le.trans (min_le_right _ _), (le_max_right _ _).trans hq1.le⟩⟩
  have hmin : min s u ∈ uIcc s u := ⟨le_rfl, min_le_max⟩
  have hmax : max s u ∈ uIcc s u := ⟨min_le_max, le_rfl⟩
  have key : ∃ y ∈ uIcc s u, dist τ y < δ := by
    rcases lt_or_ge τ (min s u) with h1 | h1
    · refine ⟨min s u, hmin, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hτ.1]
    rcases lt_or_ge (max s u) τ with h2 | h2
    · refine ⟨max s u, hmax, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hτ.2]
    exact ⟨τ, ⟨h1, h2⟩, by simpa using hδ⟩
  exact hsub (mem_thickening_iff.2 key)

lemma meas_exists_zero {Y K : Type*} [MeasurableSpace Y] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.SeparableSpace K] (f : Y → K → ℝ) (hc : ∀ y, Continuous (f y))
    (h0 : ∀ y k, 0 ≤ f y k) (hm : ∀ k, Measurable fun y => f y k) :
    MeasurableSet {y | ∃ k, f y k = 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have e : {y | ∃ k, f y k = 0} = ⋂ n : ℕ, ⋃ k ∈ D, {y | f y k < 1/((n:ℝ)+1)} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | f y k < 1/((n:ℝ)+1)} := isOpen_lt (hc y) continuous_const
      obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty _ ho ⟨k, by
        show f y k < 1/((n:ℝ)+1)
        rw [hk]; positivity⟩
      exact ⟨d, hd2, hd1⟩
    · intro h
      obtain ⟨d, -, -⟩ := h 0
      obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn ⟨d, mem_univ _⟩ (hc y).continuousOn
      refine ⟨k, le_antisymm (le_of_not_gt fun hpos => ?_) (h0 y k)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      obtain ⟨d, -, hd⟩ := h n
      exact lt_irrefl _ (((hk (mem_univ d)).trans_lt hd).trans hn)
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun k _ =>
    measurableSet_lt (hm k) measurable_const

/-- The curve of a family of pieces depends measurably on the base point. -/
lemma meas_raw {Y : Type*} [MeasurableSpace Y] {c : Y → Curve} (hc : Measurable c) (j : ℤ)
    {p q s u : ℝ} (h : ∀ y, ∀ τ ∈ Icc p q, (c y).run τ ≠ pole) (hs : s ∈ Icc p q)
    (hu : u ∈ Icc p q) : Measurable fun y => Curve.ofRaw (raw (c y) j (h y) hs hu) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  refine CurveBorel.continuous_ofRaw.measurable.comp
    (ContinuousMap.measurable_iff_eval.2 fun w => ?_)
  exact OnePoint.continuous_coe.measurable.comp
    ((meas_pos hc (s+(u-s)*(w:ℝ))).add measurable_const)

lemma cont_raw {K : Type*} [TopologicalSpace K] {c : Curve} (j : ℤ) {p q : ℝ}
    (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole) (s u : K → ℝ) (hsc : Continuous s) (huc : Continuous u)
    (hs : ∀ k, s k ∈ Icc p q) (hu : ∀ k, u k ∈ Icc p q) :
    Continuous fun k => Curve.ofRaw (raw c j h (hs k) (hu k)) := by
  refine CurveBorel.continuous_ofRaw.comp (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  show Continuous fun z : K × unitInterval =>
    pt (deck j (pos c (s z.1+(u z.1-s z.1)*(z.2:ℝ))))
  refine (good_cont j h).comp_continuous ?_ fun z => arg_mem (hs _) (hu _) z.2.2
  exact (hsc.comp continuous_fst).add (((huc.comp continuous_fst).sub (hsc.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))

section SharedMeas

variable {X : Type*} [MeasurableSpace X] {c d : X → Curve} (hc : Measurable c) (hd : Measurable d)
  (G : Set X) (hG : MeasurableSet G)
  (hGc : ∀ x ∈ G, Fin2 (c x) ∧ (c x).Simple) (hGd : ∀ x ∈ G, Fin2 (d x) ∧ (d x).Simple)

lemma meas_good {c : X → Curve} (hc : Measurable c) (p q : ℝ) :
    MeasurableSet {x | ∀ τ ∈ Icc p q, (c x).run τ ≠ pole} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have h := meas_exists_zero (Y := X) (K := Icc p q) (fun x k => dist ((c x).run k) pole)
    (fun x => ((run_cont (c x)).comp continuous_subtype_val).dist continuous_const)
    (fun _ _ => dist_nonneg) (fun k => (meas_run hc _).dist measurable_const)
  have e : {x | ∀ τ ∈ Icc p q, (c x).run τ ≠ pole} =
      {x | ∃ k : Icc p q, dist ((c x).run k) pole = 0}ᶜ := by
    ext x
    simp [dist_eq_zero]
  rw [e]; exact h.compl

include hG

/-- Pieces of `c` away from infinity against the one junk curve. -/
lemma meas_junk {c : X → Curve} (hc : Measurable c) (j : ℤ) (strict : Bool) :
    MeasurableSet (G ∩ {x | ∃ s u : ℝ, (if strict then s < u else s ≠ u) ∧ ¬ Bad (c x) s u ∧
      lpiece (c x) j s u = J0}) := by
  set good : ℚ → ℚ → Set X := fun p q => G ∩ {x | ∀ τ ∈ Icc (p:ℝ) q, (c x).run τ ≠ pole}
    with hgood
  have hgm : ∀ p q, MeasurableSet (good p q) := fun p q => hG.inter (meas_good hc _ _)
  set K : ℚ → ℚ → ℕ → Set (ℝ × ℝ) := fun p q n => (Icc (p:ℝ) q ×ˢ Icc (p:ℝ) q) ∩
    {k | 1/((n:ℝ)+1) ≤ (if strict then k.2 - k.1 else |k.2 - k.1|)} with hK
  have hKc : ∀ p q n, IsCompact (K p q n) := fun p q n => by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const ?_)
    cases strict <;> simp <;> fun_prop
  let E : ℚ → ℚ → ℕ → Set (good 0 0) := fun _ _ _ => ∅
  have e : G ∩ {x | ∃ s u : ℝ, (if strict then s < u else s ≠ u) ∧ ¬ Bad (c x) s u ∧
      lpiece (c x) j s u = J0} = ⋃ (p : ℚ) (q : ℚ) (n : ℕ),
      {x | x ∈ good p q ∧ ∃ k ∈ K p q n, lpiece (c x) j k.1 k.2 = J0} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, s, u, hsu, hb, he⟩
      obtain ⟨p, q, hpq, hs, hu⟩ := good_interval hb
      have hpos : 0 < (if strict then u - s else |u - s|) := by
        cases strict
        · simp at hsu ⊢
          exact sub_ne_zero.2 (Ne.symm hsu)
        · simpa using hsu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨p, q, n, ⟨hx, hpq⟩, (s, u), ⟨⟨hs, hu⟩, hn.le⟩, he⟩
    · rintro ⟨p, q, n, ⟨hx, hpq⟩, k, ⟨⟨hs, hu⟩, hn⟩, he⟩
      refine ⟨hx, k.1, k.2, ?_, fun ⟨τ, hτ, hp⟩ => hpq τ
        ((convex_Icc (p:ℝ) q).ordConnected.uIcc_subset hs hu hτ) hp, he⟩
      have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      have h := hpos.trans_le hn
      cases strict
      · simp at h ⊢
        exact fun e => h (by rw [e, sub_self])
      · simpa using h
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (K p q n) := isCompact_iff_compactSpace.1 (hKc p q n)
  have hg : ∀ y : good p q, ∀ τ ∈ Icc (p:ℝ) q, (c y).run τ ≠ pole := fun y => y.2.2
  have h := meas_exists_zero (Y := good p q) (K := K p q n)
    (fun y k => dist (Curve.ofRaw (raw (c y) j (hg y) k.2.1.1 k.2.1.2)) J0)
    (fun y => (cont_raw j (hg y) (fun k : K p q n => k.1.1) (fun k => k.1.2)
      (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
      (fun k => k.2.1.1) (fun k => k.2.1.2)).dist continuous_const)
    (fun _ _ => dist_nonneg)
    (fun k => (meas_raw (hc.comp measurable_subtype_coe) j hg k.2.1.1 k.2.1.2).dist
      measurable_const)
  have e2 : {x | x ∈ good p q ∧ ∃ k ∈ K p q n, lpiece (c x) j k.1 k.2 = J0} =
      Subtype.val '' {y : good p q | ∃ k : K p q n,
        dist (Curve.ofRaw (raw (c y) j (hg y) k.2.1.1 k.2.1.2)) J0 = 0} := by
    ext x
    constructor
    · rintro ⟨hx, k, hk, he⟩
      refine ⟨⟨x, hx⟩, ⟨⟨k, hk⟩, ?_⟩, rfl⟩
      rw [dist_eq_zero]
      exact (piece_good j hx.2 hk.1.1 hk.1.2).symm.trans he
    · rintro ⟨y, ⟨k, he⟩, rfl⟩
      refine ⟨y.2, k.1, k.2, ?_⟩
      rw [dist_eq_zero] at he
      exact (piece_good j (hg y) k.2.1.1 k.2.1.2).trans he
  rw [e2]
  exact (hgm p q).subtype_image h

include hc hd

/-- Pieces of `c` and of `d`, both away from infinity. -/
lemma meas_both (j k : ℤ) :
    MeasurableSet (G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
      lpiece (c x) j s u = lpiece (d x) k t v}) := by
  set good : ℚ → ℚ → ℚ → ℚ → Set X := fun p q p' q' =>
    G ∩ {x | ∀ τ ∈ Icc (p:ℝ) q, (c x).run τ ≠ pole} ∩
      {x | ∀ τ ∈ Icc (p':ℝ) q', (d x).run τ ≠ pole} with hgood
  have hgm : ∀ p q p' q', MeasurableSet (good p q p' q') := fun p q p' q' =>
    (hG.inter (meas_good hc _ _)).inter (meas_good hd _ _)
  set K : ℚ → ℚ → ℚ → ℚ → ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun p q p' q' n =>
    ((Icc (p:ℝ) q ×ˢ Icc (p:ℝ) q) ×ˢ (Icc (p':ℝ) q' ×ˢ Icc (p':ℝ) q')) ∩
      ({z | 1/((n:ℝ)+1) ≤ z.1.2 - z.1.1} ∩ {z | 1/((n:ℝ)+1) ≤ |z.2.2 - z.2.1|}) with hK
  have hKc : ∀ p q p' q' n, IsCompact (K p q p' q' n) := fun p q p' q' n => by
    refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))
    · fun_prop
    · fun_prop
  have e : G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
      lpiece (c x) j s u = lpiece (d x) k t v} =
      ⋃ (p : ℚ) (q : ℚ) (p' : ℚ) (q' : ℚ) (n : ℕ),
      {x | x ∈ good p q p' q' ∧ ∃ z ∈ K p q p' q' n,
        lpiece (c x) j z.1.1 z.1.2 = lpiece (d x) k z.2.1 z.2.2} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, s, u, t, v, hsu, htv, hb, hb', he⟩
      obtain ⟨p, q, hpq, hs, hu⟩ := good_interval hb
      obtain ⟨p', q', hpq', ht, hv⟩ := good_interval hb'
      have h1 : 0 < min (u - s) |v - t| :=
        lt_min (sub_pos.2 hsu) (abs_pos.2 (sub_ne_zero.2 (Ne.symm htv)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      exact ⟨p, q, p', q', n, ⟨⟨hx, hpq⟩, hpq'⟩, ((s, u), (t, v)),
        ⟨⟨⟨hs, hu⟩, ⟨ht, hv⟩⟩, hn.le.trans (min_le_left _ _), hn.le.trans (min_le_right _ _)⟩, he⟩
    · rintro ⟨p, q, p', q', n, ⟨⟨hx, hpq⟩, hpq'⟩, z, ⟨⟨⟨hs, hu⟩, ⟨ht, hv⟩⟩, hn1, hn2⟩, he⟩
      have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      refine ⟨hx, z.1.1, z.1.2, z.2.1, z.2.2, sub_pos.1 (hpos.trans_le hn1),
        fun e => ?_, fun ⟨τ, hτ, hp⟩ => hpq τ
          ((convex_Icc (p:ℝ) q).ordConnected.uIcc_subset hs hu hτ) hp,
        fun ⟨τ, hτ, hp⟩ => hpq' τ
          ((convex_Icc (p':ℝ) q').ordConnected.uIcc_subset ht hv hτ) hp, he⟩
      have h := hpos.trans_le hn2
      rw [e, sub_self, abs_zero] at h
      exact lt_irrefl _ h
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun p' =>
    MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (K p q p' q' n) := isCompact_iff_compactSpace.1 (hKc p q p' q' n)
  have hg : ∀ y : good p q p' q', ∀ τ ∈ Icc (p:ℝ) q, (c y).run τ ≠ pole := fun y => y.2.1.2
  have hg' : ∀ y : good p q p' q', ∀ τ ∈ Icc (p':ℝ) q', (d y).run τ ≠ pole := fun y => y.2.2
  have h := meas_exists_zero (Y := good p q p' q') (K := K p q p' q' n)
    (fun y z => dist (Curve.ofRaw (raw (c y) j (hg y) z.2.1.1.1 z.2.1.1.2))
      (Curve.ofRaw (raw (d y) k (hg' y) z.2.1.2.1 z.2.1.2.2)))
    (fun y => (cont_raw j (hg y) (fun z : K p q p' q' n => z.1.1.1) (fun z => z.1.1.2)
        (by fun_prop) (by fun_prop) (fun z => z.2.1.1.1) (fun z => z.2.1.1.2)).dist
      (cont_raw k (hg' y) (fun z : K p q p' q' n => z.1.2.1) (fun z => z.1.2.2)
        (by fun_prop) (by fun_prop) (fun z => z.2.1.2.1) (fun z => z.2.1.2.2)))
    (fun _ _ => dist_nonneg)
    (fun z => (meas_raw (hc.comp measurable_subtype_coe) j hg z.2.1.1.1 z.2.1.1.2).dist
      (meas_raw (hd.comp measurable_subtype_coe) k hg' z.2.1.2.1 z.2.1.2.2))
  have e2 : {x | x ∈ good p q p' q' ∧ ∃ z ∈ K p q p' q' n,
        lpiece (c x) j z.1.1 z.1.2 = lpiece (d x) k z.2.1 z.2.2} =
      Subtype.val '' {y : good p q p' q' | ∃ z : K p q p' q' n,
        dist (Curve.ofRaw (raw (c y) j (hg y) z.2.1.1.1 z.2.1.1.2))
          (Curve.ofRaw (raw (d y) k (hg' y) z.2.1.2.1 z.2.1.2.2)) = 0} := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, he⟩
      refine ⟨⟨x, hx⟩, ⟨⟨z, hz⟩, ?_⟩, rfl⟩
      rw [dist_eq_zero]
      exact (piece_good j hx.1.2 hz.1.1.1 hz.1.1.2).symm.trans
        (he.trans (piece_good k hx.2 hz.1.2.1 hz.1.2.2))
    · rintro ⟨y, ⟨z, he⟩, rfl⟩
      refine ⟨y.2, z.1, z.2, ?_⟩
      rw [dist_eq_zero] at he
      exact (piece_good j (hg y) z.2.1.1.1 z.2.1.1.2).trans
        (he.trans (piece_good k (hg' y) z.2.1.2.1 z.2.1.2.2).symm)
  rw [e2]
  exact (hgm p q p' q').subtype_image h

include hGc hGd

lemma meas_shared (j k : ℤ) : MeasurableSet (G ∩ {x | Shared (c x) j (d x) k}) := by
  have e : G ∩ {x | Shared (c x) j (d x) k} =
      (G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
        lpiece (c x) j s u = lpiece (d x) k t v}) ∪
      ({x | pole ∈ (c x).trace} ∩ (G ∩ {x | ∃ t v : ℝ, (if false then t < v else t ≠ v) ∧
        ¬ Bad (d x) t v ∧ lpiece (d x) k t v = J0})) ∪
      ({x | pole ∈ (d x).trace} ∩ (G ∩ {x | ∃ s u : ℝ, (if true then s < u else s ≠ u) ∧
        ¬ Bad (c x) s u ∧ lpiece (c x) j s u = J0})) ∪
      (G ∩ {x | pole ∈ (c x).trace} ∩ {x | pole ∈ (d x).trace}) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, Bool.false_eq_true, ite_false, ite_true]
    by_cases hx : x ∈ G
    swap
    · simp [hx]
    obtain ⟨hcf, hcs⟩ := hGc x hx
    obtain ⟨hdf, hds⟩ := hGd x hx
    simp only [hx, true_and]
    have tr : ∀ {a : Curve}, Fin2 a → ∀ {s u}, Bad a s u → pole ∈ a.trace :=
      fun ha _ _ ⟨_, _, h⟩ => pole_trace ha h
    have wit : ∀ {a : Curve}, Fin2 a → pole ∈ a.trace → ∃ s u : ℝ, s < u ∧ Bad a s u := by
      rintro a - ⟨τ, -, h⟩
      exact ⟨τ, τ+1, lt_add_one τ, τ, left_mem_uIcc, h⟩
    constructor
    · rintro ⟨s, u, t, v, hsu, htv, he⟩
      by_cases h1 : Bad (c x) s u <;> by_cases h2 : Bad (d x) t v
      · exact Or.inr ⟨tr hcf h1, tr hdf h2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨tr hcf h1, t, v, htv, h2,
          he.symm.trans (piece_bad hcf hcs j hsu.ne h1)⟩))
      · exact Or.inl (Or.inr ⟨tr hdf h2, s, u, hsu, h1,
          he.trans (piece_bad hdf hds k htv h2)⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨s, u, t, v, hsu, htv, h1, h2, he⟩))
    · rintro (((⟨s, u, t, v, hsu, htv, -, -, he⟩ | ⟨hp, t, v, htv, -, he⟩) |
        ⟨hp, s, u, hsu, -, he⟩) | ⟨hp, hq⟩)
      · exact ⟨s, u, t, v, hsu, htv, he⟩
      · obtain ⟨s, u, hsu, hb⟩ := wit hcf hp
        exact ⟨s, u, t, v, hsu, htv, (piece_bad hcf hcs j hsu.ne hb).trans he.symm⟩
      · obtain ⟨t, v, htv, hb⟩ := wit hdf hp
        exact ⟨s, u, t, v, hsu, htv.ne, he.trans (piece_bad hdf hds k htv.ne hb).symm⟩
      · obtain ⟨s, u, hsu, hb⟩ := wit hcf hp
        obtain ⟨t, v, htv, hb'⟩ := wit hdf hq
        exact ⟨s, u, t, v, hsu, htv.ne,
          (piece_bad hcf hcs j hsu.ne hb).trans (piece_bad hdf hds k htv.ne hb').symm⟩
  rw [e]
  exact (((meas_both hc hd G hG j k).union
    ((meas_poleTrace hc).inter (meas_junk G hG hd k false))).union
    ((meas_poleTrace hd).inter (meas_junk G hG hc j true))).union
    ((hG.inter (meas_poleTrace hc)).inter (meas_poleTrace hd))

end SharedMeas

end IGBlueprint.CrossBorel

end CrossingEvent
