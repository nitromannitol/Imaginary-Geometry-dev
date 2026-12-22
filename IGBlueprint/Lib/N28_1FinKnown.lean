import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N30_2KnownMean
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Events known from the past of the plane ray, and stopped values as Borel
functions of a later past. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib

/-- The values of `PlaneRay.past`. -/
abbrev Hist := ℝ → ℂ × ℝ × ℂ

variable {P : Measure PlaneRay}

theorem known_iUnion {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} [Countable ι] {A : ι → Set Ω} (h : ∀ i, Known P m (A i)) : Known P m (⋃ i, A i) := by
  choose B hB he using h
  refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,?_⟩
  filter_upwards [ae_all_iff.2 he] with ω hω
  simp only [mem_iUnion]
  exact exists_congr hω

theorem known_mono {Ω : Type} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : m ≤ m') {A : Set Ω} (hA : Known P m A) : Known P m' A := by
  obtain ⟨B,hB,he⟩ := hA
  exact ⟨B,h _ hB,he⟩

theorem known_iInter {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} [Countable ι] {A : ι → Set Ω} (h : ∀ i, Known P m (A i)) : Known P m (⋂ i, A i) := by
  choose B hB he using h
  refine ⟨⋂ i, B i,MeasurableSet.iInter hB,?_⟩
  filter_upwards [ae_all_iff.2 he] with ω hω
  simp only [mem_iInter]
  exact forall_congr' hω

theorem known_inter {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Set Ω} (hA : Known P m A) (hB : Known P m B) : Known P m (A ∩ B) := by
  obtain ⟨A',hA',h1⟩ := hA
  obtain ⟨B',hB',h2⟩ := hB
  exact ⟨A' ∩ B',hA'.inter hB',(h1.and h2).mono fun ω h => and_congr h.1 h.2⟩

theorem known_empty {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} : Known P m ∅ :=
  ⟨∅,@MeasurableSet.empty _ m,.of_forall fun _ => Iff.rfl⟩

theorem known_univ {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} : Known P m univ :=
  ⟨univ,@MeasurableSet.univ _ m,.of_forall fun _ => Iff.rfl⟩

/-- A Borel event of the past. -/
theorem known_past {C : Set Hist} (hC : MeasurableSet C) (t : ℝ) :
    Known P (observed fun a : PlaneRay => a.past t) {a | a.past t ∈ C} :=
  ⟨_,⟨C,hC,rfl⟩,.of_forall fun _ => Iff.rfl⟩

theorem observed_past_mono {s t : ℝ} (h : s ≤ t) :
    observed (fun a : PlaneRay => a.past s) ≤ observed (fun a : PlaneRay => a.past t) := by
  rintro A ⟨B,hB,rfl⟩
  have hm : Measurable fun (y : Hist) (u : ℝ) => y (min u s) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply _
  refine ⟨(fun (y : Hist) (u : ℝ) => y (min u s)) ⁻¹' B,hm hB,?_⟩
  ext a
  have he : (fun u : ℝ => a.past t (min u s)) = a.past s := by
    funext u
    simp only [PlaneRay.past]
    rw [min_eq_left ((min_le_right u s).trans h)]
  change (fun u : ℝ => a.past t (min u s)) ∈ B ↔ a.past s ∈ B
  rw [he]

theorem recordStop_lt {σ : PlaneRay → ℝ} (hσ : RecordStop P PlaneRay.past σ) {q c : ℝ} (hq : q ≤ c) :
    Known P (observed fun a : PlaneRay => a.past c) {a | σ a < q} := by
  have he : {a | σ a < q} = ⋃ r : {r : ℚ // (r : ℝ) < q}, {a | σ a ≤ (r : ℝ)} := by
    ext a
    simp only [mem_ofPred_eq,mem_iUnion,Subtype.exists,exists_prop]
    constructor
    · intro h
      obtain ⟨r,h1,h2⟩ := exists_rat_btwn h
      exact ⟨r,h2,h1.le⟩
    · rintro ⟨r,h1,h2⟩
      exact h2.trans_lt h1
  rw [he]
  exact known_iUnion fun r => known_mono (observed_past_mono (r.2.le.trans hq)) (hσ.2 r)

/-- The stop truncated at `c`, as a Borel function of the past of `c`. -/
theorem exists_read_stop {σ : PlaneRay → ℝ} (hσ : RecordStop P PlaneRay.past σ) (c : ℝ) :
    ∃ g : Hist → ℝ, Measurable g ∧ ∀ᵐ a ∂P, min (σ a) c = g (a.past c) := by
  obtain ⟨g₀,hg₀,he⟩ := N30_2KnownMean.exists_measurable_of_known_cuts (P := P)
    (G := observed fun a : PlaneRay => a.past c) (M := fun a => min (σ a) c) (fun q => by
      rcases le_or_gt (q : ℝ) c with h | h
      · have h1 : {a | min (σ a) c < (q : ℝ)} = {a | σ a < (q : ℝ)} := by
          ext a
          simp only [mem_ofPred_eq,min_lt_iff,not_lt_of_ge h,or_false]
        rw [h1]
        exact recordStop_lt hσ h
      · have h1 : {a | min (σ a) c < (q : ℝ)} = univ := by
          ext a
          simp only [mem_ofPred_eq,min_lt_iff,h,or_true,mem_univ]
        rw [h1]
        exact known_univ)
  obtain ⟨g,hg,hgg⟩ := hg₀.exists_eq_measurable_comp
  exact ⟨g,hg,he.mono fun a ha => ha.trans (congrFun hgg a)⟩

/-- The dyadic time just after `x`. -/
def dyad (n : ℕ) (x : ℝ) : ℝ := (⌈x*2^n⌉ : ℝ)/2^n

theorem tendsto_dyad (x : ℝ) : Tendsto (fun n => dyad n x) atTop (𝓝 x) := by
  have h2 : Tendsto (fun n : ℕ => x+(1/2 : ℝ)^n) atTop (𝓝 x) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).const_add x
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => ?_) fun n => ?_
  · have h : (0 : ℝ) < 2^n := by positivity
    simp only [dyad]
    rw [le_div_iff₀ h]
    exact Int.le_ceil _
  · have h : (0 : ℝ) < 2^n := by positivity
    simp only [dyad]
    rw [div_le_iff₀ h,add_mul,one_div,inv_pow,inv_mul_cancel₀ h.ne']
    exact (Int.ceil_lt_add_one _).le

/-- The value of the path at the truncated stop is a Borel function of the
past of `c`. -/
theorem exists_read_eta (hcont : ∀ᵐ a ∂P, Continuous a.η) {σ : PlaneRay → ℝ} {c : ℝ} {g : Hist → ℝ}
    (hg : Measurable g) (he : ∀ᵐ a ∂P, min (σ a) c = g (a.past c)) :
    ∃ G : Hist → ℂ, Measurable G ∧ ∀ᵐ a ∂P, a.η (min (σ a) c) = G (a.past c) := by
  let F : ℕ → Hist → ℂ := fun n y => (y (dyad n (g y))).2.2
  have hF (n : ℕ) : Measurable (F n) := by
    have h1 : Measurable fun z : ℤ × Hist => (z.2 ((z.1 : ℝ)/2^n)).2.2 :=
      measurable_from_prod_countable_right fun k => by
        have h : Measurable fun y : Hist => y ((k : ℝ)/2^n) := measurable_pi_apply _
        exact measurable_snd.comp (measurable_snd.comp h)
    exact h1.comp ((Int.measurable_ceil.comp (hg.mul_const _)).prodMk measurable_id)
  refine ⟨fun y => limUnder atTop fun n => F n y,(StronglyMeasurable.limUnder (l := atTop) (f := F)
    fun n => (hF n).stronglyMeasurable).measurable,?_⟩
  filter_upwards [hcont,he] with a ha he
  refine (Tendsto.limUnder_eq ?_).symm
  have h1 : (fun n => F n (a.past c)) = fun n => a.η (min (dyad n (g (a.past c))) c) := rfl
  rw [h1]
  have h2 : Tendsto (fun n => min (dyad n (g (a.past c))) c) atTop (𝓝 (min (σ a) c)) := by
    rw [←he]
    have h3 := (tendsto_dyad (min (σ a) c)).min (tendsto_const_nhds (x := c))
    rwa [min_eq_left (min_le_right _ _)] at h3
  exact (ha.tendsto _).comp h2

end IGBlueprint.Lib.N28_1Fin
