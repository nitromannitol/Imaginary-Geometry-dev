import IGBlueprint.Lib.N29_4Observation
import Mathlib.Topology.Sequences

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A compact search through a continuous observed prefix yields a
measurable event. -/
private theorem measurableSet_compact_zero {Ω K : Type} [MeasurableSpace Ω] [PseudoMetricSpace K]
    {D : Set K} (hD : IsCompact D) {f : Ω → K → ℝ} (hf : ∀ x, ContinuousOn (f x) D)
    (hm : ∀ z ∈ D, Measurable fun x => f x z) (hn : ∀ x z, 0 ≤ f x z) :
    MeasurableSet {x | ∃ z ∈ D, f x z = 0} := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  obtain ⟨L,hLD,hLc,hDL⟩ := hD.isSeparable.exists_countable_dense_subset
  have he : {x | ∃ z ∈ D, f x z = 0} = ⋂ n : ℕ, ⋃ z ∈ L, {x | f x z < 1/((n : ℝ)+1)} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨z,hz,he⟩ n
      obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.1 (hDL hz)
      have hlimD := tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall fun i => hLD (ha i)⟩
      have ht := (hf x z hz).tendsto.comp hlimD
      obtain ⟨j,hj⟩ := (ht.eventually_lt_const (show f x z < 1/((n : ℝ)+1) by rw [he]; positivity)).exists
      exact ⟨a j,ha j,hj⟩
    · intro h
      obtain ⟨z,hz,hmin⟩ := hD.exists_isMinOn hDne (hf x)
      refine ⟨z,hz,le_antisymm ?_ (hn x z)⟩
      by_contra! hpos
      obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hpos
      obtain ⟨v,hv,he⟩ := h n
      have hle : f x z ≤ f x v := hmin (hLD hv)
      linarith
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hLc fun z hz =>
    measurableSet_lt (hm z (hLD hz)) measurable_const

/-- The outermost swallowed coordinate of the decoded prefix. -/
def observedExtent (a : HalfPath) (s : Side) (t : ℝ≥0) : ℝ :=
  sSup (N29_3M.S (decodedPrefix a t) s.sign t)

theorem observedExtent_eq {a : HalfPath} (ha : a.valid) (s : Side) (t : ℝ≥0) :
    observedExtent a s t = a.extent s t := by
  unfold observedExtent HalfPath.extent N29_3M.S
  rw [decodedPrefix_eq ha]
  congr 1
  ext r
  simp only [mem_ofPred_eq,mem_image,mem_Icc]
  constructor <;> rintro ⟨hr,u,hu,he⟩ <;> exact ⟨hr,u,hu,by simpa [min_eq_left hu.2] using he⟩

/-- The decoded outermost swallowed coordinate is measurable, including
when a real mark is touched only at a single time. -/
theorem measurable_observedExtent {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (s : Side) (t : ℝ≥0) :
    Measurable[F t] fun x => observedExtent (X x) s t := by
  letI : MeasurableSpace Ω := F t
  let η := fun x => decodedPrefix (X x) t
  have hc (x : Ω) : Continuous (η x) := decodedPrefix_continuous (X x) t
  have h0 (x : Ω) : η x 0 = 0 := decodedPrefix_zero (X x) t
  have hm (u : ℝ≥0) : Measurable fun x => η x u := @measurable_decodedPrefix Ω mΩ F X hA t u
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have ha (x : Ω) : 0 ≤ observedExtent (X x) s t := N29_3M.extent_nonneg (hc x) (h0 x) hσ t
  apply measurable_of_Ioi
  intro r
  by_cases hr : r < 0
  · have he : (fun x => observedExtent (X x) s t) ⁻¹' Ioi r = univ := by
      ext x; simp [show r < observedExtent (X x) s t from hr.trans_le (ha x)]
    rw [he]
    exact MeasurableSet.univ
  · have hr0 : 0 ≤ r := le_of_not_gt hr
    let f := fun (n : ℕ) x (u : ℝ≥0) => |(η x u).im|+max (r+1/((n:ℝ)+1)-s.sign*(η x u).re) 0
    have hfm (n : ℕ) : MeasurableSet {x | ∃ u ∈ Icc (0:ℝ≥0) t, f n x u = 0} := by
      apply measurableSet_compact_zero isCompact_Icc
      · intro x
        exact ((continuous_im.comp (hc x)).abs.add
          ((continuous_const.sub (continuous_const.mul (continuous_re.comp (hc x)))).max continuous_const)).continuousOn
      · intro u _
        exact (measurable_im.comp (hm u)).abs.add
          ((measurable_const.sub (measurable_const.mul (measurable_re.comp (hm u)))).max measurable_const)
      · intro x u; dsimp [f]; positivity
    have he : (fun x => observedExtent (X x) s t) ⁻¹' Ioi r = ⋃ n : ℕ, {x | ∃ u ∈ Icc (0:ℝ≥0) t, f n x u = 0} := by
      ext x
      simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨v,hv,hvr⟩ := exists_lt_of_lt_csSup ⟨0,N29_3M.zero_mem_S (h0 x) t⟩
          (show r < sSup (N29_3M.S (η x) s.sign t) from hx)
        obtain ⟨u,hu,he⟩ := hv.2
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 hvr)
        refine ⟨n,u,hu,?_⟩
        have hsign := N29_3M.sign_mul_sign_mul hσ v
        have hη : η x u = ((s.sign*v : ℝ) : ℂ) := he
        dsimp [f]
        rw [hη,ofReal_im,ofReal_re,abs_zero,zero_add,hsign,max_eq_right (by linarith)]
      · rintro ⟨n,u,hu,he⟩
        have hsum := he
        dsimp [f] at hsum
        have hpos : 0 < 1/((n:ℝ)+1) := by positivity
        have h1 : (η x u).im = 0 := abs_eq_zero.1 (by linarith [le_max_right (r+1/((n:ℝ)+1)-s.sign*(η x u).re) 0,abs_nonneg (η x u).im])
        have h2 : r+1/((n:ℝ)+1) ≤ s.sign*(η x u).re := by
          linarith [le_max_left (r+1/((n:ℝ)+1)-s.sign*(η x u).re) 0,abs_nonneg (η x u).im]
        let v := s.sign*(η x u).re
        have hv : v ∈ N29_3M.S (η x) s.sign t := by
          refine ⟨by dsimp [v]; linarith,⟨u,hu,?_⟩⟩
          rw [show s.sign*v = (η x u).re from N29_3M.sign_mul_sign_mul hσ _]
          exact Complex.ext (by simp) (by simpa using h1)
        exact (show r < v by dsimp [v]; linarith).trans_le
          (le_csSup (N29_3M.bddAbove_S (hc x) hσ t) hv)
    rw [he]
    exact MeasurableSet.iUnion hfm

end IGBlueprint.Lib.N29_4
