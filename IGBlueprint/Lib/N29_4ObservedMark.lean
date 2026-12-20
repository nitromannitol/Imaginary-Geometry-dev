import IGBlueprint.Lib.N29_4ObservedExtent
import IGBlueprint.Lib.N29_4UniformMarks
import InteractingSLE.Spec.Sec7.Lemma71DUsual
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Read the boundary image at a fixed real coordinate by vertical
approach in the decoded hydrodynamic map. -/
def observedBoundary (a : HalfPath) (t : ℝ≥0) (x : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => (observedMap a t ((x : ℂ)+(1/((n:ℝ)+1):ℝ)*I)).re

theorem measurable_observedBoundary {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (t : ℝ≥0) (x : ℝ) :
    Measurable[F t] fun ω => observedBoundary (X ω) t x := by
  letI : MeasurableSpace Ω := F t
  exact (StronglyMeasurable.limUnder fun n : ℕ =>
    (Complex.measurable_re.comp (@measurable_observedMap Ω mΩ F X hA t
      ((x : ℂ)+(1/((n:ℝ)+1):ℝ)*I))).stronglyMeasurable).measurable

/-- The boundary read agrees with the actual surviving image outside the
swallowed extent. -/
theorem observedBoundary_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0)
    {s : Side} {x : ℝ} (hx : a.extent s t < s.sign*x) :
    observedBoundary a t x = a.survivingImage t x := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  obtain ⟨ρ,hρ,hdis⟩ := N29_3M.free_of_extent ha.1 ha.2.1 hσ t x hx
  let z := fun n : ℕ => (x : ℂ)+(1/((n:ℝ)+1):ℝ)*I
  have hz : Tendsto z atTop (𝓝 (x : ℂ)) := by
    have h := continuous_ofReal.tendsto (0:ℝ) |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [z] using (h.mul_const I).const_add (x : ℂ)
  have hzH (n : ℕ) : z n ∈ QuantumZipper.H := by
    change 0 < (z n).im
    simp only [z,add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,zero_mul,add_zero,zero_add]
    positivity
  have hz' : Tendsto z atTop (𝓝[QuantumZipper.H] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall hzH⟩
  have h := (continuous_re.tendsto _).comp ((N29_3R.tendsto_bv (prefix_hull ha t) (actual_mapOut ha t) hρ hdis).comp hz')
  have hl : Tendsto (fun n => (observedMap a t (z n)).re) atTop (𝓝 (N29_3R.bv (a.g t) x).re) := by
    refine h.congr' ?_
    filter_upwards [hz.eventually (ball_mem_nhds (x : ℂ) hρ)] with n hn
    have hE : z n ∈ a.exterior t := by
      rw [exterior_eq_fill ha]
      exact ⟨hzH n,fun hK => Set.disjoint_left.1 hdis hn hK⟩
    rw [observedMap_eq ha t hE]
    rfl
  unfold observedBoundary HalfPath.survivingImage
  rw [show (fun n : ℕ => (observedMap a t ((x : ℂ)+(1/((n:ℝ)+1):ℝ)*I)).re) = _ from rfl,
    hl.limUnder_eq,exterior_eq_fill ha]
  exact (congrArg Complex.re (N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hρ hdis)).symm

/-- A countable approximation from the exterior of a mark's clipped
distance from the origin. -/
def observedMarkIndex (a : HalfPath) (s : Side) (t : ℝ≥0) (x : ℝ) (n : ℕ) : ℕ :=
  ⌈(2 : ℝ≥0)^n*(max |x| (observedExtent a s t)).toNNReal⌉₊+1

def observedMark (a : HalfPath) (s : Side) (t : ℝ≥0) (x : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => observedBoundary a t (s.sign*((observedMarkIndex a s t x n : ℝ)/2^n))

set_option maxHeartbeats 800000 in
theorem measurable_observedMark {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (s : Side) (t : ℝ≥0) (x : ℝ) :
    Measurable[F t] fun ω => observedMark (X ω) s t x := by
  letI : MeasurableSpace Ω := F t
  have hExt : Measurable (fun ω => observedExtent (X ω) s t) :=
    @measurable_observedExtent Ω mΩ F X hA s t
  have hClip : Measurable (fun ω => (max |x| (observedExtent (X ω) s t)).toNNReal) :=
    measurable_real_toNNReal.comp ((measurable_const (a := |x|)).max hExt)
  have hCeil : Measurable (Nat.ceil : ℝ≥0 → ℕ) := Nat.measurable_ceil
  have hind (n : ℕ) : Measurable fun ω => observedMarkIndex (X ω) s t x n := by
    have hMul : Measurable (fun ω => (2 : ℝ≥0)^n*(max |x| (observedExtent (X ω) s t)).toNNReal) :=
      (measurable_const (a := (2 : ℝ≥0)^n)).mul hClip
    have h := (hCeil.comp hMul).add_const 1
    exact h
  have hb (n : ℕ) : Measurable (fun p : Ω × ℕ => observedBoundary (X p.1) t (s.sign*((p.2:ℝ)/2^n))) :=
    measurable_from_prod_countable_left fun k => @measurable_observedBoundary Ω mΩ F X hA t (s.sign*((k:ℝ)/2^n))
  have hstep (n : ℕ) : StronglyMeasurable (fun ω => observedBoundary (X ω) t (s.sign*((observedMarkIndex (X ω) s t x n : ℝ)/2^n))) := by
    have hpair : Measurable (fun ω : Ω => (ω,observedMarkIndex (X ω) s t x n)) := measurable_id.prodMk (hind n)
    exact ((hb n).comp hpair).stronglyMeasurable
  exact (StronglyMeasurable.limUnder hstep).measurable

/-- The decoded mark agrees with the actual mark, including a swallowed
mark at either support end. -/
theorem observedMark_eq {a : HalfPath} (ha : a.valid) (s : Side) (t : ℝ≥0)
    {x : ℝ} (hx : 0 ≤ s.sign*x) : observedMark a s t x = a.mark s x t := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  let B := max |x| (a.extent s t)
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  let q := fun n : ℕ => (Sec7.Lemma71D.dyR n B.toNNReal : ℝ)
  have hB' : (B.toNNReal : ℝ) = B := Real.coe_toNNReal B hB
  have hq (n : ℕ) : q n = (observedMarkIndex a s t x n : ℝ)/2^n := by
    unfold q Sec7.Lemma71D.dyR observedMarkIndex
    rw [observedExtent_eq ha]
    push_cast
    rfl
  have hqB (n : ℕ) : B < q n := by
    rw [←hB']
    exact_mod_cast Sec7.Lemma71D.lt_dyR n B.toNNReal
  have hlim : Tendsto q atTop (𝓝 B) := by
    rw [←hB']
    exact NNReal.continuous_coe.continuousAt.tendsto.comp (Sec7.Lemma71D.tendsto_dyR B.toNNReal)
  have hb : ∀ n, observedBoundary a t (s.sign*q n) = a.survivingImage t (s.sign*q n) := by
    intro n
    apply observedBoundary_eq ha t (s := s)
    rw [N29_3M.sign_mul_sign_mul hσ]
    exact (le_max_right _ _).trans_lt (hqB n)
  have hfree := N29_3M.free_of_extent ha.1 ha.2.1 hσ t
  have hb' (v : ℝ) (hv : a.extent s t < s.sign*v) :
      a.survivingImage t v = (N29_3R.bv (a.g t) v).re := by
    obtain ⟨ρ,hρ,hd⟩ := hfree v hv
    unfold HalfPath.survivingImage
    rw [exterior_eq_fill ha]
    exact congrArg Complex.re (N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t)
      (fun _ _ => rfl) hρ hd)
  have hEq : observedMark a s t x = limUnder atTop (fun n => (N29_3R.bv (a.g t) (s.sign*q n)).re) := by
    unfold observedMark
    congr 1
    funext n
    rw [←hq,hb,hb']
    rw [N29_3M.sign_mul_sign_mul hσ]
    exact (le_max_right _ _).trans_lt (hqB n)
  rw [hEq]
  unfold HalfPath.mark
  split_ifs with hs
  · have hBe : B = a.extent s t := max_eq_right hs
    have hlim' : Tendsto q atTop (𝓝[>] (a.extent s t)) := by
      apply tendsto_nhdsWithin_iff.2
      exact ⟨hBe ▸ hlim,Eventually.of_forall fun n => hBe ▸ hqB n⟩
    have h := (N29_3M.tendsto_edge (prefix_hull ha t) (actual_mapOut ha t) hσ hfree).2.2
    have h' : Tendsto (fun n => (N29_3R.bv (a.g t) (s.sign*q n)).re) atTop _ := h.comp hlim'
    rw [h'.limUnder_eq]
    unfold HalfPath.edge
    have he : (fun v => a.survivingImage t (s.sign*v)) =ᶠ[𝓝[>] (a.extent s t)]
        (fun v => (N29_3R.bv (a.g t) (s.sign*v)).re) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      apply hb'
      rw [N29_3M.sign_mul_sign_mul hσ]
      exact hv
    exact (h.congr' he.symm).limUnder_eq.symm
  · have hBe : B = |x| := max_eq_left (le_of_not_ge hs)
    have hxa : |x| = s.sign*x := by
      rcases hσ with h|h
      · rw [h,one_mul] at hx ⊢; exact abs_of_nonneg hx
      · rw [h] at hx ⊢; rw [abs_of_nonpos (by linarith)]; ring
    have hfx := hfree x (by rw [←hxa]; exact lt_of_not_ge hs)
    obtain ⟨ρ,hρ,hd⟩ := hfx
    obtain ⟨d,_,_,hderiv⟩ := N29_3R.hasDerivAt_bv (prefix_hull ha t) (actual_mapOut ha t) hρ hd
    have hl : Tendsto (fun n => s.sign*q n) atTop (𝓝 x) := by
      have hh := hlim.const_mul s.sign
      rw [hBe,hxa,N29_3M.sign_mul_sign_mul hσ] at hh
      exact hh
    have hlim' : Tendsto (fun n => (N29_3R.bv (a.g t) (s.sign*q n)).re) atTop _ := hderiv.continuousAt.tendsto.comp hl
    rw [hlim'.limUnder_eq,hb' x (by rw [←hxa]; exact lt_of_not_ge hs)]

end IGBlueprint.Lib.N29_4
