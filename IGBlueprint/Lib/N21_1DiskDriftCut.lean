import IGBlueprint.Lib.N21_1DiskDrift
import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Complex Set Filter MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A lifted gap strictly between the two cut endpoints guarantees that
its raw mark and driver are different on the circle, regardless of the
retained turn index. -/
theorem circleMark_ne_of_gap {a : CircleWord} {i : a.Idx} (hi : a.gap i∈Ioo 0 (2*π)) :
    cis (a.w-a.v i)≠1 := by
  intro hn
  obtain ⟨k,hk⟩ := (IGBlueprint.Lib.N21_1.cis_eq_one_iff _).1 hn
  have he : a.gap i=2*π*((a.turns i-k:ℤ):ℝ) := by
    unfold CircleWord.gap CircleWord.offset
    push_cast
    linarith
  have hpos : (0:ℝ)<((a.turns i-k:ℤ):ℝ) := by
    rw [he] at hi
    have hpi : 0<2*π := by positivity
    rcases mul_pos_iff.1 hi.1 with h|h
    · exact h.2
    · linarith [h.1]
  have hlt : ((a.turns i-k:ℤ):ℝ)<1 := by
    have hh : 2*π*((a.turns i-k:ℤ):ℝ)<2*π*1 := by rw [← he,mul_one];exact hi.2
    by_contra hn
    have h := mul_le_mul_of_nonneg_left (not_lt.1 hn) (show 0≤2*π by positivity)
    linarith
  have h1 : (0:ℤ)<a.turns i-k := by exact_mod_cast hpos
  have h2 : a.turns i-k<1 := by exact_mod_cast hlt
  omega

/-- On every finite clock interval through the true lifetime of a
frozen radial solution, all marked noncontact drift cancellations hold
simultaneously almost everywhere in time. -/
theorem ae_diskComplexDrift_im_zero {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (h : r.solves q (b/Real.sqrt q) a B) {T : ℝ≥0} (hT : (T:ℝ≥0∞)≤r.life) :
    ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),∀ x : ℂ,‖x‖<1 → (diskComplexDrift (r.atCut a u.toNNReal) q b x).im=0 := by
  have hAll : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),∀ i : a.Idx,r.gap a i u.toNNReal∈Ioo 0 (2*π) :=
    ae_all_iff.2 fun i => ((h.2 T hT).2.2.1 i).1.1
  filter_upwards [hAll] with u hu x hx
  let a' := r.atCut a u.toNNReal
  have hs (i : a'.Idx) : cis (a'.w-a'.v i)≠1 := by
    obtain ⟨j,rfl⟩ := (cutLabel r a u.toNNReal).surjective i
    exact circleMark_ne_of_gap (by simpa only [a',cutLabel_gap] using hu j)
  have hx1 : x≠1 := by intro he;rw [he,norm_one] at hx;linarith
  have hy (i : a'.Idx) : cis (a'.w-a'.v i)*x≠1 := by
    intro he
    have hn := congrArg norm he
    rw [norm_mul,norm_cis,one_mul,norm_one] at hn
    linarith
  have he := diskComplexDrift_eq (b := b) hq hx1 hy hs
  change (diskComplexDrift a' q b x).im=0
  rw [he]
  have he' : (1+(a'.total:ℂ)/2)/(Real.sqrt q:ℂ)=((1+a'.total/2)/Real.sqrt q:ℝ) := by push_cast;rfl
  rw [he',Complex.ofReal_im]

end IGBlueprint.Lib.N21_1Pair
