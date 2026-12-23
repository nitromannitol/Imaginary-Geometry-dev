import IGBlueprint.Lib.N69_2FinVal
import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N44_2Fin
import IGBlueprint.Lib.N64_4FinHgt
import IGBlueprint.Lib.N69_2FinLeg
import IGBlueprint.Lib.N47_2FinSli

/-!
# Node 69.2: the law of the field of a copy

`outU a i f`: the field `f` of the slit in the outward coordinate of the copy `i`; `ofU a i f`: the same with the angle of the arrival taken off. `cop_fol`: the
boundary data of `outU a i f`. **`cop_law`**: if `f` has the law of the data of the slit, then `ofU a i f` has the law of the data `stp a i` of the copy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_5Fin (Fol fol_law conf_coord coord_mem)
open IGBlueprint.Lib.N42_1Fin (Conf)
open InteractingSLE (IsBoundedHarmonicExtension)

variable {a a' : Arrival} {i : ℕ}

/-- The field of the slit in the outward coordinate of the copy `i`. -/
def outU (a : Arrival) (i : ℕ) (f : HField) : HField := coordField hWin (localCoord (Rm a i)) (alp a i) (chi a.k) f

/-- The same without the angle of the arrival. -/
def ofU (a : Arrival) (i : ℕ) (f : HField) : HField := shift (outU a i f) (-(a.θ * chi a.k))

/-- **The outward field of the copy `i`.** -/
def ofV (a : Arrival) (i : ℕ) : HField := ofU a i a.unzipped

theorem fldV_of : fldV a i = signedIn a.k (ofV a i) := rfl

section Same

variable (h : SameRecord.sameSetting a a')
include h

theorem srcV_same : srcV a i = srcV a' i := by
  unfold srcV; rw [SameRecord.seam_eq h, SameRecord.index_eq h, SameRecord.port_eq h]

theorem gapV_same : gapV a i = gapV a' i := by
  unfold gapV clsV; rw [srcV_same h, SameRecord.index_eq h, SameRecord.port_eq h]

theorem Rm_same : Rm a i = Rm a' i := by unfold Rm; rw [srcV_same h, gapV_same h, SameRecord.index_eq h]

theorem alp_same : alp a i = alp a' i := by
  funext z; unfold alp turnV; rw [gapV_same h, SameRecord.index_eq h]

theorem stp_same : stp a i = stp a' i := by
  unfold stp; rw [SameRecord.slitData_eq h, Rm_same h, alp_same h, srcV_same h, gapV_same h, SameRecord.index_eq h, h.1, h.2.1]

theorem ofU_same (f : HField) : ofU a i f = ofU a' i f := by
  unfold ofU outU; rw [Rm_same h, alp_same h, h.1, h.2.1]

end Same

/-! ### The coordinate change -/

theorem Rm_img (hg : gapV a i ≠ 0) : localCoord (Rm a i) '' H = H := by
  have h1 : ∀ z ∈ H, localCoord (Rm a i) z = (if i = a.index.natAbs then z else localCoord (targetMap (gapV a i)) z) + srcV a i := fun z hz => Rm_coord hg hz
  rw [image_congr h1]
  have h2 : (fun z => (if i = a.index.natAbs then z else localCoord (targetMap (gapV a i)) z)) '' H = H := by
    split_ifs with hi
    · exact image_id' _
    · exact (conf_coord hg).2
  have h3 := N42_1Fin.image_shift (srcV a i)
  have h4 : (fun z : ℂ => (if i = a.index.natAbs then z else localCoord (targetMap (gapV a i)) z) + (srcV a i : ℂ)) =
    (fun z : ℂ => z + (srcV a i : ℂ)) ∘ fun z => (if i = a.index.natAbs then z else localCoord (targetMap (gapV a i)) z) := rfl
  rw [h4, image_comp, h2, h3]

theorem imR_inj (hg : gapV a i ≠ 0) : InjOn (imR a i) {y | fin a i y} := fun x hx y hy h => by
  unfold imR at h
  have h' := add_right_cancel h
  by_cases hi : i = a.index.natAbs
  · simpa only [ite_eq_left hi] using h'
  · simp only [ite_eq_right hi] at h'
    have h1 : gapV a i + x ≠ 0 := fun e => (hx.resolve_left hi) (by linarith)
    have h2 : gapV a i + y ≠ 0 := fun e => (hy.resolve_left hi) (by linarith)
    rw [div_eq_div_iff h1 h2] at h'
    have h4 : gapV a i * gapV a i * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (mul_self_eq_zero.1 h5) hg
    · linarith

theorem Rm_lim (hg : gapV a i ≠ 0) {y : ℝ} (hf : fin a i y) : Tendsto (localCoord (Rm a i)) (𝓝[H] (y : ℂ)) (𝓝[H] ((imR a i y : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => (mob_conf (Rm_mob hg)).maps hz⟩
  have h0 : Tendsto (fun z : ℂ => (if i = a.index.natAbs then z else (gapV a i : ℂ) * z / ((gapV a i : ℂ) + z)) + srcV a i) (𝓝 (y : ℂ))
      (𝓝 ((imR a i y : ℝ) : ℂ)) := by
    unfold imR
    by_cases hi : i = a.index.natAbs
    · simp only [ite_eq_left hi]; push_cast
      exact tendsto_id.add_const _
    · simp only [ite_eq_right hi]; push_cast
      have h1 : (gapV a i : ℂ) + (y : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact_mod_cast fun h => (hf.resolve_left hi) (by linarith)
      have h5 : ContinuousAt (fun z : ℂ => (gapV a i : ℂ) * z / ((gapV a i : ℂ) + z)) (y : ℂ) := ContinuousAt.div (by fun_prop) (by fun_prop) h1
      exact h5.tendsto.add_const _
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Rm_coord hg hz]
  split_ifs
  · rfl
  · rw [N33_1FinBd.coord_target hz]

theorem alp_harm (z : ℂ) (hz : z ∈ H) : InnerProductSpace.HarmonicAt (alp a i) z := by
  unfold alp
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; exact InnerProductSpace.harmonicAt_const _
  · simp only [ite_eq_right hi]
    have h2 : InnerProductSpace.HarmonicAt (fun z => -2 * (z + ((gapV a i : ℝ) : ℂ)).arg) z :=
      InteractingSLE.Impl.harmonicOnNhd_const_mul (-2) (N15_8Fin.harmonic_arg (d := gapV a i)) z hz
    have h3 := h2.add (InnerProductSpace.harmonicAt_const (2 * (if gapV a i < 0 then π else 0) + fullTurn * turnV a i))
    convert h3 using 1
    funext y
    show -2 * ((y + ((gapV a i : ℝ) : ℂ)).arg - _) + _ = -2 * _ + _
    ring

theorem alp_bdd : ∃ C, ∀ z : ℂ, |alp a i z| ≤ C := by
  refine ⟨4 * π + |fullTurn * turnV a i|, fun z => (abs_add_le _ _).trans (add_le_add ?_ le_rfl)⟩
  split_ifs
  · rw [abs_zero]; positivity
  · show |-2 * ((z + ((gapV a i : ℝ) : ℂ)).arg - if gapV a i < 0 then π else 0)| ≤ _
    rw [abs_mul]
    have h1 := abs_le.1 (Complex.abs_arg_le_pi (z + ((gapV a i : ℝ) : ℂ)))
    have h2 : |(z + ((gapV a i : ℝ) : ℂ)).arg - if gapV a i < 0 then π else 0| ≤ 2 * π := by
      split_ifs <;> exact abs_le.2 ⟨by linarith [h1.1, Real.pi_pos], by linarith [h1.2, Real.pi_pos]⟩
    rw [show |(-2 : ℝ)| = 2 by norm_num]
    linarith

/-! ### The law -/

/-- **The boundary data of the field of a copy.** -/
theorem cop_fol (hg : gapV a i ≠ 0) {μ : Measure HField} {G : ℝ → ℝ} (h : Fol μ G) :
    Measurable (outU a i) ∧ Fol (μ.map (outU a i)) fun y => G (imR a i y) - turnN a i y * period a.k := by
  have hc := mob_conf (Rm_mob (a := a) (i := i) hg)
  refine h.pull (c := fun z => -chi a.k * alp a i z) hc (Rm_img hg) (continuousOn_const.mul (alp_lift hg).1) fun S m hS hm => ?_
  refine ⟨{y | ¬ fin a i y} ∪ ({y | fin a i y} ∩ imR a i ⁻¹' S), ?_, fun z hz => ?_, ?_, fun y hy => ?_⟩
  · refine Set.Finite.union ((finite_singleton (-gapV a i)).subset fun y hy => ?_) ?_
    · by_contra h1; exact hy (Or.inr h1)
    · refine Set.Finite.of_finite_image (f := imR a i) (hS.subset ?_) ((imR_inj hg).mono inter_subset_left)
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
  · have h1 : InnerProductSpace.HarmonicAt (fun z => m (localCoord (Rm a i) z)) z :=
      N4_1.harmonicAt_comp (hm.1 _ (hc.maps hz)) (hc.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    exact h1.add (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi a.k) (fun w hw => alp_harm w hw) z hz)
  · obtain ⟨C, hC⟩ := hm.2.1
    obtain ⟨C', hC'⟩ := alp_bdd (a := a) (i := i)
    refine ⟨C + |chi a.k| * C', fun z hz => (abs_add_le _ _).trans (add_le_add (hC _ (hc.maps hz)) ?_)⟩
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hC' z) (abs_nonneg _)
  · simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage, not_or, not_and, not_not] at hy
    have h1 := (hm.2.2 _ (hy.2 hy.1)).comp (Rm_lim hg hy.1)
    have h2 := (alp_lim hg hy.1).const_mul (-chi a.k)
    have e : G (imR a i y) - turnN a i y * period a.k = G (imR a i y) + -chi a.k * (fullTurn * turnN a i y) := by unfold period fullTurn; ring
    show Tendsto _ _ (𝓝 (G (imR a i y) - turnN a i y * period a.k))
    rw [e]
    exact h1.add h2

/-- **The law of the field of a copy.** -/
theorem cop_law (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hg : gapV a i ≠ 0) :
    HasLawOn a.slitData.law (ofU a i) (stp a i).law := by
  obtain ⟨m1, h1⟩ := cop_fol (i := i) hg (fol_law (N62_7Fin.slit_valid hz hb))
  obtain ⟨m2, h2⟩ := h1.shift (-(a.θ * chi a.k))
  have hm : Measurable (ofU a i) := m2.comp m1
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map m2 m1] at h2
  exact h2.eq (stp_valid hz hb hg) (S := {y | ¬ fin a i y}) ((finite_singleton (-gapV a i)).subset fun y hy => by
    by_contra h1; exact hy (Or.inr h1)) fun y hy => by
      rw [stp_val hg (not_not.1 hy)]; ring

/-! ### The turns are permitted -/

/-- **Both extreme walks are permitted by the data of a copy.** -/
theorem stp_permits {K : ℝ} (hK : narrow K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
    (hi : i ≤ a.index.natAbs) (hg : gapV a i ≠ 0)
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo (-lam a.k - period a.k / 2) (lam a.k)) :
    (stp a i).permits (dual K) N47_2Fin.tipPlan := by
  have hk0 : 0 < dual K := (N47_2Fin.dual_flowing (by linarith [hK.1])).1
  obtain ⟨h1, h2, hP, -⟩ := N64_4Fin.per_facts hK
  have ht : ∀ s : Side, s.θ * chi (dual K) = -s.sign * (period (dual K) / 4) := fun s => by unfold Side.θ period; ring
  have ht' : a.θ * chi a.k = -(period (dual K) / 4) := by rw [hθ, hk, ht]; simp [Side.sign]
  intro j hj s x hx hxc
  obtain ⟨s', rfl⟩ := N47_2Fin.mem_tipPlan hj
  obtain ⟨hf, -⟩ := fin_off hxc
  have hm := mid_val hz (hk ▸ ⟨h1, h2⟩) hi hg hc hf fun h => hxc (stp_changes hg hf h)
  have e1 : (stp a i).value x = _ := stp_val hg hf
  have e2 : (foreverTurn s'.θ s').θ * chi (dual K) = -s'.sign * (period (dual K) / 4) := ht s'
  unfold Steps.reading avoid
  rw [e2, e1, ht']
  rw [hk] at hm ⊢
  have e3 : (dual K / 2 - 2) = -(period (dual K) / 2) / lam (dual K) := by rw [hP]; field_simp; ring
  rw [e3, ← sub_pos]
  have e4 : ∀ V : ℝ, -1 + V / lam (dual K) - (-(period (dual K) / 2) / lam (dual K) - 2) = (lam (dual K) + V + period (dual K) / 2) / lam (dual K) := fun V => by
    field_simp; ring
  rw [e4]
  refine div_pos ?_ h1
  cases s
  · have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have := hm.2 hx'
    cases s' <;> simp [Side.sign] <;> linarith
  · have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have := hm.1 hx'
    cases s' <;> simp [Side.sign] <;> linarith

end IGBlueprint.Lib.N69_2Fin
