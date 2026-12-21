import IGBlueprint.Lib.N27_5ActualFutureAccess
import IGBlueprint.Lib.N29_2Opening

/-! Arbitrarily small free openings are available in a countable
fixed list of dyadic sizes, two rational target points, and four
rational anchors per size. Shrinking the cap does not change its
Möbius chart or the real location of the force point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5SmallOpening
open N29_2

def radius (n : ℕ) : ℝ := (1/16)*(1/2)^n

theorem radius_pos (n : ℕ) : 0<radius n := by unfold radius;positivity

theorem radius_le (n : ℕ) : radius n≤1/16 := by
  unfold radius
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℝ)^n≤1)
    (by norm_num)).trans_eq (mul_one _)

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  simpa [radius] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul (1/16:ℝ)

def anchors (r : ℝ) : Set ℝ := {7*r/4,15*r/8,-(7*r/4),-(15*r/8)}

/-- With the same target and reciprocal word, any smaller positive
radius has a valid unforced anchor in the four rational choices. -/
theorem smaller_anchor {w v ρ : ℝ} {z : ℂ} {R x r : ℝ}
    (hR : (PlaneTurn.before w v ρ z R x).valid)
    (hFree : (PlaneTurn.before w v ρ z R x).unforced) (hr : 0<r) (hrR : r≤R) :
    ∃ y∈anchors r,(PlaneTurn.before w v ρ z r y).valid ∧
      (PlaneTurn.before w v ρ z r y).unforced := by
  let o₀ := PlaneTurn.before w v ρ z R x
  let o (y : ℝ) := PlaneTurn.before w v ρ z r y
  let L := o₀.location (0 : Fin 1)
  have hx0 : x≠0 := by
    intro he
    have h := hR.2.2.2.2.1.1
    change 3*R/2<|x| at h
    rw [he,abs_zero] at h
    linarith [hR.2.1]
  have hMake (y : ℝ) (hy : |y|∈Ioo (3*r/2) (2*r)) (hyL : y≠L)
      (hSign : (x<0→y<0) ∧ (0<x→0<y)) : (o y).valid ∧ (o y).unforced := by
    have hMarks := marks_subset_single w v ρ z r y
    have hy0 : y≠0 := by intro he;rw [he,abs_zero] at hy;linarith [hy.1]
    have hNot : y∉(o y).word.marks := by
      intro hyM
      have hm := hMarks hyM
      change y∈({0,L}:Set ℝ) at hm
      simp only [mem_insert_iff,mem_singleton_iff] at hm
      exact hm.elim hy0 hyL
    refine ⟨⟨hR.1,hr,?_,hR.2.2.2.1,hy,hNot⟩,?_⟩
    · change 8*r<z.im
      have h8 := hR.2.2.1
      change 8*R<z.im at h8
      linarith
    · intro i
      exact ⟨fun h=>hSign.1 ((hFree i).1 h),fun h=>hSign.2 ((hFree i).2 h)⟩
  rcases lt_or_gt_of_ne hx0 with hx|hx
  · by_cases h : -(7*r/4)=L
    · refine ⟨-(15*r/8),by simp [anchors],hMake _ ?_ ?_ ⟨fun _=>by linarith,fun hn=>(not_lt_of_ge hx.le hn).elim⟩⟩
      · rw [abs_neg,abs_of_pos (by positivity : 0<15*r/8)]
        exact ⟨by linarith,by linarith⟩
      · rw [←h];intro he;linarith
    · refine ⟨-(7*r/4),by simp [anchors],hMake _ ?_ h ⟨fun _=>by linarith,fun hn=>(not_lt_of_ge hx.le hn).elim⟩⟩
      rw [abs_neg,abs_of_pos (by positivity : 0<7*r/4)]
      exact ⟨by linarith,by linarith⟩
  · by_cases h : 7*r/4=L
    · refine ⟨15*r/8,by simp [anchors],hMake _ ?_ ?_ ⟨fun hn=>(not_lt_of_ge hx.le hn).elim,fun _=>by linarith⟩⟩
      · rw [abs_of_pos (by positivity : 0<15*r/8)]
        exact ⟨by linarith,by linarith⟩
      · rw [←h];intro he;linarith
    · refine ⟨7*r/4,by simp [anchors],hMake _ ?_ h ⟨fun hn=>(not_lt_of_ge hx.le hn).elim,fun _=>by linarith⟩⟩
      rw [abs_of_pos (by positivity : 0<7*r/4)]
      exact ⟨by linarith,by linarith⟩

/-- The finite targets can be fixed before shrinking; every radius
in the dyadic list then has an eligible anchor. -/
theorem exists_opening_list {w v ρ : ℝ} (hWord : (CircleWord.reciprocal w v ρ).legal) :
    ∃ z∈({I,-1+I}:Set ℂ),∀ n : ℕ,∃ x∈anchors (radius n),
      (PlaneTurn.before w v ρ z (radius n) x).valid ∧
      (PlaneTurn.before w v ρ z (radius n) x).unforced := by
  obtain ⟨z,hz,x,_,hValid,hFree⟩ := exists_small_unforced_opening hWord
  exact ⟨z,hz,fun n=>smaller_anchor hValid hFree (radius_pos n) (radius_le n)⟩

/-- Any positive physical clearance requirement admits a member of
this countable list small enough to satisfy it. -/
theorem exists_opening_below {w v ρ ε : ℝ} (hWord : (CircleWord.reciprocal w v ρ).legal) (hε : 0<ε) :
    ∃ (z : ℂ) (n : ℕ) (x : ℝ),z∈({I,-1+I}:Set ℂ) ∧ radius n<ε ∧ x∈anchors (radius n) ∧
      (PlaneTurn.before w v ρ z (radius n) x).valid ∧
      (PlaneTurn.before w v ρ z (radius n) x).unforced := by
  obtain ⟨z,hz,hList⟩ := exists_opening_list hWord
  obtain ⟨n,hn⟩ := (radius_tendsto.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨x,hx,hV,hF⟩ := hList n
  exact ⟨z,n,x,hz,hn,hx,hV,hF⟩

end IGBlueprint.Lib.N27_5SmallOpening

#print axioms IGBlueprint.Lib.N27_5SmallOpening.smaller_anchor
#print axioms IGBlueprint.Lib.N27_5SmallOpening.exists_opening_list
#print axioms IGBlueprint.Lib.N27_5SmallOpening.exists_opening_below
