import IGBlueprint.Lib.N37_4FinGeqRay
import IGBlueprint.Lib.N28_2P3Cha
import IGBlueprint.Lib.N27_3FinEdge

/-!
# Node 37.4: the half-plane coordinate of the exterior at two times

`co r e s` is the coordinate of the exterior of the past at the time `s` through the opening `opn` (it depends only on the pole). For `s` near
`T` the coordinates at `s` and at `T` are near on bounded sets (`co_near`) and the tail of the ray is near the root (`co_tail`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N27_3Fin (Hp f_punc phys_ext phys_injOn)
open IGBlueprint.Lib.N28_2P3 (opn seat pole_opn)

variable {e : PlaneRay} {ρ r : ℝ} {E : Side} {T S s : ℝ}

/-- The opening at the driver `0`. -/
def o₀ (r : ℝ) : Opening := opn 0 r .left ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ 0

theorem o₀_im (r : ℝ) : 0 < (o₀ r).z.im := one_pos

/-- The half-plane coordinate of a point of the exterior at the time `s`. -/
def co (r : ℝ) (e : PlaneRay) (s : ℝ) (x : ℂ) : ℂ := (o₀ r).inv (cis (e.U s) * J (e.trace s) x)

theorem cis_cancel (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← N24_5Scale.cis_add, add_neg_cancel]; simp [cis]

theorem opn_f (w : ℂ) : (opn ρ r E e s).f w = cis (-e.U s) * (o₀ r).f w := by
  have h1 : cis (0 : ℝ) = 1 := by simp [cis]
  show cis (-e.U s) * star (seat r) / seat r * (w - seat r) / (w - star (seat r)) =
    cis (-e.U s) * (cis (-(0 : ℝ)) * star (seat r) / seat r * (w - seat r) / (w - star (seat r)))
  rw [neg_zero, h1]; ring

theorem o₀_zero : (o₀ r).f 0 = 1 := by
  rw [N24_1Fin.f_zero (o₀_im r)]
  show cis (-(0 : ℝ)) = 1
  rw [neg_zero]; simp [cis]

theorem o₀_inv_one : (o₀ r).inv 1 = 0 := by
  rw [← o₀_zero (r := r), N24_1Fin.inv_f (o₀_im r) (by simp)]

theorem phys_opn (w : ℂ) : phys (e.trace s) (opn ρ r E e s) w = F (e.trace s) (cis (-e.U s) * (o₀ r).f w) := by
  show F _ _ = _
  rw [opn_f]

variable (hg : e.geometricTo T)
include hg

theorem co_disc (hs : s ≤ T) {x : ℂ} (hx : x ∈ ext (e.trace s)) :
    ‖cis (e.U s) * J (e.trace s) x‖ < 1 ∧ cis (e.U s) * J (e.trace s) x ≠ 0 := by
  have h1 := N24_3Fin.mem_punc.1 ((hull_trace hg hs).J_mem hx)
  have h2 : cis (e.U s) ≠ 0 := Complex.exp_ne_zero _
  exact ⟨by rw [norm_mul, N24_3Fin.norm_cis', one_mul]; exact h1.1, mul_ne_zero h2 h1.2⟩

theorem co_f (hs : s ≤ T) {x : ℂ} (hx : x ∈ ext (e.trace s)) :
    (o₀ r).f (co r e s x) = cis (e.U s) * J (e.trace s) x ∧ co r e s x ∈ H :=
  N24_1Fin.f_inv_D (o₀_im r) (mem_ball_zero_iff.2 (co_disc hg hs hx).1)

theorem co_mem (hs : s ≤ T) {x : ℂ} (hx : x ∈ ext (e.trace s)) : co r e s x ∈ Hp (opn ρ r E e s) := by
  refine ⟨(co_f hg hs hx).2, fun h => ?_⟩
  have h1 := (co_f (r := r) hg hs hx).1
  have h2 : co r e s x = (o₀ r).z := h
  rw [h2, N24_1Fin.f_center] at h1
  exact (co_disc hg hs hx).2 h1.symm

theorem co_phys (hs : s ≤ T) {x : ℂ} (hx : x ∈ ext (e.trace s)) :
    phys (e.trace s) (opn ρ r E e s) (co r e s x) = x := by
  rw [phys_opn, (co_f hg hs hx).1, ← mul_assoc, mul_comm (cis _), cis_cancel, one_mul, (hull_trace hg hs).F_J hx]

theorem phys_co (hs : s ≤ T) {w : ℂ} (hw : w ∈ Hp (opn ρ r E e s)) :
    co r e s (phys (e.trace s) (opn ρ r E e s) w) = w := by
  have hK := hull_trace hg hs
  have h1 := phys_ext hK (o := opn ρ r E e s) one_pos hw
  exact phys_injOn hK (o := opn ρ r E e s) one_pos (co_mem hg hs h1) hw (co_phys hg hs h1)

theorem co_diff (hs : s ≤ T) : DifferentiableOn ℂ (co r e s) (ext (e.trace s)) := by
  have h1 := (N27_1Fin.inv_diff (o₀ r) (o₀_im r)).comp (((hull_trace hg hs).J_diff).const_mul (cis (e.U s)))
    (fun x hx => mem_ball_zero_iff.2 (co_disc hg hs hx).1)
  exact h1

theorem co_inj (hs : s ≤ T) : InjOn (co r e s) (ext (e.trace s)) := fun x hx y hy h => by
  rw [← co_phys (ρ := 0) (E := .left) (r := r) hg hs hx, h, co_phys hg hs hy]

omit hg in
/-- The inverse of the opening is uniformly continuous near a bounded part of the closed half-plane. -/
theorem inv_unif (r R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ R → ∀ v : ℂ,
    ‖v - (o₀ r).f w‖ < δ → ‖(o₀ r).inv v - w‖ < ε := by
  set o := o₀ r
  have hz := o₀_im r
  set C : Set ℂ := o.f '' (closedBall 0 R ∩ {w | 0 ≤ w.im}) with hC
  have hCc : IsCompact C := ((isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
    ((N24_1Fin.continuousOn_f hz).mono inter_subset_right)
  have hct : ∀ v ∈ C, ContinuousAt o.inv v := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : o.f w - o.poleImage ≠ 0 := sub_ne_zero.2 (N24_1Fin.f_ne_pole hz hw.2)
    unfold Opening.inv
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h1
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 (hCc.uniformContinuousAt_of_continuousAt o.inv hct (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun w hw hwR v hv => ?_⟩
  have h1 : o.f w ∈ C := mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hwR, hw⟩
  have h2 : dist (o.inv (o.f w)) (o.inv v) < ε := h (by rw [dist_comm, dist_eq_norm]; exact hv) h1
  rwa [N24_1Fin.inv_f hz hw, dist_comm, dist_eq_norm] at h2

/-- **The coordinates at `s` and at `T` are near on bounded sets.** -/
theorem co_near (r R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ < T, ∀ s ∈ Ioo s₀ T, ∀ x ∈ ext (e.trace T), x ∈ ext (e.trace s) →
    ‖co r e s x‖ ≤ R → ‖co r e T x - co r e s x‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := inv_unif r R hε
  obtain ⟨s₀, hs₀, h1⟩ := coord_near hg (half_pos hδ)
  have h2 : ContinuousWithinAt (fun s => cis (e.U s)) (Iic T) T := by
    have h3 : Continuous cis := by unfold cis; fun_prop
    exact h3.continuousAt.comp_continuousWithinAt (hg.2.1 T self_mem_Iic)
  obtain ⟨s₁, hs₁, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (h2.eventually (Metric.ball_mem_nhds _ (half_pos hδ)))
  refine ⟨max s₀ s₁, max_lt hs₀ hs₁, fun s hs x hx hxs hR => ?_⟩
  have h4 := co_f (r := r) hg hs.2.le hxs
  refine h _ (le_of_lt h4.2) hR _ ?_
  rw [h4.1]
  have h5 := (h1 s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩).1 x hx
  have h6 : ‖cis (e.U s) - cis (e.U T)‖ < δ / 2 := by
    rw [← dist_eq_norm]; exact h3 ⟨(le_max_right _ _).trans_lt hs.1, hs.2.le⟩
  have h7 := N24_3Fin.mem_punc.1 ((hull_trace hg le_rfl).J_mem hx)
  calc ‖cis (e.U T) * J (e.trace T) x - cis (e.U s) * J (e.trace s) x‖
      = ‖-((cis (e.U s) - cis (e.U T)) * J (e.trace T) x) + -(cis (e.U s) * (J (e.trace s) x - J (e.trace T) x))‖ := by congr 1; ring
    _ ≤ ‖cis (e.U s) - cis (e.U T)‖ * ‖J (e.trace T) x‖ + ‖J (e.trace s) x - J (e.trace T) x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_neg, norm_mul, norm_mul, N24_3Fin.norm_cis', one_mul]
    _ < δ := by nlinarith [norm_nonneg (cis (e.U s) - cis (e.U T)), norm_nonneg (J (e.trace T) x), h7.1]

/-- **The tail of the ray is near the root.** -/
theorem co_tail (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ < T, ∀ s ∈ Ioo s₀ T, Frsh e T s → ∀ y ∈ Ioc s T,
    ‖co r e s (e.η y)‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := inv_unif r 0 hε
  obtain ⟨s₀, hs₀, h1⟩ := coord_near hg hδ
  refine ⟨s₀, hs₀, fun s hs hF y hy => ?_⟩
  have h2 := (h1 s hs).2 hF y hy
  have h3 := h 0 (by simp) (by simp) (cis (e.U s) * J (e.trace s) (e.η y)) (by
    rw [o₀_zero]
    have h4 : cis (e.U s) * J (e.trace s) (e.η y) - 1 = cis (e.U s) * (J (e.trace s) (e.η y) - cis (-e.U s)) := by
      rw [mul_sub, cis_cancel]
    rw [h4, norm_mul, N24_3Fin.norm_cis', one_mul]; exact h2)
  rwa [sub_zero] at h3

end IGBlueprint.Lib.N37_4Fin
