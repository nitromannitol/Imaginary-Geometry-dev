import IGBlueprint.Lib.N79_1FedRchJlm
import IGBlueprint.Lib.N79_1FedRchCor
import IGBlueprint.Lib.N79_1CovScl

/-!
# `OffStep`: the corner with constant data, read from far away

`offStep`: the field with constant data on the two sides of the corner, read through `jou` off the ball of radius `R > 4`, has the null sets of the field of a pocket
with constant data. By the inversion this is the comparison at a flat boundary, `N79_1Edge.equivalent_halfBall`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Cov
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N62_6Fin.Qk (fla)

variable {e : Side} {k w M R : ℝ}

theorem tj_ne {z : ℂ} (hz : 0 < z.im) : tj e z ≠ 0 := fun h => by
  have h1 := (tj_eq (ne_of_im hz)).1 h
  have h2 : (z - (e.sign : ℂ)) ^ 2 = 0 := by linear_combination h1 + sg_sq e
  have h3 := congrArg Complex.im (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  rw [Complex.ofReal_im] at h3
  exact hz.ne' h3

/-- The boundary far from the origin goes to the boundary. -/
theorem jou_far (hM : 4 < M) {t : ℝ} (ht : |t| < M⁻¹) {K : Set ℂ} (hK : K ⊆ H) (hKc : IsCompact K) :
    ∀ᶠ z in 𝓝[H] (t : ℂ), jou e (neginv z) ∉ K := by
  have h0 : ∀ z ∈ K, z ≠ 0 := fun z hz => ne_of_im (hK hz)
  have c1 : ContinuousOn (fun z => neginv (tj e z)) K := by
    have h1 : ContinuousOn (tj e) K := ((continuousOn_id.add (continuousOn_id.inv₀ h0)).neg).add continuousOn_const
    exact (h1.inv₀ fun z hz => tj_ne (hK hz)).neg
  have c2 : IsCompact (K ∩ cap1) := hKc.inter_right (by
    have : cap1 = closedBall (0:ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by ext z; simp [cap1]
    rw [this]; exact isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
  have c3 := c2.image_of_continuousOn (c1.mono inter_subset_left)
  have h2 : (t:ℂ) ∉ (fun z => neginv (tj e z)) '' (K ∩ cap1) := by
    rintro ⟨z, ⟨hz, hz1⟩, h⟩
    have hz2 : 0 < z.im := hK hz
    have h3 : tj e z = neginv t := by rw [← h]; exact (neginv_neginv _).symm
    have h4 : (tj e z).im = 0 := by
      rw [h3]; have : neginv (t:ℂ) = ((-t⁻¹ : ℝ) : ℂ) := by unfold neginv; push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [tj_im] at h4
    have h5 : ‖z‖ = 1 := by
      have h6 := (mul_eq_zero.1 h4).resolve_left hz2.ne'
      have h7 : Complex.normSq z = 1 := by rw [← inv_inv (Complex.normSq z), sub_eq_zero.1 h6, inv_one]
      rw [Complex.normSq_eq_norm_sq] at h7; nlinarith [norm_nonneg z]
    have h8 : ‖tj e z‖ ≤ 4 := by
      unfold tj
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h9 := norm_add_le z z⁻¹
      rw [norm_inv, h5] at h9
      have h6 : ‖2 * (e.sign : ℂ)‖ = 2 := by cases e <;> simp [Side.sign]
      linarith
    have h10 : t ≠ 0 := by
      rintro rfl
      exact tj_ne hz2 (h3.trans (by simp [neginv]))
    rw [h3, neginv_norm, Complex.norm_real, Real.norm_eq_abs] at h8
    have h11 : M < |t|⁻¹ := (lt_inv_comm₀ (by linarith) (abs_pos.2 h10)).2 ht
    linarith
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c3.isClosed.isOpen_compl.mem_nhds h2), self_mem_nhdsWithin] with z hz hzH hzK
  obtain ⟨k1, -, k3⟩ := jou_spec (e := e) (neginv_im hzH).le
  exact hz ⟨_, ⟨hzK, k1⟩, by show neginv (tj e _) = z; rw [k3, neginv_neginv]⟩

open Classical in
/-- The values on the two sides. -/
theorem corner_val (e : Side) {a x : ℝ} (h : a * x < 0) :
    (corner k e w).value a - chi k * ((if a < 0 then 2 * π else 0) + e.select (-(2 * π)) 0) = (fla e.opp w (lam k)).value x := by
  show (if a ∈ e.ray then w else e.sign * (period k - lam k)) - _ = if x ∈ e.opp.ray then w else e.opp.sign * lam k
  unfold period
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases e <;>
    simp [Side.ray, Side.sign, Side.opp, Side.select, h1, h2, h1.not_gt, h2.not_gt] <;> ring

theorem inv_real (t : ℝ) : neginv (t:ℂ) = ((-t⁻¹ : ℝ) : ℂ) := by unfold neginv; push_cast; rfl

/-- The corner in the inverted half disc. -/
theorem corner_inv (hM : 4 < M) (hMR : M < R) :
    Equivalent ((corner k e w).law.map (coordField (halfBall 0 R⁻¹) (fun z => jou e (neginv z)) (fun z => joa e (neginv z)) (chi k)))
      ((gffLaw hWin fun z => (fla e.opp w (lam k)).mean (neginv z)).map (restrictField (halfBall 0 R⁻¹))) := by
  have hM0 : 0 < M := by linarith
  have hR := hM0.trans hMR
  obtain ⟨j1, j2, j3⟩ := jou_conf e
  obtain ⟨hA, ⟨B, hB⟩, hAl⟩ := N25_6Fin.mean_spec (fla_valid e w (period k - lam k))
  obtain ⟨hA', ⟨B', hB'⟩, hAl'⟩ := N25_6Fin.mean_spec (fla_valid e.opp w (lam k))
  have hin : ∀ z ∈ points (halfBall 0 M⁻¹), 0 < z.im := fun z hz => hz.2
  have hm : MapsTo neginv (points (halfBall 0 M⁻¹)) H := fun z hz => neginv_im (hin z hz)
  have hj : ∀ z ∈ points (halfBall 0 M⁻¹), jou e (neginv z) ∈ H := fun z hz => (j3 (hm hz)).1
  refine N79_1Edge.equivalent_halfBall (x := 0) (ρ := M⁻¹) (ε := R⁻¹) (σ := chi k) (U := hWin) (m := (corner k e w).mean) (F := {0})
    (by positivity) ((inv_lt_inv₀ hR hM0).2 hMR) (finite_singleton 0) N6_4Fin.greenian_hWin hA (j1.comp (neginv_diff hin) hm)
    (fun a ha b hb h => neginv_inj _ ha hb (j2 (hm ha) (hm hb) h)) hj ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact N4_1.harmonicAt_comp (joa_harm e (hm hz)) ((analyticAt_inv (ne_of_im (hin z hz))).neg)
  · intro z hz
    exact N4_1.harmonicAt_comp (hA' _ (neginv_im hz)) ((analyticAt_inv (ne_of_im hz)).neg)
  · intro t ht K hK hKc
    rw [sub_zero] at ht
    exact jou_far hM ht hK hKc
  · refine ⟨B + |chi k| * (5 * π) + B', fun z hz => ?_⟩
    have h1 : |joa e (neginv z)| ≤ 5 * π := by
      unfold joa
      have a1 := abs_le.1 (Complex.abs_arg_le_pi (jou e (neginv z)))
      have a2 := abs_le.1 (Complex.abs_arg_le_pi (1 - jou e (neginv z) ^ 2))
      have a3 := Real.pi_pos
      rw [abs_le]
      cases e <;> simp only [Side.select, ↓reduceIte, reduceCtorEq] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hB _ (hj z hz)) ?_)) (hB' _ (hm hz)))
    rw [abs_mul]; gcongr
  · intro t ht ht0
    rw [mem_singleton_iff] at ht0
    rw [sub_zero] at ht
    have hx : 4 < |-t⁻¹| := by
      rw [abs_neg, abs_inv]
      exact hM.trans ((lt_inv_comm₀ hM0 (abs_pos.2 ht0)).2 ht)
    obtain ⟨a, h1, h2, -, -, h5⟩ := jou_real (e := e) hx
    have hl : Tendsto neginv (𝓝[H] (t:ℂ)) (𝓝[H] ((-t⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using neginv_im hz⟩
      have h1 : ContinuousAt neginv (t:ℂ) := (continuousAt_inv₀ (Complex.ofReal_ne_zero.2 ht0)).neg
      rw [← inv_real]
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have ha : a ∉ (({0} : Finset ℝ) : Set ℝ) := by simpa using abs_pos.1 h2
    have hx0 : -t⁻¹ ∉ (({0} : Finset ℝ) : Set ℝ) := by simpa using ht0
    have k1 := (hAl a ha).comp ((jou_lim hx h1).comp hl)
    have k2 := ((joa_lim hx h1).comp hl).const_mul (chi k)
    have k3 := (hAl' _ hx0).comp hl
    have k4 := (k1.sub k2).sub k3
    rw [← corner_val e h5] at k4
    simpa [corner] using k4

/-- **`OffStep`.** -/
theorem offStep : OffStep := by
  intro k _ e w _ R hR
  obtain ⟨M, hM, hMR⟩ := exists_between hR
  have hM0 : 0 < M := by linarith
  have hR0 := hM0.trans hMR
  obtain ⟨j1, j2, j3⟩ := jou_conf e
  have h1 := corner_inv (k := k) (e := e) (w := w) hM hMR
  have hb := fla_valid e.opp w (lam k)
  have h2 := inv_equiv hb hb hM0 hMR fun _ _ => rfl
  have h3 := N25_2.equivalent_trans h1 (N25_2.equivalent_symm h2)
  have hin : ∀ z ∈ points (halfBall 0 R⁻¹), 0 < z.im := fun z hz => hz.2
  have hin' : ∀ z ∈ points (offW R), 0 < z.im := fun z hz => hz.2
  have hmi : MapsTo neginv (points (halfBall 0 R⁻¹)) H := fun z hz => neginv_im (hin z hz)
  have hm : MapsTo neginv (points (offW R)) (points (halfBall 0 R⁻¹)) := fun z hz => by
    refine ⟨?_, neginv_im hz.2⟩
    show neginv z ∈ ball (((0:ℝ):ℂ)) R⁻¹
    rw [Complex.ofReal_zero, mem_ball_zero_iff, neginv_norm]
    exact (inv_lt_inv₀ (hR0.trans hz.1) hR0).2 hz.1
  have hz0 : ∀ (s : ℝ) (S : Set ℂ), ContinuousOn (fun z => -s * (fun _ : ℂ => (0:ℝ)) z) S := fun s S => continuousOn_const
  have hf : Measurable (coordField (U := hWin) (halfBall 0 R⁻¹) neginv (fun _ => 0) 0) :=
    N25_6.measurable_pullAdd_window (neginv_diff hin) (neginv_inj _) hmi (hz0 _ _)
  have hg : Measurable (coordField (U := halfBall 0 R⁻¹) (offW R) neginv (fun _ => 0) (chi k)) :=
    N25_6.measurable_pullAdd_window (neginv_diff hin') (neginv_inj _) hm (hz0 _ _)
  have d1 : DifferentiableOn ℂ (fun z => jou e (neginv z)) (points (halfBall 0 R⁻¹)) := j1.comp (neginv_diff hin) hmi
  have i1 : InjOn (fun z => jou e (neginv z)) (points (halfBall 0 R⁻¹)) := fun a ha b hb h => neginv_inj _ ha hb (j2 (hmi ha) (hmi hb) h)
  have m1 : MapsTo (fun z => jou e (neginv z)) (points (halfBall 0 R⁻¹)) (points hWin) := fun z hz => (j3 (hmi hz)).1
  have a1 : ContinuousOn (fun z => joa e (neginv z)) (points (halfBall 0 R⁻¹)) := (joa_cont e).comp (neginv_diff hin).continuousOn hmi
  have hf' : Measurable (coordField (U := hWin) (halfBall 0 R⁻¹) (fun z => jou e (neginv z)) (fun z => joa e (neginv z)) (chi k)) :=
    N25_6.measurable_pullAdd_window d1 i1 m1 (continuousOn_const.mul a1)
  have he : (fun h : HField => coordField (offW R) neginv (fun _ => 0) (chi k) (coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) 0 h)) = restrictField (offW R) := by
    funext h
    have h0 : coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) 0 h = coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) (chi k) h := by
      unfold coordField; simp only [mul_zero]
    rw [h0, N14_1.coordField_comp_on (U := hWin) (j := id) (c := fun _ => 0) (chi k) (neginv_diff hin) (neginv_inj _) hmi continuousOn_const (neginv_diff hin')
      (neginv_inj _) hm continuousOn_const (fun z _ => neginv_neginv z) (fun z _ => add_zero _) h, ← N21_2.pullAdd_id_restrict (offW_le R)]
    unfold coordField
    congr 1
    funext z
    simp
  have hH : MapsTo (jou e) (points (offW R)) (points (hCap 2)) := fun z hz => by
    rw [capPts]; exact ⟨(j3 (offW_le R hz)).1, ball_subset_ball one_le_two (j3 (offW_le R hz)).2⟩
  have hcH : hCap 2 ≤ hWin := fun z hz => by
    have h : z ∈ points (hCap 2) := hz
    rw [capPts] at h; exact h.1
  have b1 : ContinuousOn (joa e) (points (offW R)) := (joa_cont e).mono (offW_le R)
  have he' : (fun h : HField => coordField (offW R) neginv (fun _ => 0) (chi k) (coordField (halfBall 0 R⁻¹) (fun z => jou e (neginv z)) (fun z => joa e (neginv z)) (chi k) h)) =
      fun h => coordField (offW R) (jou e) (joa e) (chi k) (restrictField (hCap 2) h) := by
    funext h
    rw [N14_1.coordField_restrict_ambient hcH (chi k) (j1.mono (offW_le R)) (j2.mono (offW_le R)) hH b1 h]
    exact N14_1.coordField_comp_on (U := hWin) (j := jou e) (c := joa e) (chi k) d1 i1 m1 a1 (neginv_diff hin') (neginv_inj _) hm continuousOn_const
      (fun z _ => congrArg (jou e) (neginv_neginv z)) (fun z _ => by show joa e (neginv (neginv z)) + 0 = _; rw [neginv_neginv, add_zero]) h
  have hq : Measurable (coordField (U := hCap 2) (offW R) (jou e) (joa e) (chi k)) :=
    N25_6.measurable_pullAdd_window (j1.mono (offW_le R)) (j2.mono (offW_le R)) hH (continuousOn_const.mul b1)
  have h4 := h3.1.map hg
  rw [Measure.map_map hg hf', Measure.map_map hg hf] at h4
  rw [Measure.map_map hq (N79Transfer.measurable_restrict hcH)]
  exact (congrArg (fun f => (corner k e w).law.map f) he').symm ▸ (congrArg (fun f => (fla e.opp w (lam k)).law.map f) he) ▸ h4

end IGBlueprint.Lib.N79_1FedRch
