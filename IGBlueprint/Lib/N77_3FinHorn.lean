import IGBlueprint.Geometry
import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 77.3: horns

`horn c`: the open region `x > 0`, `c x < y < c x + x/(1+x)`, for `c > 0`; `shutHorn c` is its closure in the
sphere. Horns with different `c` meet in a bounded set only (`horn_meet`), so no path from `0` to `∞` stays in the
closures of two of them. `rail c s` are the curves of the sphere on which the horn is bounded (`s = 0, 1`), or which
run inside (`s = 1/2`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The width of the horn. -/
def wid (x : ℝ) : ℝ := x / (1 + |x|)

theorem wid_cont : Continuous wid :=
  continuous_id.div (continuous_const.add continuous_abs) fun x => by positivity

theorem wid_zero : wid 0 = 0 := by simp [wid]

theorem wid_pos {x : ℝ} (hx : 0 < x) : 0 < wid x := div_pos hx (by positivity)

theorem wid_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wid x := div_nonneg hx (by positivity)

theorem wid_le_one {x : ℝ} (hx : 0 ≤ x) : wid x ≤ 1 := by
  rw [wid, abs_of_nonneg hx, div_le_one (by linarith)]
  linarith

def horn (c : ℝ) : Set ℂ := {z | 0 < z.re ∧ c * z.re < z.im ∧ z.im < c * z.re + wid z.re}

def hornK (c : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ c * z.re ≤ z.im ∧ z.im ≤ c * z.re + wid z.re}

def shutHorn (c : ℝ) : Region := insert pole (pt '' hornK c)

/-- The curve `y = c x + s · wid x` over `x = |w|`. -/
def railC (c s : ℝ) (w : ℂ) : ℂ := ⟨‖w‖, c * ‖w‖ + s * wid ‖w‖⟩

def rail (c s : ℝ) : SphereMap := atInfinity (railC c s)

variable {c c' s : ℝ}

theorem railC_cont : Continuous (railC c s) := by
  have h1 : Continuous fun w : ℂ => c * ‖w‖ + s * wid ‖w‖ :=
    (continuous_const.mul continuous_norm).add (continuous_const.mul (wid_cont.comp continuous_norm))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_norm.prodMk h1)

theorem railC_norm (w : ℂ) : ‖w‖ ≤ ‖railC c s w‖ := by
  have := Complex.abs_re_le_norm (railC c s w)
  rwa [show (railC c s w).re = ‖w‖ from rfl, abs_norm] at this

theorem rail_cont : Continuous (rail c s) := by
  refine OnePoint.continuous_map railC_cont ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono railC_norm tendsto_norm_cobounded_atTop

theorem rail_pole : rail c s pole = pole := rfl

theorem rail_pt (w : ℂ) : rail c s (pt w) = pt (railC c s w) := rfl

theorem railC_zero : railC c s 0 = 0 := by
  refine Complex.ext ?_ ?_ <;> simp [railC, wid_zero]

theorem rail_zero : rail c s (pt 0) = pt 0 := by rw [rail_pt, railC_zero]

theorem horn_H (hc : 0 < c) : horn c ⊆ H := fun z hz =>
  show 0 < z.im from (mul_pos hc hz.1).trans hz.2.1

theorem horn_open : IsOpen (horn c) := by
  have h1 : Continuous fun z : ℂ => c * z.re := continuous_const.mul Complex.continuous_re
  exact (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt h1 Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im (h1.add (wid_cont.comp Complex.continuous_re))))

theorem hornK_closed : IsClosed (hornK c) := by
  have h1 : Continuous fun z : ℂ => c * z.re := continuous_const.mul Complex.continuous_re
  exact (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le h1 Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im (h1.add (wid_cont.comp Complex.continuous_re))))

theorem horn_sub : horn c ⊆ hornK c := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem shutHorn_closed : IsClosed (shutHorn c) := by
  have : (shutHorn c)ᶜ = pt '' (hornK c)ᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h (mem_insert _ _)) ?_
      rintro ⟨w, -, h⟩
      exact OnePoint.coe_ne_infty _ h
    | coe z =>
      show pt z ∉ insert pole (pt '' hornK c) ↔ pt z ∈ pt '' (hornK c)ᶜ
      rw [N1_2.pt_inj.mem_set_image, mem_insert_iff, N1_2.pt_inj.mem_set_image, not_or]
      exact and_iff_right (OnePoint.coe_ne_infty _)
  exact ⟨this ▸ OnePoint.isOpenMap_coe _ hornK_closed.isOpen_compl⟩

theorem horn_conn : IsConnected (horn c) := by
  have e : horn c = (fun p : ℝ × ℝ => (⟨p.1, c * p.1 + p.2 * wid p.1⟩ : ℂ)) '' (Ioi 0 ×ˢ Ioo 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hw := wid_pos h1
      refine ⟨(z.re, (z.im - c * z.re) / wid z.re), ⟨h1, div_pos (by linarith) hw, ?_⟩, ?_⟩
      · rw [div_lt_one hw]; linarith
      · refine Complex.ext rfl ?_
        show c * z.re + (z.im - c * z.re) / wid z.re * wid z.re = z.im
        rw [div_mul_cancel₀ _ hw.ne']; ring
    · rintro ⟨⟨x, u⟩, ⟨h1, h2, h3⟩, rfl⟩
      have hw := wid_pos (x := x) h1
      refine ⟨h1, ?_, ?_⟩
      · show c * x < c * x + u * wid x
        have := mul_pos h2 hw; linarith
      · show c * x + u * wid x < c * x + wid x
        have := mul_lt_of_lt_one_left hw h3; linarith
  rw [e]
  refine (((convex_Ioi _).prod (convex_Ioo _ _)).isConnected ⟨(1, 1/2), by simp; norm_num⟩).image _ ?_
  refine Continuous.continuousOn ?_
  have h1 : Continuous fun p : ℝ × ℝ => c * p.1 + p.2 * wid p.1 :=
    (continuous_const.mul continuous_fst).add (continuous_snd.mul (wid_cont.comp continuous_fst))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk h1)

theorem hornK_zero {z : ℂ} (hz : z ∈ hornK c) (h : z.re = 0) : z = 0 := by
  obtain ⟨-, h2, h3⟩ := hz
  rw [h, mul_zero] at h2 h3
  rw [wid_zero, add_zero] at h3
  exact Complex.ext h (le_antisymm h3 h2)

theorem hornK_H (hc : 0 < c) {z : ℂ} (hz : z ∈ hornK c) (h : z ≠ 0) : z ∈ H := by
  have h1 : 0 < z.re := lt_of_le_of_ne hz.1 fun e => h (hornK_zero hz e.symm)
  exact (mul_pos hc h1).trans_le hz.2.1

theorem shutHorn_cases (hc : 0 < c) {p : Sph} (hp : p ∈ shutHorn c) : p = pole ∨ p = pt 0 ∨ p ∈ half := by
  rcases hp with h | ⟨z, hz, rfl⟩
  · exact .inl h
  · by_cases h : z = 0
    · exact .inr (.inl (by rw [h]))
    · exact .inr (.inr ⟨z, hornK_H hc hz h, rfl⟩)

theorem shutHorn_half (hc : 0 < c) : shutHorn c ⊆ closure half := fun p hp => by
  rcases shutHorn_cases hc hp with h | h | h
  · rw [h]; exact N17_2Chart.pole_mem
  · rw [h]; exact N17_2Chart.pt_zero_mem
  · exact subset_closure h

/-- The rails lie in the closed horn. -/
theorem rail_mem (h0 : 0 ≤ s) (h1 : s ≤ 1) (p : Sph) : rail c s p ∈ shutHorn c := by
  induction p using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe w =>
    refine mem_insert_of_mem _ ⟨_, ⟨norm_nonneg w, ?_, ?_⟩, rfl⟩
    · show c * ‖w‖ ≤ c * ‖w‖ + s * wid ‖w‖
      have := mul_nonneg h0 (wid_nonneg (norm_nonneg w)); linarith
    · show c * ‖w‖ + s * wid ‖w‖ ≤ c * ‖w‖ + wid ‖w‖
      have := mul_le_of_le_one_left (wid_nonneg (norm_nonneg w)) h1; linarith

theorem rail_horn {w : ℂ} (h0 : 0 < s) (h1 : s < 1) (hw : w ≠ 0) : railC c s w ∈ horn c := by
  have hn := norm_pos_iff.2 hw
  have hd := wid_pos hn
  refine ⟨hn, ?_, ?_⟩
  · show c * ‖w‖ < c * ‖w‖ + s * wid ‖w‖
    have := mul_pos h0 hd; linarith
  · show c * ‖w‖ + s * wid ‖w‖ < c * ‖w‖ + wid ‖w‖
    have := mul_lt_of_lt_one_left hd h1; linarith

theorem rail_not_horn (hs : s = 0 ∨ s = 1) (w : ℂ) : railC c s w ∉ horn c := by
  rintro ⟨-, h2, h3⟩
  change c * ‖w‖ < c * ‖w‖ + s * wid ‖w‖ at h2
  change c * ‖w‖ + s * wid ‖w‖ < c * ‖w‖ + wid ‖w‖ at h3
  rcases hs with h | h <;> rw [h] at h2 h3 <;> linarith

/-- The closed horn is the horn and its two rails. -/
theorem shutHorn_sub : shutHorn c ⊆ pt '' horn c ∪ (range (rail c 0) ∪ range (rail c 1)) := by
  rintro p (h | ⟨z, ⟨h1, h2, h3⟩, rfl⟩)
  · exact .inr (.inl ⟨pole, h.symm⟩)
  · have hn : ‖((z.re : ℝ) : ℂ)‖ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg h1]
    have key : ∀ s, z.im = c * z.re + s * wid z.re → pt z ∈ range (rail c s) := fun s h => by
      refine ⟨pt (z.re : ℂ), ?_⟩
      rw [rail_pt]
      refine congrArg pt (Complex.ext hn ?_)
      show c * ‖((z.re : ℝ) : ℂ)‖ + s * wid ‖((z.re : ℝ) : ℂ)‖ = z.im
      rw [hn, h]
    rcases h2.eq_or_lt with h | h
    · exact .inr (.inl (key 0 (by linarith)))
    rcases h3.eq_or_lt with h' | h'
    · exact .inr (.inr (key 1 (by linarith)))
    refine .inl ⟨z, ⟨lt_of_le_of_ne h1 fun e => ?_, h, h'⟩, rfl⟩
    rw [← e, wid_zero] at h'
    rw [← e] at h
    linarith

/-- **Two horns meet in a bounded set.** -/
theorem horn_meet (h : c < c') : ∃ R, hornK c ∩ hornK c' ⊆ closedBall 0 R := by
  have hd : 0 < c' - c := sub_pos.2 h
  refine ⟨1 / (c' - c) + (|c| * (1 / (c' - c)) + 1), fun z hz => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, -, h5, -⟩ := hz
  have h6 := wid_le_one h1
  have hx : z.re ≤ 1 / (c' - c) := by
    rw [le_div_iff₀ hd]; nlinarith
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (by rwa [abs_of_nonneg h1]) ?_)
  have h7 : |c * z.re| ≤ |c| * (1 / (c' - c)) := by
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h8 := abs_le.1 h7
  have h9 : 0 ≤ |c| * (1 / (c' - c)) := by positivity
  rw [abs_le]
  constructor <;> linarith [wid_nonneg h1]

end IGBlueprint.Lib.N77_3Fin
