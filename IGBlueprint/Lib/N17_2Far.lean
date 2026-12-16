import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.CurveBorel
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Node 17.2: a far cut point

Step (b) of report 1691. The printed proof cuts a pocket of diameter `s > ε` at a boundary point
far from both ends, "by connectedness and boundary diameter `s`". With the spherical distance:

* `sDiam_closure_le`: an open set `U ⊆ half` has `sDiam (closure U) ≤ 3 * sDiam (frontier U)`.
  From `x ∈ U` the vertical ray down to the real line and the one up to `pole` both leave `U`;
  the two exits `b, b'` lie on a semicircle with `x` between them, so `sdist x b ≤ sdist b b'`.
* `frontier half` is connected, and the chart of a marked chamber maps it onto a set containing
  `frontier C.U`.
* `exists_far_cut`: a chamber with `ε ≤ sDiam (closure C.U)` has a cut point
  `z ∈ frontier half \ {pt 0, pole}` whose image is `ε / 32` far from both ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Real

namespace IGBlueprint.Lib.N17_2Far

open IGBlueprint IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N17_2Comp

/-! ### Vertical lines -/

/-- The point `a + s i` of the sphere. -/
def V (a s : ℝ) : Sph := pt ((a : ℂ) + (s : ℂ) * Complex.I)

theorem continuous_V (a : ℝ) : Continuous (V a) :=
  OnePoint.continuous_coe.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

theorem norm_sq_vert (a s : ℝ) : ‖(a : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

theorem norm_vert_sub (a s t : ℝ) :
    ‖((a : ℂ) + (s : ℂ) * Complex.I) - ((a : ℂ) + (t : ℂ) * Complex.I)‖ = |s - t| := by
  rw [show ((a : ℂ) + (s : ℂ) * Complex.I) - ((a : ℂ) + (t : ℂ) * Complex.I) =
      ((s - t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem sarg_V (a s t : ℝ) : CurveBorel.sarg (V a s) (V a t) =
    |s - t| / (√(1 + (a ^ 2 + s ^ 2)) * √(1 + (a ^ 2 + t ^ 2))) := by
  have e : CurveBorel.sarg (V a s) (V a t) =
      ‖((a : ℂ) + (s : ℂ) * Complex.I) - ((a : ℂ) + (t : ℂ) * Complex.I)‖ /
        (√(1 + ‖(a : ℂ) + (s : ℂ) * Complex.I‖ ^ 2) *
          √(1 + ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ 2)) := rfl
  rw [e, norm_vert_sub, norm_sq_vert, norm_sq_vert]

theorem sarg_V_pole (a s : ℝ) : CurveBorel.sarg (V a s) pole = 1 / √(1 + (a ^ 2 + s ^ 2)) := by
  have e : CurveBorel.sarg (V a s) pole =
      1 / √(1 + ‖(a : ℂ) + (s : ℂ) * Complex.I‖ ^ 2) := rfl
  rw [e, norm_sq_vert]

theorem sdist_mono {x y x' y' : Sph} (h : CurveBorel.sarg x y ≤ CurveBorel.sarg x' y') :
    sdist x y ≤ sdist x' y' := by
  rw [CurveBorel.sdist_eq, CurveBorel.sdist_eq]
  exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin h) zero_le_two

theorem sdist_nonneg (x y : Sph) : 0 ≤ sdist x y := by
  rw [CurveBorel.sdist_eq]
  exact mul_nonneg zero_le_two (Real.arcsin_nonneg.2 (CurveBorel.sarg_nonneg x y))

/-- On the upper half of a vertical line, a point between two others is closer to the lower one
than the upper one is. -/
theorem sdist_V_le {a s t v : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htv : t ≤ v) :
    sdist (V a s) (V a t) ≤ sdist (V a s) (V a v) := by
  apply sdist_mono
  rw [sarg_V, sarg_V, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub]
  have hA : 0 < √(1 + (a ^ 2 + s ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < √(1 + (a ^ 2 + t ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hC : 0 < √(1 + (a ^ 2 + v ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hB2 := Real.sq_sqrt (show 0 ≤ 1 + (a ^ 2 + t ^ 2) by positivity)
  have hC2 := Real.sq_sqrt (show 0 ≤ 1 + (a ^ 2 + v ^ 2) by positivity)
  have key : (t - s) * √(1 + (a ^ 2 + v ^ 2)) ≤ (v - s) * √(1 + (a ^ 2 + t ^ 2)) := by
    have h1 : 0 ≤ (t - s) * √(1 + (a ^ 2 + v ^ 2)) := mul_nonneg (by linarith) hC.le
    have h2 : 0 ≤ (v - s) * √(1 + (a ^ 2 + t ^ 2)) := mul_nonneg (by linarith) hB.le
    have hsq : ((t - s) * √(1 + (a ^ 2 + v ^ 2))) ^ 2 ≤ ((v - s) * √(1 + (a ^ 2 + t ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, hB2, hC2]
      have e : (v - s) ^ 2 * (1 + (a ^ 2 + t ^ 2)) - (t - s) ^ 2 * (1 + (a ^ 2 + v ^ 2)) =
          (v - t) * (2 * (t - s) * (1 + a ^ 2) + 2 * (t - s) * t * s + (v - t) * (1 + a ^ 2) +
            (v - t) * s * (2 * t - s)) := by ring
      have hp : 0 ≤ (v - t) * (2 * (t - s) * (1 + a ^ 2) + 2 * (t - s) * t * s +
          (v - t) * (1 + a ^ 2) + (v - t) * s * (2 * t - s)) := by
        have h3 : 0 ≤ t - s := by linarith
        have h4 : 0 ≤ v - t := by linarith
        have h5 : 0 ≤ 2 * t - s := by linarith
        have h6 : 0 ≤ t := by linarith
        positivity
      linarith
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key hA.le
  linarith

theorem sdist_V_le_pole {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sdist (V a s) (V a t) ≤ sdist (V a s) pole := by
  apply sdist_mono
  rw [sarg_V, sarg_V_pole, abs_of_nonpos (by linarith), neg_sub]
  have hA : 0 < √(1 + (a ^ 2 + s ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < √(1 + (a ^ 2 + t ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have ht : |t| ≤ √(1 + (a ^ 2 + t ^ 2)) := Real.abs_le_sqrt (by nlinarith)
  have ht' : t - s ≤ √(1 + (a ^ 2 + t ^ 2)) := by linarith [le_abs_self t]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left ht' hA.le
  linarith

/-- Points going to infinity in `ℂ` tend to `pole`. -/
theorem tendsto_pt_pole {g : ℝ → ℂ} (h : ∀ s, s ≤ ‖g s‖) :
    Tendsto (fun s => pt (g s)) atTop (𝓝 pole) := by
  have h1 : Tendsto g atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    exact tendsto_atTop_mono (fun s => h s) tendsto_id
  have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

theorem tendsto_V_pole (a : ℝ) : Tendsto (V a) atTop (𝓝 pole) :=
  tendsto_pt_pole (g := fun s : ℝ => (a : ℂ) + (s : ℂ) * Complex.I) fun s => by
    have h := Complex.abs_im_le_norm ((a : ℂ) + (s : ℂ) * Complex.I)
    have e : ((a : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
    rw [e] at h
    exact (le_abs_self s).trans h

/-! ### Boundary diameter -/

/-- A preconnected set meeting an open set and its complement meets its frontier. -/
theorem exists_frontier_of_preconnected {S U : Set Sph} (hS : IsPreconnected S) (hU : IsOpen U)
    {x y : Sph} (hx : x ∈ S) (hxU : x ∈ U) (hy : y ∈ S) (hyU : y ∉ U) :
    ∃ b ∈ S, b ∈ frontier U := by
  by_contra h
  push_neg at h
  have hfr : ∀ p ∈ S, p ∉ U → p ∉ closure U := fun p hp hpU hpc =>
    h p hp ⟨hpc, by rwa [hU.interior_eq]⟩
  obtain ⟨p, -, hpU, hpc⟩ := hS U (closure U)ᶜ hU isClosed_closure.isOpen_compl
    (fun p hp => by
      by_cases hpU : p ∈ U
      · exact Or.inl hpU
      · exact Or.inr (hfr p hp hpU))
    ⟨x, hx, hxU⟩ ⟨y, hy, hfr y hy hyU⟩
  exact hpc (subset_closure hpU)

theorem isOpen_half : IsOpen half := OnePoint.isOpenMap_coe _ N1_1.isOpen_H

/-- From a point of an open `U ⊆ half`, two frontier points `b, b'` with `sdist x b ≤ sdist b b'`. -/
theorem exists_frontier_near {U : Set Sph} (hUo : IsOpen U) (hU : U ⊆ half) {x : Sph}
    (hx : x ∈ U) : ∃ b ∈ frontier U, ∃ b' ∈ frontier U, sdist x b ≤ sdist b b' := by
  obtain ⟨z, hz, rfl⟩ := hU hx
  have hzi : 0 < z.im := hz
  have hzV : pt z = V z.re z.im := by
    unfold V
    rw [Complex.re_add_im]
  rw [hzV] at hx ⊢
  have hV0 : V z.re 0 ∉ U := fun h => by
    have h' := mem_half.1 (hU h)
    simp at h'
  obtain ⟨b, ⟨s, hs, rfl⟩, hb⟩ := exists_frontier_of_preconnected
    (isPreconnected_Icc.image _ (continuous_V z.re).continuousOn) hUo
    (mem_image_of_mem _ (⟨hzi.le, le_rfl⟩ : z.im ∈ Icc 0 z.im)) hx
    (mem_image_of_mem _ (⟨le_rfl, hzi.le⟩ : (0 : ℝ) ∈ Icc 0 z.im)) hV0
  have hup : IsPreconnected (V z.re '' Ici z.im ∪ {pole}) := by
    refine (isPreconnected_Ici.image _ (continuous_V z.re).continuousOn).subset_closure
      subset_union_left (union_subset subset_closure ?_)
    rw [singleton_subset_iff]
    exact mem_closure_of_tendsto (tendsto_V_pole z.re)
      ((eventually_ge_atTop z.im).mono fun s hs => mem_image_of_mem _ hs)
  have hpole : pole ∉ U := fun h => pole_not_mem_half (hU h)
  obtain ⟨b', hb'S, hb'⟩ := exists_frontier_of_preconnected hup hUo
    (Or.inl (mem_image_of_mem _ (le_refl z.im))) hx (Or.inr rfl) hpole
  refine ⟨_, hb, b', hb', ?_⟩
  rw [CurveBorel.sdist_comm]
  rcases hb'S with ⟨v, hv, rfl⟩ | hv
  · exact sdist_V_le hs.1 hs.2 hv
  · rw [mem_singleton_iff.1 hv]
    exact sdist_V_le_pole hs.1 hs.2

theorem bdd_sdist (A : Set Sph) : BddAbove {d | ∃ x ∈ A, ∃ y ∈ A, d = sdist x y} :=
  ⟨π, by rintro _ ⟨x, -, y, -, rfl⟩; exact CurveBorel.sdist_le_pi x y⟩

theorem sdist_le_sDiam {A : Set Sph} {x y : Sph} (hx : x ∈ A) (hy : y ∈ A) :
    sdist x y ≤ sDiam A :=
  le_csSup (bdd_sdist A) ⟨x, hx, y, hy, rfl⟩

theorem sDiam_nonneg (A : Set Sph) : 0 ≤ sDiam A :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, y, -, rfl⟩; exact sdist_nonneg x y)

/-- **Boundary diameter.** -/
theorem sDiam_closure_le {U : Set Sph} (hUo : IsOpen U) (hU : U ⊆ half) :
    sDiam (closure U) ≤ 3 * sDiam (frontier U) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hD0 := sDiam_nonneg (frontier U)
  have hU3 : ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ 3 * sDiam (frontier U) := by
    intro x hx y hy
    obtain ⟨b, hb, b', hb', h1⟩ := exists_frontier_near hUo hU hx
    obtain ⟨c, hc, c', hc', h2⟩ := exists_frontier_near hUo hU hy
    have h3 := CurveBorel.sdist_triangle x b y
    have h4 := CurveBorel.sdist_triangle b c y
    have h5 := sdist_le_sDiam hb hc
    have h6 := sdist_le_sDiam hb hb'
    have h7 := sdist_le_sDiam hc hc'
    have h8 := CurveBorel.sdist_comm c y
    linarith
  refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 hx (ε / 4) (by positivity)
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  have hpi : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have h1 : sdist x x' ≤ ε / 2 := (CurveBorel.sdist_le_dist x x').trans
    ((mul_le_mul_of_nonneg_right hpi dist_nonneg).trans (by linarith))
  have h2 : sdist y y' ≤ ε / 2 := (CurveBorel.sdist_le_dist y y').trans
    ((mul_le_mul_of_nonneg_right hpi dist_nonneg).trans (by linarith))
  have h3 := CurveBorel.sdist_triangle x x' y
  have h4 := CurveBorel.sdist_triangle x' y' y
  have h5 := CurveBorel.sdist_comm y' y
  have h6 := hU3 x' hx' y' hy'
  linarith

/-! ### The frontier of `half` -/

theorem pt_real_mem (r : ℝ) : pt (r : ℂ) ∈ frontier half := by
  rw [isOpen_half.frontier_eq]
  refine ⟨?_, fun h => by have h' := mem_half.1 h; simp at h'⟩
  have h1 : (r : ℂ) ∈ closure QuantumZipper.H := by
    show (r : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ (r : ℂ).im
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩

theorem pole_mem_frontier : pole ∈ frontier half := by
  rw [isOpen_half.frontier_eq]
  exact ⟨pole_mem, pole_not_mem_half⟩

theorem frontier_half_cases {p : Sph} (hp : p ∈ frontier half) :
    p = pole ∨ ∃ r : ℝ, p = pt (r : ℂ) := by
  rw [isOpen_half.frontier_eq] at hp
  obtain ⟨hcl, hnot⟩ := hp
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe w =>
    right
    refine ⟨w.re, ?_⟩
    have h1 : w.im ≤ 0 := not_lt.1 fun h => hnot (mem_half.2 h)
    have h2 : 0 ≤ w.im := by
      by_contra hneg
      push_neg at hneg
      have ho : IsOpen (pt '' {u : ℂ | u.im < 0}) :=
        OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
      obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := mem_closure_iff.1 hcl _ ho ⟨w, hneg, rfl⟩
      have h3 := mem_half.1 hu'
      exact absurd hu (not_lt.2 h3.le)
    have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp; linarith)
    exact congrArg pt e

theorem isPreconnected_frontier_half : IsPreconnected (frontier half) := by
  have hL : IsPreconnected (range fun r : ℝ => pt (r : ℂ)) :=
    isPreconnected_range (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have heq : frontier half = (range fun r : ℝ => pt (r : ℂ)) ∪ {pole} := by
    ext p
    constructor
    · intro hp
      rcases frontier_half_cases hp with rfl | ⟨r, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨r, rfl⟩
    · rintro (⟨r, rfl⟩ | hp)
      · exact pt_real_mem r
      · rw [mem_singleton_iff.1 hp]
        exact pole_mem_frontier
  rw [heq]
  refine hL.subset_closure subset_union_left (union_subset subset_closure ?_)
  rw [singleton_subset_iff]
  exact mem_closure_of_tendsto (tendsto_pt_pole (g := fun r : ℝ => (r : ℂ)) fun s => by
      simp [le_abs_self])
    (Eventually.of_forall fun r => ⟨r, rfl⟩)

/-- The frontier of a chart's region comes from the frontier of `half`. -/
theorem frontier_subset_image {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) :
    frontier U ⊆ f '' frontier half := by
  have hbij := hf.1.1.1.2.2.1
  have hcont := hf.1.1.2
  have hUo : IsOpen U := hf.1.1.1.2.1.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcl : closure U ⊆ f '' closure half := by
    refine closure_minimal ?_ (hK.image_of_continuousOn hcont).isClosed
    rw [← hbij.image_eq]
    exact image_mono subset_closure
  intro p hp
  rw [hUo.frontier_eq] at hp
  obtain ⟨q, hq, rfl⟩ := hcl hp.1
  refine ⟨q, ?_, rfl⟩
  rw [isOpen_half.frontier_eq]
  exact ⟨hq, fun h => hp.2 (hbij.mapsTo h)⟩

/-! ### The far cut -/

/-- **Step (b).** A chamber of diameter at least `ε` has a cut point far from both ends. -/
theorem exists_far_cut (C : Chamber) (hC : C.marked) (hCh : C.U ⊆ half) {ε : ℝ} (hε : 0 < ε)
    (hd : ε ≤ sDiam (closure C.U)) :
    ∃ z ∈ frontier half \ {pt 0, pole},
      ε / 32 ≤ sdist (C.chart z) C.enter ∧ ε / 32 ≤ sdist (C.chart z) C.leave := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  by_contra hno
  push_neg at hno
  have hr : 0 < ε / 32 := by positivity
  have hcover : ∀ z ∈ frontier half,
      C.chart z ∈ Metric.ball C.enter (ε / 32) ∪ Metric.ball C.leave (ε / 32) := by
    intro z hz
    by_cases h0 : z = pt 0
    · left
      rw [h0, hCc.1.2.1]
      exact Metric.mem_ball_self hr
    by_cases h1 : z = pole
    · right
      rw [h1, hCc.1.2.2]
      exact Metric.mem_ball_self hr
    have hz' : z ∈ frontier half \ {pt 0, pole} := by
      refine ⟨hz, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h0, h1⟩
    by_cases hfar : ε / 32 ≤ sdist (C.chart z) C.enter
    · right
      exact Metric.mem_ball.2 ((CurveBorel.dist_le_sdist _ _).trans_lt (hno z hz' hfar))
    · left
      exact Metric.mem_ball.2 ((CurveBorel.dist_le_sdist _ _).trans_lt (not_le.1 hfar))
  have hconn : IsPreconnected (C.chart '' frontier half) :=
    isPreconnected_frontier_half.image _ (hCc.1.1.2.mono frontier_subset_closure)
  have h0 : pt 0 ∈ frontier half := by simpa using pt_real_mem 0
  have he : C.enter ∈ C.chart '' frontier half := ⟨pt 0, h0, hCc.1.2.1⟩
  have hl : C.leave ∈ C.chart '' frontier half := ⟨pole, pole_mem_frontier, hCc.1.2.2⟩
  obtain ⟨m, -, hm1, hm2⟩ := hconn _ _ Metric.isOpen_ball Metric.isOpen_ball
    (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := hp
      exact hcover z hz)
    ⟨_, he, Metric.mem_ball_self hr⟩ ⟨_, hl, Metric.mem_ball_self hr⟩
  have hm1' := Metric.mem_ball.1 hm1
  have hm2' := Metric.mem_ball.1 hm2
  have hdist : ∀ p ∈ C.chart '' frontier half, dist p m < 2 * (ε / 32) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hcover z hz with h | h
    · have h' := Metric.mem_ball.1 h
      have := dist_triangle (C.chart z) C.enter m
      have := dist_comm m C.enter
      linarith
    · have h' := Metric.mem_ball.1 h
      have := dist_triangle (C.chart z) C.leave m
      have := dist_comm m C.leave
      linarith
  have hfr : sDiam (frontier C.U) ≤ 8 * (ε / 32) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hp' := hdist p (frontier_subset_image hCc hp)
    have hq' := hdist q (frontier_subset_image hCc hq)
    have h1 := dist_triangle p m q
    have h2 := dist_comm m q
    have h3 := CurveBorel.sdist_le_dist p q
    have h4 : π / 2 * dist p q ≤ 2 * dist p q :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) dist_nonneg
    linarith
  have hcl := sDiam_closure_le hCc.1.1.1.2.1.1 hCh
  linarith

end IGBlueprint.Lib.N17_2Far
