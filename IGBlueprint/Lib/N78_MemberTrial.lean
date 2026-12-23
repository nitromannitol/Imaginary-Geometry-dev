import IGBlueprint.Lib.N78_MemberCut
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N78_CurveArcs
import IGBlueprint.Lib.N78_EdgeAngle

/-! Member of the records of block Q: a trial with success. The stub is `[0, 4]`, the two paths
are the two half axes, the crossing paths are the two horizontal segments of the strip at the
height of the tip and half a turn further. The receivers are short intervals round the edge angles
at these two heights, and the jumps of the outer datum are chosen such that `matched` holds. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Member
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Arc
open IGBlueprint.OuterObservation IGBlueprint.AnnularCut

/-! ### Curves given by arcs -/

/-- The inverse of the clock of an arc. -/
lemma clock_inverse {F : ℝ → Sph} {τ : ℝ → ℝ} (h : IsClock F τ) (hF : Arc F) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (Icc 0 1) ∧
      InjOn σ (Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ ContinuousOn τ (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, (Curve.ofFun F).run t = F (σ t) := by
  let T : unitInterval → unitInterval := fun u => ⟨τ u, h.mem u.2⟩
  have hmono : StrictMono T := fun a b hab => h.mono a.2 b.2 hab
  have hsurj : Function.Surjective T := fun t => by
    obtain ⟨u, hu, e⟩ := h.surj t.2
    exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  let e := hmono.orderIsoOfSurjective T hsurj
  let σ : ℝ → ℝ := fun t => (e.symm (projIcc 0 1 zero_le_one t) : ℝ)
  have hσ : ∀ u ∈ Icc (0:ℝ) 1, σ (τ u) = u := by
    intro u hu
    have h1 : projIcc 0 1 zero_le_one (τ u) = e ⟨u, hu⟩ := by
      rw [projIcc_of_mem _ (h.mem hu)]
      rfl
    show (e.symm (projIcc 0 1 zero_le_one (τ u)) : ℝ) = u
    rw [h1, e.symm_apply_apply]
  have hτσ : ∀ t ∈ Icc (0:ℝ) 1, τ (σ t) = t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := h.surj ht
    rw [hσ u hu]
  refine ⟨σ, ?_, fun t _ => (e.symm _).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp
      (e.symm.continuous.comp continuous_projIcc)).continuousOn
  · intro a ha b hb hab
    rw [← hτσ a ha, ← hτσ b hb, hab]
  · have := hσ 0 (left_mem_Icc.2 zero_le_one)
    rwa [h.zero] at this
  · have := hσ 1 (right_mem_Icc.2 zero_le_one)
    rwa [h.one] at this
  · have h1 : ContinuousOn (fun u => (e (projIcc 0 1 zero_le_one u) : ℝ)) (Icc 0 1) :=
      (continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)).continuousOn
    refine h1.congr fun u hu => ?_
    show τ u = (T (projIcc 0 1 zero_le_one u) : ℝ)
    rw [projIcc_of_mem _ hu]
  · intro t ht
    conv_lhs => rw [← hτσ t ht]
    exact h.run _ (e.symm _).2

/-- A map which carries one arc to another one, point by point, carries the curve. -/
lemma map_arc {F G : ℝ → Sph} {f : Sph → Sph} (hF : Arc F) (hG : Arc G)
    (hfg : ∀ u ∈ Icc (0:ℝ) 1, f (F u) = G u) : (Curve.ofFun F).map f = Curve.ofFun G := by
  obtain ⟨τ, h⟩ := hF.clock
  obtain ⟨σ, hc, hm, hi, h0, h1, -, hr⟩ := clock_inverse h hF
  have hGσ : Arc fun t => G (σ t) :=
    ⟨hG.cont.comp hc hm, fun a ha b hb e => hi ha hb (hG.inj (hm ha) (hm hb) e)⟩
  have e1 : (Curve.ofFun F).map f = Curve.ofFun fun t => G (σ t) := by
    refine N5_2.ofFun_congr fun t ht => ?_
    show f ((Curve.ofFun F).run t) = G (σ t)
    rw [hr t ht, hfg _ (hm ht)]
  rw [e1]
  refine Arc.ofFun_eq hG hGσ (fun u hu => mem_image_of_mem _ (hm hu)) ?_ ?_
  · simp only [h0]
  · simp only [h1]

lemma arc_between {F : ℝ → Sph} (hF : Arc F) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hab : a < b) :
    (Curve.ofFun F).between (F a) (F b) = Curve.ofFun fun s => F (a + (b-a)*s) := by
  obtain ⟨τ, h⟩ := hF.clock
  show (Curve.ofFun F).part _ _ = _
  rw [h.firstTime_point hF ha, h.firstTime_point hF hb]
  exact h.part hF ha hb hab

/-! ### The two half axes -/

/-- `false`: the positive axis. `true`: the negative one. -/
def sgn (j : Bool) : ℝ := if j then -1 else 1

def Fp (j : Bool) : ℝ → Sph :=
  if j then fun u => mirror (N78Ray.gp u) else N78Ray.gp

lemma mirror_pt_real (x : ℝ) : mirror (pt (x:ℂ)) = pt ((-x : ℝ) : ℂ) := by
  change pt (-(star (x:ℂ))) = _
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

lemma Fp_of (j : Bool) {u : ℝ} (hu : u < 1) : Fp j u = pt ((sgn j * (4*u/(1-u)) : ℝ) : ℂ) := by
  cases j
  · simp [Fp, sgn, N78Ray.gp, hu]
  · have : Fp true u = mirror (N78Ray.gp u) := rfl
    rw [this, N78Ray.gp, if_pos hu, mirror_pt_real]
    simp [sgn]

lemma Fp_one (j : Bool) : Fp j 1 = pole := by
  have h : N78Ray.gp 1 = pole := by simp [N78Ray.gp]
  cases j
  · exact h
  · show mirror (N78Ray.gp 1) = pole
    rw [h]
    rfl

lemma arc_Fp (j : Bool) : Arc (Fp j) := by
  have hc : ContinuousOn N78Ray.gp (Icc 0 1) := N78Ray.continuousOn_gp
  have hi : InjOn N78Ray.gp (Icc 0 1) := N78Ray.injOn_gp
  cases j
  · exact ⟨hc, hi⟩
  · refine ⟨N3_2.continuous_mirror.comp_continuousOn hc, fun a ha b hb e => hi ha hb ?_⟩
    exact Function.LeftInverse.injective N1_1.mirror_mirror e

/-- The distance at which the path passes the value of the parameter `u`. -/
lemma dist_lt {u p : ℝ} (hu : u < p) (hp : p < 1) : 4*u/(1-u) < 4*p/(1-p) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma dist_nonneg' {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) : 0 ≤ 4*u/(1-u) :=
  div_nonneg (by linarith) (by linarith)

/-! ### The slit map on the real axis, and the outer region -/

lemma h_formula {u : ℂ} (hu : ‖u‖ ≤ 1) (h0 : u ≠ 0) : S0.h u = pt ((1+u)^2 / u) := by
  show N78Ray.ray.inv 0 (pt u) = _
  rw [N78Ray.inv_ray, N78Ray.hm_of (mem_closedBall_zero_iff.2 hu) h0]
  simp

lemma h_real {r : ℝ} (hr : |r| ≤ 1) (h0 : r ≠ 0) : S0.h (r:ℂ) = pt ((2 + r + r⁻¹ : ℝ) : ℂ) := by
  have h0' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  rw [h_formula (by rwa [Complex.norm_real, Real.norm_eq_abs]) h0']
  congr 1
  push_cast
  field_simp
  ring

lemma h_cis (θ : ℝ) {r : ℝ} (hr : r = 1) :
    S0.h ((r:ℂ) * cis θ) = pt ((4 * Real.cos (θ/2)^2 : ℝ) : ℂ) := by
  subst hr
  rw [Complex.ofReal_one, one_mul]
  have h0 : cis θ ≠ 0 := Complex.exp_ne_zero _
  rw [h_formula (norm_cis' θ).le h0]
  congr 1
  have h1 : cis θ + (cis θ)⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    unfold cis
    rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, ← neg_mul]
    push_cast
    ring
  have h2 : (1 + cis θ)^2 / cis θ = 2 + (cis θ + (cis θ)⁻¹) := by
    field_simp
    ring
  have h3 : 4 * Real.cos (θ/2)^2 = 2 + 2 * Real.cos θ := by
    have h4 := Real.cos_sq (θ/2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h4
    rw [h4]; ring
  rw [h2, h1, h3]
  push_cast
  ring

/-- The open interval `(-1/2, 9/2)` of the real axis lies in the outer region. -/
lemma real_mem_Ω {x : ℝ} (h1 : -(1/2) < x) (h2 : x < 9/2) : pt (x:ℂ) ∈ S0.Ω := by
  rintro ⟨u, hu, e⟩
  have hun : ‖u‖ ≤ 1/2 := mem_closedBall_zero_iff.1 hu
  have h0 : u ≠ 0 := by
    rintro rfl
    have : S0.h 0 = pole := S0.pole
    rw [this] at e
    exact pt_ne_pole' _ e.symm
  rw [h_formula (hun.trans (by norm_num)) h0, N78Ray.pt_inj, div_eq_iff h0] at e
  have him : u.im = 0 := by
    have hre := congrArg Complex.re e
    have hi := congrArg Complex.im e
    simp [pow_two, Complex.mul_re, Complex.mul_im] at hre hi
    have hsq : u.re^2 + u.im^2 ≤ 1/4 := by
      have := mul_self_le_mul_self (norm_nonneg u) hun
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply] at this
      nlinarith
    by_contra hne
    have hx : x = 2*(1 + u.re) := by
      apply mul_right_cancel₀ hne
      nlinarith
    rw [hx] at hre
    nlinarith [mul_self_pos.2 hne]
  have hur : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hr0 : u.re ≠ 0 := fun h => h0 (by rw [hur, h, Complex.ofReal_zero])
  have hra : |u.re| ≤ 1/2 := (Complex.abs_re_le_norm u).trans hun
  rw [hur] at e
  have e' : (1 + u.re)^2 = x * u.re := by exact_mod_cast e
  rcases hr0.lt_or_gt with h | h
  · have : -(1/2) ≤ u.re := by linarith [(abs_le.1 hra).1]
    nlinarith
  · have : u.re ≤ 1/2 := by linarith [(abs_le.1 hra).2]
    nlinarith
where
  pt_ne_pole' (a : ℂ) (h : pt a = pole) : False := N78Ray.pt_ne_pole a h

/-- The parameter at which the path `j` leaves the outer region. -/
def qp (j : Bool) : ℝ := if j then 1/9 else 9/17

/-- The parameter of the point at which the piece inside begins. -/
def pp (j : Bool) : ℝ := if j then 0 else 1/2

lemma h_half (j : Bool) : S0.h ((sgn j * (1/2) : ℝ) : ℂ) = Fp j (qp j) := by
  have h1 : qp j < 1 := by cases j <;> norm_num [qp]
  rw [Fp_of j h1, h_real (by cases j <;> norm_num [sgn, abs_le])
    (by cases j <;> norm_num [sgn])]
  congr 2
  cases j <;> norm_num [sgn, qp]

lemma h_one (j : Bool) : S0.h ((sgn j : ℝ) : ℂ) = Fp j (pp j) := by
  have h1 : pp j < 1 := by cases j <;> norm_num [pp]
  rw [Fp_of j h1, h_real (by cases j <;> norm_num [sgn]) (by cases j <;> norm_num [sgn])]
  congr 2
  cases j <;> norm_num [sgn, pp]

lemma Fp_mem_Ω (j : Bool) {u : ℝ} (hu : 0 ≤ u) (hq : u < qp j) : Fp j u ∈ S0.Ω := by
  have hq1 : qp j < 1 := by cases j <;> norm_num [qp]
  rw [Fp_of j (hq.trans hq1)]
  have h1 := dist_lt hq hq1
  have h2 := dist_nonneg' hu (hq.trans hq1)
  cases j
  · have h3 : 4*qp false/(1-qp false) = 9/2 := by norm_num [qp]
    refine real_mem_Ω ?_ ?_ <;> simp only [sgn, Bool.false_eq_true, if_false, one_mul] <;> linarith
  · have h3 : 4*qp true/(1-qp true) = 1/2 := by norm_num [qp]
    refine real_mem_Ω ?_ ?_ <;> simp only [sgn, if_true, neg_one_mul] <;> linarith

lemma Fp_frontier (j : Bool) : Fp j (qp j) ∈ frontier S0.Ω := by
  have hq : (0:ℝ) < qp j := by cases j <;> norm_num [qp]
  have hq1 : qp j < 1 := by cases j <;> norm_num [qp]
  rw [S0.isOpen_Ω.frontier_eq]
  refine ⟨?_, fun h => h ?_⟩
  · have hc : ContinuousWithinAt (Fp j) (Ico 0 (qp j)) (qp j) :=
      ((arc_Fp j).cont (qp j) ⟨hq.le, hq1.le⟩).mono
        fun u hu => ⟨hu.1, hu.2.le.trans hq1.le⟩
    have hcl : qp j ∈ closure (Ico 0 (qp j)) := by
      rw [closure_Ico hq.ne]
      exact right_mem_Icc.2 hq.le
    have hsub : Fp j '' Ico 0 (qp j) ⊆ closure S0.Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact subset_closure (Fp_mem_Ω j hu.1 hu.2)
    exact closure_minimal hsub isClosed_closure (hc.mem_closure_image hcl)
  · rw [← h_half j]
    refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases j <;> norm_num [sgn, abs_le]

/-! ### The edge angle of the member cut -/

lemma c0_eq : c0 = cis drv := by
  have h := Complex.norm_mul_exp_arg_mul_I c0
  rw [c0_spec.1, Complex.ofReal_one, one_mul] at h
  have e : drv = Complex.arg c0 := by
    show Complex.arg c0 - N78Ray.ray.w 0 = _
    rw [N78Ray.w_ray, sub_zero]
  rw [e]
  exact h.symm

lemma c0_div (y : ℝ) : c0 / cis y = cis (drv - y) := by
  rw [c0_eq]
  unfold cis
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma cis_edgeAngle (y : ℝ) : cis (cut.edgeAngle y) = G (S0.γ (cis (drv - y))) := by
  have hI := cut_marked
  have hspec := diskLift_spec cut hI
  obtain ⟨L, hL⟩ := AnnularCut.exists_edge_limit cut hI y
  have hne : (𝓝[cut.openStrip] ((cut.modulus : ℂ) + y * Complex.I)).NeBot := strip_neBot y
  have hm : cut.map = Fm c0 := map_eq drv
  have h1 : Tendsto cut.diskLog (𝓝[cut.openStrip] ((cut.modulus : ℂ) + y * Complex.I))
      (𝓝 (G (S0.γ (c0 / cis y)))) := by
    have h := Fm_tendsto drv c0_spec.1 y
    rw [← hm] at h
    exact h
  have h2 : Tendsto cut.diskLog (𝓝[cut.openStrip] ((cut.modulus : ℂ) + y * Complex.I))
      (𝓝 (Complex.exp L)) := by
    refine ((Complex.continuous_exp.tendsto L).comp hL).congr' ?_
    exact eventually_nhdsWithin_of_forall fun w hw => hspec.2.1 w hw
  have h3 : Complex.exp L = G (S0.γ (c0 / cis y)) := tendsto_nhds_unique h2 h1
  have h4 : cut.edgeAngle y = L.im := by
    unfold AnnularCut.edgeAngle
    rw [hL.limUnder_eq]
  rw [c0_div] at h3
  have h5 : ‖G (S0.γ (cis (drv - y)))‖ = 1 := by
    have h6 : S0.γ (cis (drv - y)) ∈ H '' sphere 0 1 := by
      rw [H_spec.2.2.2.2.2.2]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_cis' _))
    obtain ⟨s, hs, e⟩ := h6
    rw [← e, G_H (sphere_subset_closedBall hs)]
    exact mem_sphere_zero_iff_norm.1 hs
  have h7 : L.re = 0 := by
    rw [← h3, Complex.norm_exp] at h5
    exact (Real.exp_eq_one_iff _).1 h5
  rw [h4, ← h3]
  unfold cis
  congr 1
  apply Complex.ext <;> simp [h7]

lemma cis_edgeAngle_inj {y z : ℝ} (h : cis (cut.edgeAngle y) = cis (cut.edgeAngle z)) :
    cis (drv - y) = cis (drv - z) := by
  rw [cis_edgeAngle, cis_edgeAngle] at h
  have hmem : ∀ a : ℝ, S0.γ (cis a) ∈ H '' sphere 0 1 := fun a => by
    rw [H_spec.2.2.2.2.2.2]
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_cis' _))
  obtain ⟨s, hs, es⟩ := hmem (drv - y)
  obtain ⟨t, ht, et⟩ := hmem (drv - z)
  rw [← es, ← et, G_H (sphere_subset_closedBall hs), G_H (sphere_subset_closedBall ht)] at h
  exact S0.injOn_γ (mem_sphere_zero_iff_norm.2 (norm_cis' _))
    (mem_sphere_zero_iff_norm.2 (norm_cis' _)) (by rw [← es, ← et, h])

/-- The height of the path `j` in the strip. -/
def dj (j : Bool) : ℝ := if j then drv + π else drv

def ej (j : Bool) : ℝ := cut.edgeAngle (dj j)

lemma ej_gap : ej true - ej false ∈ Ioo 0 (2*π) := by
  have hI := cut_marked
  have hπ := Real.pi_pos
  have hmono := AnnularCut.edgeAngle_mono cut hI
  have hlt : ej false < ej true := hmono (show drv < drv + π by linarith)
  refine ⟨sub_pos.2 hlt, not_le.1 fun hge => ?_⟩
  have h0 : ej false = cut.edgeAngle drv := rfl
  have h1 : ej true = cut.edgeAngle (drv + π) := rfl
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show drv ≤ drv + π by linarith)
    (AnnularCut.edgeAngle_continuous cut hI).continuousOn
    (show ej false + 2*π ∈ Icc (cut.edgeAngle drv) (cut.edgeAngle (drv + π)) from
      ⟨by linarith, by linarith⟩)
  have h2 : cis (cut.edgeAngle y) = cis (cut.edgeAngle drv) := by
    rw [e, h0]
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have : Complex.exp (((2*π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  have h3 := cis_edgeAngle_inj h2
  rw [sub_self] at h3
  have h4 : cis (drv - y) = 1 := by rw [h3]; simp [cis]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  have h5 : drv - y = n * (2*π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h6 : n = 0 := by
    have a : (-1:ℝ) < n := by nlinarith [hy.2]
    have b : (n:ℝ) < 1 := by nlinarith [hy.1]
    have a' : (-1:ℤ) < n := by exact_mod_cast a
    have b' : n < (1:ℤ) := by exact_mod_cast b
    omega
  rw [h6] at h5
  have h7 : y = drv := by
    rw [Int.cast_zero, zero_mul] at h5
    linarith
  rw [h7, h0] at e
  linarith

/-! ### The outer datum: receivers and jumps -/

lemma exists_notMultiple {a b : ℝ} (hab : a < b) : ∃ τ ∈ Ioo a b, Int.fract (τ/(2*π)) ≠ 0 := by
  have hπ := Real.pi_gt_three
  set m := (a+b)/2 with hm
  by_cases h : Int.fract (m/(2*π)) = 0
  · set d := min (b - m) 1 / 2 with hd
    have hd0 : 0 < d := by
      have : 0 < min (b - m) 1 := lt_min (by rw [hm]; linarith) one_pos
      positivity
    have hdb : d < b - m := by
      have := min_le_left (b - m) 1
      linarith
    have hd1 : d ≤ 1/2 := by
      have := min_le_right (b - m) 1
      linarith
    refine ⟨m + d, ⟨by linarith, by linarith⟩, ?_⟩
    have h1 : d/(2*π) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 : Int.fract ((m+d)/(2*π)) = d/(2*π) := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, m/(2*π) = k := ⟨⌊m/(2*π)⌋, by
        have := Int.floor_add_fract (m/(2*π))
        rw [h, add_zero] at this
        exact this.symm⟩
      rw [add_div, hk, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by positivity, h1⟩]
    rw [h2]
    positivity
  · exact ⟨m, ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩, h⟩

lemma floor_shift {u t : ℝ} (hu : u ∈ Ico (0:ℝ) (2*π)) (ht : t ∈ Ico (0:ℝ) (2*π)) :
    ⌊(u - t)/(2*π)⌋ = if t ≤ u then 0 else -1 := by
  have h2 : (0:ℝ) < 2*π := by positivity
  split_ifs with h
  · rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
    push_cast
    exact ⟨by linarith, by linarith [hu.2, ht.1]⟩
  · rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
    push_cast
    exact ⟨by linarith [hu.1, ht.2], by linarith⟩

lemma floor_val {x : ℝ} {k : ℤ} (h1 : k*(2*π) ≤ x) (h2 : x < (k+1)*(2*π)) :
    ⌊x/(2*π)⌋ = k := by
  have h : (0:ℝ) < 2*π := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff₀ h]
  exact ⟨h1, h2⟩

/-- A step function which drops by `p.r` over one turn and takes the value `c` round `e0` and
`c - p.d` round `e1`. -/
lemma exists_jumps (p : PairParameters) (c : ℝ) {e0 e1 : ℝ} (h : e1 - e0 ∈ Ioo 0 (2*π)) :
    ∃ δ > 0, δ ≤ (e1-e0)/3 ∧ δ ≤ (2*π - (e1-e0))/3 ∧ ∃ J : Marks,
      (J.map Prod.fst).Pairwise (· < ·) ∧ (∀ m ∈ J, m.1 ∈ Ico 0 fullTurn) ∧
      ∀ M : OuterObservation, M.jumps = J →
        (∀ x ∈ Ioo (e0-δ) (e0+δ), M.height p x = c) ∧
        ∀ x ∈ Ioo (e1-δ) (e1+δ), M.height p x = c - p.d := by
  have hπ := Real.pi_pos
  have h2 : (0:ℝ) < 2*π := by positivity
  set δ := min (e1-e0) (2*π - (e1-e0)) / 3 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min (e1-e0) (2*π - (e1-e0)) := lt_min h.1 (by linarith [h.2])
    positivity
  have hδ1 : δ ≤ (e1-e0)/3 := by
    have := min_le_left (e1-e0) (2*π - (e1-e0))
    linarith
  have hδ2 : δ ≤ (2*π - (e1-e0))/3 := by
    have := min_le_right (e1-e0) (2*π - (e1-e0))
    linarith
  obtain ⟨τ1, h1, f1⟩ := exists_notMultiple (show e0 + δ < e1 - δ by linarith)
  obtain ⟨τ2, h3, f2⟩ := exists_notMultiple (show e1 + δ < e0 + 2*π - δ by linarith)
  set n1 := ⌊τ1/(2*π)⌋ with hn1
  set n2 := ⌊τ2/(2*π)⌋ with hn2
  set t1 := 2*π*Int.fract (τ1/(2*π)) with ht1
  set t2 := 2*π*Int.fract (τ2/(2*π)) with ht2
  have e1' : τ1 = t1 + n1*(2*π) := by
    have h4 := Int.fract_add_floor (τ1/(2*π))
    rw [← hn1, eq_div_iff h2.ne'] at h4
    rw [ht1]; linear_combination -h4
  have e2' : τ2 = t2 + n2*(2*π) := by
    have h4 := Int.fract_add_floor (τ2/(2*π))
    rw [← hn2, eq_div_iff h2.ne'] at h4
    rw [ht2]; linear_combination -h4
  have m1 : t1 ∈ Ioo 0 (2*π) := by
    refine ⟨mul_pos h2 (lt_of_le_of_ne (Int.fract_nonneg _) f1.symm), ?_⟩
    exact mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)
  have m2 : t2 ∈ Ioo 0 (2*π) := by
    refine ⟨mul_pos h2 (lt_of_le_of_ne (Int.fract_nonneg _) f2.symm), ?_⟩
    exact mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)
  have hne : t1 ≠ t2 := by
    intro e
    have h4 : τ2 - τ1 = ((n2 - n1 : ℤ) : ℝ) * (2*π) := by
      rw [e1', e2', e]; push_cast; ring
    have h5 : 0 < τ2 - τ1 := by linarith [h1.2, h3.1]
    have h6 : τ2 - τ1 < 2*π := by linarith [h1.1, h3.2]
    rw [h4] at h5 h6
    have a : (0:ℝ) < ((n2 - n1 : ℤ) : ℝ) := (mul_pos_iff_of_pos_right h2).1 h5
    have b : ((n2 - n1 : ℤ) : ℝ) < 1 := (mul_lt_iff_lt_one_left h2).1 h6
    have a' : (0:ℤ) < n2 - n1 := by exact_mod_cast a
    have b' : n2 - n1 < (1:ℤ) := by exact_mod_cast b
    omega
  set base := c + p.d*n1 + (p.r-p.d)*n2 with hbase
  set J : Marks := if t1 < t2 then [(0, base), (t1, -p.d), (t2, -(p.r-p.d))]
    else [(0, base), (t2, -(p.r-p.d)), (t1, -p.d)] with hJ
  -- the step function
  set g : ℝ → ℝ := fun x => c - p.d*((⌊(x-τ1)/(2*π)⌋ : ℝ) + 1)
    - (p.r-p.d)*((⌊(x-τ2)/(2*π)⌋ : ℝ) + 1) with hg
  have hfl : ∀ (u t τ : ℝ) (n : ℤ), τ = t + n*(2*π) →
      ⌊(u-τ)/(2*π)⌋ = ⌊(u-t)/(2*π)⌋ - n := by
    intro u t τ n e
    have : (u-τ)/(2*π) = (u-t)/(2*π) - n := by
      rw [e]; field_simp; ring
    rw [this, Int.floor_sub_intCast]
  have hheight : ∀ M : OuterObservation, M.jumps = J → ∀ x, M.height p x = g x := by
    intro M hM x
    set k := ⌊x/fullTurn⌋ with hk
    set u := x - fullTurn*k with hu
    have hu' : u ∈ Ico (0:ℝ) (2*π) := by
      have e : u = 2*π * Int.fract (x/(2*π)) := by
        rw [hu, hk, Int.fract]; unfold fullTurn; field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _),
        mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    have hv : M.boundary.value u
        = base + (if t1 ≤ u then -p.d else 0) + (if t2 ≤ u then -(p.r-p.d) else 0) := by
      show (M.jumps.map fun m => if m.1 ≤ u then m.2 else 0).sum = _
      rw [hM, hJ]
      split_ifs <;> simp [hu'.1] <;> split_ifs <;> ring
    have hgu : M.boundary.value u = g u := by
      rw [hv, hg]
      simp only
      rw [hfl u t1 τ1 n1 e1', hfl u t2 τ2 n2 e2', floor_shift hu' ⟨m1.1.le, m1.2⟩,
        floor_shift hu' ⟨m2.1.le, m2.2⟩, hbase]
      split_ifs <;> push_cast <;> ring
    have hper : g x = g u - k*p.r := by
      have e : ∀ τ : ℝ, ⌊(x-τ)/(2*π)⌋ = ⌊(u-τ)/(2*π)⌋ + k := by
        intro τ
        have : (x-τ)/(2*π) = (u-τ)/(2*π) + k := by
          rw [hu]; unfold fullTurn; field_simp; ring
        rw [this, Int.floor_add_intCast]
      simp only [hg]
      rw [e τ1, e τ2]
      push_cast; ring
    show M.boundary.value u - k*p.r = g x
    rw [hgu, hper]
  have hτ : τ1 < τ2 := by linarith [h1.2, h3.1]
  refine ⟨δ, hδ0, hδ1, hδ2, J, ?_, ?_, fun M hM => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [hJ]
    split_ifs with hlt
    · simp [m1.1, m2.1, hlt]
    · have : t2 < t1 := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      simp [m1.1, m2.1, this]
  · intro m hm
    have h0 : (0:ℝ) ∈ Ico 0 fullTurn := ⟨le_rfl, h2⟩
    have a1 : t1 ∈ Ico 0 fullTurn := ⟨m1.1.le, m1.2⟩
    have a2 : t2 ∈ Ico 0 fullTurn := ⟨m2.1.le, m2.2⟩
    rw [hJ] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl <;> assumption
  · have a : ⌊(x-τ1)/(2*π)⌋ = -1 := floor_val
      (by push_cast; linarith [hx.1, h1.2, h3.1, h3.2])
      (by push_cast; linarith [hx.2, h1.1])
    have b : ⌊(x-τ2)/(2*π)⌋ = -1 := floor_val
      (by push_cast; linarith [hx.1, h3.2])
      (by push_cast; linarith [hx.2, h1.1, h1.2, h3.1])
    rw [hheight M hM, hg]
    simp only [a, b]
    push_cast; ring
  · have a : ⌊(x-τ1)/(2*π)⌋ = 0 := floor_val
      (by push_cast; linarith [hx.1, h1.2])
      (by push_cast; linarith [hx.2, h3.1, h3.2, h1.1])
    have b : ⌊(x-τ2)/(2*π)⌋ = -1 := floor_val
      (by push_cast; linarith [hx.1, h1.1, h1.2, h3.2])
      (by push_cast; linarith [hx.2, h3.1])
    rw [hheight M hM, hg]
    simp only [a, b]
    push_cast; ring

/-! ### The crossing paths and their passages -/

/-- The horizontal segment of the strip at the height `dj j`. -/
lemma line_re (x y : ℝ) : ((x:ℂ) + (y:ℂ) * Complex.I).re = x := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

def Xf (j : Bool) (s : ℝ) : Sph := pt (((Real.log 2 * s : ℝ) : ℂ) + (dj j) * Complex.I)

lemma arc_Xf (j : Bool) : Arc (Xf j) := by
  refine ⟨(OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).add continuous_const)).continuousOn,
    fun a _ b _ e => ?_⟩
  have h := congrArg Complex.re (N78Ray.pt_inj.1 e)
  have h' : Real.log 2 * a = Real.log 2 * b := by rwa [line_re, line_re] at h
  exact mul_left_cancel₀ log2.ne' h'

/-- A passage along a whole horizontal line is below every higher one. -/
lemma lower_of_lines {a b : Passage} {ha hb : ℝ} (h : ha < hb)
    (Ha : range a.pos = {z : ℂ | z.im = ha}) (Hb : range b.pos = {z : ℂ | z.im = hb}) :
    a.lower b := by
  have side : ∀ (c : Passage) (k : ℝ), range c.pos = {z : ℂ | z.im = k} →
      c.above = {z : ℂ | k < z.im} ∧ c.below = {z : ℂ | z.im < k} := by
    intro c k hc
    have hcompl : (range c.pos)ᶜ = {z : ℂ | z.im ≠ k} := by rw [hc]; rfl
    have key : ∀ (S T : Set ℂ) (w : ℂ), IsPreconnected S → w ∈ S → S ⊆ {z : ℂ | z.im ≠ k} →
        (∀ z : ℂ, z ∈ connectedComponentIn {z : ℂ | z.im ≠ k} w → z ∈ T) → T = S →
        connectedComponentIn {z : ℂ | z.im ≠ k} w = S := by
      intro S T w hS hw hsub hT e
      exact Subset.antisymm (fun z hz => e ▸ hT z hz) (hS.subset_connectedComponentIn hw hsub)
    have up : ∀ y : ℝ, k < y →
        connectedComponentIn (range c.pos)ᶜ (y*Complex.I) = {z : ℂ | k < z.im} := by
      intro y hy
      have hw : ((y:ℂ)*Complex.I).im = y := by simp
      rw [hcompl]
      refine key _ _ _ (convex_halfSpace_im_gt k).isPreconnected (show k < _ by rw [hw]; exact hy)
        (fun z hz => ne_of_gt hz) (fun z hz => ?_) rfl
      have hmem : y*Complex.I ∈ {z : ℂ | z.im ≠ k} := show _ ≠ k by rw [hw]; exact hy.ne'
      have h1 := isPreconnected_connectedComponentIn.image _ Complex.continuous_im.continuousOn
        (s := connectedComponentIn {z : ℂ | z.im ≠ k} (y*Complex.I))
      show k < z.im
      by_contra hle
      have h2 : k ∈ Complex.im '' connectedComponentIn {z : ℂ | z.im ≠ k} (y*Complex.I) :=
        h1.ordConnected.out (mem_image_of_mem _ hz)
          (mem_image_of_mem _ (mem_connectedComponentIn hmem))
          ⟨not_lt.1 hle, by rw [hw]; exact hy.le⟩
      obtain ⟨v, hv, e⟩ := h2
      exact connectedComponentIn_subset _ _ hv e
    have down : ∀ y : ℝ, y < k →
        connectedComponentIn (range c.pos)ᶜ (y*Complex.I) = {z : ℂ | z.im < k} := by
      intro y hy
      have hw : ((y:ℂ)*Complex.I).im = y := by simp
      rw [hcompl]
      refine key _ _ _ (convex_halfSpace_im_lt k).isPreconnected (show _ < k by rw [hw]; exact hy)
        (fun z hz => ne_of_lt hz) (fun z hz => ?_) rfl
      have hmem : y*Complex.I ∈ {z : ℂ | z.im ≠ k} := show _ ≠ k by rw [hw]; exact hy.ne
      have h1 := isPreconnected_connectedComponentIn.image _ Complex.continuous_im.continuousOn
        (s := connectedComponentIn {z : ℂ | z.im ≠ k} (y*Complex.I))
      show z.im < k
      by_contra hle
      have h2 : k ∈ Complex.im '' connectedComponentIn {z : ℂ | z.im ≠ k} (y*Complex.I) :=
        h1.ordConnected.out (mem_image_of_mem _ (mem_connectedComponentIn hmem))
          (mem_image_of_mem _ hz) ⟨by rw [hw]; exact hy.le, not_lt.1 hle⟩
      obtain ⟨v, hv, e⟩ := h2
      exact connectedComponentIn_subset _ _ hv e
    constructor
    · ext z
      constructor
      · intro hz
        obtain ⟨y, h1, h2⟩ := (hz.and (eventually_gt_atTop k)).exists
        rwa [up y h2] at h1
      · intro hz
        filter_upwards [eventually_gt_atTop k] with y hy
        rw [up y hy]; exact hz
    · ext z
      constructor
      · intro hz
        obtain ⟨y, h1, h2⟩ := (hz.and (eventually_lt_atBot k)).exists
        rwa [down y h2] at h1
      · intro hz
        filter_upwards [eventually_lt_atBot k] with y hy
        rw [down y hy]; exact hz
  obtain ⟨a1, a2⟩ := side a ha Ha
  obtain ⟨b1, b2⟩ := side b hb Hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a2, b2]
    exact fun z hz => lt_trans hz h
  · rw [b1, a1]
    exact fun z hz => lt_trans h hz
  · rw [Ha, b2]
    intro z hz
    have : {z : ℂ | z.im < hb} = Complex.im ⁻¹' Iio hb := rfl
    rw [this, Complex.closure_preimage_im]
    have hz' : z.im = ha := hz
    exact subset_closure (show z.im < hb by rw [hz']; exact h)
  · rw [Hb, a1]
    intro z hz
    have : {z : ℂ | ha < z.im} = Complex.im ⁻¹' Ioi ha := rfl
    rw [this, Complex.closure_preimage_im]
    have hz' : z.im = hb := hz
    exact subset_closure (show ha < z.im by rw [hz']; exact h)

/-- Passages along horizontal lines of different heights share no piece. -/
lemma not_shared_of_lines {a b : Passage} {ha hb : ℝ} (h : ha ≠ hb)
    (ca : Continuous a.pos) (cb : Continuous b.pos)
    (Ha : ∀ t, (a.pos t).im = ha) (Hb : ∀ t, (b.pos t).im = hb) : ¬ a.sharedAny b := by
  rintro ⟨s, -, u, -, t, -, v, -, -, -, e⟩
  have tr : ∀ (c : Passage) (x y : ℝ), Continuous c.pos →
      (c.piece x y).trace = (fun r => pt (c.pos (x+(y-x)*r))) '' unitInterval := by
    intro c x y hc
    exact N5_2.trace_ofFun (OnePoint.continuous_coe.comp
      (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have h0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : pt (a.pos (s+(u-s)*0)) ∈ (a.piece s u).trace := by
    rw [tr a s u ca]; exact mem_image_of_mem _ h0
  rw [e, tr b t v cb] at h1
  obtain ⟨r, -, hr⟩ := h1
  have h2 := congrArg Complex.im (N78Ray.pt_inj.1 hr)
  rw [Ha, Hb] at h2
  exact h h2.symm

/-- The extended line of the crossing path `j` runs once along its whole horizontal line. -/
lemma extended_line (j : Bool) (I : AnnularCut) :
    let a := I.extendedLine (Curve.ofFun (Xf j))
    Continuous a.pos ∧ range a.pos = {z : ℂ | z.im = dj j} := by
  intro a
  have hF := arc_Xf j
  obtain ⟨τ, h⟩ := hF.clock
  obtain ⟨σ, hc, hm, -, h0, h1, -, hr⟩ := clock_inverse h hF
  set m := Real.log 2 with hml
  set f : ℝ → ℝ := fun t => if t < 0 then t else if t ≤ 1 then m * σ t else m + (t - 1) with hf
  have hs : (Curve.ofFun (Xf j)).start = pt (0 + (dj j) * Complex.I) := by
    rw [h.start]; unfold Xf; rw [mul_zero, Complex.ofReal_zero]
  have hfin : (Curve.ofFun (Xf j)).finish = pt ((m:ℂ) + (dj j) * Complex.I) := by
    rw [h.finish]; unfold Xf; rw [mul_one]
  have hpos : ∀ t, a.pos t = (f t : ℂ) + (dj j) * Complex.I := by
    intro t
    show (if t < 0 then value (Curve.ofFun (Xf j)).start + (t:ℂ)
      else if t ≤ 1 then value ((Curve.ofFun (Xf j)).run t)
      else value (Curve.ofFun (Xf j)).finish + ((t-1 : ℝ) : ℂ)) = _
    simp only [hf]
    split_ifs with c1 c2
    · rw [hs]
      show (0 + (dj j) * Complex.I) + (t:ℂ) = _
      ring
    · rw [hr t ⟨not_lt.1 c1, c2⟩]
      rfl
    · rw [hfin]
      show ((m:ℂ) + (dj j) * Complex.I) + ((t-1 : ℝ) : ℂ) = _
      push_cast; ring
  have hfc : Continuous f := by
    have hcf : ContinuousOn f (Icc 0 1) := by
      refine ((continuousOn_const (c := m)).mul hc).congr fun t ht => ?_
      simp only [hf, if_neg (not_lt.2 ht.1), if_pos ht.2, Pi.mul_apply]
    set pr : ℝ → ℝ := fun t => (projIcc (0:ℝ) 1 zero_le_one t : ℝ) with hpr
    have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
    have hσ' : Continuous fun t => m * σ (pr t) :=
      continuous_const.mul (hc.comp_continuous hprc fun t => (projIcc (0:ℝ) 1 zero_le_one t).2)
    have e : f = fun t => min t 0 + m * σ (pr t) + max (t-1) 0 := by
      funext t
      simp only [hf, hpr]
      split_ifs with c1 c2
      · rw [projIcc_of_le_left _ c1.le, min_eq_left c1.le, max_eq_right (by linarith)]
        simp [h0]
      · rw [projIcc_of_mem _ ⟨not_lt.1 c1, c2⟩, min_eq_right (not_lt.1 c1),
          max_eq_right (by linarith)]
        show m * σ t = 0 + m * σ t + 0
        ring
      · have c3 : 1 ≤ t := (not_le.1 c2).le
        rw [projIcc_of_right_le _ c3, min_eq_right (not_lt.1 c1), max_eq_left (by linarith)]
        simp [h1]
    rw [e]
    exact ((continuous_id.min continuous_const).add hσ').add
      ((continuous_id.sub continuous_const).max continuous_const)
  have hfs : Function.Surjective f := by
    refine hfc.surjective ?_ ?_
    · refine (tendsto_atTop_add_const_left atTop (m-1) tendsto_id).congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      simp only [hf, if_neg (not_lt.2 (zero_le_one.trans ht.le)), if_neg (not_le.2 ht), id]
      ring
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
      simp only [hf, if_pos ht, id]
  have e : a.pos = fun t => (f t : ℂ) + (dj j) * Complex.I := funext hpos
  refine ⟨?_, ?_⟩
  · rw [e]
    exact (Complex.continuous_ofReal.comp hfc).add continuous_const
  · rw [e]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      show ((f t : ℂ) + (dj j) * Complex.I).im = dj j
      simp
    · intro hz
      obtain ⟨t, ht⟩ := hfs z.re
      refine ⟨t, ?_⟩
      have hz' : z.im = dj j := hz
      show (f t : ℂ) + (dj j) * Complex.I = z
      rw [ht, ← hz']
      exact Complex.re_add_im z

/-! ### The trial -/

lemma log_point (x y : ℝ) (hx : x ∈ Icc 0 (Real.log 2)) :
    cut.logPoint ((x:ℂ) + y * Complex.I) = S0.h ((Real.exp (-x) : ℂ) * cis (drv - y)) := by
  have hm : cut.map = Fm c0 := map_eq drv
  have he : Complex.exp (((x:ℂ) + y * Complex.I) - (Real.log 2 : ℂ))
      = ((Real.exp x / 2 : ℝ) : ℂ) * cis y := by
    rw [show ((x:ℂ) + y * Complex.I) - (Real.log 2 : ℂ)
      = ((x - Real.log 2 : ℝ) : ℂ) + y * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log two_pos]
    rfl
  have hmem : ((Real.exp x / 2 : ℝ) : ℂ) * cis y ∈ cA := by
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx.1
    have h2 : Real.exp x ≤ 2 := by
      rw [← Real.exp_log two_pos]
      exact Real.exp_le_exp.2 hx.2
    show 1/2 ≤ ‖_‖ ∧ ‖_‖ ≤ 1
    rw [norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor <;> linarith
  show cut.map (pt (Complex.exp (((x:ℂ) + y * Complex.I) - (Real.log 2 : ℂ)))) = _
  rw [he, hm, Fm_pt hmem, ← c0_div]
  congr 1
  have h1 : cis y ≠ 0 := Complex.exp_ne_zero _
  have h2 : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne'
  rw [Real.exp_neg]
  push_cast
  field_simp

/-- The images of the crossing segment. -/
def Gf (j : Bool) (s : ℝ) : Sph := S0.h ((sgn j * Real.exp (-(Real.log 2 * s)) : ℝ) : ℂ)

lemma exp_range {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Real.exp (-(Real.log 2 * s)) ∈ Icc (1/2 : ℝ) 1 := by
  have h := log2
  constructor
  · have : Real.exp (-Real.log 2) = 1/2 := by
      rw [Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div]
    rw [← this, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_of_le_one_right h.le hs.2
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg h.le hs.1

lemma Gf_pt (j : Bool) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Gf j s = pt ((2 + sgn j * (Real.exp (-(Real.log 2 * s))
      + (Real.exp (-(Real.log 2 * s)))⁻¹) : ℝ) : ℂ) := by
  set r := Real.exp (-(Real.log 2 * s)) with hr
  have h := exp_range hs
  rw [← hr] at h
  have r0 : (0:ℝ) < r := lt_of_lt_of_le (by norm_num) h.1
  unfold Gf
  rw [← hr, h_real]
  · cases j
    · simp only [sgn, Bool.false_eq_true, if_false, one_mul]
      congr 2; ring
    · simp only [sgn, if_true, neg_one_mul]
      congr 2; rw [inv_neg]; ring
  · cases j
    · simp only [sgn, Bool.false_eq_true, if_false, one_mul, abs_of_pos r0]; exact h.2
    · simp only [sgn, if_true, neg_one_mul, abs_neg, abs_of_pos r0]; exact h.2
  · cases j
    · simpa [sgn] using r0.ne'
    · simpa [sgn] using r0.ne'

lemma arc_Gf (j : Bool) : Arc (Gf j) := by
  refine ⟨?_, fun a ha b hb e => ?_⟩
  · have hc : Continuous fun s : ℝ => ((sgn j * Real.exp (-(Real.log 2 * s)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
    refine (S0.continuousOn_h.comp hc.continuousOn fun s hs => ?_)
    have h := exp_range hs
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have : |sgn j| = 1 := by cases j <;> simp [sgn]
    rw [this, one_mul]
    exact h.2
  · rw [Gf_pt j ha, Gf_pt j hb, N78Ray.pt_inj, Complex.ofReal_inj] at e
    set x := Real.exp (-(Real.log 2 * a)) with hx
    set y := Real.exp (-(Real.log 2 * b)) with hy
    have x1 : x ≤ 1 := (exp_range ha).2
    have y1 : y ≤ 1 := (exp_range hb).2
    have x0 : (0:ℝ) < x := Real.exp_pos _
    have y0 : (0:ℝ) < y := Real.exp_pos _
    have hs : sgn j ≠ 0 := by cases j <;> simp [sgn]
    have e1 : x + x⁻¹ = y + y⁻¹ := mul_left_cancel₀ hs (by linarith)
    have e2 : (x - y) * (x*y - 1) = 0 := by
      field_simp at e1
      linear_combination e1
    have e3 : x = y := by
      rcases mul_eq_zero.1 e2 with h | h
      · linarith
      · have : x = 1 := by nlinarith
        have : y = 1 := by nlinarith
        linarith
    rw [hx, hy, Real.exp_eq_exp, neg_inj] at e3
    exact mul_left_cancel₀ log2.ne' e3

lemma Gf_zero (j : Bool) : Gf j 0 = Fp j (pp j) := by
  unfold Gf
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact h_one j

lemma Gf_one (j : Bool) : Gf j 1 = Fp j (qp j) := by
  unfold Gf
  have : Real.exp (-(Real.log 2 * 1)) = 1/2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div]
  rw [this]
  exact h_half j

/-! ### The auxiliary segments -/

def aux (j : Bool) (t : ℝ) : Sph :=
  pt ((if j then -3 else 6) + (((1-t)/4 : ℝ) : ℂ) * Complex.I)

lemma arc_aux (j : Bool) : Arc (aux j) := by
  refine ⟨(OnePoint.continuous_coe.comp (continuous_const.add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).div_const 4)).mul
      continuous_const))).continuousOn, fun a _ b _ e => ?_⟩
  have h := congrArg Complex.im (N78Ray.pt_inj.1 e)
  cases j <;> simp at h <;> linarith

lemma aux_im (j : Bool) (t : ℝ) :
    (((if j then -3 else 6) : ℂ) + (((1-t)/4 : ℝ) : ℂ) * Complex.I).im = (1-t)/4 := by
  cases j <;> simp

/-! ### The banks of the straight ray -/

lemma prefix_ray (s : ℝ) : N78Ray.ray.prefixTo s
    = Curve.ofFun fun u => pt ((N78Ray.pos s * u : ℝ) : ℂ) := by
  refine N5_2.ofFun_congr fun u hu => ?_
  show (if u ≤ 0 then pt 0 else pt ((N78Ray.pos (s + Real.log u) : ℝ) : ℂ)) = _
  split_ifs with h
  · have : u = 0 := le_antisymm h hu.1
    simp [this]
  · congr 2
    unfold N78Ray.pos
    rw [Real.exp_add, Real.exp_log (not_le.1 h), mul_assoc]

lemma arc_prefix (s : ℝ) : Arc fun u => pt ((N78Ray.pos s * u : ℝ) : ℂ) := by
  refine ⟨(OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id))).continuousOn, fun a _ b _ e => ?_⟩
  have h := Complex.ofReal_injective (N78Ray.pt_inj.1 e)
  exact mul_left_cancel₀ (N78Ray.pos_pos s).ne' h

lemma banks_ray (s : ℝ) : N78Ray.ray.banksAt s := by
  have hπ := Real.pi_pos
  refine ⟨⟨hπ, by unfold fullTurn; change π < 2*π; linarith⟩, Or.inl ⟨?_, fun side => ?_⟩⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro v ⟨-, u, huv, e⟩
    change ((N78Ray.pos u : ℝ) : ℂ) = ((N78Ray.pos v : ℝ) : ℂ) at e
    have e1 := Complex.ofReal_injective e
    have : N78Ray.pos u < N78Ray.pos v :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 huv) (by norm_num)
    exact this.ne e1
  · set d : ℝ := π - side.select 0 fullTurn with hd
    have hd' : d = π ∨ d = -π := by
      cases side
      · left; simp [hd, Side.select]
      · right
        have : Side.select Side.right (0:ℝ) fullTurn = 2*π := by
          simp [Side.select, fullTurn]
        rw [hd, this]; ring
    set Q : ℝ → ℝ := fun u => N78Ray.pos s * ((1 - Real.cos (π*u))/2) with hQ
    have harc : ∀ u : ℝ, N78Ray.ray.inv s (cpt (N78Ray.ray.v s + u * d))
        = pt ((Q u : ℝ) : ℂ) := by
      intro u
      have hv : N78Ray.ray.v s = -π := by
        show N78Ray.ray.w s - π = -π
        rw [N78Ray.w_ray, zero_sub]
      rw [hv, N78Ray.inv_ray]
      set θ := -π + u*d with hθ
      have h0 : cis θ ≠ 0 := Complex.exp_ne_zero _
      have hcos : Real.cos θ = -Real.cos (π*u) := by
        rcases hd' with h | h
        · rw [hθ, h, show -π + u*π = π*u - π by ring, Real.cos_sub_pi]
        · rw [hθ, h, show -π + u*(-π) = -(π*u + π) by ring, Real.cos_neg, Real.cos_add_pi]
      show N78Ray.hm s (pt (cis θ)) = _
      rw [N78Ray.hm_of (mem_closedBall_zero_iff.2 (norm_cis' θ).le) h0]
      congr 1
      have h1 : cis θ + (cis θ)⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
        unfold cis
        rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, ← neg_mul]
        push_cast
        ring
      have h2 : (Real.exp s : ℂ) * (1 + cis θ)^2 / cis θ
          = (Real.exp s : ℂ) * (2 + (cis θ + (cis θ)⁻¹)) := by
        field_simp
        ring
      rw [h2, h1, hcos, hQ]
      unfold N78Ray.pos
      push_cast
      ring
    have e1 : N78Ray.ray.outerArc s side = Curve.ofFun fun u => pt ((Q u : ℝ) : ℂ) := by
      refine N5_2.ofFun_congr fun u _ => ?_
      exact harc u
    have hmono : StrictMonoOn (fun u => (1 - Real.cos (π*u))/2) (Icc 0 1) := by
      intro a ha b hb hab
      have := Real.strictAntiOn_cos ⟨mul_nonneg hπ.le ha.1, mul_le_of_le_one_right hπ.le ha.2⟩
        ⟨mul_nonneg hπ.le hb.1, mul_le_of_le_one_right hπ.le hb.2⟩
        (mul_lt_mul_of_pos_left hab hπ)
      linarith
    have hQarc : Arc fun u => pt ((Q u : ℝ) : ℂ) := by
      refine ⟨(OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).div_const 2)))).continuousOn,
        fun a ha b hb e => ?_⟩
      have h := Complex.ofReal_injective (N78Ray.pt_inj.1 e)
      exact hmono.injOn ha hb (mul_left_cancel₀ (N78Ray.pos_pos s).ne' h)
    rw [e1, prefix_ray]
    refine Arc.ofFun_eq (arc_prefix s) hQarc (fun u hu => ?_) ?_ ?_
    · refine ⟨(1 - Real.cos (π*u))/2, ⟨?_, ?_⟩, rfl⟩
      · linarith [Real.cos_le_one (π*u)]
      · linarith [Real.neg_one_le_cos (π*u)]
    · simp [hQ]
    · simp [hQ, Real.cos_pi]

/-- The first path is marked at the stub `[0, 4]`. -/
lemma marked_prefix : markedPrefix cut (Curve.ofFun (Fp false)) := by
  have hF := arc_Fp false
  obtain ⟨τ, h⟩ := hF.clock
  set A := Curve.ofFun (Fp false) with hA
  have hpath : N78Ray.ray.path = A := N78Ray.path_ray
  have hex : ∃ e : PlaneRay, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      e.path = A ∧ ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s :=
    ⟨N78Ray.ray, ray_generated, N78Ray.cobounded_ray, hpath, fun s _ => banks_ray s⟩
  have hspec := Classical.epsilon_spec hex
  have hco : coordinateRay A = Classical.epsilon fun e : PlaneRay => e.generated ∧
      Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A ∧
      ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s := rfl
  rw [← hco] at hspec
  have hη : (coordinateRay A).η = N78Ray.ray.η :=
    N78Ray.eta_of hspec.1 hspec.2.1 (hspec.2.2.1.trans hpath.symm)
  have hpre : ∀ s, (coordinateRay A).prefixTo s = N78Ray.ray.prefixTo s := fun s => by
    unfold PlaneRay.prefixTo
    rw [hη]
  refine ⟨?_, ?_⟩
  · show N78Ray.ray.prefixTo 0 = (coordinateRay A).prefixTo 0
    rw [hpre]
  · have hv : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have hval : Fp false (1/2) = pt ((N78Ray.pos 0 : ℝ) : ℂ) := by
      rw [Fp_of false (by norm_num)]
      congr 2
      norm_num [sgn, N78Ray.pos]
    have htimes : A.times (pt ((N78Ray.pos 0 : ℝ) : ℂ)) = {τ (1/2)} := by
      ext t
      constructor
      · rintro ⟨ht, e⟩
        obtain ⟨u, hu, rfl⟩ := h.surj ht
        rw [hA, h.run u hu, ← hval] at e
        rw [hF.inj hu hv e]
        rfl
      · rintro rfl
        exact ⟨h.mem hv, by rw [hA, h.run _ hv, hval]⟩
    have hpart : A.part 0 (τ (1/2)) = N78Ray.ray.prefixTo 0 := by
      have h1 := h.part hF (left_mem_Icc.2 zero_le_one) hv (by norm_num)
      rw [h.zero, ← hA] at h1
      rw [h1, prefix_ray]
      have hG : Arc fun s => Fp false (0 + (1/2 - 0)*s) :=
        hF.affine (left_mem_Icc.2 zero_le_one) hv (by norm_num)
      refine Arc.ofFun_eq (arc_prefix 0) hG (fun s hs => ?_) ?_ ?_
      · have hs2 : 0 + (1/2 - 0)*s < (1:ℝ) := by linarith [hs.2]
        have h0 : 0 ≤ 0 + (1/2 - 0)*s := by linarith [hs.1]
        have hlt : 0 + (1/2 - 0)*s ≤ (1:ℝ)/2 := by linarith [hs.2]
        have hd : 4*(0 + (1/2 - 0)*s)/(1-(0 + (1/2 - 0)*s)) ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hd0 := dist_nonneg' h0 hs2
        refine ⟨(4*(0 + (1/2 - 0)*s)/(1-(0 + (1/2 - 0)*s)))/4,
          ⟨by positivity, by linarith⟩, ?_⟩
        rw [Fp_of false hs2]
        congr 2
        have : N78Ray.pos 0 = 4 := by simp [N78Ray.pos]
        rw [this]
        simp only [sgn, Bool.false_eq_true, if_false, one_mul]
        ring
      · rw [Fp_of false (by norm_num)]
        norm_num [sgn]
      · have e : (0:ℝ) + (1/2 - 0)*1 = 1/2 := by norm_num
        show Fp false (0 + (1/2 - 0)*1) = _
        rw [e, hval, mul_one]
    have hcap : (coordinateRay A).capTime A 0 = τ (1/2) := by
      unfold PlaneRay.capTime
      rw [hpre]
      have : {t ∈ unitInterval | A.part 0 t = N78Ray.ray.prefixTo 0} = {τ (1/2)} := by
        ext t
        constructor
        · rintro ⟨ht, e⟩
          have h1 := congrArg Curve.finish e
          rw [finish_part A ht, prefix_finish ray_generated] at h1
          exact htimes.subset ⟨ht, h1⟩
        · rintro rfl
          exact ⟨h.mem hv, hpart⟩
      rw [this, csInf_singleton]
    show A.times (pt ((coordinateRay A).η 0)) = {(coordinateRay A).capTime A 0}
    rw [hη, hcap]
    exact htimes

/-- The stub carries the two banks, without contact: the mark is at the initial end. -/
lemma stub_mark : cut.stubMark := by
  have hπ := Real.pi_pos
  have hF := arc_prefix 0
  obtain ⟨τ, h⟩ := hF.clock
  obtain ⟨-, -, -, -, -, -, hτc, -⟩ := clock_inverse h hF
  have hstub : cut.stub = Curve.ofFun fun u => pt ((N78Ray.pos 0 * u : ℝ) : ℂ) := prefix_ray 0
  set q : ℝ → ℝ := fun y => Real.cos ((y - drv)/2)^2 with hq
  have hq01 : ∀ y, q y ∈ Icc (0:ℝ) 1 := fun y =>
    ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  have hqc : Continuous q := by rw [hq]; fun_prop
  have hqe : ∀ y, q y = (1 + Real.cos (y - drv))/2 := fun y => by
    rw [hq]
    simp only
    rw [Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero)]
    ring
  have hpt : ∀ y : ℝ, cut.logPoint (y*Complex.I) = cut.stub.run (τ (q y)) := by
    intro y
    have h1 := log_point 0 y ⟨le_rfl, log2.le⟩
    rw [Complex.ofReal_zero, zero_add] at h1
    rw [h1, h_cis (drv - y) (by rw [neg_zero, Real.exp_zero]), hstub, h.run _ (hq01 y)]
    congr 2
    have : (drv - y)/2 = -((y - drv)/2) := by ring
    rw [this, Real.cos_neg]
    simp [N78Ray.pos, hq]
  have hmono : StrictMonoOn τ (Icc 0 1) := h.mono
  have hf : cut.force = drv + π := rfl
  have hd : cut.driver = drv := rfl
  have q0 : q (drv + π) = 0 := by
    rw [hqe, add_sub_cancel_left, Real.cos_pi]; ring
  refine ⟨fun y => τ (q y), fun y => τ (q y), ⟨?_, ?_, ?_, fun y _ => ⟨h.mem (hq01 y), hpt y⟩⟩,
    ⟨?_, ?_, ?_, fun y _ => ⟨h.mem (hq01 y), hpt y⟩⟩, Or.inr ?_⟩
  · exact hτc.comp hqc.continuousOn fun y _ => hq01 y
  · intro a ha b hb hab
    rw [hd, hf] at ha hb
    refine hmono.monotoneOn (hq01 b) (hq01 a) ?_
    rw [hqe, hqe]
    have := Real.strictAntiOn_cos.antitoneOn
      (show a - drv ∈ Icc 0 π from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      (show b - drv ∈ Icc 0 π from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (by linarith)
    linarith
  · show τ (q drv) = 1
    have : q drv = 1 := by rw [hqe, sub_self, Real.cos_zero]; ring
    rw [this, h.one]
  · exact hτc.comp hqc.continuousOn fun y _ => hq01 y
  · intro a ha b hb hab
    rw [hd, hf] at ha hb
    unfold fullTurn at ha hb
    refine hmono.monotoneOn (hq01 a) (hq01 b) ?_
    rw [hqe, hqe]
    have e : ∀ z, Real.cos (z - drv) = Real.cos (drv + 2*π - z) := fun z => by
      rw [show drv + 2*π - z = 2*π - (z - drv) by ring, Real.cos_two_pi_sub]
    rw [e a, e b]
    have := Real.strictAntiOn_cos.antitoneOn
      (show drv + 2*π - b ∈ Icc 0 π from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (show drv + 2*π - a ∈ Icc 0 π from ⟨by linarith [ha.2], by linarith [ha.1]⟩)
      (by linarith)
    linarith
  · show τ (q (drv + fullTurn)) = 1
    have : q (drv + fullTurn) = 1 := by
      rw [hqe, add_sub_cancel_left]
      unfold fullTurn
      rw [Real.cos_two_pi]; ring
    rw [this, h.one]
  · rw [hf]
    have : τ (q (drv + π)) = 0 := by rw [q0, h.zero]
    exact ⟨this, this⟩

/-- The two crossing paths are in the required order. -/
lemma ordered_cross : cut.ordered (Curve.ofFun (Xf false), Curve.ofFun (Xf true)) := by
  have hπ := Real.pi_pos
  have hm : cut.modulus = Real.log 2 := rfl
  have hstrip : cut.openStrip = Complex.re ⁻¹' Ioo 0 (Real.log 2) := rfl
  have hdj : ∀ j : Bool, cut.start j = Xf j 0 := by
    intro j
    unfold AnnularCut.start Xf
    rw [mul_zero, Complex.ofReal_zero, zero_add]
    cases j <;> rfl
  have hB : ∀ s : Bool, let B := Curve.ofFun (Xf s)
      B.Simple ∧ B.start = cut.start s ∧ B.finish ∈ cut.oneEdge ∧
        B.trace ⊆ closure cut.strip ∧ B.firstTime cut.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (cut.start e))) ∉ B.openTrace := by
    intro s B
    have hF := arc_Xf s
    obtain ⟨τ, h⟩ := hF.clock
    have hre : ∀ u : ℝ, (((Real.log 2 * u : ℝ) : ℂ) + (dj s) * Complex.I).re = Real.log 2 * u :=
      fun u => line_re _ _
    refine ⟨h.simple hF, ?_, ?_, ?_, ?_, fun j e hmem => ?_⟩
    · rw [hdj]; exact h.start
    · rw [h.finish]
      refine ⟨_, ?_, rfl⟩
      show (((Real.log 2 * 1 : ℝ) : ℂ) + (dj s) * Complex.I).re = cut.modulus
      rw [hre, mul_one, hm]
    · rw [trace_ofFun hF]
      have hc : Continuous fun u : ℝ => pt (((Real.log 2 * u : ℝ) : ℂ) + (dj s) * Complex.I) :=
        OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).add continuous_const)
      rintro x ⟨u, hu, rfl⟩
      have h1 : u ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
      refine closure_mono ?_ (hc.continuousOn.image_closure (mem_image_of_mem _ h1))
      rintro y ⟨v, hv, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show (((Real.log 2 * v : ℝ) : ℂ) + (dj s) * Complex.I).re ∈ Ioo 0 cut.modulus
      rw [hre, hm]
      exact ⟨mul_pos log2 hv.1, mul_lt_of_lt_one_right log2 hv.2⟩
    · rw [h.firstTime (right_mem_Icc.2 zero_le_one), h.one]
      · refine ⟨_, ?_, rfl⟩
        show (((Real.log 2 * 1 : ℝ) : ℂ) + (dj s) * Complex.I).re = cut.modulus
        rw [hre, mul_one, hm]
      · rintro u - hu1 ⟨w, hw, e⟩
        have e1 := N78Ray.pt_inj.1 e
        have e2 : w.re = Real.log 2 := hw
        rw [e1, hre] at e2
        exact absurd e2 (mul_lt_of_lt_one_right log2 hu1).ne
    · rw [h.openTrace] at hmem
      obtain ⟨u, hu, e1⟩ := hmem
      rw [hdj] at e1
      have e2 := congrArg Complex.re (N78Ray.pt_inj.1 e1)
      rw [hre] at e2
      change _ = (deck j (((Real.log 2 * 0 : ℝ) : ℂ) + (dj e) * Complex.I)).re at e2
      have e3 : (deck j (((Real.log 2 * 0 : ℝ) : ℂ) + (dj e) * Complex.I)).re = 0 := by
        simp [deck, fullTurn]
      rw [e3] at e2
      exact (mul_pos log2 hu.1).ne' e2
  have hB' : ∀ s : Bool, let B := if s then (Curve.ofFun (Xf false), Curve.ofFun (Xf true)).2
        else (Curve.ofFun (Xf false), Curve.ofFun (Xf true)).1
      B.Simple ∧ B.start = cut.start s ∧ B.finish ∈ cut.oneEdge ∧
        B.trace ⊆ closure cut.strip ∧ B.firstTime cut.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (cut.start e))) ∉ B.openTrace := by
    intro s
    cases s
    · exact hB false
    · exact hB true
  refine ⟨hB', ?_, fun j => ?_⟩
  · rw [disjoint_left]
    rintro x ⟨hx, hne⟩ ⟨z, ⟨y, -, rfl⟩, rfl⟩
    have hF := arc_Xf false
    rw [show (Curve.ofFun (Xf false), Curve.ofFun (Xf true)).1 = Curve.ofFun (Xf false) from rfl,
      trace_ofFun hF] at hx
    obtain ⟨u, hu, e⟩ := hx
    have e1 := congrArg Complex.re (N78Ray.pt_inj.1 e)
    have e2 : Real.log 2 * u = 0 := by
      rw [line_re] at e1
      exact e1.trans (by simp)
    have u0 : u = 0 := (mul_eq_zero.1 e2).resolve_left log2.ne'
    obtain ⟨τ, h⟩ := hF.clock
    refine hne ?_
    show pt (y*Complex.I) = (Curve.ofFun (Xf false)).start
    rw [h.start, ← u0]
    exact e.symm
  · intro C D
    obtain ⟨ca, Ha⟩ := extended_line false cut
    obtain ⟨cb, Hb⟩ := extended_line true cut
    have shift : ∀ (a : Passage) (h : ℝ) (k : ℤ), Continuous a.pos →
        range a.pos = {z : ℂ | z.im = h} →
        Continuous (a.translate k).pos ∧
          range (a.translate k).pos = {z : ℂ | z.im = h + k*(2*π)} := by
      intro a h k ca Ha
      have hd : ∀ z : ℂ, (deck k z).im = z.im + k*(2*π) := fun z => by
        simp [deck, fullTurn]; ring
      refine ⟨?_, ?_⟩
      · show Continuous (deck k ∘ a.pos)
        exact (continuous_id.add continuous_const).comp ca
      · show range (deck k ∘ a.pos) = _
        rw [range_comp, Ha]
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : w.im = h := hw
          show (deck k w).im = h + k*(2*π)
          rw [hd, hw']
        · intro hz
          have hz' : z.im = h + k*(2*π) := hz
          refine ⟨z - fullTurn * k * Complex.I, ?_, by unfold deck; ring⟩
          show (z - fullTurn * k * Complex.I).im = h
          simp [fullTurn, hz']
          ring
    have hC := shift _ _ j ca Ha
    have hD := shift _ _ j cb Hb
    have hC' := shift _ _ (j+1) ca Ha
    have d0 : dj false = drv := rfl
    have d1 : dj true = drv + π := rfl
    have l1 : dj false + j*(2*π) < dj true + j*(2*π) := by rw [d0, d1]; linarith
    have l2 : dj true + j*(2*π) < dj false + ((j+1 : ℤ) : ℝ)*(2*π) := by
      rw [d0, d1]; push_cast; linarith
    have im : ∀ (a : Passage) (h : ℝ), range a.pos = {z : ℂ | z.im = h} →
        ∀ t, (a.pos t).im = h := fun a h Ha t => Ha.subset (mem_range_self t)
    exact ⟨lower_of_lines l1 hC.2 hD.2, lower_of_lines l2 hD.2 hC'.2,
      not_shared_of_lines l1.ne hC.1 hD.1 (im _ _ hC.2) (im _ _ hD.2),
      not_shared_of_lines l2.ne hD.1 hC'.1 (im _ _ hD.2) (im _ _ hC'.2)⟩

/-- A trial with success, for every good choice of the parameters, with a matched outer datum. -/
theorem exists_success_matched (p : PairParameters) (hp : p.good) :
    ∃ T : OuterTrial, T.success ∧ T.test = true ∧ T.observation.matched p := by
  have hπ := Real.pi_pos
  set c : ℝ := π*chi p.q/2-lam p.q with hc
  obtain ⟨δ, hδ, hδ1, hδ2, J, hJ1, hJ2, hJ3⟩ := exists_jumps p c (e0 := ej false) (e1 := ej true)
    ej_gap
  set R : Bool → ℝ × ℝ := fun j => (ej j - δ, ej j + δ) with hR
  set M : OuterObservation := { outer with receiverEnds := R, jumps := J } with hM
  set I : AnnularCut := { cut with outer := M } with hI
  have hgap := ej_gap
  have hrec : ∀ j, M.receivers j = Ioo (ej j - δ) (ej j + δ) := fun j => rfl
  have hsub : ∀ a ∈ M.receivers false, ∀ b ∈ M.receivers true, b - a ∈ Ioo 0 (2*π) := by
    intro a ha b hb
    rw [hrec] at ha hb
    exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have hgood : M.good := by
    have h := outer_good
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      fun j => show ej j - δ < ej j + δ by linarith, ?_, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, hJ1, hJ2⟩
    rw [disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have h1 := hsub a ha b hb
    unfold cis at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h2 : b - a = n * (2*π) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    rw [h2] at h1
    have a1 : (0:ℝ) < n := (mul_pos_iff_of_pos_right (by positivity)).1 h1.1
    have a2 : (n:ℝ) < 1 := (mul_lt_iff_lt_one_left (by positivity)).1 h1.2
    have b1 : (0:ℤ) < n := by exact_mod_cast a1
    have b2 : n < (1:ℤ) := by exact_mod_cast a2
    omega
  have hmk : I.marked := ⟨hgood, cut_marked.2⟩
  have hmatched : M.matched p := by
    refine ⟨fun a ha b hb => ?_, fun s => ⟨c, Or.inl hc, fun a ha => ?_⟩⟩
    · have e : ∀ s, M.offsets s = 0 := fun _ => rfl
      simp only [e, Int.cast_zero, mul_zero, add_zero]
      exact hsub a ha b hb
    · intro x u _ _
      have e : x = a := by
        show a + fullTurn * ((0:ℤ):ℝ) = a
        simp
      rw [e]
      rw [hrec] at ha
      cases s
      · simp only [Bool.false_eq_true, if_false, add_zero]
        exact (hJ3 M rfl).1 a ha
      · simp only [if_true]
        rw [(hJ3 M rfl).2 a ha]
        ring
  have hlog : ∀ j : Bool, ∀ u ∈ Icc (0:ℝ) 1, (I.logPoint ∘ value) (Xf j u) = Gf j u := by
    intro j u hu
    have hx : Real.log 2 * u ∈ Icc 0 (Real.log 2) :=
      ⟨mul_nonneg log2.le hu.1, mul_le_of_le_one_right log2.le hu.2⟩
    show cut.logPoint (((Real.log 2 * u : ℝ) : ℂ) + (dj j) * Complex.I) = _
    rw [log_point _ _ hx]
    unfold Gf
    congr 1
    have e : cis (drv - dj j) = ((sgn j : ℝ) : ℂ) := by
      cases j
      · simp [dj, sgn, cis]
      · have : drv - dj true = -π := by simp [dj]
        rw [this]
        unfold cis
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp [sgn]
    rw [e, mul_comm]
    push_cast
    ring
  have hmap : ∀ j : Bool, (Curve.ofFun (Xf j)).map (I.logPoint ∘ value) = Curve.ofFun (Gf j) :=
    fun j => map_arc (arc_Xf j) (arc_Gf j) (hlog j)
  have hfull : ∀ j : Bool, ∃ τ, IsClock (Fp j) τ := fun j => (arc_Fp j).clock
  have hpp : ∀ j : Bool, pp j ∈ Icc (0:ℝ) 1 := fun j => by cases j <;> norm_num [pp]
  have hqq : ∀ j : Bool, qp j ∈ Icc (0:ℝ) 1 := fun j => by cases j <;> norm_num [qp]
  have hpq : ∀ j : Bool, pp j < qp j := fun j => by cases j <;> norm_num [pp, qp]
  have hp1 : ∀ j : Bool, pp j < 1 := fun j => by cases j <;> norm_num [pp]
  have htip : I.stub.finish = Fp false (pp false) := by
    have h1 : I.stub.finish = pt (N78Ray.ray.η 0) := stub_finish
    rw [h1, Fp_of false (hp1 false)]
    change pt ((N78Ray.pos 0 : ℝ) : ℂ) = _
    congr 2
    norm_num [sgn, pp, N78Ray.pos]
  have hstart : ∀ j : Bool, (if j then I.logPoint (I.force*Complex.I) else I.stub.finish)
      = Fp j (pp j) := by
    intro j
    cases j
    · exact htip
    · have h1 := hlog true 0 (left_mem_Icc.2 zero_le_one)
      rw [Gf_zero] at h1
      simp only [if_true]
      rw [← h1]
      show _ = I.logPoint (((Real.log 2 * 0 : ℝ) : ℂ) + (dj true) * Complex.I)
      rw [mul_zero, Complex.ofReal_zero, zero_add]
      rfl
  have hcross : ∀ j : Bool, logCrossing I j (Curve.ofFun (Fp j)) (Curve.ofFun (Xf j)) := by
    intro j
    obtain ⟨τ, h⟩ := hfull j
    have hF := arc_Fp j
    refine ⟨?_, ?_⟩
    · have hfr : I.outer.region = S0.Ω := outer_region
      have h1 : (Curve.ofFun (Fp j)).firstTime (frontier I.outer.region) = τ (qp j) := by
        rw [hfr]
        refine h.firstTime (hqq j) (Fp_frontier j) fun u hu hlt hmem => ?_
        rw [S0.isOpen_Ω.frontier_eq] at hmem
        exact hmem.2 (Fp_mem_Ω j hu.1 hlt)
      show _ = (Curve.ofFun (Fp j)).part ((Curve.ofFun (Fp j)).firstTime
        {if j then I.logPoint (I.force*Complex.I) else I.stub.finish}) _
      rw [hstart, h.firstTime_point hF (hpp j), h1, h.part hF (hpp j) (hqq j) (hpq j), hmap]
      have hA : Arc fun s => Fp j (pp j + (qp j - pp j)*s) := hF.affine (hpp j) (hqq j) (hpq j)
      refine Arc.ofFun_eq hA (arc_Gf j) (fun u hu => ?_) ?_ ?_
      · set r := Real.exp (-(Real.log 2 * u)) with hr
        have hrr := exp_range hu
        rw [← hr] at hrr
        have r0 : (0:ℝ) < r := lt_of_lt_of_le (by norm_num) hrr.1
        set D : ℝ := r + r⁻¹ + 2 * sgn j with hD
        have hD' : 2 + sgn j * (r + r⁻¹) = sgn j * D := by
          have : sgn j * sgn j = 1 := by cases j <;> simp [sgn]
          rw [hD]
          linear_combination -2 * this
        have hinv : r⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ r0 two_pos]
          linarith [hrr.1]
        have hge : 2 ≤ r + r⁻¹ := by
          have : r + r⁻¹ - 2 = (r-1)^2/r := by field_simp; ring
          have : 0 ≤ (r-1)^2/r := div_nonneg (sq_nonneg _) r0.le
          linarith
        have hle : r + r⁻¹ ≤ 5/2 := by
          have : 5/2 - (r + r⁻¹) = (2*r-1)*(2-r)/(2*r) := by field_simp; ring
          have : 0 ≤ (2*r-1)*(2-r)/(2*r) := div_nonneg
            (mul_nonneg (by linarith [hrr.1]) (by linarith [hrr.2])) (by positivity)
          linarith
        have hD0 : 0 ≤ D := by
          rw [hD]; cases j <;> simp [sgn] <;> linarith
        set v : ℝ := D/(D+4) with hv
        have v1 : v < 1 := by rw [hv, div_lt_one (by linarith)]; linarith
        have vD : 4*v/(1-v) = D := by
          have : D + 4 ≠ 0 := by linarith
          have e : 1 - v = 4/(D+4) := by rw [hv]; field_simp; ring
          rw [e, hv]; field_simp
        have mono : ∀ a b : ℝ, a < 1 → b < 1 → 4*a/(1-a) ≤ 4*b/(1-b) → a ≤ b := by
          intro a b ha hb hab
          by_contra hlt
          exact absurd hab (not_le.2 (dist_lt (not_le.1 hlt) ha))
        have vlo : pp j ≤ v := by
          refine mono _ _ (hp1 j) v1 ?_
          rw [vD, hD]; cases j <;> norm_num [sgn, pp] <;> linarith
        have vhi : v ≤ qp j := by
          refine mono _ _ v1 (by cases j <;> norm_num [qp]) ?_
          rw [vD, hD]; cases j <;> norm_num [sgn, qp] <;> linarith
        have hqp : 0 < qp j - pp j := sub_pos.2 (hpq j)
        refine ⟨(v - pp j)/(qp j - pp j), ⟨div_nonneg (by linarith) hqp.le,
          (div_le_one hqp).2 (by linarith)⟩, ?_⟩
        have e : pp j + (qp j - pp j) * ((v - pp j)/(qp j - pp j)) = v := by
          rw [mul_div_cancel₀ _ hqp.ne']; ring
        show Fp j (pp j + (qp j - pp j) * ((v - pp j)/(qp j - pp j))) = Gf j u
        rw [e, Gf_pt j hu, Fp_of j v1, vD, ← hr, hD']
      · simp [Gf_zero]
      · simp [Gf_one]
    · have h1 := (arc_Xf j).clock
      obtain ⟨σ, hs⟩ := h1
      rw [hs.start]
      unfold AnnularCut.start Xf
      rw [mul_zero, Complex.ofReal_zero, zero_add]
      cases j <;> rfl
  -- the trial
  refine ⟨⟨M, I, (Curve.ofFun (aux false), Curve.ofFun (aux true)),
    (Curve.ofFun (Xf false), Curve.ofFun (Xf true)),
    (Curve.ofFun (Fp false), Curve.ofFun (Fp true)), 0, true⟩, ?_, rfl, hmatched⟩
  refine ⟨rfl, hmk, cut_separated, stub_mark, marked_prefix, ?_, ?_, hcross false,
    hcross true, fun j => ?_, ?_⟩
  · -- the tip is not on the second path
    show I.stub.finish ∉ (Curve.ofFun (Fp true)).trace
    rw [htip, trace_ofFun (arc_Fp true)]
    rintro ⟨u, hu, e⟩
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1, Fp_one, Fp_of false (hp1 false)] at e
      exact N78Ray.pt_ne_pole _ e.symm
    · rw [Fp_of true h1, Fp_of false (hp1 false), N78Ray.pt_inj, Complex.ofReal_inj] at e
      have h2 := dist_nonneg' hu.1 h1
      have h3 : sgn false * (4 * pp false / (1 - pp false)) = 4 := by norm_num [sgn, pp]
      rw [h3] at e
      simp only [sgn, if_true, neg_one_mul] at e
      linarith
  · have hrecv : ∀ j : Bool, (Curve.ofFun (Xf j)).finish ∈ I.receive j := by
      intro j
      obtain ⟨τ, h⟩ := (arc_Xf j).clock
      rw [h.finish]
      have e1 : value (Xf j 1) = ((Real.log 2 * 1 : ℝ) : ℂ) + (dj j) * Complex.I := rfl
      refine ⟨⟨_, ?_, rfl⟩, ?_⟩
      · show (((Real.log 2 * 1 : ℝ) : ℂ) + (dj j) * Complex.I).re = Real.log 2
        rw [line_re, mul_one]
      · have e : (value (Xf j 1)).im = dj j := by
          rw [e1, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
            mul_one, zero_add]
        rw [e]
        show ej j - fullTurn * ((0:ℤ):ℝ) ∈ Ioo (ej j - δ) (ej j + δ)
        rw [Int.cast_zero, mul_zero, sub_zero]
        exact ⟨by linarith, by linarith⟩
    exact ⟨ordered_cross, hrecv false, hrecv true⟩
  · -- the auxiliary pieces
    have key : (Curve.ofFun (aux j)).Simple ∧
        (Curve.ofFun (aux j)).openTrace ⊆ onSphere (M.auxiliary j) ∧
        (Curve.ofFun (aux j)).start = pt (M.seeds j) ∧
        (Curve.ofFun (aux j)).finish ∈ (Curve.ofFun (Fp j)).trace ∧
        Disjoint ((Curve.ofFun (aux j)).trace \ {(Curve.ofFun (aux j)).finish})
          ((Curve.ofFun (Fp false)).trace ∪ (Curve.ofFun (Fp true)).trace) := by
      have hA := arc_aux j
      obtain ⟨τ, h⟩ := hA.clock
      refine ⟨h.simple hA, ?_, ?_, ?_, ?_⟩
      · rw [h.openTrace]
        rintro x ⟨t, ht, rfl⟩
        refine ⟨_, ?_, rfl⟩
        show (if j then -3 else 6) + (((1-t)/4 : ℝ) : ℂ) * Complex.I ∈
          interior (ball (if j then (-3:ℂ) else 6) (1/2))
        rw [isOpen_ball.interior_eq, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      · rw [h.start]
        show aux j 0 = pt ((if j then -3 else 6) + Complex.I/4)
        unfold aux
        congr 2
        push_cast; ring
      · rw [h.finish, trace_ofFun (arc_Fp j)]
        have hval : aux j 1 = pt ((if j then -3 else 6 : ℝ) : ℂ) := by
          unfold aux
          cases j <;> simp
        rw [hval]
        set v : ℝ := if j then 3/7 else 3/5 with hv
        have v1 : v < 1 := by rw [hv]; cases j <;> norm_num
        refine ⟨v, ⟨by rw [hv]; cases j <;> norm_num, v1.le⟩, ?_⟩
        rw [Fp_of j v1, hv]
        congr 2
        cases j <;> norm_num [sgn]
      · rw [disjoint_left]
        rintro x ⟨hx, hne⟩ hx'
        rw [trace_ofFun hA] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        have ht1 : t ≠ 1 := by
          rintro rfl
          exact hne h.finish.symm
        have im : (0:ℝ) < (1-t)/4 := by
          have : t < 1 := lt_of_le_of_ne ht.2 ht1
          linarith
        have axis : ∀ k : Bool, aux j t ∉ (Curve.ofFun (Fp k)).trace := by
          intro k hk
          rw [trace_ofFun (arc_Fp k)] at hk
          obtain ⟨u, hu, e⟩ := hk
          rcases eq_or_lt_of_le hu.2 with h1 | h1
          · rw [h1, Fp_one] at e
            exact N78Ray.pt_ne_pole _ e.symm
          · rw [Fp_of k h1] at e
            have e1 := congrArg Complex.im (N78Ray.pt_inj.1 e)
            rw [Complex.ofReal_im, aux_im] at e1
            linarith
        rcases hx' with hx' | hx'
        · exact axis false hx'
        · exact axis true hx'
    cases j
    · exact key
    · exact key
  · -- the outer lines
    have hA : ∀ j : Bool, (Curve.ofFun (Xf j)).map (I.logPoint ∘ value) = Curve.ofFun (Gf j) :=
      hmap
    have hGstart : ∀ j : Bool, (Curve.ofFun (Gf j)).start = Fp j (pp j) := fun j => by
      obtain ⟨τ, h⟩ := (arc_Gf j).clock
      rw [h.start, Gf_zero]
    have hGfinish : ∀ j : Bool, (Curve.ofFun (Gf j)).finish = Fp j (qp j) := fun j => by
      obtain ⟨τ, h⟩ := (arc_Gf j).clock
      rw [h.finish, Gf_one]
    have hafter : ∀ j : Bool, (Curve.ofFun (Fp j)).after
        ((Curve.ofFun (Fp j)).through {Fp j (pp j)})
          = Curve.ofFun fun s => Fp j (pp j + (1 - pp j)*s) := by
      intro j
      obtain ⟨τ, h⟩ := hfull j
      unfold Curve.through
      rw [h.firstTime_point (arc_Fp j) (hpp j)]
      exact h.after (arc_Fp j) (hpp j) (hp1 j)
    set loop : Bool → ℝ → ℂ := fun j => if j then loop2 else loop1 with hloop
    set P : Bool → ℝ → Sph := fun j t => S0.h (loop j t) with hP
    have hPa : ∀ j, Arc (P j) := fun j => by
      cases j
      · exact ⟨continuousOn_loop1, injOn_path1⟩
      · exact ⟨continuousOn_loop2, injOn_path2⟩
    have hhalf : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have h1m : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hloopv : ∀ (j : Bool) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
        loop j (1/2 + (1 - 1/2)*s) = ((sgn j * ((1-s)/2) : ℝ) : ℂ) := by
      intro j s hs
      cases j
      · show loop1 _ = _
        unfold loop1
        rcases eq_or_lt_of_le hs.1 with h | h
        · subst h
          rw [if_pos (by norm_num)]
          have e : (π:ℝ) - 2*π*(1/2 + (1 - 1/2)*0) = 0 := by ring
          rw [e]
          simp [cis, sgn]
        · rw [if_neg (by linarith)]
          congr 1
          simp [sgn]; ring
      · show loop2 _ = _
        unfold loop2
        rcases eq_or_lt_of_le hs.1 with h | h
        · subst h
          rw [if_pos (by norm_num)]
          have e : -(2*π*(1/2 + (1 - 1/2)*0)) = -π := by ring
          have e' : cis (-π) = -1 := by
            unfold cis
            rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
            norm_num
          rw [e, e']
          simp [sgn]
        · rw [if_neg (by linarith)]
          congr 1
          simp [sgn]; ring
    have hPhalf : ∀ j, P j (1/2) = Fp j (qp j) := by
      intro j
      have h := hloopv j 0 (left_mem_Icc.2 zero_le_one)
      rw [mul_zero, add_zero, sub_zero] at h
      simp only [hP]
      rw [h, h_half]
    have hPone : ∀ j, P j 1 = pole := by
      intro j
      have h := hloopv j 1 h1m
      have e : (1/2 : ℝ) + (1 - 1/2)*1 = 1 := by norm_num
      rw [e, sub_self, zero_div, mul_zero, Complex.ofReal_zero] at h
      simp only [hP]
      rw [h]
      exact S0.pole
    have hjoin : ∀ j : Bool, (Curve.ofFun (Gf j)).join
        ((Curve.ofFun (P j)).between (Curve.ofFun (Gf j)).finish pole)
          = Curve.ofFun fun s => Fp j (pp j + (1 - pp j)*s) := by
      intro j
      rw [hGfinish, ← hPhalf, ← hPone j, arc_between (hPa j) hhalf h1m (by norm_num)]
      have hH : Arc fun s => Fp j (pp j + (1 - pp j)*s) :=
        (arc_Fp j).affine (hpp j) h1m (hp1 j)
      have hG2 : Arc fun s => P j (1/2 + (1 - 1/2)*s) := (hPa j).affine hhalf h1m (by norm_num)
      have hpp1 : 0 < 1 - pp j := sub_pos.2 (hp1 j)
      -- a point of the half axis beyond `pp j`
      have onH : ∀ x : Sph, ∀ v ∈ Icc (pp j) 1, x = Fp j v →
          x ∈ (fun s => Fp j (pp j + (1 - pp j)*s)) '' Icc 0 1 := by
        intro x v hv e
        refine ⟨(v - pp j)/(1 - pp j), ⟨div_nonneg (by linarith [hv.1]) hpp1.le,
          (div_le_one hpp1).2 (by linarith [hv.2])⟩, ?_⟩
        show Fp j (pp j + (1 - pp j) * ((v - pp j)/(1 - pp j))) = x
        rw [e, mul_div_cancel₀ _ hpp1.ne']
        congr 1; ring
      have mono : ∀ a b : ℝ, a < 1 → b < 1 → 4*a/(1-a) ≤ 4*b/(1-b) → a ≤ b := by
        intro a b ha hb hab
        by_contra hlt
        exact absurd hab (not_le.2 (dist_lt (not_le.1 hlt) ha))
      -- the point of the outer line at parameter `v`
      have key : ∀ s ∈ Icc (0:ℝ) 1, P j (1/2 + (1 - 1/2)*s) = pole ∨
          ∃ w ∈ Ico (qp j) 1, P j (1/2 + (1 - 1/2)*s) = Fp j w := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with h | h
        · left
          rw [h]
          have e : (1/2 : ℝ) + (1 - 1/2)*1 = 1 := by norm_num
          rw [e, hPone]
        right
        set r : ℝ := (1-s)/2 with hr
        have r0 : 0 < r := by rw [hr]; linarith
        have r2 : r ≤ 1/2 := by rw [hr]; linarith [hs.1]
        have hval : P j (1/2 + (1 - 1/2)*s)
            = pt ((2 + sgn j * (r + r⁻¹) : ℝ) : ℂ) := by
          simp only [hP]
          rw [hloopv j s hs, ← hr, h_real]
          · cases j
            · simp only [sgn, Bool.false_eq_true, if_false, one_mul]
              congr 2; ring
            · simp only [sgn, if_true, neg_one_mul]
              congr 2; rw [inv_neg]; ring
          · cases j
            · simp only [sgn, Bool.false_eq_true, if_false, one_mul, abs_of_pos r0]; linarith
            · simp only [sgn, if_true, neg_one_mul, abs_neg, abs_of_pos r0]; linarith
          · cases j <;> simp [sgn, r0.ne']
        have hge : 5/2 ≤ r + r⁻¹ := by
          have : r + r⁻¹ - 5/2 = (1-2*r)*(2-r)/(2*r) := by field_simp; ring
          have : 0 ≤ (1-2*r)*(2-r)/(2*r) := div_nonneg
            (mul_nonneg (by linarith) (by linarith)) (by positivity)
          linarith
        set D : ℝ := r + r⁻¹ + 2 * sgn j with hD
        have hD' : 2 + sgn j * (r + r⁻¹) = sgn j * D := by
          have : sgn j * sgn j = 1 := by cases j <;> simp [sgn]
          rw [hD]
          linear_combination -2 * this
        have hD0 : 0 ≤ D := by
          rw [hD]; cases j <;> simp [sgn] <;> linarith
        set w : ℝ := D/(D+4) with hw
        have w1 : w < 1 := by rw [hw, div_lt_one (by linarith)]; linarith
        have wD : 4*w/(1-w) = D := by
          have : D + 4 ≠ 0 := by linarith
          have e : 1 - w = 4/(D+4) := by rw [hw]; field_simp; ring
          rw [e, hw]; field_simp
        have wlo : qp j ≤ w := by
          refine mono _ _ (by cases j <;> norm_num [qp]) w1 ?_
          rw [wD, hD]; cases j <;> norm_num [sgn, qp] <;> linarith
        exact ⟨w, ⟨wlo, w1⟩, by rw [hval, Fp_of j w1, wD, hD']⟩
      refine join_eq hH (arc_Gf j) hG2 ?_ ?_ ?_ ?_ ?_ ?_
      · show Gf j 1 = P j (1/2 + (1 - 1/2)*0)
        rw [mul_zero, add_zero, hPhalf, Gf_one]
      · intro u hu v hv e
        have hG : ∃ z ∈ Icc (pp j) (qp j), Gf j u = Fp j z ∧ (z = qp j → u = 1) := by
          have hq1 : qp j < 1 := by cases j <;> norm_num [qp]
          set r := Real.exp (-(Real.log 2 * u)) with hr
          have hrr := exp_range hu
          rw [← hr] at hrr
          have r0 : (0:ℝ) < r := lt_of_lt_of_le (by norm_num) hrr.1
          have hge : 2 ≤ r + r⁻¹ := by
            have : r + r⁻¹ - 2 = (r-1)^2/r := by field_simp; ring
            have : 0 ≤ (r-1)^2/r := div_nonneg (sq_nonneg _) r0.le
            linarith
          have hle : r + r⁻¹ ≤ 5/2 := by
            have : 5/2 - (r + r⁻¹) = (2*r-1)*(2-r)/(2*r) := by field_simp; ring
            have : 0 ≤ (2*r-1)*(2-r)/(2*r) := div_nonneg
              (mul_nonneg (by linarith [hrr.1]) (by linarith [hrr.2])) (by positivity)
            linarith
          set D : ℝ := r + r⁻¹ + 2 * sgn j with hD
          have hD' : 2 + sgn j * (r + r⁻¹) = sgn j * D := by
            have : sgn j * sgn j = 1 := by cases j <;> simp [sgn]
            rw [hD]
            linear_combination -2 * this
          have hD0 : 0 ≤ D := by
            rw [hD]; cases j <;> simp [sgn] <;> linarith
          set z : ℝ := D/(D+4) with hz
          have z1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
          have zD : 4*z/(1-z) = D := by
            have : D + 4 ≠ 0 := by linarith
            have e : 1 - z = 4/(D+4) := by rw [hz]; field_simp; ring
            rw [e, hz]; field_simp
          have zlo : pp j ≤ z := by
            refine mono _ _ (hp1 j) z1 ?_
            rw [zD, hD]; cases j <;> norm_num [sgn, pp] <;> linarith
          have zhi : z ≤ qp j := by
            refine mono _ _ z1 hq1 ?_
            rw [zD, hD]; cases j <;> norm_num [sgn, qp] <;> linarith
          have hval : Gf j u = Fp j z := by
            rw [Gf_pt j hu, Fp_of j z1, zD, ← hr, hD']
          refine ⟨z, ⟨zlo, zhi⟩, hval, fun h => ?_⟩
          refine (arc_Gf j).inj hu h1m ?_
          rw [hval, h, Gf_one]
        obtain ⟨z, hz, ez, hz1⟩ := hG
        have hq1 : qp j < 1 := by cases j <;> norm_num [qp]
        have z01 : z ∈ Icc (0:ℝ) 1 := ⟨(hpp j).1.trans hz.1, hz.2.trans hq1.le⟩
        rw [ez] at e
        rcases key v hv with h | ⟨w, hw, h⟩
        · rw [h, ← Fp_one j] at e
          have := (arc_Fp j).inj z01 h1m e
          exact absurd (this ▸ hz.2) (not_le.2 hq1)
        · rw [h] at e
          have h2 := (arc_Fp j).inj z01 ⟨(hqq j).1.trans hw.1, hw.2.le⟩ e
          exact hz1 (le_antisymm hz.2 (h2 ▸ hw.1))
      · intro u hu
        have hq1 : qp j < 1 := by cases j <;> norm_num [qp]
        set r := Real.exp (-(Real.log 2 * u)) with hr
        have hrr := exp_range hu
        rw [← hr] at hrr
        have r0 : (0:ℝ) < r := lt_of_lt_of_le (by norm_num) hrr.1
        have hge : 2 ≤ r + r⁻¹ := by
          have : r + r⁻¹ - 2 = (r-1)^2/r := by field_simp; ring
          have : 0 ≤ (r-1)^2/r := div_nonneg (sq_nonneg _) r0.le
          linarith
        set D : ℝ := r + r⁻¹ + 2 * sgn j with hD
        have hD' : 2 + sgn j * (r + r⁻¹) = sgn j * D := by
          have : sgn j * sgn j = 1 := by cases j <;> simp [sgn]
          rw [hD]
          linear_combination -2 * this
        have hD0 : 0 ≤ D := by
          rw [hD]; cases j <;> simp [sgn] <;> linarith
        set z : ℝ := D/(D+4) with hz
        have z1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
        have zD : 4*z/(1-z) = D := by
          have : D + 4 ≠ 0 := by linarith
          have e : 1 - z = 4/(D+4) := by rw [hz]; field_simp; ring
          rw [e, hz]; field_simp
        have zlo : pp j ≤ z := by
          refine mono _ _ (hp1 j) z1 ?_
          rw [zD, hD]; cases j <;> norm_num [sgn, pp] <;> linarith
        refine onH _ z ⟨zlo, z1.le⟩ ?_
        rw [Gf_pt j hu, Fp_of j z1, zD, ← hr, hD']
      · intro v hv
        rcases key v hv with h | ⟨w, hw, h⟩
        · exact onH _ 1 ⟨(hpp j).2, le_rfl⟩ (by rw [h, Fp_one])
        · exact onH _ w ⟨(hpq j).le.trans hw.1, hw.2.le⟩ h
      · show Gf j 0 = Fp j (pp j + (1 - pp j)*0)
        rw [mul_zero, add_zero, Gf_zero]
      · show P j (1/2 + (1 - 1/2)*1) = Fp j (pp j + (1 - pp j)*1)
        have e : (1/2 : ℝ) + (1 - 1/2)*1 = 1 := by norm_num
        have e' : pp j + (1 - pp j)*1 = 1 := by ring
        rw [e, e', hPone, Fp_one]
    have hC : ∀ j : Bool, (Curve.ofFun (Gf j)).join
        ((Curve.ofFun (P j)).between (Curve.ofFun (Gf j)).finish pole)
          = (Curve.ofFun (Fp j)).after ((Curve.ofFun (Fp j)).through
              {(Curve.ofFun (Gf j)).start}) := by
      intro j
      rw [hjoin, hGstart, hafter]
    intro A B C
    have eA : A = Curve.ofFun (Gf false) := hA false
    have eB : B = Curve.ofFun (Gf true) := hA true
    have eC1 : C.1 = (Curve.ofFun (Gf false)).join
        ((Curve.ofFun (P false)).between (Curve.ofFun (Gf false)).finish pole) := by
      show A.join (path1.between A.finish pole) = _
      rw [eA]
      rfl
    have eC2 : C.2 = (Curve.ofFun (Gf true)).join
        ((Curve.ofFun (P true)).between (Curve.ofFun (Gf true)).finish pole) := by
      show B.join (path2.between B.finish pole) = _
      rw [eB]
      rfl
    rw [eC1, eC2, eA, eB]
    exact ⟨hC false, hC true⟩

/-- The member asked for: a trial with success and the bit on. -/
theorem exists_success : ∃ T : OuterTrial, T.success ∧ T.test = true := by
  obtain ⟨T, h1, h2, -⟩ := exists_success_matched ⟨2, 2, 1⟩
    ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  exact ⟨T, h1, h2⟩

end IGBlueprint.Lib.N78_Member
