import IGBlueprint.Lib.N80_3FinEdgLoc
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-!
# Node 80.3, edge lemma, part 2: the height along the edge

The boundary value exists at every point of the edge, its height `bdry` is differentiable with positive derivative, and every value near a
boundary value is taken near the boundary point (`local_surj`). The derivatives at points of distance at most 1/2 are comparable (`bdry_ratio`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv')

local notation "per" => N77_4Cht.period

variable {m : ℝ} {F : ℂ → ℂ}

/-- What the reflection gives, as one record. -/
structure Refl (F : ℂ → ℂ) (y : ℝ) (G : ℂ → ℂ) : Prop where
  dif : DifferentiableOn ℂ G (ball ((y : ℂ) * I) 1)
  inj : InjOn G (ball ((y : ℂ) * I) 1)
  eq : ∀ z ∈ ball ((y : ℂ) * I) 1, 0 < z.re → G z = F z
  zero : ∀ z ∈ ball ((y : ℂ) * I) 1, z.re = 0 → (G z).re = 0
  neg : ∀ z ∈ ball ((y : ℂ) * I) 1, z.re < 0 → (G z).re < 0

theorem Pre.refl (h : Pre m F) (hm : 1 ≤ m) (y : ℝ) : ∃ G, Refl F y G := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := local_refl h hm y
  exact ⟨G, h1, h2, h3, h4, h5⟩

theorem mem_edge_ball {y y' r : ℝ} : ((y' : ℂ) * I) ∈ ball ((y : ℂ) * I) r ↔ |y' - y| < r := by
  rw [mem_ball, dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]

theorem Refl.tendsto {y y' : ℝ} {G : ℂ → ℂ} (g : Refl F y G) (hy : |y' - y| < 1) :
    Tendsto F (𝓝[openStrip m] ((y' : ℂ) * I)) (𝓝 (G (y' * I))) := by
  have hb := (mem_edge_ball (r := 1)).2 hy
  have h1 : Tendsto G (𝓝[openStrip m] ((y' : ℂ) * I)) (𝓝 (G (y' * I))) :=
    ((g.dif.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)).tendsto).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with z hz hz'
  exact g.eq z hz' hz.1

theorem Refl.value (hm : 1 ≤ m) {y y' : ℝ} {G : ℂ → ℂ} (g : Refl F y G) (hy : |y' - y| < 1) :
    G (y' * I) = bdry m F y' * I := by
  have := near_edge hm y'
  have h1 := (g.tendsto (m := m) hy).limUnder_eq
  apply Complex.ext
  · rw [g.zero _ (mem_edge_ball.2 hy) (by simp)]; simp
  · rw [bdry, h1]; simp

/-- The boundary value. -/
theorem Pre.tendsto (h : Pre m F) (hm : 1 ≤ m) (y : ℝ) :
    Tendsto F (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (bdry m F y * I)) := by
  obtain ⟨G, g⟩ := h.refl hm y
  have h0 : |y - y| < 1 := by simp
  rw [← g.value hm h0]
  exact g.tendsto h0

theorem Refl.hasDerivAt (hm : 1 ≤ m) {y y' : ℝ} {G : ℂ → ℂ} (g : Refl F y G) (hy : |y' - y| < 1) :
    HasDerivAt (bdry m F) (deriv G (y' * I)).re y' ∧ (deriv G (y' * I)).im = 0 := by
  have hb := (mem_edge_ball (r := 1)).2 hy
  have h1 : HasDerivAt G (deriv G (y' * I)) ((y' : ℂ) * I) := (g.dif.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => G (t * I)) (deriv G (y' * I) * I) y' := by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) y' := (hasDerivAt_id y').ofReal_comp.mul_const I
    have := h1.comp y' h3
    rw [one_mul] at this
    exact this
  have hn : ∀ᶠ t : ℝ in 𝓝 y', |t - y| < 1 :=
    (isOpen_lt (by fun_prop : Continuous fun t : ℝ => |t - y|) continuous_const).mem_nhds hy
  have h4 : HasDerivAt (fun t : ℝ => (bdry m F t : ℂ) * I) (deriv G (y' * I) * I) y' :=
    h2.congr_of_eventuallyEq (by filter_upwards [hn] with t ht using (g.value hm ht).symm)
  constructor
  · have := (imCLM.hasFDerivAt (x := (bdry m F y' : ℂ) * I)).comp_hasDerivAt y' h4
    simpa [Function.comp_def] using this
  · have := (reCLM.hasFDerivAt (x := (bdry m F y' : ℂ) * I)).comp_hasDerivAt y' h4
    have h5 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(deriv G (y' * I)).im) y' := by simpa [Function.comp_def] using this
    have := h5.unique (hasDerivAt_const y' (0 : ℝ))
    linarith

theorem Refl.deriv_pos (h : Pre m F) (hm : 1 ≤ m) {y y' : ℝ} {G : ℂ → ℂ} (g : Refl F y G) (hy : |y' - y| < 1) :
    0 < (deriv G (y' * I)).re := by
  have hb := (mem_edge_ball (r := 1)).2 hy
  have h1 : HasDerivAt G (deriv G (y' * I)) ((y' : ℂ) * I) := (g.dif.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  have hne : deriv G (y' * I) ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball g.dif g.inj hb
  have him := (g.hasDerivAt hm hy).2
  have h2 : HasDerivAt (fun t : ℝ => G (y' * I + t)) (deriv G (y' * I)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => (y' : ℂ) * I + (t : ℂ)) 1 0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add _
    have h1' : HasDerivAt G (deriv G (y' * I)) ((y' : ℂ) * I + ((0 : ℝ) : ℂ)) := by simpa using h1
    have := h1'.comp (0 : ℝ) h3
    rw [mul_one] at this
    exact this
  have h4 : HasDerivAt (fun t : ℝ => (G (y' * I + t)).re) (deriv G (y' * I)).re 0 := by
    simpa [Function.comp_def] using (reCLM.hasFDerivAt (x := G ((y' : ℂ) * I + ((0 : ℝ) : ℂ)))).comp_hasDerivAt (0 : ℝ) h2
  have h5 := h4.tendsto_slope_zero_right
  have h6 : 0 ≤ (deriv G (y' * I)).re := by
    refine ge_of_tendsto h5 ?_
    have hc : Continuous fun t : ℝ => (y' : ℂ) * I + (t : ℂ) := by fun_prop
    have h7 : ∀ᶠ t : ℝ in 𝓝[>] 0, (y' : ℂ) * I + (t : ℂ) ∈ ball ((y : ℂ) * I) 1 :=
      mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hb)))
    filter_upwards [h7, self_mem_nhdsWithin] with t ht ht'
    have hp : (0 : ℝ) < ((y' : ℂ) * I + (t : ℂ)).re := by simpa using ht'
    have h8 := h.pos _ (ball_strip hm ht hp)
    rw [← g.eq _ ht hp] at h8
    have h9 := g.zero _ hb (by simp)
    simp only [zero_add, ofReal_zero, add_zero, h9, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht')) h8.le
  rcases h6.eq_or_lt with h7 | h7
  · exact absurd (Complex.ext h7.symm him) hne
  · exact h7

theorem Pre.strictMono (h : Pre m F) (hm : 1 ≤ m) : StrictMono (bdry m F) := by
  refine strictMono_of_deriv_pos fun y => ?_
  obtain ⟨G, g⟩ := h.refl hm y
  have h0 : |y - y| < 1 := by simp
  rw [(g.hasDerivAt hm h0).1.deriv]
  exact g.deriv_pos h hm h0

theorem Pre.differentiable (h : Pre m F) (hm : 1 ≤ m) : Differentiable ℝ (bdry m F) := fun y => by
  obtain ⟨G, g⟩ := h.refl hm y
  exact (g.hasDerivAt hm (by simp)).1.differentiableAt

/-- Values near a boundary value are taken near the boundary point. -/
theorem Pre.local_surj (h : Pre m F) (hm : 1 ≤ m) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : ℂ, 0 < v.re → ‖v - bdry m F y * I‖ < δ → ∃ w ∈ openStrip m, ‖w - y * I‖ < ε ∧ F w = v := by
  obtain ⟨G, g⟩ := h.refl hm y
  have hs : ball ((y : ℂ) * I) (min ε 1) ⊆ ball ((y : ℂ) * I) 1 := ball_subset_ball (min_le_right _ _)
  have ho : IsOpen (G '' ball ((y : ℂ) * I) (min ε 1)) :=
    QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_ball g.dif g.inj hs isOpen_ball
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho (G (y * I)) ⟨_, mem_ball_self (by positivity), rfl⟩
  refine ⟨δ, hδ, fun v hv hvd => ?_⟩
  obtain ⟨w, hw, hwv⟩ := hb (show v ∈ ball (G (y * I)) δ by rw [g.value hm (by simp), mem_ball, dist_eq_norm]; exact hvd)
  have hre : 0 < w.re := by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h1 | h1
    · have := g.neg w (hs hw) h1; rw [hwv] at this; linarith
    · have := g.zero w (hs hw) h1; rw [hwv] at this; linarith
  refine ⟨w, ball_strip hm (hs hw) hre, ?_, by rw [← g.eq w (hs hw) hre, hwv]⟩
  rw [← dist_eq_norm]
  exact (mem_ball.1 hw).trans_le (min_le_left _ _)

/-- The ratio in the comparison of the derivatives. -/
def ratio : ℝ := 2 ^ QuantumZipper.CA.Koebe.koebeDistExp

theorem one_le_ratio : 1 ≤ ratio := Real.one_le_rpow one_le_two QuantumZipper.CA.Koebe.koebeDistExp_pos.le

theorem half_rpow : (1 / 2 : ℝ) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) = ratio := by
  rw [ratio, one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]

theorem dist_factor {t : ℝ} (h : t ≤ 1 / 2) : (1 - t) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) ≤ ratio := by
  rw [← half_rpow]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (neg_nonpos.2 QuantumZipper.CA.Koebe.koebeDistExp_pos.le)

theorem Pre.bdry_ratio (h : Pre m F) (hm : 1 ≤ m) {y y' : ℝ} (hy : |y' - y| ≤ 1 / 2) :
    deriv (bdry m F) y' ≤ ratio * deriv (bdry m F) y := by
  obtain ⟨G, g⟩ := h.refl hm y
  have h0 : |y - y| < 1 := by simp
  have h1 : |y' - y| < 1 := by linarith
  have e : ∀ t : ℝ, |t - y| < 1 → deriv (bdry m F) t = ‖deriv G (t * I)‖ := fun t ht => by
    obtain ⟨h3, h4⟩ := g.hasDerivAt hm ht
    have h5 := g.deriv_pos h hm ht
    have h6 : deriv G (t * I) = ((deriv G (t * I)).re : ℂ) := Complex.ext (by simp) (by simpa using h4)
    rw [h3.deriv]
    conv_rhs => rw [h6, norm_real, Real.norm_of_nonneg h5.le]
  rw [e y' h1, e y h0, mul_comm ratio]
  have hd : dist ((y' : ℂ) * I) (y * I) = |y' - y| := by
    rw [dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  refine (QuantumZipper.CA.Koebe.norm_deriv_le_distortion g.dif g.inj (mem_edge_ball.2 h1)).trans ?_
  refine mul_le_mul_of_nonneg_left (dist_factor (by rw [hd]; linarith)) (norm_nonneg _)

/-- Near the edge the real part is at most a multiple of the distance to the edge. -/
theorem Pre.re_le (h : Pre m F) (hm : 1 ≤ m) {w : ℂ} (hw : w ∈ openStrip m) (h2 : w.re ≤ 1 / 2) :
    (F w).re ≤ ratio * deriv (bdry m F) w.im * w.re := by
  obtain ⟨G, g⟩ := h.refl hm w.im
  have h0 : |w.im - w.im| < 1 := by simp
  have hd : dist w ((w.im : ℂ) * I) = w.re := by
    have : w - (w.im : ℂ) * I = (w.re : ℂ) := Complex.ext (by simp) (by simp)
    rw [dist_eq_norm, this, norm_real, Real.norm_of_nonneg hw.1.le]
  have hb : w ∈ ball ((w.im : ℂ) * I) 1 := by rw [mem_ball, hd]; linarith
  have h3 := QuantumZipper.CA.Koebe.norm_sub_le_growth_global g.dif g.inj hb
  have h5 := g.deriv_pos h hm h0
  have h6 : deriv G (w.im * I) = ((deriv G (w.im * I)).re : ℂ) := Complex.ext (by simp) (by simpa using (g.hasDerivAt hm h0).2)
  have h7 : ‖deriv G (w.im * I)‖ = deriv (bdry m F) w.im := by
    rw [(g.hasDerivAt hm h0).1.deriv]
    conv_lhs => rw [h6, norm_real, Real.norm_of_nonneg h5.le]
  rw [hd, h7] at h3
  have h8 : (F w).re ≤ ‖G w - G (w.im * I)‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, g.zero _ (mem_edge_ball.2 h0) (by simp), g.eq w hb hw.1, sub_zero]
  have h9 : 0 < deriv (bdry m F) w.im := by rw [(g.hasDerivAt hm h0).1.deriv]; exact h5
  have h10 := dist_factor (t := w.re / 1) (by rw [div_one]; exact h2)
  calc (F w).re ≤ _ := h8.trans h3
    _ ≤ w.re * (deriv (bdry m F) w.im * ratio) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10 h9.le) hw.1.le
    _ = _ := by ring

end IGBlueprint.Lib.N80_3Fin.Edg
