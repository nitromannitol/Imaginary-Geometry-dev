import IGBlueprint.Lib.ChartGirs
import IGBlueprint.Lib.N4_1ItoImage
import IGBlueprint.Lib.N4_1ItoNormalize
import IGBlueprint.Lib.N4_1ItoPathLive
import IGBlueprint.Lib.N4_1ItoRepresent
import IGBlueprint.Lib.N4_1TransportClosed
section
/-! A compact reflected part of the two Loewner evolutions. Time is
original capacity. The real interval contains the driver and all shared
forces, including those which have already collided. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure SharedSlab (ι : Type) (T : ℝ≥0) where
  O : Set ℂ
  left : ℝ
  right : ℝ
  s : ℝ → ℝ
  a : ℝ → ℝ
  f : ℝ → ℂ → ℂ
  w : ℝ → ℝ
  W : ℝ → ℝ
  v : ℝ → ι → ℝ
  V : ℝ → ι → ℝ
  opened : IsOpen O
  convex : Convex ℝ O
  interior : ∀ x ∈ Icc left right, (x : ℂ) ∈ O
  driver : MapsTo w (Icc 0 (T : ℝ)) (Icc left right)
  forces : ∀ i, MapsTo (fun t => v t i) (Icc 0 (T : ℝ)) (Icc left right)
  clock : ContinuousOn s (Icc 0 (T : ℝ))
  start : s 0 = 0
  speed : ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt s (a t ^ 2) t
  cont : ContinuousOn w (Icc 0 (T : ℝ))
  hol : ∀ t ∈ Icc 0 (T : ℝ), DifferentiableOn ℂ (f t) O
  inj : ∀ t ∈ Icc 0 (T : ℝ), InjOn (f t) O
  first : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 (T : ℝ) ×ˢ O)
  second : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc 0 (T : ℝ) ×ˢ O)
  slope : ∀ t ∈ Icc 0 (T : ℝ), deriv (f t) (w t) = a t
  positive : ∀ t ∈ Icc 0 (T : ℝ), 0 < a t
  mapped : ∀ t ∈ Icc 0 (T : ℝ), f t (w t) = W (s t)
  marks : ∀ t ∈ Icc 0 (T : ℝ), ∀ i, f t (v t i) = V (s t) i
  ac : ∀ i, AbsolutelyContinuousOnInterval (fun t => v t i) 0 T
  ode : ∀ i, ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) →
    w t ≠ v t i ∧ HasDerivAt (fun u => v u i) (2/(v t i-w t)) t
  flow : ∀ t ∈ Icc 0 (T : ℝ), ∀ z ∈ O, z.im ≠ 0 → f t z = f 0 z + ∫ u in (0 : ℝ)..t,
    2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z - w u)

namespace SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem driver_mem (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : (p.w t : ℂ) ∈ p.O :=
  p.interior _ (p.driver ht)

theorem velocity :
    ContinuousOn (fun x : ℝ × ℂ => chartVelocity (p.f x.1) (p.w x.1) x.2)
      (Icc 0 (T : ℝ) ×ˢ p.O) := by
  refine velocity_on_slab p.opened p.convex p.cont p.driver_mem p.hol p.inj ?_ p.first p.second
  intro t ht
  rw [p.slope t ht]
  exact Complex.ofReal_ne_zero.mpr (p.positive t ht).ne'

theorem image_force (i : ι) :
    IntervalIntegrable (fun u => 2/(p.V u i - p.W u)) volume 0 (p.s T) ∧
      (∀ u ∈ Icc 0 (p.s T), p.V u i = p.V 0 i + ∫ y in (0 : ℝ)..u, 2/(p.V y i - p.W y)) ∧
      ∀ᵐ u : ℝ, u ∈ Icc 0 (p.s T) → p.W u ≠ p.V u i :=
  force_on_chart (V := fun u => p.V u i) T.coe_nonneg p.opened p.convex p.clock p.start p.speed
    p.cont p.driver_mem p.interior (p.forces i) p.hol p.inj p.first p.second p.slope p.positive
    p.mapped (fun t ht => p.marks t ht i) (p.ac i) (p.ode i) p.flow

end SharedSlab
end IGBlueprint.Lib.N4_1
end
end
section
/-! The compensated target drift on the old clock. The pointwise
fractions need not extend continuously across the collision set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

def correction (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  chartDrift q b (p.f u) (p.w u) (fun i => p.v u i) (R u)

def drift (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((∑ i, b i / (p.w u - p.v u i)) + R u) / Real.sqrt q - p.correction q b R u

def compensator (q : ℝ) (b : ι → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..p.s t, (∑ i, b i / (p.W u - p.V u i)) / Real.sqrt q

def sliceSpeed (q : ℝ) (u v : ℝ) : ℝ :=
  (chartVelocity (p.f u) (p.w u) (p.w v)).re / Real.sqrt q

def curvature (q : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt q * (deriv (deriv (p.f u)) (p.w u)).re / 2

theorem image_compensator {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (R : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    p.compensator q b t = ∫ u in (0 : ℝ)..t,
      p.sliceSpeed q u u + p.a u * p.drift q b R u + p.curvature q u := by
  symm
  refine integral_comp_image hq b p.f p.w p.W p.v p.V R p.a p.s p.clock p.start p.speed
    (fun u hu => p.slope u (Ioo_subset_Icc_self hu))
    (fun u hu => p.positive u (Ioo_subset_Icc_self hu))
    (fun u hu => p.mapped u (Ioo_subset_Icc_self hu))
    (fun u hu => p.marks u (Ioo_subset_Icc_self hu)) ?_ ?_ ?_ ht
  · filter_upwards [ae_all_iff.mpr p.ode] with u hu h i using (hu i h).1
  · intro u hu i h
    have h' := Ioo_subset_Icc_self hu
    exact fun e => h (Complex.ofReal_injective
      (p.inj u h' (p.driver_mem u h') (p.interior _ (p.forces i h')) e))
  · intro u hu
    have h' := Ioo_subset_Icc_self hu
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp p.opened _ (p.driver_mem u h')
    exact ⟨r,hr,(p.hol u h').mono hb⟩

omit [Fintype ι] in
private theorem slice_velocity_continuous {v : ℝ} (hv : v ∈ Icc 0 (T : ℝ)) :
    ContinuousOn (fun u => chartVelocity (p.f u) (p.w u) (p.w v)) (Icc 0 (T : ℝ)) := by
  let F : ℝ → ℝ × ℂ := fun u => (u,(p.w v : ℂ))
  have hF : Continuous F := continuous_id.prodMk continuous_const
  have hm : MapsTo F (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ) ×ˢ p.O) :=
    fun u hu => ⟨hu,p.driver_mem v hv⟩
  let g : ℝ × ℂ → ℂ := fun z => chartVelocity (p.f z.1) (p.w z.1) z.2
  have hg : ContinuousOn g (Icc 0 (T : ℝ) ×ˢ p.O) := p.velocity
  have h : ContinuousOn (g ∘ F) (Icc 0 (T : ℝ)) := hg.comp hF.continuousOn hm
  have he : g ∘ F = fun u : ℝ => chartVelocity (p.f u) (p.w u) (p.w v) := by
    funext u
    rfl
  rw [← he]
  exact h

omit [Fintype ι] in
theorem slice_increment (q y : ℝ) {v t : ℝ} (hv : v ∈ Icc 0 (T : ℝ))
    (ht : t ∈ Icc 0 (T : ℝ)) :
    ((p.f t (p.w v)).re - y) / Real.sqrt q - ((p.f 0 (p.w v)).re - y) / Real.sqrt q =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q u v := by
  let F : ℝ → ℂ := fun u => p.f u (p.w v)
  let V : ℝ → ℂ := fun u => chartVelocity (p.f u) (p.w u) (p.w v)
  have hf : ContinuousOn F (Icc 0 (T : ℝ)) ∧
      ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt F (V t) t :=
    chart_flow_reflection p.opened T.coe_nonneg p.driver_mem p.hol p.inj
      p.velocity p.flow _ (p.driver_mem v hv)
  have hV : ContinuousOn V (Icc 0 (T : ℝ)) := p.slice_velocity_continuous hv
  change ((F t).re-y) / Real.sqrt q - ((F 0).re-y) / Real.sqrt q =
    ∫ u in (0 : ℝ)..t, (V u).re / Real.sqrt q
  exact scaled_slice_increments (f := F) (V := V) hf.1 hV hf.2 y (Real.sqrt q) ht

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Continuous evaluation of the stopped transition derivatives in
old time, including the two-time evaluation of the velocity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

def cut (T t : ℝ≥0) : ℝ := ↑(min t T)

theorem cut_mem (T t : ℝ≥0) : cut T t ∈ Icc 0 (T : ℝ) :=
  ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (min_le_right _ _)⟩

theorem cut_cut (T t : ℝ≥0) : cut T (min t T) = cut T t := by simp [cut]
theorem cut_eq {t T : ℝ≥0} (ht : t ≤ T) : cut T t = t := by rw [cut,min_eq_left ht]

theorem cut_real {u : ℝ} {t T : ℝ≥0} (ht : t ≤ T) (hu : u ∈ Icc 0 (t : ℝ)) :
    cut T u.toNNReal = u := by
  have h := Real.toNNReal_le_toNNReal hu.2
  rw [Real.toNNReal_coe] at h
  rw [cut_eq (h.trans ht),Real.coe_toNNReal _ hu.1]

theorem cut_int {t T : ℝ≥0} (ht : t ≤ T) (g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..t, g (cut T u.toNNReal)) = ∫ u in (0 : ℝ)..t, g u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.coe_nonneg] at hu
  dsimp only
  rw [cut_real ht hu]

theorem cut_cont (T : ℝ≥0) : Continuous (cut T) :=
  NNReal.continuous_coe.comp (continuous_id.min continuous_const)

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem cont_driver : Continuous (fun t => p.w (cut T t)) :=
  p.cont.comp_continuous (cut_cont T) (cut_mem T)

theorem cont_cut_deriv {g : ℝ → ℂ → ℂ}
    (hg : ContinuousOn (fun u : ℝ × ℂ => g u.1 u.2) (Icc 0 (T : ℝ) ×ˢ p.O)) :
    Continuous (fun t => (g (cut T t) (p.w (cut T t))).re) := by
  have h := (cut_cont T).prodMk (Complex.continuous_ofReal.comp p.cont_driver)
  exact Complex.continuous_re.comp (hg.comp_continuous h
    (fun t => ⟨cut_mem T t,p.driver_mem _ (cut_mem T t)⟩))

theorem cont_slope : Continuous (fun t => p.a (cut T t)) := by
  refine (p.cont_cut_deriv (g := fun u => deriv (p.f u)) p.first).congr ?_
  intro t
  rw [p.slope _ (cut_mem T t),Complex.ofReal_re]

theorem cont_curvature (q : ℝ) : Continuous (fun t => p.curvature q (cut T t)) :=
  (continuous_const.mul
    (p.cont_cut_deriv (g := fun u => deriv (deriv (p.f u))) p.second)).div_const _

theorem cont_slice (q : ℝ) :
    Continuous (fun u : ℝ≥0 × ℝ≥0 => p.sliceSpeed q (cut T u.1) (cut T u.2)) := by
  have h := ((cut_cont T).comp (continuous_fst (Y := ℝ≥0))).prodMk
    (Complex.continuous_ofReal.comp (p.cont_driver.comp continuous_snd))
  exact (Complex.continuous_re.comp (p.velocity.comp_continuous h
    (fun u => ⟨cut_mem T u.1,p.driver_mem _ (cut_mem T u.2)⟩))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Reading one regularized drift term at an arbitrary time. At a
contact the value uses the second derivative. This identity holds at
stopping times even when the probability of contact is positive. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem read_contact (i : ι) {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) :
    driverCorrection (p.f u) (p.w u) (p.v u i) =
      if p.w u = p.v u i then deriv (deriv (p.f u)) (p.w u) / (2 * (p.a u : ℂ))
      else (p.a u : ℂ) / ((p.W (p.s u) : ℂ) - p.V (p.s u) i) -
        1 / ((p.w u : ℂ) - p.v u i) := by
  split
  · rename_i h
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp p.opened _ (p.driver_mem _ hu)
    rw [← h,correction_diag ((p.hol u hu).mono hb) hr,p.slope u hu]
  · rename_i h
    have hn : (p.w u : ℂ) ≠ p.v u i := fun he => h (Complex.ofReal_injective he)
    have hi : p.f u (p.w u) ≠ p.f u (p.v u i) :=
      fun he => hn (p.inj u hu (p.driver_mem _ hu) (p.interior _ (p.forces i hu)) he)
    rw [correction_off hn hi,p.slope _ hu,p.mapped _ hu,p.marks _ hu i]

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {σ : Ω → ℝ≥0}
    {a : ∀ ω, SharedSlab ι (σ ω)} {t : Ω → ℝ}

theorem measurable_contact (i : ι) (ht : ∀ ω, t ω ∈ Icc 0 (σ ω : ℝ))
    (hw : Measurable fun ω => (a ω).w (t ω))
    (hv : Measurable fun ω => (a ω).v (t ω) i)
    (hW : Measurable fun ω => (a ω).W ((a ω).s (t ω)))
    (hV : Measurable fun ω => (a ω).V ((a ω).s (t ω)) i)
    (ha : Measurable fun ω => (a ω).a (t ω))
    (hh : Measurable fun ω => deriv (deriv ((a ω).f (t ω))) ((a ω).w (t ω))) :
    Measurable fun ω => driverCorrection ((a ω).f (t ω)) ((a ω).w (t ω)) ((a ω).v (t ω) i) := by
  have h := Complex.continuous_ofReal.measurable
  simp_rw [fun ω => (a ω).read_contact i (ht ω)]
  refine Measurable.ite (measurableSet_eq_fun hw hv) (hh.div (measurable_const.mul (h.comp ha))) ?_
  exact ((h.comp ha).div ((h.comp hW).sub (h.comp hV))).sub
    (measurable_const.div ((h.comp hw).sub (h.comp hv)))

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Spatial derivatives of the actual real driver chart, uniformly
on the rescaled collar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

def position (q : ℝ) (t : ℝ≥0) : ℝ := p.w (cut T t) / Real.sqrt q

def slice (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  ((p.f (cut T t) (Real.sqrt q*z : ℝ)).re - p.W 0) / Real.sqrt q

def d1 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  (deriv (p.f (cut T t)) (Real.sqrt q*z : ℝ)).re

def d2 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  Real.sqrt q * (deriv (deriv (p.f (cut T t))) (Real.sqrt q*z : ℝ)).re / 2

def d3 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  Real.sqrt q ^ 2 * (deriv (deriv (deriv (p.f (cut T t)))) (Real.sqrt q*z : ℝ)).re / 2

theorem position_cancel {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    Real.sqrt q * p.position q t = p.w (cut T t) := by
  rw [position,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']

theorem position_mem {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    p.position q t ∈ Icc (p.left / Real.sqrt q) (p.right / Real.sqrt q) :=
  ⟨div_le_div_of_nonneg_right (p.driver (cut_mem T t)).1 (Real.sqrt_nonneg _),
   div_le_div_of_nonneg_right (p.driver (cut_mem T t)).2 (Real.sqrt_nonneg _)⟩

theorem derivatives {q C : ℝ} (hq : 0 < q)
    (h3 : ∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
      |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ C)
    (t : ℝ≥0) (z : ℝ) (hz : z ∈ Icc (p.left / Real.sqrt q) (p.right / Real.sqrt q)) :
    HasDerivAt (p.slice q t) (p.d1 q t z) z ∧
      HasDerivAt (p.d1 q t) (2*p.d2 q t z) z ∧
      HasDerivAt (p.d2 q t) (p.d3 q t z) z ∧ |p.d3 q t z| ≤ C := by
  have hk := Real.sqrt_pos.mpr hq
  have hx : Real.sqrt q*z ∈ Icc p.left p.right := by
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hk).mp hz.1,(le_div_iff₀ hk).mp hz.2⟩
  have he := scaled_slice_derivatives p.opened (p.hol _ (cut_mem T t)) hk (p.W 0) z (p.interior _ hx)
  refine ⟨he.1,he.2.1,he.2.2,?_⟩
  rw [d3,Real.sq_sqrt hq.le]
  exact h3 _ (cut_mem T t) _ hx

theorem slice_eq {q : ℝ} (hq : 0 < q) (t v : ℝ≥0) :
    p.slice q t (p.position q v) =
      ((p.f (cut T t) (p.w (cut T v))).re - p.W 0) / Real.sqrt q := by
  rw [slice,p.position_cancel hq]

theorem slice_diagonal {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    p.slice q t (p.position q t) = (p.W (p.s (cut T t)) - p.W 0) / Real.sqrt q := by
  rw [p.slice_eq hq,p.mapped _ (cut_mem T t),Complex.ofReal_re]

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! The integrated velocity and image drift after stopping in old time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem slice_live {q : ℝ} (hq : 0 < q) (v : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    p.slice q t (p.position q v) - p.slice q 0 (p.position q v) =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q (cut T u.toNNReal) (cut T v) := by
  rw [p.slice_eq hq,p.slice_eq hq,cut_eq ht,cut_eq (show (0 : ℝ≥0) ≤ T from bot_le),
    NNReal.coe_zero,cut_int ht (fun u => p.sliceSpeed q u (cut T v))]
  exact p.slice_increment q (p.W 0) (cut_mem T v) ⟨t.coe_nonneg,ht⟩

variable [Fintype ι]

theorem comp_live {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (R : ℝ → ℝ)
    {t : ℝ≥0} (ht : t ≤ T) :
    p.compensator q b (cut T t) - p.compensator q b (cut T 0) =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q (cut T u.toNNReal) (cut T u.toNNReal) +
        p.a (cut T u.toNNReal) * p.drift q b R u + p.curvature q (cut T u.toNNReal) := by
  have h0 : p.compensator q b (cut T 0) = 0 := by simp [compensator,cut,p.start]
  rw [h0,sub_zero,p.image_compensator hq b R (cut_mem T t),cut_eq ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.coe_nonneg] at hu
  dsimp only
  rw [cut_real ht hu]

def innovation (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) : ℝ :=
  (p.W (p.s (cut T t)) - p.W 0) / Real.sqrt q - p.compensator q b (cut T t)

theorem innovation_zero (q : ℝ) (b : ι → ℝ) : p.innovation q b 0 = 0 := by
  simp [innovation,compensator,cut,p.start]

theorem image_equation {q : ℝ} (hq : 0 < q) (b : ι → ℝ) {B : ℝ≥0 → ℝ}
    (hB : ∀ t ≤ T, B (p.s t).toNNReal = p.innovation q b t)
    {t : ℝ≥0} (ht : t ≤ T) :
    p.W (p.s t) = p.W 0 + Real.sqrt q * B (p.s t).toNNReal +
      ∫ u in (0 : ℝ)..p.s t, ∑ i, b i / (p.W u - p.V u i) := by
  rw [hB t ht,innovation,cut_eq ht,compensator,intervalIntegral.integral_div,mul_sub,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne',mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  ring

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! The image capacity clock reads the squared derivative. Its range
contains every intermediate capacity and the transformed drift has a
continuous primitive there, even when the pointwise drift is singular. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem monotone_clock : MonotoneOn p.s (Icc 0 (T : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.clock
  · rw [interior_Icc]
    exact fun t ht => (p.speed t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(p.speed t ht).deriv]
    exact sq_nonneg _

theorem clock_mem {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) : p.s u ∈ Icc 0 (p.s T) := by
  refine ⟨?_,p.monotone_clock hu (right_mem_Icc.mpr T.coe_nonneg) hu.2⟩
  have h := p.monotone_clock (left_mem_Icc.mpr T.coe_nonneg) hu hu.1
  rwa [p.start] at h

theorem read_clock {u : ℝ} (hu : u ∈ Icc 0 (p.s T)) :
    ∃ t : ℝ≥0, t ≤ T ∧ p.s t = u := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.coe_nonneg p.clock
    (show u ∈ Icc (p.s 0) (p.s T) by rwa [p.start])
  exact ⟨⟨t,ht.1⟩,ht.2,he⟩

theorem clock_integral {t : ℝ≥0} (ht : t ≤ T) :
    p.s (cut T t) = ∫ u in (0 : ℝ)..t, p.a (cut T u.toNNReal)^2 := by
  have ha : Continuous (fun u : ℝ => p.a (cut T u.toNNReal)^2) :=
    (p.cont_slope.comp continuous_real_toNNReal).pow 2
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) t) : HasDerivAt p.s (p.a (cut T u.toNNReal)^2) u := by
    rw [cut_real ht (Ioo_subset_Icc_self hu)]
    exact p.speed u ⟨hu.1,hu.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩
  rw [cut_eq ht,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (p.clock.mono hsub) hd (ha.intervalIntegrable _ _),p.start,sub_zero]

variable [Fintype ι]

theorem image_integrable (b : ι → ℝ) :
    IntervalIntegrable (fun u => ∑ i, b i / (p.W u - p.V u i)) volume 0 (p.s T) := by
  have hi (i : ι) : IntervalIntegrable (fun u => b i / (p.W u - p.V u i)) volume 0 (p.s T) := by
    have he : (fun u => b i / (p.W u - p.V u i)) =
        fun u => (-b i / 2) * (2 / (p.V u i - p.W u)) := by
      funext u
      rw [← neg_sub (p.W u) (p.V u i),div_neg]
      ring
    rw [he]
    exact (p.image_force i).1.const_mul _
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset ι) (fun i _ => hi i)

theorem cont_innovation (q : ℝ) (b : ι → ℝ) (hW : ContinuousOn p.W (Icc 0 (p.s T))) :
    Continuous (p.innovation q b) := by
  have hs := p.clock.comp_continuous (cut_cont T) (cut_mem T)
  have hu (t : ℝ≥0) := p.clock_mem (cut_mem T t)
  have hp := intervalIntegral.continuousOn_primitive_interval'
    ((p.image_integrable b).div_const (Real.sqrt q)) left_mem_uIcc
  rw [uIcc_of_le (p.clock_mem (right_mem_Icc.mpr T.coe_nonneg)).1] at hp
  exact (((hW.comp_continuous hs hu).sub continuous_const).div_const _).sub
    (hp.comp_continuous hs hu)

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Read the transported driving noise from the current driver and
force locations. This does not require measuring the singular drift
as an integral over a random interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem compensator_read (q : ℝ) (b : ι → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    p.compensator q b t =
      (∑ i, (-b i / 2) * (p.V (p.s t) i - p.V 0 i)) / Real.sqrt q := by
  have hs := p.clock_mem ht
  have hsub : uIcc 0 (p.s t) ⊆ uIcc 0 (p.s T) := by
    rw [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  have he : (fun u => ∑ i, b i / (p.W u - p.V u i)) =
      fun u => ∑ i, (-b i / 2) * (2 / (p.V u i - p.W u)) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (p.W u) (p.V u i),div_neg]
    ring
  rw [compensator,intervalIntegral.integral_div,he,
    intervalIntegral.integral_finsetSum fun i _ =>
      (((p.image_force i).1.mono_set hsub).const_mul (-b i / 2))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,(p.image_force i).2.1 _ hs,add_sub_cancel_left]

theorem innovation_read (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) :
    p.innovation q b t = (p.W (p.s (cut T t)) - p.W 0 -
      ∑ i, (-b i / 2) * (p.V (p.s (cut T t)) i - p.V 0 i)) / Real.sqrt q := by
  rw [innovation,p.compensator_read q b (cut_mem T t),← sub_div]

theorem innovation_size (q : ℝ) (b : ι → ℝ) {A : ℝ} {D : ι → ℝ} (t : ℝ≥0)
    (hw : |p.W (p.s (cut T t)) - p.W 0| ≤ A)
    (hv : ∀ i, |p.V (p.s (cut T t)) i - p.V 0 i| ≤ D i) :
    |p.innovation q b t| ≤ (A + ∑ i, |-b i / 2| * D i) / Real.sqrt q := by
  rw [p.innovation_read,abs_div,abs_of_nonneg (Real.sqrt_nonneg q)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (abs_sub _ _).trans (add_le_add hw ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! When the underlying Brownian motion is tilted, the remaining
driver term still has integrable variation, by the force equations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem original_integrable (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : IntervalIntegrable R volume 0 T) :
    IntervalIntegrable (fun u => (∑ i, b i / (p.w u - p.v u i)) + R u) volume 0 T := by
  have hi (i : ι) : IntervalIntegrable (fun u => b i / (p.w u - p.v u i)) volume 0 T := by
    have h := (integrate_real_velocity T.coe_nonneg (p.ac i)
      (g := fun u => 2 / (p.v u i - p.w u)) ((p.ode i).mono fun _ hu h => (hu h).2)).1
    have he : (fun u => b i / (p.w u - p.v u i)) =
        fun u => (-b i / 2) * (2 / (p.v u i - p.w u)) := by
      funext u
      rw [← neg_sub (p.w u) (p.v u i),div_neg]
      ring
    rw [he]
    exact h.const_mul _
  have hsum : IntervalIntegrable (fun u => ∑ i, b i / (p.w u - p.v u i)) volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset ι)
      (fun i _ => hi i)
  exact hsum.add hR

theorem tilted_driver {q : ℝ} (hq : 0 < q) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : IntervalIntegrable R volume 0 T) (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    {β M : ℝ≥0 → ℝ}
    (hw : ∀ t ≤ T, p.w t = Real.sqrt q * β t +
       ∫ u in (0 : ℝ)..t, (∑ i, b i / (p.w u - p.v u i)) + R u)
    (hm : ∀ t ≤ T, M t = β t + ∫ u in (0 : ℝ)..t, p.correction q b R u) :
    IntervalIntegrable (p.drift q b R) volume 0 T ∧
      ∀ t ≤ T, p.w t / Real.sqrt q = M t + ∫ u in (0 : ℝ)..t, p.drift q b R u := by
  have hi := p.original_integrable b hR
  have hj := he.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  refine ⟨(hi.div_const _).sub hj,fun t ht => ?_⟩
  have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  simp only [hw t ht,hm t ht,drift]
  rw [intervalIntegral.integral_sub ((hi.div_const (Real.sqrt q)).mono_set hs) (hj.mono_set hs),
    intervalIntegral.integral_div,add_div,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hq).ne']
  ring

theorem drift_bound {b : ℝ → ℝ} {K : ℝ} (hi : IntervalIntegrable b volume 0 T)
    (hL : (∫ u in (0 : ℝ)..T, 2 + |b u|) ≤ K) (t : ℝ≥0) :
    |∫ u in (0 : ℝ)..cut T t, b u| ≤ K := by
  have ht := cut_mem T t
  have hs : uIcc 0 (cut T t) ⊆ uIcc 0 (T : ℝ) := by
    rw [uIcc_of_le ht.1,uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc_right ht.2
  have hh : IntervalIntegrable (fun u => 2 + |b u|) volume 0 T :=
    intervalIntegrable_const.add hi.abs
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  refine (intervalIntegral.integral_mono_on ht.1 (hi.abs.mono_set hs) (hh.mono_set hs)
    (fun _ _ => le_add_of_nonneg_left (by norm_num))).trans ?_
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun u => add_nonneg (by norm_num) (abs_nonneg (b u))) hh).trans hL

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Stopped Itô data for the transformed driver under the change of
measure. The bounds on the derivatives are spatial, while the bound
on the force drift is only an integral bound. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem path_data {q K C : ℝ} (hq : 0 < q) (b : ι → ℝ) {R : ℝ → ℝ}
    {M : ℝ≥0 → ℝ} (hc : Continuous M)
    (hi : IntervalIntegrable (p.drift q b R) volume 0 T)
    (hm : ∀ t ≤ T, p.w t / Real.sqrt q = M t + ∫ u in (0 : ℝ)..t, p.drift q b R u)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), |p.w t / Real.sqrt q| ≤ K)
    (hv : ∀ t ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q t v| ≤ K)
    (h3 : ∀ t ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
      |q * (deriv (deriv (deriv (p.f t))) (x : ℂ)).re / 2| ≤ C)
    (hL : (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤ K) :
    Nonempty (ChartPathData (fun t => M (min t T))
      (fun t => M (min t T) ^ 2 - ↑(min t T)) (p.innovation q b)
      (fun t => p.a (cut T t)) (fun t => p.curvature q (cut T t)) K C) := by
  let A := fun t => ∫ u in (0 : ℝ)..cut T t, p.drift q b R u
  let J := fun t => p.compensator q b (cut T t)
  let Z := fun u : ℝ≥0 × ℝ≥0 => p.sliceSpeed q (cut T u.1) (cut T u.2)
  have hD (t : ℝ≥0) : p.a (cut T t) = p.d1 q t (p.position q t) := by
    rw [d1,p.position_cancel hq,p.slope _ (cut_mem T t),Complex.ofReal_re]
  have hH (t : ℝ≥0) : p.curvature q (cut T t) = p.d2 q t (p.position q t) := by
    rw [d2,p.position_cancel hq];rfl
  have hA (t : ℝ≥0) (ht : t ≤ T) :
      A t - A 0 = ∫ u in (0 : ℝ)..t, p.drift q b R u := by
    dsimp only [A]
    rw [cut_eq ht,cut_eq (show (0 : ℝ≥0) ≤ T from bot_le),NNReal.coe_zero]
    simp
  refine path_data_live (r := T) (X := p.position q) (B := A) (J := J) (R := Z)
    (f := p.slice q) (d := p.d1 q) (h := p.d2 q) (j := p.d3 q)
    (l := p.left / Real.sqrt q) (y := p.right / Real.sqrt q)
    (fun t => hm _ (min_le_right t T)) ?_ hD hH hi
    (hc.comp (continuous_id.min continuous_const)) (p.cont_driver.div_const _)
    p.cont_slope (p.cont_curvature q) (p.cont_slice q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA (fun v _ ht => p.slice_live hq v ht)
    (fun _ ht => p.comp_live hq b R ht) (p.derivatives hq h3) (p.position_mem hq)
    (fun t => hx _ (cut_mem T t)) (drift_bound hi hL)
    (fun u => hv _ (cut_mem T u.1) _ (cut_mem T u.2)) hL
  · intro t
    rw [p.slice_diagonal hq];rfl
  · intro t
    simp
  · intro t
    simp only [A,cut_cut]
  · intro t
    simp only [J,cut_cut]
  · intro t
    funext z
    simp only [slice,cut_cut]
  · intro t
    funext z
    simp only [d1,cut_cut]
  · intro t
    funext z
    simp only [d2,cut_cut]
  · intro t v
    simp only [Z,cut_cut]

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Continuity of the image driver. The common clock is a quotient map
onto its range on the compact interval. No inverse regularity is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem mapped_cont : ContinuousOn (fun t => p.W (p.s t)) (Icc 0 (T : ℝ)) := by
  let x : ℂ := p.w 0
  have hx : x ∈ p.O := p.driver_mem 0 (left_mem_Icc.mpr T.coe_nonneg)
  have hf := (chart_flow_reflection p.opened T.coe_nonneg p.driver_mem p.hol p.inj
    p.velocity p.flow x hx).1.domRestrict
  have hc : Continuous fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2))
      (univ ×ˢ p.O) (Icc 0 (T : ℝ) ×ˢ p.O) := fun u h => ⟨u.1.property,h.2⟩
  have hw : Continuous fun u : Icc (0 : ℝ) T => (p.w u : ℂ) :=
    Complex.continuous_ofReal.comp p.cont.domRestrict
  have hd := continuous_dslope_family (f := fun u : Icc (0 : ℝ) T => p.f u)
    p.opened p.convex (continuous_const (y := x)) hw (fun _ => hx)
    (fun u => p.driver_mem _ u.property) (fun u => p.hol _ u.property)
    (p.first.comp hc.continuousOn hm)
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (Complex.continuous_re.comp (((hw.sub (continuous_const (y := x))).smul hd).add hf)).congr ?_
  intro u
  change (((p.w u : ℂ) - x) • dslope (p.f u) x (p.w u) + p.f u x).re = _
  rw [sub_smul_dslope,sub_add_cancel,p.mapped _ u.property,Complex.ofReal_re]
  all_goals rfl

theorem image_cont : ContinuousOn p.W (Icc 0 (p.s T)) := by
  let g : Icc (0 : ℝ) T → Icc 0 (p.s T) := fun t => ⟨_,p.clock_mem t.property⟩
  have hs : Function.Surjective g := by
    intro u
    obtain ⟨t,ht,he⟩ := p.read_clock u.property
    exact ⟨⟨t,t.coe_nonneg,ht⟩,Subtype.ext he⟩
  have hc : Continuous g := p.clock.domRestrict.subtype_mk _
  have hq := IsQuotientMap.of_surjective_continuous hs hc
  exact continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr p.mapped_cont.domRestrict)

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Analytic localization for the stopped moving chart. Derivatives and
the normalized driver are bounded on the compact collar. The bound for
the singular part is imposed on total variation only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

structure Bounds (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (K C c : ℝ) : Prop where
  time : (T : ℝ) ≤ K
  location : ∀ u ∈ Icc 0 (T : ℝ), |p.w u / Real.sqrt q| ≤ K
  velocity : ∀ u ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q u v| ≤ K
  third : ∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
    |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ C
  variation : (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤ K
  speed : ∀ u ∈ Icc 0 (T : ℝ), c ≤ p.a u ^ 2 ∧ p.a u ^ 2 ≤ K
  curvature : ∀ u ∈ Icc 0 (T : ℝ), |p.curvature q u| ≤ K
  innovation : ∀ t ≤ T, |p.innovation q b t| ≤ K
  capacity : p.s T ≤ K

variable {p} {q K C c : ℝ} {b : ι → ℝ} {R : ℝ → ℝ}

theorem Bounds.slope_bound (h : p.Bounds q b R K C c) (hK : 1 ≤ K) (t : ℝ≥0) :
    |p.a (cut T t)| ≤ K := by
  have hv := (h.speed _ (cut_mem T t)).2
  rw [abs_of_pos (p.positive _ (cut_mem T t))]
  nlinarith [sq_nonneg (p.a (cut T t) - 1)]

theorem Bounds.capacity_bound (h : p.Bounds q b R K C c) (t : ℝ≥0) :
    |p.s (cut T t)| ≤ K := by
  have hs := p.clock_mem (cut_mem T t)
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans h.capacity

theorem Bounds.innovation_bound (h : p.Bounds q b R K C c) (t : ℝ≥0) :
    |p.innovation q b t| ≤ K := by
  have hi := h.innovation _ (min_le_right t T)
  simpa only [SharedSlab.innovation,cut_cut] using hi

theorem Bounds.to_data (h : p.Bounds q b R K C c)
    (hq : 0 < q) (hR : IntervalIntegrable R volume 0 T)
    (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    {β M : ℝ≥0 → ℝ} (hc : Continuous M)
    (hw : ∀ t ≤ T, p.w t = Real.sqrt q * β t +
       ∫ u in (0 : ℝ)..t, (∑ i, b i / (p.w u - p.v u i)) + R u)
    (hm : ∀ t ≤ T, M t = β t + ∫ u in (0 : ℝ)..t, p.correction q b R u) :
    Nonempty (ChartPathData (fun t => M (min t T))
      (fun t => M (min t T) ^ 2 - ↑(min t T)) (p.innovation q b)
      (fun t => p.a (cut T t)) (fun t => p.curvature q (cut T t)) K C) := by
  obtain ⟨hi,hm'⟩ := p.tilted_driver hq b hR he hw hm
  exact p.path_data hq b hc hi hm' h.location h.velocity h.third h.variation

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! On the equivalent measure the transformed driver solves the
force equation driven by a genuine Brownian motion in the inverse
clock filtration, up to the full image of the stopping interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
open InteractingSLE.ZhanGT4

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {Q : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)}

structure AdaptedChart (𝓕 : Filtration ℝ≥0 mΩ) (p : ∀ ω, SharedSlab ι (σ ω))
    (q : ℝ) (b : ι → ℝ) : Prop where
  stop : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)
  slope : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)
  curvature : StronglyAdapted 𝓕 fun t ω => (p ω).curvature q (cut (σ ω) t)
  innovation : StronglyAdapted 𝓕 fun t ω => (p ω).innovation q b t
  capacity : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t)

theorem image_motion (hq : 0 < q) (hK : 1 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : AdaptedChart 𝓕 p q b) (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    {M : ℝ≥0 → Ω → ℝ} (hm : IsFilteredBrownianReal 𝓕 M Q)
    (hmc : ∀ ω, Continuous (M · ω)) (hmK : ∀ t ω, |M (min t (σ ω)) ω| ≤ K)
    (hp : ∀ᵐ ω ∂Q, Nonempty (ChartPathData (fun t => M (min t (σ ω)) ω)
      (fun t => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) ((p ω).innovation q b)
      (fun t => (p ω).a (cut (σ ω) t)) (fun t => (p ω).curvature q (cut (σ ω) t)) K C)) :
    let L := fun ω (t : ℝ≥0) => (p ω).s (cut (σ ω) t) + ((t : ℝ) - cut (σ ω) t)
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock L u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock L u ω ≤ invClock L v ω)
      (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
      (∀ ω, Continuous (B · ω)) ∧
      ∀ ω, ∀ u ∈ Icc 0 ((p ω).s (σ ω)), (p ω).W u =
        (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
          ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i) := by
  have hm' := moving_chart_representation hm hmc ha.stop hK hC (fun ω => (h ω).time) hmK
    ha.slope ha.curvature ha.innovation ha.capacity
    (fun t ω => (h ω).slope_bound hK t)
    (fun t ω => (h ω).curvature _ (cut_mem _ t))
    (fun t ω => (h ω).innovation_bound t) (fun t ω => (h ω).capacity_bound t)
    (fun ω => (p ω).cont_innovation q b (p ω).image_cont)
    (fun ω => (p ω).cont_slope)
    (fun t ω => by simp only [innovation,cut_cut])
    (fun t ω => by rw [cut_cut]) (fun t ω => by rw [cut_cut])
    (fun ω _ ht => (p ω).clock_integral ht) hp
    (fun ω => (p ω).innovation_zero q b)
    (fun ω => (p ω).clock.comp_continuous (cut_cont _) (cut_mem _)) hc hc1
    (fun ω t _ => (h ω).speed _ (cut_mem _ t))
  obtain ⟨hτ,hmono,B,hB,hBc,hread⟩ := hm'
  refine ⟨hτ,hmono,B,hB,hBc,?_⟩
  intro ω u hu
  obtain ⟨t,ht,rfl⟩ := (p ω).read_clock hu
  apply (p ω).image_equation hq b (B := (B · ω)) _ ht
  intro v hv
  simpa only [cut_eq hv] using hread ω v hv

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Adaptedness of the image innovation follows directly from observations
at the stopped time and time zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

theorem adapted_of_observations (q : ℝ) (b : ι → ℝ)
    (hs : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (ha : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t))
    (hh : StronglyAdapted 𝓕 fun t ω => (p ω).curvature q (cut (σ ω) t))
    (hc : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t))
    (hw : StronglyAdapted 𝓕 fun t ω => (p ω).W ((p ω).s (cut (σ ω) t)))
    (hv : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).V ((p ω).s (cut (σ ω) t)) i) :
    AdaptedChart 𝓕 p q b := by
  refine ⟨hs,ha,hh,?_,hc⟩
  intro t
  have h0 : Measurable[𝓕 t] fun ω => (p ω).W 0 := by
    simpa [cut,SharedSlab.start] using
      (hw 0).measurable.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
  have h1 (i : ι) : Measurable[𝓕 t] fun ω => (p ω).V 0 i := by
    simpa [cut,SharedSlab.start] using
      (hv i 0).measurable.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
  simp only [innovation_read]
  exact (((hw t).measurable.sub h0).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hv i t).measurable.sub (h1 i)))).div_const _ |>.stronglyMeasurable

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Adaptedness of both the correction and the transformed driving
system from the stopped real coordinates and two chart derivatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

structure Observed (𝓕 : Filtration ℝ≥0 mΩ) (p : ∀ ω, SharedSlab ι (σ ω))
    (R : Ω → ℝ → ℝ) : Prop where
  stop : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)
  w : StronglyAdapted 𝓕 fun t ω => (p ω).w (cut (σ ω) t)
  v : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).v (cut (σ ω) t) i
  W : StronglyAdapted 𝓕 fun t ω => (p ω).W ((p ω).s (cut (σ ω) t))
  V : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).V ((p ω).s (cut (σ ω) t)) i
  clock : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t)
  slope : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)
  second : StronglyAdapted 𝓕 fun t ω =>
    deriv (deriv ((p ω).f (cut (σ ω) t))) ((p ω).w (cut (σ ω) t))
  remote : StronglyAdapted 𝓕 fun t ω => R ω (cut (σ ω) t)

variable {R : Ω → ℝ → ℝ}

theorem Observed.chart (h : Observed 𝓕 p R) (q : ℝ) (b : ι → ℝ) :
    AdaptedChart 𝓕 p q b := by
  refine adapted_of_observations q b h.stop h.slope ?_ h.clock h.W h.V
  intro t
  exact ((measurable_const.mul (Complex.continuous_re.measurable.comp
    (h.second t).measurable)).div_const _).stronglyMeasurable

theorem Observed.drift (h : Observed 𝓕 p R) (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => (p ω).correction q b (R ω) (cut (σ ω) t) := by
  have hi (i : ι) := measurable_contact (mΩ := 𝓕 t) (a := p)
    (t := fun ω => cut (σ ω) t) i (fun ω => cut_mem _ _)
    (h.w t).measurable (h.v i t).measurable (h.W t).measurable (h.V i t).measurable
    (h.slope t).measurable (h.second t).measurable
  have hc := Complex.continuous_ofReal.measurable
  unfold correction chartDrift
  simp_rw [fun ω => (p ω).slope _ (cut_mem (σ ω) t)]
  exact (Complex.continuous_re.measurable.comp
    ((((measurable_const.mul (h.second t).measurable).div (hc.comp (h.slope t).measurable)).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (hi i))).add
        (hc.comp (h.remote t).measurable))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Continuity of the Brownian drift on a compact reflected slab.
Only the remote term needs an extra continuity hypothesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem force_regular (i : ι) :
    ContinuousOn (fun u => driverCorrection (p.f u) (p.w u) (p.v u i)) (Icc 0 (T : ℝ)) := by
  have hv := (p.ac i).continuousOn
  rw [uIcc_of_le T.coe_nonneg] at hv
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2))
      (univ ×ˢ p.O) (Icc 0 (T : ℝ) ×ˢ p.O) := fun u h => ⟨u.1.property,h.2⟩
  refine continuous_correction (X := Icc (0 : ℝ) T) (f := fun u : Icc (0 : ℝ) T => p.f u)
    (w := fun u : Icc (0 : ℝ) T => (p.w u : ℂ))
    (v := fun u : Icc (0 : ℝ) T => (p.v u i : ℂ)) p.opened p.convex
    (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp p.cont))
    (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hv))
    (fun u => p.driver_mem _ u.property) (fun u => p.interior _ (p.forces i u.property))
    (fun u => p.hol _ u.property) (fun u => p.inj _ u.property) ?_
    (p.first.comp hc.continuousOn hm) (p.second.comp hc.continuousOn hm)
  intro u
  rw [p.slope _ u.property]
  exact Complex.ofReal_ne_zero.mpr (p.positive _ u.property).ne'

theorem correction_cont [Fintype ι] (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 (T : ℝ))) :
    ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)) := by
  have hw := continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn p.cont)
  have hm : MapsTo (fun t => (t,(p.w t : ℂ))) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ) ×ˢ p.O) :=
    fun t ht => ⟨ht,p.driver_mem t ht⟩
  have ha (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : deriv (p.f t) (p.w t) ≠ 0 := by
    rw [p.slope _ ht]
    exact Complex.ofReal_ne_zero.mpr (p.positive _ ht).ne'
  have hs : ContinuousOn (fun t => ∑ i, (b i : ℂ) *
      driverCorrection (p.f t) (p.w t) (p.v t i)) (Icc 0 (T : ℝ)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (p.force_regular i)
  exact (Complex.continuous_re.comp_continuousOn
    ((((continuousOn_const.mul (p.second.comp hw hm)).div (p.first.comp hw hm) ha).sub hs).add
      (Complex.continuous_ofReal.comp_continuousOn hR))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Compact localization of the quantitative hypotheses used by the
stopped chart representation. All bounds here concern one actual slab;
the probabilistic localization will choose a common bound at a stop. -/
set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem exists_compact_bounds (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 (T : ℝ)))
    (hthird : ContinuousOn (fun u : ℝ × ℝ =>
      (deriv (deriv (deriv (p.f u.1))) (u.2 : ℂ)).re)
      (Icc 0 (T : ℝ) ×ˢ Icc p.left p.right)) :
    ∃ K C c : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      IntervalIntegrable (p.drift q b R) volume 0 T ∧ p.Bounds q b R K C c := by
  let I : Set ℝ≥0 := Icc 0 T
  have hI : IsCompact I := isCompact_Icc
  have hI0 : (0 : ℝ≥0) ∈ I := ⟨le_rfl,bot_le⟩
  obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn
    ((p.cont_driver.div_const (Real.sqrt q)).continuousOn)
  obtain ⟨B,hB⟩ := (hI.prod hI).exists_bound_of_continuousOn (p.cont_slice q).continuousOn
  obtain ⟨D,hD⟩ := hI.exists_bound_of_continuousOn ((p.cont_slope.pow 2).continuousOn)
  obtain ⟨E,hE⟩ := hI.exists_bound_of_continuousOn (p.cont_curvature q).continuousOn
  obtain ⟨F,hF⟩ := hI.exists_bound_of_continuousOn (p.cont_innovation q b p.image_cont).continuousOn
  have hc3 : ContinuousOn (fun u : ℝ × ℝ =>
      q * (deriv (deriv (deriv (p.f u.1))) (u.2 : ℂ)).re / 2)
      (Icc 0 (T : ℝ) ×ˢ Icc p.left p.right) :=
    (continuousOn_const.mul hthird).div_const 2
  obtain ⟨G,hG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc3
  obtain ⟨r,hr,hmin⟩ := hI.exists_isMinOn ⟨0,hI0⟩ (p.cont_slope.pow 2).continuousOn
  let c := min 1 (p.a (cut T r)^2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos (p.positive _ (cut_mem T r)))
  let V := ∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|
  let K := 1 + (T : ℝ) + |A| + |B| + |D| + |E| + |F| + |V| + |p.s T|
  have hK₀ : 1 ≤ K := by
    dsimp [K]
    linarith [T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,
      abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hAK : A ≤ K := by
    dsimp [K]
    linarith [le_abs_self A,T.coe_nonneg,abs_nonneg B,
      abs_nonneg D,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hBK : B ≤ K := by
    dsimp [K]
    linarith [le_abs_self B,T.coe_nonneg,abs_nonneg A,
      abs_nonneg D,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hDK : D ≤ K := by
    dsimp [K]
    linarith [le_abs_self D,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hEK : E ≤ K := by
    dsimp [K]
    linarith [le_abs_self E,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg D,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hFK : F ≤ K := by
    dsimp [K]
    linarith [le_abs_self F,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg D,abs_nonneg E,abs_nonneg V,abs_nonneg (p.s T)]
  have ht (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : u.toNNReal ∈ I :=
    ⟨bot_le,by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hu.2⟩
  have hi := p.original_integrable b (hR.intervalIntegrable_of_Icc T.coe_nonneg)
  have hDint : IntervalIntegrable (p.drift q b R) volume 0 T :=
    (hi.div_const _).sub ((p.correction_cont q b hR).intervalIntegrable_of_Icc T.coe_nonneg)
  refine ⟨K,|G|,c,hK₀,abs_nonneg _,hc,min_le_left _ _,hDint,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [K]
    linarith [abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,abs_nonneg F,
      abs_nonneg V,abs_nonneg (p.s T)]
  · intro u hu
    have h := hA _ (ht u hu)
    rw [Real.norm_eq_abs,cut_real le_rfl hu] at h
    exact h.trans hAK
  · intro u hu v hv
    have h := hB (u.toNNReal,v.toNNReal) ⟨ht u hu,ht v hv⟩
    rw [Real.norm_eq_abs,cut_real le_rfl hu,cut_real le_rfl hv] at h
    exact h.trans hBK
  · intro u hu x hx
    have h : |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ G := by
      simpa only [Real.norm_eq_abs] using hG (u,x) ⟨hu,hx⟩
    exact h.trans (le_abs_self G)
  · dsimp [K]
    linarith [le_abs_self V,T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,
      abs_nonneg F,abs_nonneg (p.s T)]
  · intro u hu
    have h₀ := hmin (ht u hu)
    have h₁ : ‖p.a (cut T u.toNNReal)^2‖ ≤ D := hD _ (ht u hu)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),cut_real le_rfl hu] at h₁
    change p.a (cut T r)^2 ≤ p.a (cut T u.toNNReal)^2 at h₀
    rw [cut_real le_rfl hu] at h₀
    exact ⟨(min_le_right _ _).trans h₀,h₁.trans hDK⟩
  · intro u hu
    have h := hE _ (ht u hu)
    rw [Real.norm_eq_abs,cut_real le_rfl hu] at h
    exact h.trans hEK
  · intro t ht'
    have h := hF t ⟨bot_le,ht'⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans hFK
  · dsimp [K]
    linarith [le_abs_self (p.s T),T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,
      abs_nonneg E,abs_nonneg F,abs_nonneg V]

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Each shared force remains on its original side of the driving
function. Even without separation its total variation is bounded by
the width of the interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

def sided (i : ι) : Prop :=
  (∀ u ∈ Icc 0 (T : ℝ), p.w u ≤ p.v u i) ∨ (∀ u ∈ Icc 0 (T : ℝ), p.v u i ≤ p.w u)

theorem force_size (i : ι) (h : p.sided i) :
    (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) ≤ p.right - p.left := by
  have h0 := p.forces i (left_mem_Icc.mpr T.coe_nonneg)
  have h1 := p.forces i (right_mem_Icc.mpr T.coe_nonneg)
  have he := (integrate_real_velocity T.coe_nonneg (p.ac i)
    (g := fun u => 2 / (p.v u i - p.w u)) ((p.ode i).mono fun _ hu h => (hu h).2)).2
    _ (right_mem_Icc.mpr T.coe_nonneg)
  rcases h with h|h
  · have e : (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) =
        ∫ u in (0 : ℝ)..T, 2 / (p.v u i - p.w u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      exact abs_of_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr (h u hu)))
    rw [e]
    linarith [h0.1,h1.2]
  · have e : (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) =
        ∫ u in (0 : ℝ)..T, -(2 / (p.v u i - p.w u)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      exact abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_two
        (sub_nonpos.mpr (h u hu)))
    rw [e,intervalIntegral.integral_neg]
    linarith [h0.2,h1.1]

theorem weighted_size [Fintype ι] (b : ι → ℝ) (h : ∀ i, p.sided i) :
    (∫ u in (0 : ℝ)..T, |∑ i, b i / (p.w u - p.v u i)|) ≤
      ∑ i, |-b i / 2| * (p.right - p.left) := by
  have hi (i : ι) : IntervalIntegrable (fun u => 2 / (p.v u i - p.w u)) volume 0 T :=
    (integrate_real_velocity T.coe_nonneg (p.ac i)
      ((p.ode i).mono fun _ hu h => (hu h).2)).1
  have he : (fun u => ∑ i, b i / (p.w u - p.v u i)) =
      fun u => ∑ i, (-b i / 2) * (2 / (p.v u i - p.w u)) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (p.w u) (p.v u i),div_neg]
    ring
  have hi₁ := IntervalIntegrable.sum Finset.univ (fun i _ => (hi i).const_mul (-b i / 2))
  have hi₂ := IntervalIntegrable.sum Finset.univ (fun i _ => (hi i).abs.const_mul |-b i / 2|)
  rw [Finset.sum_fn] at hi₁ hi₂
  simp only [congrFun he]
  refine (intervalIntegral.integral_mono_on T.coe_nonneg hi₁.abs hi₂ ?_).trans ?_
  · intro u _
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun i => (-b i / 2) * (2 / (p.v u i - p.w u))) Finset.univ
  rw [intervalIntegral.integral_finsetSum fun i _ => (hi i).abs.const_mul |-b i / 2|]
  simp only [intervalIntegral.integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p.force_size i (h i)) (abs_nonneg _)

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Bounded Girsanov on a reflected collar. The stopped correction is
continuous through force contacts. Its Brownian integral is needed only
before the cut, even though the new noise is defined for all time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {P : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)} {β : ℝ≥0 → Ω → ℝ}

theorem tilt (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    (hm : ∀ t, Measurable[𝓕 t] fun ω => (p ω).correction q b (R ω) (cut (σ ω) t))
    (hc : ∀ ω, ContinuousOn ((p ω).correction q b (R ω)) (Icc 0 (σ ω : ℝ)))
    {L A : ℝ} (hl : 0 ≤ L) (he : ∀ ω, ∀ u ∈ Icc 0 (σ ω : ℝ), |(p ω).correction q b (R ω) u| ≤ L)
    (hb : ∀ t ω, |β (min t (σ ω)) ω| ≤ A) (hK : ∀ ω, A + L*(σ ω : ℝ) ≤ K) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ M : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓕 M Q ∧ (∀ ω, Continuous (M · ω)) ∧
      (∀ t ω, |M (min t (σ ω)) ω| ≤ K) ∧
      ∀ ω, ∀ t ≤ σ ω, M t ω = β t ω +
        ∫ u in (0 : ℝ)..t, (p ω).correction q b (R ω) u := by
  have := hβ.isProbabilityMeasure'
  let Y := fun t ω => (p ω).correction q b (R ω) (cut (σ ω) t)
  let F := fun x : ℝ => (projIcc (-L) L (neg_le_self hl) x : ℝ)
  have hf (x) : |F x| ≤ L := abs_le.mpr (projIcc _ _ (neg_le_self hl) x).property
  have hy (ω : Ω) : Continuous (Y · ω) :=
    (hc ω).comp_continuous (cut_cont _) (cut_mem _)
  obtain ⟨Q,hQ,M,hM,hMc,hchange⟩ := ChartGirs.exists_girsanov hβ hβc (Y := Y)
    hm hy (F := F) (by unfold F; fun_prop) hf K.toNNReal
  have heq (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) : M t ω = β t ω +
      ∫ u in (0 : ℝ)..t, (p ω).correction q b (R ω) u := by
    have ht' : t ≤ K.toNNReal := NNReal.coe_le_coe.mp
      (((NNReal.coe_le_coe.mpr ht).trans (h ω).time).trans (Real.le_coe_toNNReal K))
    rw [hchange ω t ht']
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hi := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) hu
    dsimp only [Y]
    rw [cut_real ht hu]
    exact congrArg Subtype.val (projIcc_of_mem (neg_le_self hl) (abs_le.mp (he ω u hi)))
  refine ⟨Q,hQ,M,hM,hMc,?_,heq⟩
  intro t ω
  rw [heq ω _ (min_le_right _ _)]
  refine (abs_add_le _ _).trans ((add_le_add (hb t ω) ?_).trans (hK ω))
  have ht := cut_mem (σ ω) t
  have hu : ∀ u ∈ uIoc 0 (cut (σ ω) t), ‖(p ω).correction q b (R ω) u‖ ≤ L := by
    intro u hu
    rw [uIoc_of_le ht.1] at hu
    rw [Real.norm_eq_abs]
    exact he ω u ⟨hu.1.le,hu.2.trans ht.2⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left ht.2 hl)

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! Local covariance of the shared Loewner system on the stopped collar.
The new experiment lives on the original sample space with an equivalent
probability, and the new filtration is the actual inverse-clock filtration. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
open InteractingSLE.ZhanGT4

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {P : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)} {β : ℝ≥0 → Ω → ℝ}

theorem local_system (hq : 0 < q) (hK : 1 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (ha : Observed 𝓕 p R) (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    (hR : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    {L A : ℝ} (hl : 0 ≤ L) (he : ∀ ω, ∀ u ∈ Icc 0 (σ ω : ℝ), |(p ω).correction q b (R ω) u| ≤ L)
    (hb : ∀ t ω, |β (min t (σ ω)) ω| ≤ A) (hcap : ∀ ω, A + L*(σ ω : ℝ) ≤ K)
    (hw : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, (p ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((p ω).w u - (p ω).v u i)) + R ω u) :
    let J := fun ω (t : ℝ≥0) => (p ω).s (cut (σ ω) t) + ((t : ℝ) - cut (σ ω) t)
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
        (hmono : ∀ u v, u ≤ v → ∀ ω, invClock J u ω ≤ invClock J v ω)
        (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, ∀ u ∈ Icc 0 ((p ω).s (σ ω)), (p ω).W u =
        (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
          ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i)) ∧
      ∀ ω i, let s := (p ω).s (σ ω)
             let V := fun u => (p ω).V u i
             let W := (p ω).W
             IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 s ∧
             (∀ u ∈ Icc 0 s, V u = V 0 + ∫ y in (0 : ℝ)..u, 2/(V y-W y)) ∧
             ∀ᵐ u : ℝ, u ∈ Icc 0 s → W u ≠ V u := by
  have hd (ω : Ω) := (p ω).correction_cont q b (hR ω)
  obtain ⟨Q,hQ,M,hM,hMc,hMK,heq⟩ := tilt hβ hβc h (ha.drift q b) hd hl he hb hcap
  have hp : ∀ᵐ ω ∂Q, Nonempty (ChartPathData (fun t => M (min t (σ ω)) ω)
      (fun t => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) ((p ω).innovation q b)
      (fun t => (p ω).a (cut (σ ω) t)) (fun t => (p ω).curvature q (cut (σ ω) t)) K C) := by
    apply hQ.ac.ae_le
    filter_upwards [hw] with ω hw
    exact (h ω).to_data hq ((hR ω).intervalIntegrable_of_Icc (σ ω).coe_nonneg) (hd ω) (hMc ω) hw (heq ω)
  obtain ⟨hτ,hmono,B,hB,hBc,hW⟩ := image_motion hq hK hC hc hc1 (ha.chart q b) h hM hMc hMK hp
  exact ⟨Q,hQ,hτ,hmono,B,hB,hBc,hW,fun ω i => (p ω).image_force i⟩

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
section
/-! A deterministic localization bound for the drift after the tilt.
It depends on the collar width, time and the two regular drifts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem variation_bound (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ} {F L : ℝ}
    (h : ∀ i, p.sided i) (hR : IntervalIntegrable R volume 0 T)
    (hf : ∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ F)
    (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    (hl : ∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ L) :
    (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤
      (T : ℝ) * (2 + (F / Real.sqrt q + L)) +
      (∑ i, |-b i / 2| * (p.right - p.left)) / Real.sqrt q := by
  have hi := p.original_integrable b hR
  have hd : IntervalIntegrable (p.drift q b R) volume 0 T :=
    (hi.div_const _).sub (he.intervalIntegrable_of_Icc T.coe_nonneg)
  have hj : IntervalIntegrable (fun u => ∑ i, b i / (p.w u - p.v u i)) volume 0 T := by
    have ha : (fun u => (∑ i, b i / (p.w u - p.v u i)) + R u - R u) =
        fun u => ∑ i, b i / (p.w u - p.v u i) := by funext u; ring
    rw [← ha]
    exact hi.sub hR
  have hk : IntervalIntegrable (fun _ => 2 + (F / Real.sqrt q + L)) volume 0 T :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on T.coe_nonneg (intervalIntegrable_const.add hd.abs)
    (hk.add (hj.abs.div_const (Real.sqrt q))) ?_).trans ?_
  · intro u hu
    let x := ∑ i, b i / (p.w u - p.v u i)
    have h₁ := (abs_add_le x (R u)).trans (add_le_add le_rfl (hf u hu))
    have h₂ := div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg q)
    rw [add_div] at h₂
    unfold drift
    have h₃ := abs_sub ((x + R u) / Real.sqrt q) (p.correction q b R u)
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg q)] at h₃
    change 2 + |(x + R u) / Real.sqrt q - p.correction q b R u| ≤
      2 + (F / Real.sqrt q + L) + |x| / Real.sqrt q
    linarith [hl u hu]
  rw [intervalIntegral.integral_add hk (hj.abs.div_const _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (p.weighted_size b h) (Real.sqrt_nonneg q))

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
#print axioms IGBlueprint.Lib.N4_1.SharedSlab
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.driver_mem
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.velocity
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_force
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.correction
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.drift
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.compensator
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.sliceSpeed
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.curvature
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_compensator
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice_increment
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_mem
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_cut
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_eq
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_real
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_int
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cut_cont
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_driver
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_cut_deriv
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_slope
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_curvature
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_slice
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.read_contact
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.measurable_contact
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.position
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.d1
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.d2
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.d3
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.position_cancel
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.position_mem
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.derivatives
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice_eq
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice_diagonal
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice_live
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.comp_live
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.innovation
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.innovation_zero
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_equation
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.monotone_clock
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.clock_mem
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.read_clock
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.clock_integral
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_integrable
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.cont_innovation
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.compensator_read
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.innovation_read
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.innovation_size
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.original_integrable
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.tilted_driver
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.drift_bound
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.path_data
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.mapped_cont
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_cont
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Bounds
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Bounds.slope_bound
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Bounds.capacity_bound
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Bounds.innovation_bound
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Bounds.to_data
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.AdaptedChart
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_motion
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.adapted_of_observations
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.chart
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.drift
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.force_regular
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.correction_cont
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_compact_bounds
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.sided
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.force_size
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.weighted_size
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.tilt
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.local_system
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.variation_bound
