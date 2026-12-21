import IGBlueprint.Lib.N76_1ChartScale
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact physical source patches admit uniform positive radii, a
single analytic class family and a quadratic image-circle comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1ChartBuffer

open N76_1CircleIndex N76_1CommonReadings N76_1ChartIndex N76_1ChartScale N76_1ChartGeometry N76_1AffineRaw N76_1CirclePatch

/-- A fixed compact derivative buffer suffices for the quadratic
linearization estimate on each individual convex source disk. The
compact buffer itself need not be convex. -/
theorem uniform_disk_quadratic {V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F V) :
    ∃ C : ℝ,0≤C ∧ ∀ z : ℂ,∀ r≥0,closedBall z r⊆K→∀ u : ℂ,‖u‖≤1→
      ‖F (z+r • u)-(F z+deriv F z*(r • u))‖≤C*r^2 := by
  have hd := hF.deriv hV
  have hdd := hd.deriv hV
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hdd.continuousOn.mono hKV)
  let C := max M 0
  have hC : 0≤C := le_max_right _ _
  refine ⟨C,hC,fun z r hr hB u hu=>?_⟩
  have hz : z∈closedBall z r := mem_closedBall_self hr
  have hw : z+r • u∈closedBall z r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu
  have hLip (v : ℂ) (hv : v∈closedBall z r) : ‖deriv F v-deriv F z‖≤C*‖v-z‖ :=
    (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hd w (hKV (hB hw))).differentiableAt (hV.mem_nhds (hKV (hB hw))))
      (fun w hw=>(hM w (hB hw)).trans (le_max_left _ _)) hz hv
  let G (w : ℂ) := F w-deriv F z*w
  have hG (w : ℂ) (hw : w∈closedBall z r) : HasDerivAt G (deriv F w-deriv F z) w := by
    have hFw := (hF w (hKV (hB hw))).differentiableAt (hV.mem_nhds (hKV (hB hw)))
    have hh := hFw.hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv F z))
    rw [mul_one] at hh
    exact hh
  have hb (w : ℂ) (hw : w∈closedBall z r) : ‖deriv G w‖≤C*r := by
    rw [(hG w hw).deriv]
    exact (hLip w hw).trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hw) hC)
  have h := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>(hG w hw).differentiableAt) hb hz hw
  have he : G (z+r • u)-G z=F (z+r • u)-(F z+deriv F z*(r • u)) := by unfold G;ring
  rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
  exact h.trans (by
    calc
      C*r*(r*‖u‖) ≤ C*r*r := by
        rw [←mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC hr) hr) hu
      _ = C*r^2 := by ring)

/-- The countable parameter family contains any prescribed finite
upper bounds and positive lower bounds, with extension radius two. -/
theorem choose_chart_parameters (B C : ℝ) {a ℓ : ℝ} (ha : 0<a) (hℓ : 0<ℓ) :
    ∃ p : Parameters,(extensionRadius p:ℝ)=2 ∧ B≤imageBound p ∧ bufferWidth p≤a ∧
      chordBound p≤ℓ/2 ∧ C≤comparisonFactor p-2 := by
  obtain ⟨b,hb⟩ := exists_nat_gt B
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt ha
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hℓ)
  let p : Parameters := ![0,b,j,c,m]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · norm_num [p,extensionRadius]
  · simp [p,imageBound];linarith
  · simpa [p,bufferWidth,one_div] using hj.le
  · have h : (2*((c:ℝ)+4)*((m:ℝ)+1))⁻¹≤((m:ℝ)+1)⁻¹ := by
      apply inv_le_inv_of_le₀ (by positivity)
      have hc0 : 0≤(c:ℝ) := by positivity
      have hm0 : 0≤(m:ℝ) := by positivity
      nlinarith [mul_nonneg hc0 hm0]
    exact (show chordBound p≤((m:ℝ)+1)⁻¹ by simpa [p,chordBound,comparisonFactor] using h).trans
      (by simpa [one_div] using hm.le)
  · simp [p,comparisonFactor];linarith

/-- For every center on a nonempty compact patch, both the exact chart
circle and its local linearization are in the same analytic class at
its dyadic radius, with a uniform physical buffer and error. -/
theorem uniform_chart_classes {U V : Window} {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKV : K⊆points V) {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hFU : MapsTo F (points V) (points U)) :
    ∃ p : Parameters,∃ δ : ℝ,0<δ ∧ δ≤1 ∧ ∀ z∈K,∀ (r : ℝ) (hr : r∈Ioo 0 δ),∀ n : ℕ,
      (1/2:ℝ)^(n+1)<r→r≤(1/2:ℝ)^n→
      ∃ hc : closedBall z r⊆points V,
      (chartCurve hF hr.1.le hc,bufferWidth p)∈analyticClass U p n ∧
      (affineCurve (F z) (deriv F z*(r:ℂ)),bufferWidth p)∈analyticClass U p n ∧
      (F z,‖deriv F z*(r:ℂ)‖)∈circleDomain U ∧
      ∀ u : UnitCircle,‖F (z+r • u.val)-(F z+deriv F z*(r • u.val))‖≤(comparisonFactor p-2)*(1/2:ℝ)^(2*n) := by
  obtain ⟨ρ,hρ,hρV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let K' := cthickening ρ K
  have hK' : IsCompact K' := hK.cthickening
  have hKV' : K'⊆points V := hρV
  have hKK : K⊆K' := self_subset_cthickening K
  obtain ⟨B,hB⟩ := hK'.exists_bound_of_continuousOn (hF.continuousOn.mono hKV')
  obtain ⟨L₀,hL₀⟩ := hK'.exists_bound_of_continuousOn ((hF.deriv V.isOpen).continuousOn.mono hKV')
  let L := max L₀ 1
  have hL : 0<L := zero_lt_one.trans_le (le_max_right _ _)
  have hLbound (z : ℂ) (hz : z∈K') : ‖deriv F z‖≤L := (hL₀ z hz).trans (le_max_left _ _)
  obtain ⟨m,hm,hLower⟩ := lower_chord V.isOpen hK' hKV' hF hi
  obtain ⟨z₀,hz₀,hmin⟩ := hK'.exists_isMinOn (hKne.mono hKK) ((hF.deriv V.isOpen).continuousOn.mono hKV').norm
  have hm' : 0<‖deriv F z₀‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF hi (hKV' hz₀))
  let ℓ := min m ‖deriv F z₀‖
  have hℓ : 0<ℓ := lt_min hm hm'
  obtain ⟨C,hC,hQuad⟩ := uniform_disk_quadratic V.isOpen hK' hKV' hF
  have hImage : IsCompact (F '' K') := hK'.image_of_continuousOn (hF.continuousOn.mono hKV')
  obtain ⟨τ,hτ,hτU⟩ := hImage.exists_thickening_subset_open U.isOpen (image_subset_iff.2 (hFU.mono_left hKV'))
  have hdist (z : ℂ) (hz : z∈K') (w : ℂ) (hw : w∉points U) : τ≤dist (F z) w := by
    by_contra hn
    exact hw (hτU (mem_thickening_iff.2 ⟨F z,mem_image_of_mem F hz,by rw [dist_comm];exact lt_of_not_ge hn⟩))
  obtain ⟨p,hR,hBp,hap,hmp,hCp⟩ := choose_chart_parameters (B+2) C (a:=τ/4) (ℓ:=ℓ) (by positivity) hℓ
  let δ := min 1 (min (ρ/2) (min (1/L) (τ/(4*L))))
  have hδ : 0<δ := by unfold δ;positivity
  refine ⟨p,δ,hδ,min_le_left _ _,fun z hz r hr n hn hn' =>?_⟩
  have hrρ : r≤ρ/2 := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrL : r≤1/L := hr.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrτ : r≤τ/(4*L) := hr.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hz' := hKK hz
  have hB' : closedBall z (r*(extensionRadius p:ℝ))⊆K' := by
    rw [hR]
    exact (closedBall_subset_closedBall (by linarith)).trans (closedBall_subset_cthickening hz ρ)
  have hsmall : closedBall z r⊆K' := (closedBall_subset_closedBall (by rw [hR];linarith [hr.1])).trans hB'
  let A := ‖deriv F z‖*r
  have hA : 0<A := mul_pos (hℓ.trans_le ((min_le_right _ _).trans (hmin hz'))) hr.1
  have hA1 : A≤1 := by
    have hh := (le_div_iff₀ hL).1 hrL
    exact (mul_le_mul_of_nonneg_right (hLbound z hz') hr.1.le).trans (by nlinarith)
  have hAτ : A≤τ/4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hL)).1 hrτ
    exact (mul_le_mul_of_nonneg_right (hLbound z hz') hr.1.le).trans (by nlinarith)
  have hAbuffer (w : ℂ) (hw : w∈closedBall (F z) A) : w∈buffer U (imageBound p) (bufferWidth p) := by
    have hdw : ‖w-F z‖≤A := by simpa [mem_closedBall,dist_eq_norm] using hw
    refine ⟨?_,mem_iInter.2 fun y=>?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (by calc ‖w‖≤‖w-F z‖+‖F z‖ := by simpa using norm_add_le (w-F z) (F z)
                     _≤B+2 := by linarith [hB z hz',hdw,hA1]).trans hBp
    · change 2*bufferWidth p≤dist w y.val
      have htri := dist_triangle (F z) w y.val
      rw [dist_comm (F z) w,dist_eq_norm] at htri
      linarith [hdist z hz' y.val y.property,hdw]
  have hFbuffer (w : ℂ) (hw : w∈closedBall z r) : F w∈buffer U (imageBound p) (bufferWidth p) := by
    have hw' := hsmall hw
    refine ⟨?_,mem_iInter.2 fun y=>?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (hB w hw').trans (by linarith)
    · exact (show 2*bufferWidth p≤τ by linarith).trans (hdist w hw' y.val y.property)
  have hAbound : ‖F z‖+A*(extensionRadius p:ℝ)≤imageBound p := by
    rw [hR]
    -- Choose the radius to bound the entire affine extension by two radius units.
    linarith [hB z hz',hA1]
  obtain ⟨hc,hcg,hag⟩ := chart_pair_good hF p hr.1 hℓ hmp hn (hB'.trans hKV')
    (fun w hw=>(hB w (hB' hw)).trans (by linarith)) hFbuffer
    (fun v hv w hw=>(mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hLower v (hsmall hv) w (hsmall hw)))
    ((min_le_right _ _).trans (hmin hz')) hAbuffer hAbound
  refine ⟨hc,hcg,hag,?_,fun u=>?_⟩
  · have he : ‖deriv F z*(r:ℂ)‖=A := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1];rfl
    rw [he]
    refine ⟨hA,fun w hw=>?_⟩
    by_contra hwu
    have h := hdist z hz' w hwu
    rw [dist_comm] at h
    linarith [mem_closedBall.1 hw]
  · have hu : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
    apply (hQuad z r hr.1.le hsmall u.val hu.le).trans
    rw [Nat.mul_comm 2 n,pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hn' 2) hC).trans
      (mul_le_mul_of_nonneg_right hCp (sq_nonneg _))

end IGBlueprint.Lib.N76_1ChartBuffer

#print axioms IGBlueprint.Lib.N76_1ChartBuffer.uniform_disk_quadratic
#print axioms IGBlueprint.Lib.N76_1ChartBuffer.choose_chart_parameters
#print axioms IGBlueprint.Lib.N76_1ChartBuffer.uniform_chart_classes
