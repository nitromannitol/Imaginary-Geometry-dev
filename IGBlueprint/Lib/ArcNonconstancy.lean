import IGBlueprint.Lib.SphereRiemann
import QuantumZipper.Proofs.Complex.BasicsReflection
import IGBlueprint.Lib.N1_4

/-!
# Boundary values of a disc uniformization

For `f` with `Extended f disc U`:
* `not_const_on_arc`: `f` is not constant on any arc of the unit circle. The arc is pulled back
  to a real interval by `z ↦ exp (z * I)`, the target point is moved to `pt 0` by a chart
  homeomorphism, and Schwarz reflection (`QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo`) with
  the identity theorem contradicts injectivity.
* `mapsTo_frontier`: the boundary values lie in `frontier U`. They lie in `closure U` by
  continuity; a value in `U` is excluded by the open mapping theorem at a finite value (some
  point of the circle near the given one has a finite value by `not_const_on_arc`).
* `mapsTo_of_isComp`: for a component `U` of `Fᶜ` with `F` closed, the boundary values lie in `F`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.ArcNonconstancy

open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-! ## Charts sending a point to `pt 0` -/

lemma holoAt_invert {u : ℂ} (hu : u ≠ 0) : HoloAt invert u := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) u := differentiableAt_inv (𝕜 := ℂ) hu
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hu] with z hz
  simp only [Function.comp_apply, invert_pt_of_ne hz, value_pt]

/-- Every point of the sphere is sent to `pt 0` by a homeomorphism that is holomorphic in the
plane chart wherever its value is finite. -/
lemma exists_chart (p : Sph) :
    ∃ M : Sph ≃ₜ Sph, M p = pt 0 ∧ ∀ u : ℂ, M (pt u) ≠ pole → HoloAt M u := by
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨invertHomeo, rfl, fun u hu => ?_⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu invert_pt_zero
    exact holoAt_invert hu0
  | coe p0 =>
    refine ⟨shiftH (-p0), ?_, fun u _ => holoAt_shiftH _ u⟩
    show shiftH (-p0) (pt p0) = pt 0
    rw [shiftH_pt, add_neg_cancel]

/-! ## The exponential pull-back of the circle -/

/-- `z ↦ exp (z * I)`: the real line onto the unit circle, the upper half-plane into the disc. -/
def E (z : ℂ) : ℂ := Complex.exp (z * Complex.I)

lemma norm_E (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
  rw [E, Complex.norm_exp]
  congr 1
  simp

lemma E_ofReal (t : ℝ) : pt (E t) = cpt t := rfl

lemma E_mem_ball {z : ℂ} (hz : 0 < z.im) : E z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_E, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma E_mem_closedBall {z : ℂ} (hz : 0 ≤ z.im) : E z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_E, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

lemma differentiable_E : Differentiable ℂ E :=
  (differentiable_id.mul_const Complex.I).cexp

lemma image_closedBall_subset : pt '' closedBall 0 1 ⊆ closure disc := by
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image OnePoint.continuous_coe

lemma pt_mem_disc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : pt w ∈ disc := mem_image_of_mem pt hw

lemma mem_ball_of_pt_mem_disc {w : ℂ} (hw : pt w ∈ disc) : w ∈ ball (0 : ℂ) 1 := by
  obtain ⟨w', hw', h⟩ := hw
  rwa [← pt_injective h]

/-- Away from one level `Im z = ρ`, the pulled-back map has no pole in the upper half-plane. -/
lemma exists_im_bound {f : SphereMap} (hinj : InjOn f disc) :
    ∃ ρ > 0, ∀ z : ℂ, 0 < z.im → z.im < ρ → f (pt (E z)) ≠ pole := by
  by_cases hw : ∃ w ∈ ball (0 : ℂ) 1, w ≠ 0 ∧ f (pt w) = pole
  · obtain ⟨w, hw1, hw0, hwp⟩ := hw
    have hn0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hn1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw1
    refine ⟨-Real.log ‖w‖, by linarith [Real.log_neg hn0 hn1], fun z hz hzρ hzp => ?_⟩
    have h1 : E z = w := pt_injective (hinj (pt_mem_disc (E_mem_ball hz)) (pt_mem_disc hw1)
      (hzp.trans hwp.symm))
    have h2 := congrArg norm h1
    rw [norm_E] at h2
    have h3 : -z.im = Real.log ‖w‖ := by rw [← h2, Real.log_exp]
    linarith
  · refine ⟨1, one_pos, fun z hz _ hzp => hw ⟨E z, E_mem_ball hz, Complex.exp_ne_zero _, hzp⟩⟩

/-! ## No constant boundary arcs -/

/-- **No constant boundary arcs.** A disc uniformization with continuous boundary values is not
constant on any nondegenerate arc of the unit circle. -/
theorem not_const_on_arc {f : SphereMap} {U : Region} (hf : Extended f disc U) {a b : ℝ}
    (hab : a < b) (p : Sph) : ¬ ∀ t ∈ Ioo a b, f (cpt t) = p := by
  intro hc
  obtain ⟨⟨-, -, hbij, hfc, hhol⟩, hcl⟩ := hf
  obtain ⟨M, hMp, hMh⟩ := exists_chart p
  obtain ⟨ρ, hρ, hρf⟩ := exists_im_bound hbij.injOn
  set x : ℝ := (a + b) / 2 with hxdef
  set Ψ : ℂ → Sph := M ∘ f ∘ pt ∘ E with hΨdef
  have hΨc : ContinuousOn Ψ QuantumZipper.Hbar := by
    refine M.continuous.comp_continuousOn (hcl.comp
      (OnePoint.continuous_coe.comp differentiable_E.continuous).continuousOn ?_)
    intro z hz
    exact image_closedBall_subset (mem_image_of_mem pt (E_mem_closedBall hz))
  have hxab : x ∈ Ioo a b := ⟨by rw [hxdef]; linarith, by rw [hxdef]; linarith⟩
  have hΨx : Ψ x = pt 0 := by
    show M (f (pt (E x))) = pt 0
    rw [E_ofReal, hc x hxab, hMp]
  have hxH : (x : ℂ) ∈ QuantumZipper.Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.Hbar] (x : ℂ), Ψ z ∈ range pt := by
    have := hΨc (x : ℂ) hxH
    rw [ContinuousWithinAt, hΨx] at this
    exact this (range_pt_mem_nhds 0)
  obtain ⟨r1, hr1, hr1s⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set r := min (min r1 ρ) (min (x - a) (b - x)) with hrdef
  have hr : 0 < r := lt_min (lt_min hr1 hρ) (lt_min (by linarith [hxab.1]) (by linarith [hxab.2]))
  have hrr1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hra : r ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
  have him : ∀ z ∈ ball (x : ℂ) r, |z.im| < r := by
    intro z hz
    have h1 := Complex.abs_im_le_norm (z - x)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact h1.trans_lt (mem_ball_iff_norm.mp hz)
  have hre : ∀ z ∈ ball (x : ℂ) r, z.re ∈ Ioo a b := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - x)
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := h1.trans_lt (mem_ball_iff_norm.mp hz)
    rw [abs_lt] at h2
    constructor <;> linarith
  have hfin : ∀ z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r, Ψ z ∈ range pt := fun z hz =>
    hr1s ⟨ball_subset_ball hrr1 hz.2, hz.1⟩
  set g : ℂ → ℂ := value ∘ Ψ with hgdef
  have hd : DifferentiableOn ℂ g (QuantumZipper.H ∩ ball (x : ℂ) r) := by
    intro z hz
    have hzim : 0 < z.im := hz.1
    have hne : f (pt (E z)) ≠ pole :=
      hρf z hzim (lt_of_lt_of_le (lt_of_abs_lt (him z hz.2)) hrρ)
    have hEz := E_mem_ball hzim
    obtain ⟨v, hv⟩ : ∃ v, f (pt (E z)) = pt v := by
      induction h : f (pt (E z)) using OnePoint.rec with
      | infty => exact absurd h hne
      | coe v => exact ⟨v, rfl⟩
    have hhf : HoloAt f (E z) := hhol (E z) (pt_mem_disc hEz) hne
    have hfca : ContinuousAt f (pt (E z)) :=
      hfc.continuousAt (isRegion_disc.1.mem_nhds (pt_mem_disc hEz))
    have hMv : M (pt v) ≠ pole := by
      obtain ⟨w, hw⟩ := hfin z ⟨QuantumZipper.H_subset_Hbar hz.1, hz.2⟩
      intro h
      have : Ψ z = pole := by
        show M (f (pt (E z))) = pole
        rw [hv, h]
      rw [this] at hw
      exact pt_ne_pole w hw
    have hcomp : HoloAt (M ∘ f) (E z) := hhf.comp hfca hv (hMh v hMv)
    have : DifferentiableAt ℂ ((value ∘ (M ∘ f) ∘ pt) ∘ E) z :=
      DifferentiableAt.comp z (hcomp : DifferentiableAt ℂ (value ∘ (M ∘ f) ∘ pt) (E z))
        (differentiable_E z)
    exact this.differentiableWithinAt
  have hcont : ContinuousOn g (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    intro z hz
    obtain ⟨w, hw⟩ := hfin z hz
    have h1 : ContinuousWithinAt Ψ (QuantumZipper.Hbar ∩ ball (x : ℂ) r) z :=
      (hΨc z hz.1).mono inter_subset_left
    have h2 : ContinuousAt value (Ψ z) := by rw [← hw]; exact continuousAt_value w
    exact h2.comp_continuousWithinAt h1
  have hreal0 : ∀ t : ℝ, t ∈ Ioo a b → g t = 0 := by
    intro t ht
    show value (M (f (pt (E t)))) = 0
    rw [E_ofReal, hc t ht, hMp]
    rfl
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (g z).im = 0 := by
    intro z hz hz0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    rw [hzr, hreal0 z.re (hre z hz)]
    simp
  have hI : ∀ t ∈ Ioo (x - r) (x + r), ((t : ℂ) ∈ ball (x : ℂ) r ∧ g t = 0) := by
    intro t ht
    have htb : (t : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_lt_iff]
      constructor <;> linarith [ht.1, ht.2]
    refine ⟨htb, hreal0 t ?_⟩
    have := hre _ htb
    simpa using this
  have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo hd hcont hreal
    (by linarith : x - r < x + r) hI
  -- two points of the half-disc with the same value
  have hpt : ∀ s : ℝ, 0 < s → s < r → f (pt (E ((x : ℂ) + (s : ℂ) * Complex.I))) = M.symm (pt 0) := by
    intro s hs hsr
    set z := (x : ℂ) + (s : ℂ) * Complex.I
    have hzim : z.im = s := by simp [z]
    have hzb : z ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm]
      simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
      exact hsr
    have hzH : z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
      ⟨show (0 : ℝ) ≤ z.im by rw [hzim]; exact hs.le, hzb⟩
    have h0 : g z = 0 := hall z hzH
    obtain ⟨w, hw⟩ := hfin z hzH
    have hw0 : w = 0 := by
      have : value (Ψ z) = 0 := h0
      rw [← hw] at this
      exact this
    rw [Homeomorph.eq_symm_apply, ← hw0]
    exact hw.symm
  have h2 := hpt (r / 2) (by positivity) (by linarith)
  have h3 := hpt (r / 3) (by positivity) (by linarith)
  have hE := pt_injective (hbij.injOn
    (pt_mem_disc (E_mem_ball (by simp; positivity)))
    (pt_mem_disc (E_mem_ball (by simp; positivity))) (h2.trans h3.symm))
  have hn := congrArg norm hE
  rw [norm_E, norm_E, Real.exp_eq_exp] at hn
  simp at hn
  linarith

/-! ## Boundary values in the frontier -/

lemma mapsTo_closure {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    MapsTo f (closure disc) (closure U) := by
  intro x hx
  have h := hf.2.image_closure (mem_image_of_mem f hx)
  rwa [hf.1.2.2.1.image_eq] at h

lemma unitCircle_subset : unitCircle ⊆ closure disc := by
  rintro _ ⟨w, hw, rfl⟩
  exact image_closedBall_subset (mem_image_of_mem pt (sphere_subset_closedBall hw))

/-- A finite value of `f` at a point of the circle is not in `U` (open mapping theorem). -/
lemma finite_value_notMem {f : SphereMap} {U : Region} (hf : Extended f disc U) {w v : ℂ}
    (hw : ‖w‖ = 1) (hv : f (pt w) = pt v) : pt v ∉ U := by
  intro hvU
  obtain ⟨⟨hdisc, -, hbij, hfc, hhol⟩, hcl⟩ := hf
  obtain ⟨_, ⟨z0, hz0, rfl⟩, hz0v⟩ := hbij.surjOn hvU
  have hz0n : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  set δ := (1 - ‖z0‖) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set g : ℂ → ℂ := value ∘ f ∘ pt with hgdef
  -- `f` is finite near `pt z0`
  have hfca : ContinuousAt f (pt z0) := hfc.continuousAt (hdisc.1.mem_nhds (pt_mem_disc hz0))
  have hev : ∀ᶠ z in 𝓝 z0, f (pt z) ∈ range pt ∧ z ∈ ball z0 δ ∧ z ∈ ball (0 : ℂ) 1 := by
    have ht : Tendsto (f ∘ pt) (𝓝 z0) (𝓝 (pt v)) := by
      rw [← hz0v]; exact hfca.comp OnePoint.continuous_coe.continuousAt
    have h0 : ∀ᶠ z in 𝓝 z0, f (pt z) ∈ range pt := ht (range_pt_mem_nhds v)
    have h1 : ∀ᶠ z in 𝓝 z0, z ∈ ball z0 δ := isOpen_ball.mem_nhds (mem_ball_self hδ)
    have h2' : ∀ᶠ z in 𝓝 z0, z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hz0
    exact h0.and (h1.and h2')
  obtain ⟨N, hN, hNo, hz0N⟩ := _root_.eventually_nhds_iff.mp hev
  have hNd : DifferentiableOn ℂ g N := by
    intro z hz
    obtain ⟨⟨u, hu⟩, -, hzb⟩ := hN z hz
    exact (hhol z (pt_mem_disc hzb) (by rw [← hu]; exact pt_ne_pole u)).differentiableWithinAt
  have hga : AnalyticAt ℂ g z0 := hNd.analyticAt (hNo.mem_nhds hz0N)
  have hgz0 : g z0 = v := by
    show value (f (pt z0)) = v
    rw [hz0v]; rfl
  have hfg : ∀ z ∈ N, f (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨⟨u, hu⟩, -, -⟩ := hN z hz
    show f (pt z) = pt (value (f (pt z)))
    rw [← hu]; rfl
  have hnot : ¬ ∀ᶠ z in 𝓝 z0, g z = g z0 := by
    intro hc
    obtain ⟨z, hz, hzne⟩ := ((hc.and (hNo.mem_nhds hz0N)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin |>.exists (f := 𝓝[≠] z0)
    have h1 : f (pt z) = f (pt z0) := by rw [hfg z hz.2, hfg z0 hz0N, hz.1]
    exact hzne (pt_injective (hbij.injOn (pt_mem_disc (hN z hz.2).2.2) (pt_mem_disc hz0) h1))
  have hmap : 𝓝 v ≤ map g (𝓝 z0) := by
    rw [← hgz0]; exact hga.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot
  have himg : g '' N ∈ 𝓝 v := hmap (image_mem_map (hNo.mem_nhds hz0N))
  -- approach `w` from inside the disc
  have hwcl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hw.le
  have h2 : Tendsto (f ∘ pt) (𝓝[ball (0 : ℂ) 1] w) (𝓝 (pt v)) := by
    have h1 : ContinuousWithinAt f (closure disc) (pt w) :=
      hcl _ (unitCircle_subset ⟨w, mem_sphere_zero_iff_norm.mpr hw, rfl⟩)
    rw [← hv]
    refine h1.tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure (pt_mem_disc hz)
  have hT : Tendsto g (𝓝[ball (0 : ℂ) 1] w) (𝓝 v) := (continuousAt_value v).tendsto.comp h2
  have : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hwcl
  have hfar : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, z ∉ ball z0 δ := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds w hδ)] with z hz hz'
    have h1 : dist z w < δ := hz
    have h2 : dist z z0 < δ := hz'
    have h3 : dist w z0 ≤ dist w z + dist z z0 := dist_triangle _ _ _
    have h4 : 1 - ‖z0‖ ≤ dist w z0 := by
      rw [dist_eq_norm]
      have := norm_sub_norm_le w z0
      linarith
    rw [dist_comm] at h1
    linarith
  have e1 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, g z ∈ g '' N := hT himg
  have e3 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, f (pt z) ∈ range pt := h2 (range_pt_mem_nhds v)
  have e4 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, z ∈ ball (0 : ℂ) 1 := self_mem_nhdsWithin
  obtain ⟨z, ⟨⟨hzimg, hzfar⟩, hzfin⟩, hzb⟩ := (((e1.and hfar).and e3).and e4).exists
  obtain ⟨z', hz'N, hgz⟩ := hzimg
  obtain ⟨u, hu⟩ := hzfin
  have h1 : f (pt z) = f (pt z') := by
    rw [hfg z' hz'N, hgz]
    show f (pt z) = pt (value (f (pt z)))
    rw [← hu]
    rfl
  have := pt_injective (hbij.injOn (pt_mem_disc hzb) (pt_mem_disc (hN z' hz'N).2.2) h1)
  exact hzfar (this ▸ (hN z' hz'N).2.1)

lemma continuous_cpt : Continuous cpt :=
  OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.mul continuous_const).cexp)

lemma norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- **Boundary values lie in the frontier.** -/
theorem mapsTo_frontier {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    MapsTo f unitCircle (frontier U) := by
  intro x hx
  have hcl := mapsTo_closure hf (unitCircle_subset hx)
  refine ⟨hcl, ?_⟩
  rw [hf.1.2.1.1.interior_eq]
  intro hxU
  obtain ⟨w, hw, rfl⟩ := hx
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  set θ := Complex.arg w
  have hθ : cpt θ = pt w := IGBlueprint.Lib.N1_4.cpt_arg hw1
  -- `t ↦ f (cpt t)` is continuous at `θ`
  have hct : ContinuousAt (f ∘ cpt) θ := by
    have h1 : ContinuousWithinAt f (closure disc) (cpt θ) := by
      rw [hθ]; exact hf.2 _ (unitCircle_subset ⟨w, hw, rfl⟩)
    have h2 := h1.comp continuous_cpt.continuousAt.continuousWithinAt
      (s := univ) (fun t _ => unitCircle_subset ⟨cis t, mem_sphere_zero_iff_norm.mpr (norm_cis t), rfl⟩)
    exact h2.continuousAt univ_mem
  have hev : ∀ᶠ t in 𝓝 θ, f (cpt t) ∈ U := by
    have := hct.preimage_mem_nhds (hf.1.2.1.1.mem_nhds (show f (cpt θ) ∈ U by rw [hθ]; exact hxU))
    exact this
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hev
  apply not_const_on_arc hf (by linarith : θ - ε < θ + ε) pole
  intro t ht
  have htU : f (cpt t) ∈ U := hεs (by
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2])
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, f (cpt t) = pt v := by
    induction h : f (cpt t) using OnePoint.rec with
    | infty => exact absurd h hne
    | coe v => exact ⟨v, rfl⟩
  rw [hv] at htU
  exact finite_value_notMem hf (norm_cis t) hv htU

/-- For a component `U` of the complement of a closed `F`, the boundary values lie in `F`. -/
theorem mapsTo_of_isComp {f : SphereMap} {F U : Region} (hF : IsClosed F) (hU : IsComp Fᶜ U)
    (hf : Extended f disc U) : MapsTo f unitCircle F :=
  fun _ hx => frontier_subset_of_isComp_compl hF hU (mapsTo_frontier hf hx)

end IGBlueprint.Lib.ArcNonconstancy
