import MoT.S05M3C
import MoT.S05M3J

/-!
# 5.M3, part D: the arc as an interval (text §7, lines 104 to 106)

`arc_interval`: the arc is the image of an open interval `J` of angles of length at most `2π`; its complement in the circle is not empty, because `e' > 0`
and `e` would be periodic. `chart_interval`: one chart on the arc. `jordan`: both charts together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open scoped Real

namespace MoT.S05M3

open Anc

variable {Ω D : Window} {c : Circle → ℂ} {φ F : ℂ → ℂ} {A : Set Circle}

/-- Some angle is not in the arc. -/
theorem exists_off (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsOpen A) (hD : Ω ≤ D) (hF : ConfOnto F hWin D)
    (hJ : Disjoint (c '' A) (points D)) (hb : Bornology.IsBounded (points hWin ∩ F ⁻¹' points Ω)) : ∃ a, a ∉ angles φ c A := by
  by_contra hall
  have hall : ∀ a, a ∈ angles φ c A := fun a => by_contra fun ha => hall ⟨a, ha⟩
  have hl := fun x => local_chart h hc hA hD hF hJ hb (hall x)
  have hmono : StrictMono (bd φ F) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h1⟩ := (hl x).2.2
    rw [h1.hasDerivAt.deriv]; exact hd
  have hper : ∀ z : ℂ, pullK φ F (z + (2 * π : ℝ)) = pullK φ F z := fun z => by
    unfold pullK circ
    rw [add_mul, Complex.exp_add]
    have : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by push_cast; exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  have hsh : Tendsto (fun z : ℂ => z + (2 * π : ℝ)) (𝓝[points hWin] ((0 : ℝ) : ℂ)) (𝓝[points hWin] ((2 * π : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z : ℂ => z + (2 * π : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) (𝓝 (((0 : ℝ) : ℂ) + (2 * π : ℝ))) :=
        (continuous_id.add continuous_const).tendsto _
      rw [Complex.ofReal_zero, zero_add] at h1
      rw [Complex.ofReal_zero]
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z + (2 * π : ℝ)).im
      simpa using (show 0 < z.im from hz)
  have h1 := (hl (2 * π)).2.1.comp hsh
  have h2 : pullK φ F ∘ (fun z : ℂ => z + (2 * π : ℝ)) = pullK φ F := funext hper
  rw [h2] at h1
  have : (𝓝[points hWin] ((0 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl_real 0)
  have h3 := Complex.ofReal_injective (tendsto_nhds_unique h1 (hl 0).2.1)
  exact (hmono (by positivity : (0 : ℝ) < 2 * π)).ne' h3

/-- The arc on the unit circle. -/
theorem arc_conn (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsConnected A) : IsPreconnected (sphere (0 : ℂ) 1 ∩ φ ⁻¹' (c '' A)) := by
  have hcs : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set f : sphere (0 : ℂ) 1 → ℂ := fun w => φ w with hf
  have hfc : Continuous f := h.cont.comp_continuous continuous_subtype_val fun w => sphere_subset_closedBall w.2
  have hfi : Function.Injective f := fun w w' he =>
    Subtype.ext (h.inj (sphere_subset_closedBall w.2) (sphere_subset_closedBall w'.2) he)
  have h1 : IsPreconnected (f ⁻¹' (c '' A)) := (hA.isPreconnected.image c hc.cont.continuousOn).preimage_of_isClosedMap hfi hfc.isClosedMap (by
    rintro _ ⟨u, -, rfl⟩
    obtain ⟨w, hw, he⟩ : c u ∈ φ '' sphere 0 1 := h.bdry ▸ mem_range_self u
    exact ⟨⟨w, hw⟩, he⟩)
  have e : sphere (0 : ℂ) 1 ∩ φ ⁻¹' (c '' A) = (↑) '' (f ⁻¹' (c '' A)) := by
    ext w; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
  rw [e]
  exact h1.image _ continuous_subtype_val.continuousOn

/-- **The arc is an interval of angles.** -/
theorem arc_interval (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsOpen A) (hA' : IsConnected A) {a : ℝ} (ha : a ∉ angles φ c A) :
    ∃ J ⊆ angles φ c A, IsOpen J ∧ J.OrdConnected ∧ BijOn (fun x : ℝ => circ φ x) J (c '' A) := by
  have hpi := Real.pi_pos
  refine ⟨angles φ c A ∩ Ioo a (a + 2 * π), inter_subset_left, (angles_open h hc hA).inter isOpen_Ioo, ?_, fun x hx => hx.1, ?_, ?_⟩
  · -- the angle as a continuous function on the circle without the point `e^{ia}`
    set L : ℂ → ℝ := fun w => a + π + (Complex.log (w * Complex.exp (((-(a + π) : ℝ) : ℂ) * Complex.I))).im with hL
    have hLe : ∀ x ∈ Ioo a (a + 2 * π), ∃ y : ℝ, y = x - (a + π) ∧ y ∈ Ioo (-π) π ∧
        Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (((-(a + π) : ℝ) : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := fun x hx =>
      ⟨_, rfl, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [← Complex.exp_add]; congr 1; push_cast; ring⟩
    have hLv : ∀ x ∈ Ioo a (a + 2 * π), L (Complex.exp ((x : ℂ) * Complex.I)) = x := fun x hx => by
      obtain ⟨y, hy, hy', he⟩ := hLe x hx
      simp only [hL]
      rw [he, Complex.log_exp (by simpa using hy'.1) (by simpa using hy'.2.le)]
      simp [hy]
    -- every point of the arc has an angle in the interval
    have hang : ∀ w ∈ sphere (0 : ℂ) 1 ∩ φ ⁻¹' (c '' A), ∃ x ∈ angles φ c A ∩ Ioo a (a + 2 * π), Complex.exp ((x : ℂ) * Complex.I) = w := by
      rintro w ⟨hw, hwA⟩
      obtain ⟨x, hx, he⟩ := exists_angle a hw
      have hxA : x ∈ angles φ c A := by
        show φ (Complex.exp ((x : ℂ) * Complex.I)) ∈ c '' A
        rw [he]; exact hwA
      exact ⟨x, ⟨hxA, lt_of_le_of_ne hx.1 fun e => ha (e ▸ hxA), hx.2⟩, he⟩
    have e : angles φ c A ∩ Ioo a (a + 2 * π) = L '' (sphere (0 : ℂ) 1 ∩ φ ⁻¹' (c '' A)) := by
      ext x; constructor
      · intro hx
        exact ⟨_, ⟨exp_sphere x, hx.1⟩, hLv x hx.2⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hang w hw
        rw [hLv x hx.2]; exact hx
    rw [e]
    refine ((arc_conn h hc hA').image L fun w hw => ?_).ordConnected
    obtain ⟨x, hx, rfl⟩ := hang w hw
    obtain ⟨y, -, hy', he⟩ := hLe x hx.2
    refine ContinuousAt.continuousWithinAt (continuousAt_const.add (Complex.continuous_im.continuousAt.comp
      (ContinuousAt.clog (by fun_prop) ?_)))
    rw [he, Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h0 => ?_, Complex.exp_ne_zero _⟩
    rw [← Complex.log_im, Complex.log_exp (by simpa using hy'.1) (by simpa using hy'.2.le)] at h0
    simp at h0
    exact hy'.2.ne h0
  · intro x hx y hy he
    have h1 := exp_inj (z := x) (w := y) (h.inj (sphere_subset_closedBall (exp_sphere x)) (sphere_subset_closedBall (exp_sphere y)) he) (by
      simp only [Complex.ofReal_re]
      rw [abs_lt]; constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2])
    exact Complex.ofReal_injective h1
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, he⟩ : c u ∈ φ '' sphere 0 1 := h.bdry ▸ mem_range_self u
    obtain ⟨x, hx, hxe⟩ := exists_angle a hw
    have h1 : circ φ x = c u := by show φ (Complex.exp ((x : ℂ) * Complex.I)) = c u; rw [hxe, he]
    have hxA : x ∈ angles φ c A := ⟨u, hu, h1.symm⟩
    exact ⟨x, ⟨hxA, lt_of_le_of_ne hx.1 fun e => ha (e ▸ hxA), hx.2⟩, h1⟩

/-- **One chart on the arc.** -/
theorem chart_interval (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsOpen A) (hD : Ω ≤ D) (hF : ConfOnto F hWin D)
    (hJ : Disjoint (c '' A) (points D)) (hb : Bornology.IsBounded (points hWin ∩ F ⁻¹' points Ω)) {J : Set ℝ} (hJA : J ⊆ angles φ c A)
    (hJo : IsOpen J) (hJc : J.OrdConnected) :
    InjOn (bd φ F) J ∧ (bd φ F '' J).OrdConnected ∧ HalfNbhd F Ω (bd φ F '' J) ∧
      ∀ x ∈ J, Tendsto F (𝓝[points hWin] (bd φ F x : ℂ)) (𝓝 (circ φ x)) := by
  have hl := fun x (hx : x ∈ J) => local_chart h hc hA hD hF hJ hb (hJA hx)
  have hcont : ContinuousOn (bd φ F) J := fun x hx => by
    obtain ⟨d, -, h1⟩ := (hl x hx).2.2
    exact h1.hasDerivAt.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (bd φ F) J := strictMonoOn_of_deriv_pos hJc.convex hcont fun x hx => by
    obtain ⟨d, hd, h1⟩ := (hl x (interior_subset hx)).2.2
    rw [h1.hasDerivAt.deriv]; exact hd
  have hev : ∀ x ∈ J, ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F (pullK φ F z) = circ φ z := fun x _ => by
    filter_upwards [self_mem_nhdsWithin] with z hz using (pullK_spec h hD hF hz).2
  refine ⟨hmono.injOn, (hJc.isPreconnected.image _ hcont).ordConnected, ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, h1⟩ := (hl x hx).2.2
    rw [← h1.map_nhds_eq hd.ne']
    exact image_mem_map (hJo.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : ∀ᶠ z in 𝓝[points hWin] (bd φ F x : ℂ), F z ∈ points Ω := (hl x hx).1 (by
      show ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F (pullK φ F z) ∈ points Ω
      filter_upwards [hev x hx, self_mem_nhdsWithin] with z hz hzH
      rw [hz]; exact h.mem hzH)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r, hr, by rintro _ ⟨z, hz, rfl⟩; exact h2 hz⟩
  · refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (hl x hx).1
    exact (h.circ_lim x).congr' ((hev x hx).mono fun z hz => hz.symm)

/-- **5.M3, third part.** -/
theorem jordan {D₁ D₂ : Window} (hΩ₁ : Ω ≤ D₁) (hΩ₂ : Ω ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) (hc : IsJordan Ω c) (hA : IsOpen A) (hA' : IsConnected A)
    (hJ₁ : Disjoint (c '' A) (points D₁)) (hJ₂ : Disjoint (c '' A) (points D₂))
    (hb₁ : Bornology.IsBounded (points hWin ∩ F₁ ⁻¹' points Ω)) (hb₂ : Bornology.IsBounded (points hWin ∩ F₂ ⁻¹' points Ω)) :
    ∃ (I₁ I₂ : Set ℝ) (p₁ p₂ : ℝ → ℂ) (g : ℝ → ℝ), I₁.OrdConnected ∧ I₂.OrdConnected ∧ HalfNbhd F₁ Ω I₁ ∧ HalfNbhd F₂ Ω I₂ ∧
      (BijOn p₁ I₁ (c '' A) ∧ ContinuousOn p₁ I₁ ∧ ∀ x ∈ I₁, Tendsto F₁ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₁ x))) ∧
      (BijOn p₂ I₂ (c '' A) ∧ ContinuousOn p₂ I₂ ∧ ∀ x ∈ I₂, Tendsto F₂ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₂ x))) ∧
      BijOn g I₁ I₂ ∧ (∀ x ∈ I₁, p₂ (g x) = p₁ x) ∧
      ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)) := by
  obtain ⟨φ, r1, r2, r3, r4, r5⟩ := riemann hc
  have h : Rm Ω c φ := ⟨r1, r2, r3, r4, r5⟩
  obtain ⟨a, ha⟩ := exists_off h hc hA hΩ₁ hF₁ hJ₁ hb₁
  obtain ⟨J, hJA, hJo, hJc, hJb⟩ := arc_interval h hc hA hA' ha
  obtain ⟨i1, o1, n1, t1⟩ := chart_interval h hc hA hΩ₁ hF₁ hJ₁ hb₁ hJA hJo hJc
  obtain ⟨i2, o2, n2, t2⟩ := chart_interval h hc hA hΩ₂ hF₂ hJ₂ hb₂ hJA hJo hJc
  -- the angle as a function on the interval of a chart
  have back : ∀ {e : ℝ → ℝ}, InjOn e J → ∀ x ∈ J, Function.invFunOn e J (e x) = x := fun hi x hx => hi.leftInvOn_invFunOn hx
  have hbij : ∀ {e : ℝ → ℝ}, InjOn e J → BijOn (Function.invFunOn e J) (e '' J) J := fun {e} hi =>
    ⟨by rintro _ ⟨x, hx, rfl⟩; rw [back hi x hx]; exact hx,
      by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he; rw [back hi x hx, back hi y hy] at he; rw [he],
      fun x hx => ⟨e x, mem_image_of_mem e hx, back hi x hx⟩⟩
  have T : ∀ {F : ℂ → ℂ}, InjOn (bd φ F) J → (∀ x ∈ J, Tendsto F (𝓝[points hWin] (bd φ F x : ℂ)) (𝓝 (circ φ x))) →
      ∀ x : ℝ, x ∈ bd φ F '' J → Tendsto F (𝓝[points hWin] (x : ℂ)) (𝓝 (circ φ ((Function.invFunOn (bd φ F) J x : ℝ) : ℂ))) := by
    rintro F hi ht _ ⟨x, hx, rfl⟩
    rw [back hi x hx]; exact ht x hx
  refine ⟨bd φ F₁ '' J, bd φ F₂ '' J, fun x => circ φ ((Function.invFunOn (bd φ F₁) J x : ℝ) : ℂ), fun x => circ φ ((Function.invFunOn (bd φ F₂) J x : ℝ) : ℂ),
    fun x => bd φ F₂ (Function.invFunOn (bd φ F₁) J x), o1, o2, n1, n2, ⟨hJb.comp (hbij i1), cont_lim_real (T i1 t1), T i1 t1⟩,
    ⟨hJb.comp (hbij i2), cont_lim_real (T i2 t2), T i2 t2⟩, i2.bijOn_image.comp (hbij i1), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [back i1 x hx, back i2 x hx]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [back i1 x hx]
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (local_chart h hc hA hΩ₁ hF₁ hJ₁ hb₁ (hJA hx)).1
    refine (local_chart h hc hA hΩ₂ hF₂ hJ₂ hb₂ (hJA hx)).2.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show Function.invFunOn F₂ (points hWin) (circ φ z) = Function.invFunOn F₂ (points hWin) (F₁ (pullK φ F₁ z))
    rw [(pullK_spec h hΩ₁ hF₁ hz).2]

end MoT.S05M3
