import IGBlueprint.Lib.N6_5FinFine
import IGBlueprint.Lib.N5_3FinMark

/-!
# Node 6.5: the side derivative under the two symmetries of the half-plane

* `sideD_deriv`: `sideD c x` is `|x|` over the derivative of the incident chart at its mark;
* `Sym E e`: a symmetry `E` of the half-plane which reverses the real line by `e`;
* `conj_chart`: incident charts correspond under a symmetry;
* `sideD_sym`: hence `sideD` is preserved (used for the end exchange and for the mirror).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)
open N6_6Region

variable {c c' : Curve} {x : ℝ} {p q : Pocket}

theorem sign_mem (σ : Side) : σ.sign ∈ σ.ray := by
  show 0 < σ.sign * σ.sign
  rw [N6_6.sign_mul_self]; exact one_pos

theorem abs_sign (σ : Side) : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]

theorem sideD_deriv (hp : ispec c x p) : ∃ d, 0 < d ∧ HasDerivAt p.atReal d p.side.sign ∧
    sideD c x = |x| / d := by
  obtain ⟨d, hd, h1, h2⟩ := N6_6.realDerivatives hp.1 (sign_mem _) hp.2.2.1
  refine ⟨d, hd, h1, ?_⟩
  rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, h2.deriv, abs_div, abs_mul, abs_sign, div_one, abs_inv,
    abs_of_pos hd, div_eq_mul_inv]

theorem ispec_ne (hp : ispec c x p) : x ≠ 0 := by
  have := N6_6.ispec_sign hp
  rintro rfl
  simp at this

theorem exists_pocket (hc : Good c) (hx : realPt x ∉ c.trace) : ∃ p, ispec c x p :=
  N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx

theorem sideD_pos (hc : Good c) (hx : realPt x ∉ c.trace) : 0 < sideD c x := by
  obtain ⟨p, hp⟩ := exists_pocket hc hx
  obtain ⟨d, hd, -, he⟩ := sideD_deriv hp
  rw [he]
  exact div_pos (abs_pos.2 (ispec_ne hp)) hd

/-- A symmetry of the half-plane reversing the real line. -/
structure Sym (E : SphereMap) (e d : ℝ → ℝ) : Prop where
  inv : ∀ z, E (E z) = z
  cont : Continuous E
  upper : MapsTo E half half
  real : ∀ x, x ≠ 0 → E (realPt x) = realPt (e x)
  sign : ∀ x, x ≠ 0 → ∀ s : ℝ, 0 < s * x → 0 < -s * e x
  one : ∀ σ : Side, e σ.sign = -σ.sign
  zero : E (pt 0) = pt 0 ∨ E (pt 0) = pole
  infty : E pole = pt 0 ∨ E pole = pole
  hol : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F H → MapsTo F H H →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G H ∧
      ∀ z ∈ H, ∃ v ∈ H, E (pt z) = pt v ∧ E (pt (F v)) = pt (G z)
  der : ∀ x, x ≠ 0 → HasDerivAt e (d x) x
  scal : ∀ x, x ≠ 0 → ∀ σ : Side, |e x| = |x| * (d x * d σ.sign) ∧ 0 < d x * d σ.sign

variable {E : SphereMap} {e d : ℝ → ℝ}

theorem Sym.closed (h : Sym E e d) : MapsTo E (closure half) (closure half) := h.upper.closure h.cont

theorem Sym.inj (h : Sym E e d) : Function.Injective E := fun a b he => by
  rw [← h.inv a, he, h.inv]

theorem Sym.image (h : Sym E e d) (D : Set Sph) : E '' D = E ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    show E (E u) ∈ D
    rw [h.inv]; exact hu
  · intro hz
    exact ⟨E z, hz, h.inv z⟩

theorem Sym.closure_im (h : Sym E e d) (D : Set Sph) : closure (E '' D) = E '' closure D := by
  refine Subset.antisymm ?_ (image_closure_subset_closure_image h.cont)
  intro z hz
  rw [h.image]
  refine (show MapsTo E (E '' D) D from ?_).closure h.cont hz
  rintro _ ⟨u, hu, rfl⟩
  rwa [h.inv]

theorem dom_half (hp : p.ofChord c) : onSphere p.dom ⊆ half := (dom_in hp).trans sdiff_subset

theorem pole_dom (hp : p.ofChord c) : pole ∉ onSphere p.dom := fun h =>
  N17_2Comp.pole_not_mem_half (dom_half hp h)

theorem opp_side (h : Sym E e d) (hp : ispec c x p) (hq : ispec c' (e x) q) :
    q.side = p.side.opp := by
  refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
  rw [N6_6.opp_sign]
  exact h.sign x (ispec_ne hp) _ (N6_6.ispec_sign hp)

theorem exists_opposite_real {t : ℝ} {σ : Side} (h : Sym E e d) (ht : 0 < σ.sign * t) :
    E (realPt t) = realPt (e t) ∧ 0 < σ.opp.sign * e t := by
  have h0 : t ≠ 0 := by rintro rfl; simp at ht
  exact ⟨h.real t h0, by rw [N6_6.opp_sign]; exact h.sign t h0 _ ht⟩

/-- **Incident charts correspond under a symmetry.** -/
theorem conj_chart (h : Sym E e d) (htr : c'.trace = E '' c.trace) (hp : ispec c x p)
    (hq : ispec c' (e x) q) : EqOn q.chart (E ∘ p.chart ∘ E) (closure half) := by
  have hx := ispec_ne hp
  have hs := opp_side h hp hq
  have hs' : p.side = q.side.opp := by rw [hs, opp_opp]
  have hpc := hp.1.2.2.2.2.1
  have hqc := hq.1.2.2.2.2.1
  have hU := pole_dom hp.1
  have hbij := hpc.1.1.1.2.2.1
  set f : SphereMap := E ∘ p.chart ∘ E with hf
  have hfc : ContinuousOn f (closure half) :=
    h.cont.comp_continuousOn (hpc.1.1.2.comp h.cont.continuousOn h.closed)
  have hfi : InjOn f (closure half) := fun a ha b hb he =>
    h.inj (hpc.2 (h.closed ha) (h.closed hb) (h.inj he))
  have hEh : E '' half = half := by
    rw [h.image]
    exact Subset.antisymm (fun z hz => by have := h.upper hz; rwa [h.inv] at this) h.upper
  have hfh : f '' half = E '' onSphere p.dom := by
    rw [hf, image_comp, image_comp, hEh, hbij.image_eq]
  obtain ⟨G, hG, hGe⟩ := h.hol (localCoord p.chart) (N17_2Chart.conformal hU hpc).1 (fun z hz => by
    have h1 := dom_half hp.1 (hbij.mapsTo (N17_2Chart.mem_half.2 hz))
    rw [N17_2Chart.chart_pt hU hpc hz] at h1
    exact N6_6.mem_of_pt_mem_half h1)
  have hext : Extended f half (E '' onSphere p.dom) := by
    rw [← hfh]
    refine N3_2.ext_of_upper hG (fun z hz => ?_) hfc hfi
    obtain ⟨v, hv, h1, h2⟩ := hGe z hz
    show E (p.chart (E (pt z))) = _
    rw [h1, N17_2Chart.chart_pt hU hpc hv, h2]
  have hEt : ∀ {z}, E z ∈ c'.trace ↔ z ∈ c.trace := by
    intro z; rw [htr]; exact h.inj.mem_set_image
  have hmem : ∀ t, 0 < q.side.sign * t → ∃ y ∈ p.base, f (realPt t) = E y := fun t ht => by
    obtain ⟨h1, h2⟩ := exists_opposite_real h ht
    rw [← hs'] at h2
    exact ⟨_, ⟨realPt (e t), ⟨e t, h2, rfl⟩, rfl⟩, by show E (p.chart (E (realPt t))) = _; rw [h1]⟩
  -- the two regions
  have hreg : E '' onSphere p.dom = onSphere q.dom := by
    have he : E (realPt x) = realPt (e x) := h.real x hx
    refine region_at hext.1.2.1 (dom_region hq.1) ?_ (dom_in hq.1) ?_ (dom_closed hq.1)
      (N6_6.not_mem_trace hq) ?_ (base_closure hq.1 hq.2.1)
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := dom_in hp.1 hz
      exact ⟨h.upper h1.1, fun h2 => h1.2 (hEt.1 h2)⟩
    · rw [h.closure_im]
      rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
      refine mem_image_of_mem _ (dom_closed hp.1 ⟨hz, ?_, fun h3 => h2 (hEt.2 h3)⟩)
      have := h.upper h1
      rwa [h.inv] at this
    · rw [h.closure_im, ← he]
      exact mem_image_of_mem _ (base_closure hp.1 hp.2.1)
  rw [hreg] at hext
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := q.side.sign) (T := c'.trace) (N6_6.sign_mul_self _)
    hext hqc.1.1 hqc.2 (fun u hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · intro t ht h1
    obtain ⟨y, hy, he⟩ := hmem t ht
    rw [he, hEt] at h1
    exact disjoint_left.1 hp.1.2.2.2.2.2.2.1 hy h1
  · intro t ht
    have ht' : 0 < q.side.opp.sign * t := by rw [N6_6.opp_sign]; linarith
    obtain ⟨h1, h2⟩ := exists_opposite_real h ht'
    show E (p.chart (E (realPt t))) ∈ _
    rw [hEt, h1]
    refine N6_6Compose.opp_mem hp.1 ?_
    rw [hs', N6_6.opp_sign]
    rw [opp_opp] at h2
    linarith
  · intro t ht
    exact disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩
  · intro t ht
    exact N6_6Compose.opp_mem hq.1 ht
  · rw [hqc.1.2.1]
    exact N9_8.run_mem_trace _ _
  · show E (p.chart (E (realPt q.side.sign))) = _
    have h0 : q.side.sign ≠ 0 := by cases q.side <;> simp [Side.sign]
    rw [h.real _ h0, h.one, ← N6_6.opp_sign, ← hs', hp.2.2.1, h.real x hx, hq.2.2.1]

/-- **The side derivative is preserved by a symmetry.** -/
theorem sideD_sym (h : Sym E e d) (htr : c'.trace = E '' c.trace) (hc : Good c) (hc' : Good c')
    (hx0 : x ≠ 0) (hx : realPt x ∉ c.trace) : sideD c' (e x) = sideD c x := by
  obtain ⟨p, hp⟩ := exists_pocket hc hx
  have hx' : realPt (e x) ∉ c'.trace := by
    rw [htr, ← h.real x hx0, h.inj.mem_set_image]; exact hx
  obtain ⟨q, hq⟩ := exists_pocket hc' hx'
  have hs := opp_side h hp hq
  have hs' : p.side = q.side.opp := by rw [hs, opp_opp]
  have hch := conj_chart h htr hp hq
  obtain ⟨a, ha, h1, h2⟩ := sideD_deriv hp
  obtain ⟨b, hb, h3, h4⟩ := sideD_deriv hq
  set s := q.side.sign with hsdef
  have hs0 : s ≠ 0 := by rw [hsdef]; cases q.side <;> simp [Side.sign]
  have hes : e s = p.side.sign := by rw [hsdef, h.one, hs', N6_6.opp_sign]
  have hpx : p.atReal (e s) = x := by
    rw [hes]
    show (value (p.chart (realPt p.side.sign))).re = x
    rw [hp.2.2.1]
    show ((x : ℂ)).re = x
    simp
  -- the chart of `q` on the real line near the mark
  have hloc : q.atReal =ᶠ[𝓝 s] fun u => e (p.atReal (e u)) := by
    have hO : IsOpen {u : ℝ | 0 < q.side.sign * u} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hO.mem_nhds (show 0 < q.side.sign * s by
      rw [hsdef, N6_6.sign_mul_self]; exact one_pos)] with u hu
    obtain ⟨g1, g2⟩ := exists_opposite_real h (show 0 < q.side.sign * u from hu)
    rw [← hs'] at g2
    obtain ⟨y, hy, hye⟩ := hp.1.2.2.2.2.2.1 ⟨realPt (e u), ⟨e u, g2, rfl⟩, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact absurd hy (by show ¬ (0 < _ * (0 : ℝ)); simp)
    have e1 : q.chart (realPt u) = realPt (e y) := by
      rw [hch (N9_8.realPt_mem_closure_half u)]
      show E (p.chart (E (realPt u))) = _
      rw [g1, ← hye, h.real y hy0]
    show (value (q.chart (realPt u))).re = e (value (p.chart (realPt (e u)))).re
    rw [e1, ← hye]
    show ((e y : ℂ)).re = e ((y : ℂ)).re
    simp
  have hd : HasDerivAt q.atReal (d x * (a * d s)) s := by
    have k1 : HasDerivAt e (d s) s := h.der s hs0
    have k2 : HasDerivAt p.atReal a (e s) := by rw [hes]; exact h1
    have k3 : HasDerivAt e (d x) (p.atReal (e s)) := by rw [hpx]; exact h.der x hx0
    exact (k3.comp s (k2.comp s k1)).congr_of_eventuallyEq hloc
  have hbe : b = d x * d s * a := by rw [h3.unique hd]; ring
  obtain ⟨g1, g2⟩ := h.scal x hx0 q.side
  rw [← hsdef] at g1 g2
  rw [h4, h2, hbe, g1, mul_comm (d x * d s) a, mul_div_mul_right _ _ g2.ne']

end IGBlueprint.Lib.N6_5Fin
