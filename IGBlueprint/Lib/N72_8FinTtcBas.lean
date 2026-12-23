import IGBlueprint.Lib.N72_8FinTtcCov

/-!
# Node 72.8, `TurnCone`: the base of the cap is the walk of the lap

`base_run`: on the base the map `φ` of `factor` runs along the walk, `φ (x / r₁) = A (n x)`. At the root this is `Extended`: a point of the boundary of `U` has no point of `U` over the same
point of the disc. From there it goes on, since the projection of `f` is one to one near each point of the walk (`loc_inj`), inside and on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N72_5Fin (kE kE_cont kE_maps)
open IGBlueprint.Lib.N13_1Fin (Sem)

variable {D : Dat}

namespace Dat.Ok

/-- **The projection of the chart is one to one near a point of the walk.** -/
theorem loc_inj (h : D.Ok) {y : Sph} (hy : y ∈ closure half) (hO : y ∈ D.O) (hp : y ≠ pole) (h0 : D.f y ≠ pt 0) (h1 : D.f y ≠ pole) :
    ∃ N ∈ 𝓝 y, InjOn (fun z => coneProjection (D.f z)) (N ∩ closure half) := by
  by_cases hh : y ∈ half
  · refine ⟨half, N1_2.isRegion_half.1.mem_nhds hh, fun z hz z' hz' e => ?_⟩
    exact h.chart.1.1.2.2.1.injOn hz.1 hz'.1 (h.inj (h.chart.1.1.2.2.1.mapsTo hz.1) (h.chart.1.1.2.2.1.mapsTo hz'.1) e)
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, y = realPt c := by
    rcases N7_3Fin.closed_cases hy with h2 | h2 | h2
    · exact absurd h2 hh
    · exact absurd h2 hp
    · exact h2
  obtain ⟨δ, hδ, hR, hb⟩ := h.rbc_f hO h0 h1
  have hc : (c : ℂ) ∈ Hbar ∩ ball (c : ℂ) δ := ⟨(Complex.ofReal_im c).ge, mem_ball_self hδ⟩
  obtain ⟨r, hr, hrδ, hi⟩ := inj_real hδ hR (hb _ hc).2.2
  refine ⟨pt '' ball (c : ℂ) r, OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds _ hr), ?_⟩
  have key : ∀ z : ℂ, z ∈ ball (c : ℂ) r → pt z ∈ closure half → z ∈ Hbar ∩ ball (c : ℂ) r ∧
      coneProjection (D.f (pt z)) = pt (Complex.exp (coverTurn (localCoord D.f z))) := fun z hz hz' => by
    have h2 : z ∈ Hbar := N59_2Fin.closure_half_im hz'
    obtain ⟨-, a2, a3⟩ := hb z ⟨h2, ball_subset_ball hrδ hz⟩
    exact ⟨⟨h2, hz⟩, by rw [a2, N72_6Fin.cone_pt a3]⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hz1⟩ _ ⟨⟨z', hz', rfl⟩, hz1'⟩ e
  obtain ⟨a1, a2⟩ := key z hz hz1
  obtain ⟨b1, b2⟩ := key z' hz' hz1'
  dsimp only at e
  change coneProjection (D.f (pt z)) = coneProjection (D.f (pt z')) at e
  rw [a2, b2] at e
  rw [hi a1 b1 (OnePoint.coe_injective e)]

variable {r₁ : ℝ} {m : ℤ} {φ : SphereMap} {n : ℝ → ℝ}

theorem base_sub (h : D.Ok) (hr1 : r₁ < D.R.radius) {x : ℝ} (hx : x ∈ Icc (-r₁) r₁) : x ∈ D.R.base := by
  rw [h.base_eq]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem fb_ne (h : D.Ok) (hr1 : r₁ < D.R.radius) (n5 : ∀ x ∈ Icc (-r₁) r₁, D.f (D.A.run (n x)) = D.B.run (D.ν x)) {x : ℝ} (hx : x ∈ Icc (-r₁) r₁) :
    D.f (D.A.run (n x)) ≠ pt 0 ∧ D.f (D.A.run (n x)) ≠ pole := by
  rw [n5 x hx]; exact h.zerB _ (h.st.oldi (h.base_sub hr1 hx))

/-- **The base of the cap is the walk.** -/
theorem base_run (h : D.Ok) (hr : 0 < r₁) (hr1 : r₁ < D.R.radius) (hφ : Sem φ)
    (he : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r₁ → D.f (φ (kE (z / r₁))) = coverShift m (D.R.F (pt z)))
    (hm : ∀ z ∈ halfDisk D.R.radius, coverShift m (D.R.F (pt z)) ∈ D.U)
    (n1 : ContinuousOn n (Icc (-r₁) r₁)) (n3 : n 0 = D.v) (n4 : MapsTo n (Icc (-r₁) r₁) (Ioo D.q₀ D.w₀))
    (n5 : ∀ x ∈ Icc (-r₁) r₁, D.f (D.A.run (n x)) = D.B.run (D.ν x)) :
    ∀ x ∈ Icc (-r₁) r₁, φ (kE ((x : ℂ) / r₁)) = D.A.run (n x) := by
  set I := Icc (-r₁) r₁ with hI
  have xm : ∀ x ∈ I, 0 ≤ ((x : ℝ) : ℂ).im ∧ ‖((x : ℝ) : ℂ)‖ ≤ r₁ := fun x hx => ⟨(Complex.ofReal_im x).ge, by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx⟩
  have cg : ContinuousOn (fun x : ℝ => φ (kE ((x : ℂ) / r₁))) I :=
    hφ.cont.comp (kE_cont.comp (by fun_prop) fun x hx => sc_mem hr (xm x hx).1 (xm x hx).2) fun x hx => kE_maps (sc_mem hr (xm x hx).1 (xm x hx).2)
  have cb : ContinuousOn (fun x => D.A.run (n x)) I := (N17_2Window.continuous_run D.A).comp_continuousOn n1
  have mg : ∀ x ∈ I, φ (kE ((x : ℂ) / r₁)) ∈ closure half := fun x hx => hφ.maps (kE_maps (sc_mem hr (xm x hx).1 (xm x hx).2))
  have ep : ∀ x ∈ I, coneProjection (D.f (φ (kE ((x : ℂ) / r₁)))) = coneProjection (D.f (D.A.run (n x))) := fun x hx => by
    rw [he _ (xm x hx).1 (xm x hx).2, cone_shift, n5 x hx]; exact h.st.old x (h.base_sub hr1 hx)
  have h00 : (0 : ℝ) ∈ I := ⟨by linarith, hr.le⟩
  -- the root
  have hzero : φ (kE (((0 : ℝ) : ℂ) / r₁)) = D.A.run (n 0) := by
    have a1 : D.f (D.A.run (n 0)) ∈ D.U := by rw [n3]; exact h.chart.1.1.2.2.1.mapsTo h.cut
    obtain ⟨v, hv, ev⟩ := h.st.root
    have ev' : D.R.F (pt ((0 : ℝ) : ℂ)) = pt v := ev.symm
    obtain ⟨u, hu, eu⟩ := h.sub a1
    have e1 := ep 0 h00
    rw [he _ (xm 0 h00).1 (xm 0 h00).2, cone_shift, ev', ← eu] at e1
    obtain ⟨m', -, hm'⟩ := shift_cases hv hu e1
    have a2 : coverShift m' (D.R.F (pt ((0 : ℝ) : ℂ))) ∈ D.U := by rw [ev', ← hm', eu]; exact a1
    have hcl : (((0 : ℝ) : ℂ)) ∈ closure (halfDisk D.R.radius) := by
      rw [Complex.ofReal_zero]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h5 := h.st.rad
      have h6 : 0 < min ε D.R.radius := lt_min hε h5
      have h7 : ‖(((min ε D.R.radius / 2 : ℝ) : ℂ) * Complex.I)‖ = min ε D.R.radius / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine ⟨((min ε D.R.radius / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · show 0 < (((min ε D.R.radius / 2 : ℝ) : ℂ) * Complex.I).im
        rw [Complex.mul_I_im, Complex.ofReal_re]; positivity
      · rw [mem_ball_zero_iff, h7]; linarith [min_le_right ε D.R.radius]
      · rw [dist_zero_left, h7]; linarith [min_le_left ε D.R.radius]
    have c1 : ContinuousWithinAt (fun w : ℂ => coverShift m' (D.R.F (pt w))) (halfDisk D.R.radius) ((0 : ℝ) : ℂ) :=
      (((N59_2Fin.continuous_coverShift m').comp_continuousOn h.F_cont) _ ⟨(Complex.ofReal_im 0).ge, by simpa using h.st.rad.le⟩).mono
        fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have e6 : ∀ᶠ w : ℂ in 𝓝[halfDisk D.R.radius] ((0 : ℝ) : ℂ), coverShift m' (D.R.F (pt w)) ∈ D.U := c1.preimage_mem_nhdsWithin (h.chart.1.1.2.1.1.mem_nhds a2)
    obtain ⟨w, hw1, hw2⟩ := (e6.and self_mem_nhdsWithin).exists
    obtain ⟨v', -, hv', e2⟩ := h.F_up hw2
    have e3 := h.inj hw1 (hm w hw2) (by rw [cone_shift, cone_shift])
    rw [e2] at e3
    have e4 : m' = m := shift_uni hv' e3
    have e5 : D.f (φ (kE (((0 : ℝ) : ℂ) / r₁))) = D.f (D.A.run (n 0)) := by
      rw [he _ (xm 0 h00).1 (xm 0 h00).2, ev', ← e4, ← hm', eu]
    have a3 : φ (kE (((0 : ℝ) : ℂ) / r₁)) ∈ half := by
      by_contra hn
      exact N77_3Fin.Sup.ext_out h.chart.1 (mg 0 h00) hn (by rw [e5]; exact a1)
    exact h.chart.1.1.2.2.1.injOn a3 (by rw [n3]; exact h.cut) e5
  -- the walk on the base
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  set Q : Set I := {x | φ (kE (((x : ℝ) : ℂ) / r₁)) = D.A.run (n x)} with hQ
  have q1 : IsClosed Q := isClosed_eq cg.domRestrict cb.domRestrict
  have q2 : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have k1 := h.walk_mem (n4 x.2)
    have k2 := h.fb_ne hr1 n5 x.2
    obtain ⟨N, hN, hi⟩ := h.loc_inj k1.1 k1.2.1 k1.2.2 k2.1 k2.2
    have c1 := cg.domRestrict.continuousAt (x := x)
    have c2 := cb.domRestrict.continuousAt (x := x)
    have hx' : φ (kE (((x : ℝ) : ℂ) / r₁)) = D.A.run (n x) := hx
    have m1 : ∀ᶠ y : I in 𝓝 x, φ (kE (((y : ℝ) : ℂ) / r₁)) ∈ N := c1.eventually (show ∀ᶠ z in 𝓝 (φ (kE (((x : ℝ) : ℂ) / r₁))), z ∈ N by rw [hx']; exact hN)
    have m2 : ∀ᶠ y : I in 𝓝 x, D.A.run (n y) ∈ N := c2.eventually (show ∀ᶠ z in 𝓝 (D.A.run (n x)), z ∈ N from hN)
    filter_upwards [m1, m2] with y h1 h2
    exact hi ⟨h1, mg y y.2⟩ ⟨h2, (h.walk_mem (n4 y.2)).1⟩ (ep y y.2)
  have q3 : Q = univ := IsClopen.eq_univ ⟨q1, q2⟩ ⟨⟨0, h00⟩, hzero⟩
  exact fun x hx => (by rw [q3]; exact mem_univ _ : (⟨x, hx⟩ : I) ∈ Q)

end Dat.Ok

end IGBlueprint.Lib.N72_8Fin.Ttc
