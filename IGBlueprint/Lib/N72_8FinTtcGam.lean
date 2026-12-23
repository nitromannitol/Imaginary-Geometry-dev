import IGBlueprint.Lib.N72_8FinTtcBas

/-!
# Node 72.8, `TurnCone`: the map `Γ` from the cap to the plane of the rest of the strand

`Geo`: the map `Γ` of the half disc of radius `r₁`, with `Z ∘ Γ` in the plane of the walk of the lap, `f ∘ Z ∘ Γ = turn ∘ F`, and `Z (Γ x) = A (n x)` on the base.
`exists_geo`: it exists, for each radius below the radius of the cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N72_5Fin (kE kE_cont kE_maps sE)
open IGBlueprint.Lib.N13_1Fin (Sem)

/-- **The cap in the plane of the rest of the strand.** -/
structure Geo (D : Dat) (r₁ : ℝ) (m : ℤ) (Γ : ℂ → ℂ) (n : ℝ → ℝ) : Prop where
  rad : 0 < r₁
  lt : r₁ < D.R.radius
  ncont : ContinuousOn n (Icc (-r₁) r₁)
  nanti : StrictAntiOn n (Icc (-r₁) r₁)
  nzero : n 0 = D.v
  nmaps : MapsTo n (Icc (-r₁) r₁) (Ioo D.q₀ D.w₀)
  nB : ∀ x ∈ Icc (-r₁) r₁, D.f (D.A.run (n x)) = D.B.run (D.ν x)
  cont : ContinuousOn Γ {z | 0 ≤ z.im ∧ ‖z‖ < r₁}
  diff : DifferentiableOn ℂ Γ (halfDisk r₁)
  maps : MapsTo Γ (halfDisk r₁) H
  injh : InjOn Γ (halfDisk r₁)
  im : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → 0 ≤ (Γ z).im
  key : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → D.f (D.Z (pt (Γ z))) = coverShift m (D.R.F (pt z))
  off : ∀ z ∈ halfDisk r₁, D.Z (pt (Γ z)) ∈ D.O ∧ D.Z (pt (Γ z)) ∉ D.A.trace
  base : ∀ x ∈ Ioo (-r₁) r₁, D.Z (pt (Γ x)) = D.A.run (n x)

variable {D : Dat}

namespace Dat.Ok

theorem past_eq (h : D.Ok) : (D.A.part 0 D.v).trace = D.A.run '' Icc 0 D.v :=
  N15_1.trace_part D.A le_rfl (h.hq₀.trans h.hqv.le) (h.hvw.le.trans h.hw₀)

theorem past_off (h : D.Ok) {o : ℝ} (h1 : D.v < o) (h2 : o ≤ 1) : D.A.run o ∉ (D.A.part 0 D.v).trace := by
  rw [h.past_eq]
  rintro ⟨u, hu, e⟩
  have := h.simA ⟨hu.1, hu.2.trans (h1.le.trans h2)⟩ ⟨(h.hq₀.trans h.hqv.le).trans h1.le, h2⟩ e
  linarith [hu.2]

theorem past_closed (h : D.Ok) : IsClosed (D.A.part 0 D.v).trace := by
  rw [h.past_eq]; exact (isCompact_Icc.image (N17_2Window.continuous_run D.A)).isClosed

theorem Z_pole (h : D.Ok) : pole ∉ D.Z '' half := fun hp => by
  obtain ⟨z, hz, e⟩ := h.rest.comp
  rw [e] at hp
  exact N17_2Comp.pole_not_mem_half (connectedComponentIn_subset _ _ hp).1

theorem Z_off (h : D.Ok) {y : Sph} (hy : y ∈ half) : D.Z y ∈ half ∧ D.Z y ∉ (D.A.part 0 D.v).trace := by
  obtain ⟨z, hz, e⟩ := h.rest.comp
  have h1 : D.Z y ∈ D.Z '' half := ⟨y, hy, rfl⟩
  rw [e] at h1
  have h2 : D.Z y ∈ half \ (D.A.part 0 D.v).trace := connectedComponentIn_subset _ _ h1
  exact ⟨h2.1, h2.2⟩

theorem Z_cl (h : D.Ok) : MapsTo D.Z (closure half) (closure half) := fun y hy =>
  closure_mono (show D.Z '' half ⊆ half by rintro _ ⟨z, hz, rfl⟩; exact (h.Z_off hz).1) (h.rest.chart.1.2.image_closure ⟨y, hy, rfl⟩)

/-- **A point of the closed half-plane which goes to the open half-plane off the past goes to the component.** -/
theorem comp_mem (h : D.Ok) {y : Sph} (hy : y ∈ closure half) (h1 : D.Z y ∈ half) (h2 : D.Z y ∉ (D.A.part 0 D.v).trace) : D.Z y ∈ D.Z '' half := by
  obtain ⟨z, hz, e⟩ := h.rest.comp
  have ho : IsOpen (half \ (D.A.part 0 D.v).trace) := N1_2.isRegion_half.1.sdiff h.past_closed
  have h3 : IsOpen (connectedComponentIn (half \ (D.A.part 0 D.v).trace) (D.Z y)) := ho.connectedComponentIn
  have h4 : D.Z y ∈ connectedComponentIn (half \ (D.A.part 0 D.v).trace) (D.Z y) := mem_connectedComponentIn ⟨h1, h2⟩
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 (h.rest.chart.1.2.image_closure ⟨y, hy, rfl⟩) _ h3 h4
  rw [e] at hu2 ⊢
  rwa [connectedComponentIn_eq hu2, ← connectedComponentIn_eq hu1]

/-- The rest of the strand in the plane of the walk. -/
theorem run_Z (h : D.Ok) {o : ℝ} (ho : o ∈ Ico D.v D.w₀) : D.κ o ∈ Ico (0 : ℝ) 1 ∧ D.X₁.path.run (D.κ o) ∈ closure half ∧ D.Z (D.X₁.path.run (D.κ o)) = D.A.run o := by
  have h1 : o ∈ Ico D.v D.s₁ := ⟨ho.1, ho.2.trans_le h.hs₁.1⟩
  have h2 := h.rest.maps h1
  obtain ⟨z, hz, e⟩ := h.nice₁.up _ h2
  exact ⟨h2, by rw [e]; exact N4_5.pt_mem_closure_half hz, h.rest.run o h1⟩

theorem exists_geo (h : D.Ok) {r₁ : ℝ} (hr : 0 < r₁) (hr1 : r₁ < D.R.radius) : ∃ m Γ n, Geo D r₁ m Γ n := by
  obtain ⟨m, hm⟩ := h.deck
  obtain ⟨φ, hφ, he, hoff⟩ := h.factor hr hr1 hm
  obtain ⟨n, n1, n2, n3, n4, n5⟩ := h.clock hr hr1
  have hU : ∀ z ∈ halfDisk D.R.radius, coverShift m (D.R.F (pt z)) ∈ D.U := fun z hz => by
    obtain ⟨y, hy, -, e⟩ := hm z hz
    rw [← e]; exact h.chart.1.1.2.2.1.mapsTo hy.2
  have hb := h.base_run hr hr1 hφ he hU n1 n3 n4 n5
  have h00 : (0 : ℝ) ∈ Icc (-r₁) r₁ := ⟨by linarith, hr.le⟩
  have ptr : (D.A.part 0 D.v).trace ⊆ D.A.trace := by
    rw [h.past_eq]; exact image_mono (Icc_subset_Icc le_rfl (h.hvw.le.trans h.hw₀))
  -- a point ahead of the root, in the open half-plane
  obtain ⟨x, hx, hxh⟩ : ∃ x ∈ Ioo (-r₁) 0, D.A.run (n x) ∈ half := by
    have c1 : ContinuousWithinAt (fun x => D.A.run (n x)) (Icc (-r₁) r₁) 0 := ((N17_2Window.continuous_run D.A).comp_continuousOn n1) 0 h00
    have c2 := c1.preimage_mem_nhdsWithin (N1_2.isRegion_half.1.mem_nhds (show D.A.run (n 0) ∈ half by rw [n3]; exact h.cut))
    obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhdsWithin_iff.1 c2
    refine ⟨-(min ε r₁ / 2), ⟨?_, ?_⟩, hb' ⟨?_, ?_, ?_⟩⟩
    all_goals have h6 : 0 < min ε r₁ := lt_min hε hr
    · linarith [min_le_right ε r₁]
    · linarith
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith [min_le_left ε r₁]
    · linarith [min_le_right ε r₁]
    · linarith
  have hxI : x ∈ Icc (-r₁) r₁ := ⟨hx.1.le, by linarith [hx.2]⟩
  have hnx : D.v < n x := by rw [← n3]; exact n2 hxI h00 hx.2
  have hw := h.run_Z ⟨hnx.le, (n4 hxI).2⟩
  have hP : D.A.run (n x) ∈ D.Z '' half := by
    rw [← hw.2.2]
    exact h.comp_mem hw.2.1 (by rw [hw.2.2]; exact hxh) (by rw [hw.2.2]; exact h.past_off hnx ((n4 hxI).2.le.trans h.hw₀))
  have hsub : φ '' half ⊆ D.Z '' half := by
    have hZo : IsOpen (D.Z '' half) := h.rest.chart.1.1.2.1.1
    have hEx : kE ((x : ℂ) / r₁) ∈ closure half := kE_maps (sc_mem hr (Complex.ofReal_im x).ge (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hxI))
    have c1 := (hφ.cont _ hEx).mono subset_closure
    have := mem_closure_iff_nhdsWithin_neBot.1 hEx
    have e6 : ∀ᶠ y in 𝓝[half] (kE ((x : ℂ) / r₁)), φ y ∈ D.Z '' half := c1.preimage_mem_nhdsWithin (hZo.mem_nhds (by rw [hb x hxI]; exact hP))
    obtain ⟨y, hy1, hy2⟩ := (e6.and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, e⟩ := h.rest.comp
    have hy1' : φ y ∈ D.Z '' half := hy1
    rw [e] at hy1' ⊢
    rw [connectedComponentIn_eq hy1']
    refine (N1_2.isRegion_half.2.image _ (hφ.cont.mono subset_closure)).2.subset_connectedComponentIn ⟨y, hy2, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hφ.up hu, fun h3 => (hoff u hu).2 (ptr h3)⟩
  obtain ⟨ψ, hψ, hZ⟩ := N77_3Fin.Sup.factor_plane h.rest.chart.1 (N77_3Fin.Sup.sem_cht hφ).1 hsub h.Z_pole
  have hZp : D.Z pole = pole := h.rest.chart.2.2
  have cl : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → kE (z / r₁) ∈ closure half := fun z h1 h2 => kE_maps (sc_mem hr h1 h2.le)
  have cs : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → z ∈ halfDisk r₁ ∨ ∃ x ∈ Ioo (-r₁) r₁, z = ((x : ℝ) : ℂ) := fun z h1 h2 => by
    rcases h1.lt_or_eq with h3 | h3
    · exact .inl ⟨h3, mem_ball_zero_iff.2 h2⟩
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3.symm)
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
      exact .inr ⟨z.re, h2, e⟩
  have np : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → ψ (kE (z / r₁)) ≠ pole := fun z h1 h2 e => by
    rcases cs z h1 h2 with h3 | ⟨x, hx, rfl⟩
    · obtain ⟨v, hv, e1⟩ := kE_half hr h3
      have := hψ.up (show pt v ∈ half from ⟨v, hv, rfl⟩)
      rw [← e1, e] at this
      exact N17_2Comp.pole_not_mem_half this
    · have h3 := hZ _ (cl _ h1 h2)
      rw [e, hZp, hb x (Ioo_subset_Icc_self hx)] at h3
      exact (h.walk_mem (n4 (Ioo_subset_Icc_self hx))).2.2 h3.symm
  have pv : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₁ → pt (value (ψ (kE (z / r₁)))) = ψ (kE (z / r₁)) := fun z h1 h2 => N57_2Fin.pt_value (np z h1 h2)
  have hd : ∀ z ∈ halfDisk r₁, 0 ≤ z.im ∧ ‖z‖ < r₁ := fun z hz => ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩
  have hEh : ∀ z ∈ halfDisk r₁, kE (z / r₁) ∈ half := fun z hz => by
    obtain ⟨v, hv, e1⟩ := kE_half hr hz
    rw [e1]; exact ⟨v, hv, rfl⟩
  refine ⟨m, fun z => value (ψ (kE (z / r₁))), n, hr, hr1, n1, n2, n3, n4, n5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have c1 : ContinuousOn (fun z : ℂ => ψ (kE (z / r₁))) {z | 0 ≤ z.im ∧ ‖z‖ < r₁} :=
      hψ.cont.comp (kE_cont.comp (by fun_prop) fun z hz => sc_mem hr hz.1 hz.2.le) fun z hz => cl z hz.1 hz.2
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => ψ (kE (z / r₁))) (N4_5.continuousAt_value (np z hz.1 hz.2)) (c1 z hz)
  · have e1 : EqOn (fun z => value (ψ (kE (z / r₁)))) (fun z => localCoord ψ (sE (z / r₁))) (halfDisk r₁) := fun z hz => by
      show value (ψ (kE (z / r₁))) = value (ψ (pt (sE (z / r₁))))
      have h1 : z / r₁ ≠ Complex.I := fun e => by
        have h2 := (hd z hz).2
        rw [(div_eq_iff (Complex.ofReal_ne_zero.2 hr.ne')).1 e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
        exact lt_irrefl _ h2
      rw [show kE (z / r₁) = pt (sE (z / r₁)) from ite_eq_right h1]
    refine DifferentiableOn.congr ?_ e1
    refine hψ.diff.comp (N72_5Fin.sym_sE.diff.comp (by fun_prop) fun z hz => ?_) fun z hz => ?_
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact (div_lt_one hr).2 (hd z hz).2
    · obtain ⟨v, hv, e2⟩ := kE_half hr hz
      have h1 : z / r₁ ≠ Complex.I := fun e => by
        have h2 := (hd z hz).2
        rw [(div_eq_iff (Complex.ofReal_ne_zero.2 hr.ne')).1 e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
        exact lt_irrefl _ h2
      rw [show kE (z / r₁) = pt (sE (z / r₁)) from ite_eq_right h1] at e2
      rw [OnePoint.coe_injective e2]; exact hv
  · intro z hz
    obtain ⟨u, hu, e⟩ := hψ.up (hEh z hz)
    show value (ψ (kE (z / r₁))) ∈ H
    rw [← e]; exact hu
  · intro z hz z' hz' e
    have h1 : ψ (kE (z / r₁)) = ψ (kE (z' / r₁)) := by
      rw [← pv z (hd z hz).1 (hd z hz).2, ← pv z' (hd z' hz').1 (hd z' hz').2]; exact congrArg pt e
    have h2 := N72_5Fin.kE_inj (sc_mem hr (hd z hz).1 (hd z hz).2.le) (sc_mem hr (hd z' hz').1 (hd z' hz').2.le) (hψ.injh (hEh z hz) (hEh z' hz') h1)
    exact (div_left_inj' (Complex.ofReal_ne_zero.2 hr.ne')).1 h2
  · intro z h1 h2
    exact N59_2Fin.closure_half_im (by rw [pv z h1 h2]; exact hψ.maps (cl z h1 h2))
  · intro z h1 h2
    rw [pv z h1 h2, hZ _ (cl z h1 h2)]; exact he z h1 h2.le
  · intro z hz
    rw [pv z (hd z hz).1 (hd z hz).2, hZ _ (cl z (hd z hz).1 (hd z hz).2)]; exact hoff _ (hEh z hz)
  · intro x hx
    have h1 : ‖((x : ℝ) : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
    rw [pv _ (Complex.ofReal_im x).ge h1, hZ _ (cl _ (Complex.ofReal_im x).ge h1)]; exact hb x (Ioo_subset_Icc_self hx)

end Dat.Ok

end IGBlueprint.Lib.N72_8Fin.Ttc
