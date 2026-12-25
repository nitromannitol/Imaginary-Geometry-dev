import IGBlueprint.Lib.PrintedP4OffNoRetrace

/-!
Theorem 1.9 of Imaginary Geometry IV for the line started off the singularity: it retraces no stretch of its past, given
that almost surely no path in the plane runs forwards along its own past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedP5

namespace IGBlueprint.PrintedIV

/-- The path in the plane runs forwards along its past almost never, for every seed. Proved in
`Lib/PrintedP4OffNoRetraceHolds`. -/
def NoForwardArcs : Prop :=
  ∀ (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ),
    p.good → PlaneVersion (sd p.q) F →
    ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
      ∀ s t, s < t → ¬ Co (ex z) (ex z) s t

/-- **No retracing, from the plane.** -/
theorem offGraph_noRetrace_of (hN : NoForwardArcs) : OffGraphNoRetraceStmt := by
  intro b p u v hp hk hb _ hu
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hf.2
  set φ : ℝ := v / (sd p.q).σ with hφ
  have hv : φ * (sd p.q).σ = v := div_mul_cancel₀ v hσ
  have hbg : Bgd b p := Or.inl hb
  have hQ := ((ae_rul hp hf hG hF φ (Complex.exp_ne_zero u)).and (hN p hf hG F φ (Complex.exp u) hp hF)).and
    (ae_all_iff.2 fun j : ℤ =>
      ae_gh frozen27_3 frozen27_5 N28_2Proof.n28_2 hp hf (fits_conic hp) hG hF (φ + j * p.r / p.σ) (Complex.exp u))
  filter_upwards [(hbg.offGraph hp hf v hu).2, hbg.lift hp hf (ae_gst hf hG hF φ (Complex.exp u)),
    hbg.carry hp hf hQ] with h h2 h3 h4
  replace h2 := h2.1
  set a := offGraph b p u v h with ha
  have hc : Continuous a.u := h2.1.1
  have h0 : ∀ t ≤ 0, a.u t = u := h2.1.2.1
  have hU : range a.pos ⊆ points b.U := h2.1.2.2.1.trans sdiff_subset
  have hh : Gh hf hG F φ (Complex.exp u) h := fun L hL => (h3 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩
  have hfl : ∀ t > 0, Fl hf hG F φ (Complex.exp u) p h a.u t := fun t ht => fl_of_cont hv hh h2 ht
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  intro s₁ s₂ h12 hI hcov
  have hs1 : 0 < s₁ := hI (left_mem_Icc.2 h12.le)
  have hs2 : 0 < s₂ := hs1.trans h12
  obtain ⟨c, c1, -, c3⟩ := window_of b.U.isOpen (K := a.pos '' Icc 0 s₂) (isCompact_Icc.image hpc)
    ((isConnected_Icc hs2.le).image _ hpc.continuousOn) ((image_subset_range _ _).trans hU)
  obtain ⟨H, ⟨⟨hQH, hNH⟩, hGh⟩, i, hi⟩ := h4 c ⟨_, c1 ⟨0, ⟨le_rfl, hs2.le⟩, rfl⟩⟩ c3
  obtain ⟨z, hz, hzv⟩ := exists_run (T := s₂) (hGh (-i)) hc h0 (fun t ht =>
    (hfl t ht.1).transfer (subset_closure.trans c3.2) hi (c1 ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)) hs2
  have hr : Rul p.q u z := (hQH (-i) u z rfl hz).1
  have hex : ∀ s, Real.exp s ≤ s₂ → ex z s = a.passage.pos (Real.exp s) := fun s hs => by
    show Complex.exp (z s) = Complex.exp (a.u (Real.exp s))
    rw [← hzv s hs]
  have hab : Real.log s₁ < Real.log s₂ := Real.log_lt_log hs1 h12
  have hcov' : ∀ t ∈ Icc (Real.log s₁) (Real.log s₂), ∃ w < Real.log s₁, ex z w = ex z t := by
    intro t ht
    have ht1 : s₁ ≤ Real.exp t := by
      calc s₁ = Real.exp (Real.log s₁) := (Real.exp_log hs1).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 ht.1
    have ht2 : Real.exp t ≤ s₂ := by
      calc Real.exp t ≤ Real.exp (Real.log s₂) := Real.exp_le_exp.2 ht.2
        _ = s₂ := Real.exp_log hs2
    obtain ⟨w, ⟨hwI, hw⟩, he⟩ := hcov ⟨Real.exp t, ⟨ht1, ht2⟩, rfl⟩
    have hw0 : 0 < w := hwI
    have hww : Real.exp (Real.log w) = w := Real.exp_log hw0
    refine ⟨Real.log w, Real.log_lt_log hw0 hw, ?_⟩
    rw [hex _ (by rw [hww]; exact (mem_Iio.1 hw).le.trans h12.le), hex t ht2, hww]
    exact he
  rcases common_arc_of_covered hr.cont_ex hr.arc hab hcov' with
    ⟨s, r, U, hsr, -, hsU, -, τ, hτs, hτ, -⟩ | ⟨s, r, hco⟩
  · exact hNH (-i) u z hz s r hsr ⟨U, hsU, τ, hτs, hτ⟩
  · exact hr.norev s r hco

end IGBlueprint.PrintedIV
