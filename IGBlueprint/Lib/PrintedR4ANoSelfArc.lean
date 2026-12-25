import IGBlueprint.Lib.PrintedR4AStrandsAsm
import IGBlueprint.Lib.N29_13FinNoSelf
import IGBlueprint.Lib.N29_13FinCar

/-!
# The continued line shares no directed arc with itself

`noSelfArc_holds`: the statement `NoSelfArc`. Up to any finite time the line lies in a disc compactly
inside the domain. In that disc the regular field is, up to the period, a sample of the plane field.
There the line up to that time is the start of a line of the plane field, at an angle moved by a
multiple of the period, which never runs along itself. The disc may contain the singular point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

/-- A common arc before a time is a common arc in logarithmic time. -/
theorem co_exp {α y : ℝ → ℂ} {T s t : ℝ} (hy : ∀ x, Real.exp x ≤ T → y x = α (Real.exp x))
    (h : Co α α s t) (hs : 0 < s) (ht : 0 < t) (hsT : s < T) (htT : t < T) :
    Co y y (Real.log s) (Real.log t) := by
  obtain ⟨u, hu, σ, hσ, hc, hm, hp⟩ := h
  have h1 : ∀ᶠ r in 𝓝[Icc s u] s, σ r < T :=
    (hc s (left_mem_Icc.2 hu.le)).eventually_lt_const (by rw [hσ]; exact htT)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set u' := min u (min (s + δ / 2) T) with hu'
  have hsu : s < u' := lt_min hu (lt_min (by linarith) hsT)
  have hu'u : u' ≤ u := min_le_left _ _
  have hu'δ : u' ≤ s + δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu'T : u' ≤ T := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ x ∈ Icc (Real.log s) (Real.log u'), Real.exp x ∈ Icc s u' := by
    intro x hx
    constructor
    · rw [← Real.exp_log hs]; exact Real.exp_le_exp.2 hx.1
    · rw [← Real.exp_log (hs.trans hsu)]; exact Real.exp_le_exp.2 hx.2
  have hsub : ∀ r ∈ Icc s u', r ∈ Icc s u := fun r hr => ⟨hr.1, hr.2.trans hu'u⟩
  have hpos : ∀ r ∈ Icc s u', 0 < σ r := by
    intro r hr
    have := hm.monotoneOn (left_mem_Icc.2 hu.le) (hsub r hr) hr.1
    rw [hσ] at this
    exact ht.trans_le this
  have hlt : ∀ r ∈ Icc s u', σ r < T := by
    intro r hr
    refine h2 ⟨?_, hsub r hr⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  refine ⟨Real.log u', Real.log_lt_log hs hsu, fun x => Real.log (σ (Real.exp x)), ?_, ?_, ?_, ?_⟩
  · show Real.log (σ (Real.exp (Real.log s))) = _
    rw [Real.exp_log hs, hσ]
  · exact ((hc.comp Real.continuous_exp.continuousOn fun x hx => hsub _ (hmem x hx))).log
      fun x hx => (hpos _ (hmem x hx)).ne'
  · intro a ha b hb hab
    exact Real.log_lt_log (hpos _ (hmem a ha))
      (hm (hsub _ (hmem a ha)) (hsub _ (hmem b hb)) (Real.exp_lt_exp.2 hab))
  · intro x hx
    have e : Real.exp (Real.log (σ (Real.exp x))) = σ (Real.exp x) :=
      Real.exp_log (hpos _ (hmem x hx))
    have hxT : Real.exp x ≤ T := (hmem x hx).2.trans hu'T
    rw [hy x hxT, hy _ (e.le.trans (hlt _ (hmem x hx)).le), e, hp _ (hsub _ (hmem x hx))]

/-- The conic field of the flow fits its seed, and the continued line is there almost surely. -/
theorem strand_setup (k α β θ : ℝ) (z u : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    (strandBg α β z b).fits (Seed.flow k α β) ∧ (Seed.flow k α β).good ∧
      ∀ᵐ g ∂(strandBg α β z b).law,
        (strandLine k α β θ z u b g).continuation (Seed.flow k α β) u (θ * chi k) g := by
  set m := mirrorMean b α β z with hmdef
  set V := around hWin z with hV
  set moved : Background := .proper V (fun w => m (w + z)) with hmoved
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits (Seed.flow k α β) := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hgraph := (n29_12 moved (Seed.flow k α β) u (θ * chi k) hp hk.2 hfit h0 hu).1
  refine ⟨hfit, hp, ?_⟩
  show ∀ᵐ g ∂moved.law, _
  exact hgraph.2.mono fun _ h => h.1

/-- **The continued line shares no directed arc with itself.** -/
theorem noSelfArc_holds (k α β θ : ℝ) (z u : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    NoSelfArc k α β θ z u b := by
  obtain ⟨hfit, hp, hline⟩ := strand_setup k α β θ z u hk hα hz b hb hu
  have hpk : flowing (Seed.flow k α β).q := hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.n28_2 hpk
  set φ : ℝ := θ * chi k / (sd (Seed.flow k α β).q).σ with hφ
  have hv : φ * (sd (Seed.flow k α β).q).σ = θ * chi k :=
    div_mul_cancel₀ _ (σ_ne (good hpk) hpk.2)
  have hgh := ae_gh frozen27_3 frozen27_5 IGBlueprint.n28_2 hp hpk hfit hG hF φ (Complex.exp u)
  have hQ : ∀ᵐ H ∂plaw (Seed.flow k α β),
      (∀ (j : ℤ) (u₀ : ℂ) (y : ℝ → ℂ), IGBlueprint.Lib.N29_13Fin.Run (p := Seed.flow k α β)
          hpk hG F (φ + j * (Seed.flow k α β).r / (Seed.flow k α β).σ) (Complex.exp u) H u₀ y →
        ∀ s t, s < t → ¬ Co (ex y) (ex y) s t) ∧
      ∀ j : ℤ, Gh (p := Seed.flow k α β) hpk hG F
        (φ + j * (Seed.flow k α β).r / (Seed.flow k α β).σ) (Complex.exp u) (U := ⊤) H :=
    ((IGBlueprint.Lib.N29_13Fin.noSelfArc hpk hG φ (Complex.exp u) hp hF).mono
      fun _ h j u₀ y hy s t hst => (h j u₀ y hy s t hst).1).and
      (ae_all_iff.2 fun j => ae_gh frozen27_3 frozen27_5 IGBlueprint.n28_2 hp hpk (fits_conic hp)
        hG hF _ _)
  show ∀ᵐ g ∂(strandBg α β z b).law, _
  filter_upwards [hline, hgh, ae_carry_fld hp hfit hQ] with h hcont h2 h3
  intro a c r _ _ _ j s t hs ht hst _ _ _ _ hco
  change a.continuation (Seed.flow k α β) u (θ * chi k) h at hcont
  have hmax := hcont.1
  set T := max s t + 1 with hT
  have hsT : s < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have htT : t < T := (le_max_right _ _).trans_lt (lt_add_one _)
  have hT0 : 0 < T := hs.trans hsT
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hmax.1
  obtain ⟨d, d1, -, d3⟩ := window_of (strandBg α β z b).U.isOpen (K := a.pos '' Icc 0 T)
    (isCompact_Icc.image hpc) ((isConnected_Icc hT0.le).image _ hpc.continuousOn)
    (by
      rintro _ ⟨x, -, rfl⟩
      exact (hmax.2.2.1 ⟨x, rfl⟩).1)
  obtain ⟨H, ⟨hQH, hGh⟩, i, hi⟩ :=
    h3 d ⟨_, d1 ⟨0, ⟨le_rfl, hT0.le⟩, rfl⟩⟩ d3
  obtain ⟨y, hy, hyx⟩ := IGBlueprint.Lib.N29_13Fin.exists_run (T := T) (hGh (-i)) hmax.1 hmax.2.1
    (fun x hx => (fl_of_cont hv h2 hcont hx.1).transfer (subset_closure.trans d3.2) hi
      (d1 ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩)) hT0
  have hex : ∀ x, Real.exp x ≤ T → ex y x = a.pos (Real.exp x) :=
    fun x hx => congrArg Complex.exp (hyx x hx)
  have key : ∀ s t : ℝ, 0 < s → 0 < t → s < T → t < T → s < t → ¬ Co a.pos a.pos s t := by
    intro s t hs ht hsT htT hst hco
    exact hQH (-i) u y hy _ _ (Real.log_lt_log hs hst) (co_exp hex hco hs ht hsT htT)
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · exact key s t hs ht hsT htT hlt hco
  · exact key t s ht hs htT hsT hlt hco.symm

end IGBlueprint.PrintedIV.R4A
