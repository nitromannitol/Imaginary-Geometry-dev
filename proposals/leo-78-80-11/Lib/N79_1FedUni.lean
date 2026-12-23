import IGBlueprint.Lib.N79_1FedBas

/-!
# `follows_edge` of node 79.1: the reference line is determined by the radial path

`Rp`: the path of `RefPath`. `edge_val`: at a contact with the inner edge the lifted tip is real, and it is the boundary value of `refArg`.
`line_unique`: two reference lines of the same radial path are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The path of a reference line. -/
structure Rp (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) : Prop where
  pos : 0 < τ
  cont : ContinuousOn Pt (Icc 0 τ)
  inj : InjOn Pt (Icc 0 τ)
  re : ∀ u ≤ τ, (Pt u).re ∈ Icc 0 x
  ins : ∀ u ≤ τ, 0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧ refArg I (Pt u) = (radialCoverTip r.W u).re
  bd : ∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re
  eq : A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))

variable {I : AnnularCut} {x : ℝ} {r : Radial} {A A' : Curve} {τ τ' : ℝ≥0} {Pt Pt' : ℝ≥0 → ℂ}

theorem RefLine.path (h : RefLine I x r A) : ∃ τ Pt, Rp I x r A τ Pt := by
  obtain ⟨-, -, -, -, -, -, -, τ, hτ, Pt, a1, a2, a3, a4, -, a6⟩ := h
  exact ⟨τ, Pt, hτ, a1, a2, fun u hu => (a3 u hu).1, fun u hu => (a3 u hu).2, a4, a6⟩

/-- Times at which the path is inside are dense. -/
theorem dense_in (hA : AllGen r.W) (hτ : 0 < τ) : Icc 0 τ ⊆ closure (Icc 0 τ ∩ {u | ‖radialTip r.W u‖ < 1}) := by
  intro u hu
  rw [mem_closure_iff_nhds]
  intro N hN
  rcases hu.2.eq_or_lt with h | h
  · obtain ⟨l, hl, hlN⟩ := exists_Ioc_subset_of_mem_nhds hN ⟨0, h ▸ hτ⟩
    obtain ⟨v, hv, hv1⟩ := N80_3Fin.Fol.tip_inside hA hl
    exact ⟨v, hlN ⟨hv.1, hv.2.le⟩, ⟨zero_le, (hv.2.le.trans hu.2)⟩, hv1⟩
  · obtain ⟨l, hl, hlN⟩ := exists_Ico_subset_of_mem_nhds hN ⟨τ, h⟩
    obtain ⟨v, hv, hv1⟩ := N80_3Fin.Fol.tip_inside hA (lt_min hl h)
    exact ⟨v, hlN ⟨hv.1.le, hv.2.trans_le (min_le_left _ _)⟩, ⟨zero_le, (hv.2.trans_le (min_le_right _ _)).le⟩, hv1⟩

/-- A point of the strip is determined by the disk point and its argument. -/
theorem strip_point (hI : I.marked) (ht : TipRead I) {w w' : ℂ} (hw : w ∈ I.openStrip) (hw' : w' ∈ I.openStrip)
    (h1 : stubMap I w = stubMap I w') (h2 : refArg I w = refArg I w') : w = w' := by
  obtain ⟨-, -, -, h4, -, -, -, -, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, -, hp, -⟩, -⟩ := ref_data hI ht
  obtain ⟨j, hj⟩ := h4 w hw w' hw' h1
  have key : ∀ n : ℕ, ∀ z ∈ I.openStrip, refArg I (z + (n * (2 * π) : ℝ) * Complex.I) = refArg I z - n * (2 * π) := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have e : z + (((n + 1 : ℕ) : ℝ) * (2 * π) : ℝ) * Complex.I = (z + (n * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by
        push_cast; ring
      have hz' : z + (n * (2 * π) : ℝ) * Complex.I ∈ I.openStrip := by
        show (z + (n * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; exact hz
      rw [e, hp _ hz', ih z hz]; push_cast; ring
  have hj0 : j = 0 := by
    rcases Int.eq_nat_or_neg j with ⟨n, hn | hn⟩
    · have h5 := key n w hw
      rw [show (n : ℝ) = ((j : ℤ) : ℝ) by rw [hn]; simp, ← hj, ← h2] at h5
      have : (j : ℝ) * (2 * π) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
    · have h5 := key n w' hw'
      have e : w' + (n * (2 * π) : ℝ) * Complex.I = w := by rw [hj, hn]; push_cast; ring
      rw [e, h2] at h5
      have : (n : ℝ) * (2 * π) = 0 := by linarith
      have h6 : (n : ℝ) = 0 := (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
      have h7 : n = 0 := by exact_mod_cast h6
      rw [hn, h7]; simp
  rw [hj, hj0]; simp

theorem tip_norm (hx : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) (u : ℝ≥0) :
    ‖radialTip r.W u‖ = Real.exp (-(radialCoverTip r.W u).im) := by
  rw [← hx, Complex.norm_exp]; simp

/-- **At a contact with the inner edge** the lifted tip is real, with the height of the contact. -/
theorem edge_val (hA : AllGen r.W) (hcov : Continuous (radialCoverTip r.W))
    (hx : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) {α : ℝ → ℝ}
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) (h : Rp I x r A τ Pt) {u : ℝ≥0} (hu : u ≤ τ)
    (h0 : (Pt u).re = 0) : radialCoverTip r.W u = α (Pt u).im := by
  have h1 : (radialCoverTip r.W u).im = 0 := by
    have h2 := N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 u)
    refine le_antisymm (not_lt.1 fun h3 => ?_) h2
    exact (h.bd u hu (by rw [tip_norm hx, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))).ne' h0
  set S : Set ℝ≥0 := Icc 0 τ ∩ {u | ‖radialTip r.W u‖ < 1} with hS
  have hne : (𝓝[S] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_in hA h.pos ⟨zero_le, hu⟩)
  have h4 : Tendsto Pt (𝓝[S] u) (𝓝[I.openStrip] (((Pt u).im : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ((Pt u).im : ℂ) * Complex.I = Pt u := Complex.ext (by simp [h0]) (by simp)
      rw [this]
      exact ((h.cont u ⟨zero_le, hu⟩).mono inter_subset_left)
    · exact eventually_nhdsWithin_of_forall fun v hv => (h.ins v hv.1.2 (h.bd v hv.1.2 hv.2)).1
  have h5 : Tendsto (fun v => (radialCoverTip r.W v).re) (𝓝[S] u) (𝓝 (α (Pt u).im)) :=
    ((hα _).comp h4).congr' (eventually_nhdsWithin_of_forall fun v hv => (h.ins v hv.1.2 (h.bd v hv.1.2 hv.2)).2.2)
  have h6 : Tendsto (fun v => (radialCoverTip r.W v).re) (𝓝[S] u) (𝓝 (radialCoverTip r.W u).re) :=
    ((Complex.continuous_re.comp hcov).tendsto u).mono_left nhdsWithin_le_nhds
  exact Complex.ext (by simpa using tendsto_nhds_unique h6 h5) (by simpa using h1)

/-- Two paths of the same radial path agree. -/
theorem path_eq (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : Rp I x r A τ Pt) (h' : Rp I x r A' τ' Pt') (hl : τ ≤ τ') :
    EqOn Pt Pt' (Icc 0 τ) := by
  have h1 : EqOn Pt Pt' (Icc 0 τ ∩ {u | ‖radialTip r.W u‖ < 1}) := fun u hu => by
    have a := h.ins u hu.1.2 (h.bd u hu.1.2 hu.2)
    have b := h'.ins u (hu.1.2.trans hl) (h'.bd u (hu.1.2.trans hl) hu.2)
    exact strip_point hI ht a.1 b.1 (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm)
  exact h1.of_subset_closure h.cont (h'.cont.mono (Icc_subset_Icc_right hl)) inter_subset_left (dense_in hA h.pos)

theorem Rp.mul_le (_h : Rp I x r A τ Pt) {v : ℝ} (hv : v ∈ unitInterval) : v.toNNReal * τ ∈ Icc 0 τ :=
  ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)⟩

theorem Rp.contI (h : Rp I x r A τ Pt) : ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * τ))) unitInterval :=
  OnePoint.continuous_coe.comp_continuousOn
    (h.cont.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun _ hv => h.mul_le hv)

theorem Rp.injI (h : Rp I x r A τ Pt) : InjOn (fun s : ℝ => pt (Pt (s.toNNReal * τ))) unitInterval := by
  intro v hv w hw e
  have h2 := mul_right_cancel₀ h.pos.ne' (h.inj (h.mul_le hv) (h.mul_le hw) (OnePoint.coe_injective e))
  have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) h2
  simpa [Real.coe_toNNReal _ hv.1, Real.coe_toNNReal _ hw.1] using h3

/-- The clock of the line. -/
theorem Rp.clock (h : Rp I x r A τ Pt) : ∃ φ : unitInterval ≃o unitInterval, ∀ t : unitInterval,
    A.run t = pt (Pt ((φ t : ℝ).toNNReal * τ)) := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param h.contI h.injI
  exact ⟨φ, fun t => by rw [h.eq]; exact hφ t⟩

theorem line_le (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLine I x r A) (h' : RefLine I x r A')
    (hp : Rp I x r A τ Pt) (hp' : Rp I x r A' τ' Pt') (hl : τ ≤ τ') : A = A' := by
  have he := path_eq hI ht hA hp hp' hl
  rcases hl.eq_or_lt with e | hlt
  · rw [hp.eq, hp'.eq]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    show pt (Pt (v.toNNReal * τ)) = pt (Pt' (v.toNNReal * τ'))
    rw [he (hp.mul_le hv), e]
  · exfalso
    obtain ⟨φ, hφ⟩ := hp.clock
    obtain ⟨ψ, hψ⟩ := hp'.clock
    have hq : (τ : ℝ) / τ' ∈ unitInterval := ⟨by positivity, (div_le_one (by exact_mod_cast hp'.pos)).2 (by exact_mod_cast hl)⟩
    set t := ψ.symm ⟨τ / τ', hq⟩ with ht0
    have h1 : A'.run t = pt (Pt τ) := by
      rw [hψ t, ht0, ψ.apply_symm_apply]
      show pt (Pt' (((τ : ℝ) / τ').toNNReal * τ')) = _
      rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hp'.pos.ne', he ⟨zero_le, le_rfl⟩]
    have h2 : A.finish = pt (Pt τ) := by
      have := hφ 1
      rw [show ((φ 1 : unitInterval) : ℝ) = 1 from IGBlueprint.Lib.N46_1.iso_one φ] at this
      simpa [Curve.finish] using this
    have h3 : A'.firstTime (QLines.level x) ≤ t := IGBlueprint.Lib.N6_3MeetEvent.firstTime_le t.2 (by rw [h1, ← h2]; exact h.2.2.2.2.1)
    rw [h'.2.2.2.2.2.1] at h3
    have h4 : t = 1 := le_antisymm t.2.2 h3
    have h5 : (ψ t : ℝ) = 1 := by rw [h4]; exact IGBlueprint.Lib.N46_1.iso_one ψ
    rw [ht0, ψ.apply_symm_apply] at h5
    have h6 : (τ : ℝ) / τ' < 1 := (div_lt_one (by exact_mod_cast hp'.pos)).2 (by exact_mod_cast hlt)
    exact h6.ne h5

/-- **The reference line is determined by the radial path.** -/
theorem line_unique (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLine I x r A) (h' : RefLine I x r A') : A = A' := by
  obtain ⟨τ, Pt, hp⟩ := RefLine.path h
  obtain ⟨τ', Pt', hp'⟩ := RefLine.path h'
  rcases le_total τ τ' with hl | hl
  · exact line_le hI ht hA h h' hp hp' hl
  · exact (line_le hI ht hA h' h hp' hp hl).symm

end IGBlueprint.Lib.N79_1Fed
