import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N29_5PinOrder

/-!
Two lifts of one curve differ by a deck translation and a change of clock.
The argument is s1's (`N77_0Dil.lifts_unique`), copied here so that this branch can use it.
-/

open Set Filter Topology InteractingSLE IGBlueprint IGBlueprint.Lib
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N77_4

def lifted (a : Passage) (A : Curve) : Prop := a.line ∧ a.packedLine.map expPacked = A

theorem icc_cases {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le hu.2 with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem path_zero (f : ℝ → ℂ) : N29_5.packedPath f 0 = pt (-1) := by
  rw [N29_5.packedPath, N29_5.phi_zero]

theorem path_one (f : ℝ → ℂ) : N29_5.packedPath f 1 = pt 1 := by
  rw [N29_5.packedPath, N29_5.phi_one]

theorem path_mem (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    N29_5.packedPath f u = packed (f (N29_5.logit u)) := by
  rw [N29_5.packedPath, N29_5.phi_of_mem f hu, N29_5.packed_eq]

theorem expPacked_neg : expPacked (pt (-1)) = pt 0 := if_pos rfl

theorem expPacked_pos : expPacked (pt 1) = pole := by
  have h : (pt 1 : Sph) ≠ pt (-1) := fun h => by
    have := OnePoint.coe_injective h
    norm_num at this
  unfold expPacked
  rw [if_neg h, if_pos rfl]

theorem proper_of_line {a : Passage} (h : a.line) : N29_1.ProperLine a.pos :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem packed_run {b : Passage} (hb : b.line) :
    ContinuousOn (N29_5.packedPath b.pos) unitInterval ∧
      InjOn (N29_5.packedPath b.pos) unitInterval :=
  N29_5.line_facts (proper_of_line hb)

def proj (f : ℝ → ℂ) (u : ℝ) : Sph := expPacked (N29_5.packedPath f u)

theorem proj_zero (f : ℝ → ℂ) : proj f 0 = pt 0 := by rw [proj, path_zero, expPacked_neg]

theorem proj_one (f : ℝ → ℂ) : proj f 1 = pole := by rw [proj, path_one, expPacked_pos]

theorem proj_mem (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    proj f u = pt (Complex.exp (f (N29_5.logit u))) := by
  rw [proj, path_mem f hu, N34_4.expPacked_packed]

theorem continuousOn_proj {a : Passage} (ha : a.line) : ContinuousOn (proj a.pos) (Icc 0 1) := by
  have hpt : Continuous fun z : ℂ => (pt z : Sph) := OnePoint.continuous_coe
  intro u hu
  rcases icc_cases hu with rfl | rfl | h
  · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici]
    have h1 : Tendsto (fun v => Complex.exp (a.pos (N29_5.logit v))) (𝓝[>] 0) (𝓝 0) := by
      refine Complex.tendsto_exp_comap_re_atBot.comp ?_
      exact tendsto_comap_iff.2 (ha.2.2.2.1.comp N29_5.tendsto_logit_zero)
    show Tendsto (proj a.pos) (𝓝[>] 0) (𝓝 (proj a.pos 0))
    rw [proj_zero]
    refine ((hpt.tendsto 0).comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact (proj_mem a.pos hv).symm
  · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic]
    have h1 : Tendsto (fun v => Complex.exp (a.pos (N29_5.logit v))) (𝓝[<] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atTop.comp (ha.2.2.2.2.comp N29_5.tendsto_logit_one)
    show Tendsto (proj a.pos) (𝓝[<] 1) (𝓝 (proj a.pos 1))
    rw [proj_one]
    have h2 : Tendsto (fun z : ℂ => (pt z : Sph)) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h2.comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    exact (proj_mem a.pos hv).symm
  · have hl : ContinuousAt N29_5.logit u :=
      N29_5.continuousOn_logit.continuousAt (Ioo_mem_nhds h.1 h.2)
    have h1 : ContinuousAt (fun v => (pt (Complex.exp (a.pos (N29_5.logit v))) : Sph)) u :=
      hpt.continuousAt.comp (Complex.continuous_exp.continuousAt.comp
        (ha.2.1.continuousAt.comp hl))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with v hv
    exact (proj_mem a.pos hv).symm

theorem map_expPacked {a : Passage} (ha : a.line) :
    a.packedLine.map expPacked = Curve.ofFun (proj a.pos) := by
  rw [N29_5.packedLine_eq]
  exact N62_7Fin.map_ofFun (packed_run ha).1 (continuousOn_proj ha)

/-- A curve which is the exponential of a line runs along it, with a strictly increasing clock. -/
theorem run_proj {c : Passage} (hc : c.line) {A : Curve} (e : A = Curve.ofFun (proj c.pos)) :
    ∃ ψ : ℝ → ℝ, N62_7Fin.Clk ψ ∧ InjOn ψ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, A.run (ψ u) = proj c.pos u := by
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (continuousOn_proj hc)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, A.run (ψ u) = proj c.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨ψ, hψ.toClk, ?_, hrun⟩
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → ψ u ≠ ψ v := by
    intro u hu v hv huv he
    have hconst : ∀ w ∈ Icc u v, proj c.pos w = proj c.pos u := by
      intro w hw
      have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
      have h1 : ψ w = ψ u := le_antisymm (he ▸ hψ.mono hwI hv hw.2) (hψ.mono hu hwI hw.1)
      rw [← hrun w hwI, ← hrun u hu, h1]
    have hsub : Ioo u v ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
      ⟨hu.1.trans_lt hw.1, hw.2.trans_le hv.2⟩
    set f : ℝ → ℂ := fun w => c.pos (N29_5.logit w) with hf
    have hinj : InjOn f (Ioo u v) := fun x hx y hy h => by
      have := hc.2.2.1 h
      rw [← N29_5.logistic_logit (hsub hx), ← N29_5.logistic_logit (hsub hy), this]
    have hcount : (f '' Ioo u v).Countable := by
      obtain ⟨m, hm⟩ := exists_between huv
      refine (countable_range fun n : ℤ => f m + n * (2 * π * Complex.I)).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      have h1 : proj c.pos w = proj c.pos m := by
        rw [hconst w (Ioo_subset_Icc_self hw), hconst m (Ioo_subset_Icc_self hm)]
      rw [proj_mem _ (hsub hw), proj_mem _ (hsub hm)] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
      exact ⟨n, hn.symm⟩
    have : (Ioo u v).Countable :=
      (mapsTo_image f (Ioo u v)).countable_of_injOn hinj hcount
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 huv)
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact absurd he (key u hu v hv h)
  · exact h
  · exact absurd he.symm (key v hv u hu h)

/-- Two lifts of one curve differ by a deck translation and a change of clock. -/
theorem lifts_unique {a b : Passage} {A : Curve} (ha : lifted a A) (hb : lifted b A) :
    ∃ i : ℤ, ∃ φ : ℝ ≃o ℝ, ∀ t, b.pos t = deck i (a.pos (φ t)) := by
  have clock : ∀ c : Passage, lifted c A → ∃ ψ : ℝ → ℝ, N62_7Fin.Clk ψ ∧ InjOn ψ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, A.run (ψ u) = proj c.pos u := fun c hc =>
    run_proj hc.1 (by rw [← hc.2, map_expPacked hc.1])
  obtain ⟨ψa, ca, ia, ra⟩ := clock a ha
  obtain ⟨ψb, cb, ib, rb⟩ := clock b hb
  set χ : ℝ → ℝ := fun u => Function.invFunOn ψa (Icc 0 1) (ψb u) with hχ
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, ψa v = ψb u := fun u hu =>
    ca.surj (cb.maps hu)
  have hχm : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Function.invFunOn_mem (hex u hu)
  have hχe : ∀ u ∈ Icc (0 : ℝ) 1, ψa (χ u) = ψb u := fun u hu =>
    Function.invFunOn_eq (hex u hu)
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → χ u < χ v := by
    intro u hu v hv huv
    have h1 : ψb u < ψb v :=
      lt_of_le_of_ne (cb.mono hu hv huv.le) fun h => huv.ne (ib hu hv h)
    by_contra hn
    have := ca.mono (hχm v hv) (hχm u hu) (not_lt.1 hn)
    rw [hχe v hv, hχe u hu] at this
    exact absurd this (not_le.2 h1)
  have hsurj : ∀ y ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, χ u = y := by
    intro y hy
    obtain ⟨u, hu, e⟩ := cb.surj (ca.maps hy)
    exact ⟨u, hu, ia (hχm u hu) hy (by rw [hχe u hu, e])⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hχ0 : χ 0 = 0 := by
    obtain ⟨u, hu, e⟩ := hsurj 0 h0
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h] at e
      exact e
    · have := hmono 0 h0 u hu h
      rw [e] at this
      exact absurd this (not_lt.2 (hχm 0 h0).1)
  have hχ1 : χ 1 = 1 := by
    obtain ⟨u, hu, e⟩ := hsurj 1 h1
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h] at e
      exact e
    · have := hmono u hu 1 h1 h
      rw [e] at this
      exact absurd this (not_lt.2 (hχm 1 h1).2)
  have hint : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have hu' := Ioo_subset_Icc_self hu
    exact ⟨hχ0 ▸ hmono 0 h0 u hu' hu.1, hχ1 ▸ hmono u hu' 1 h1 hu.2⟩
  set φ : ℝ → ℝ := fun t => N29_5.logit (χ (N29_5.logistic t)) with hφ
  have hlm : ∀ t, N29_5.logistic (φ t) = χ (N29_5.logistic t) := fun t =>
    N29_5.logistic_logit (hint _ (N29_5.logistic_mem t))
  have hφm : StrictMono φ := fun s t hst => by
    refine N29_5.strictMono_logistic.lt_iff_lt.1 ?_
    rw [hlm, hlm]
    exact hmono _ (Ioo_subset_Icc_self (N29_5.logistic_mem s)) _
      (Ioo_subset_Icc_self (N29_5.logistic_mem t)) (N29_5.strictMono_logistic hst)
  have hφs : Function.Surjective φ := fun s => by
    have hm := N29_5.logistic_mem s
    obtain ⟨u, hu, e⟩ := hsurj _ (Ioo_subset_Icc_self hm)
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      rcases icc_cases hu with h | h | h
      · rw [h, hχ0] at e
        exact absurd e hm.1.ne
      · rw [h, hχ1] at e
        exact absurd e hm.2.ne'
      · exact h
    refine ⟨N29_5.logit u, ?_⟩
    show N29_5.logit (χ (N29_5.logistic (N29_5.logit u))) = s
    rw [N29_5.logistic_logit hu', e, N29_5.logit_logistic]
  set Φ := StrictMono.orderIsoOfSurjective φ hφm hφs with hΦ
  have hexp : ∀ t, Complex.exp (b.pos t) = Complex.exp (a.pos (φ t)) := by
    intro t
    have hu := N29_5.logistic_mem t
    have hu' := Ioo_subset_Icc_self hu
    have h1' : proj b.pos (N29_5.logistic t) = proj a.pos (χ (N29_5.logistic t)) := by
      rw [← rb _ hu', ← ra _ (hχm _ hu'), hχe _ hu']
    rw [proj_mem _ hu, proj_mem _ (hint _ hu), N29_5.logit_logistic] at h1'
    exact OnePoint.coe_injective h1'
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  set g : ℝ → ℂ := fun t => (b.pos t - a.pos (φ t)) / (2 * π * Complex.I) with hg
  have hgc : Continuous g := (hb.1.2.1.sub (ha.1.2.1.comp Φ.continuous)).div_const _
  have hint' : ∀ t, ∃ n : ℤ, g t = n := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp t)
    refine ⟨n, ?_⟩
    rw [hg]
    simp only [hn]
    rw [add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
  choose n hn using hint'
  have hnc : ∀ t, n t = n 0 := by
    have hc : Continuous n := by
      refine (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff).2 ?_
      have e : ((↑) : ℤ → ℝ) ∘ n = fun t => (g t).re := by
        funext t
        simp [hn t]
      rw [e]
      exact Complex.continuous_re.comp hgc
    exact fun t => PreconnectedSpace.constant inferInstance hc
  refine ⟨n 0, Φ, fun t => ?_⟩
  have h3 := hn t
  rw [hnc t] at h3
  simp only [hg] at h3
  rw [div_eq_iff h2pi] at h3
  show b.pos t = deck (n 0) (a.pos (φ t))
  unfold deck fullTurn
  push_cast
  linear_combination h3


end IGBlueprint.Lib.N77_4
