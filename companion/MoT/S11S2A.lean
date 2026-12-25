import QuantumZipper.Proofs.Zipper.B5VSide

/-!
# 11.S2, part A: the boundary map of a simple slit (deterministic)

`W` a driver whose hull at time `T` is the slit `η(0,T]` of a simple chord; `V = B2.vrev W T`. `exists_time`: a continuous injective function
into an arc is a continuous injective function of the time of the arc. `slit_boundary`: the boundary values of `fwdMapInv W T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology QuantumZipper

namespace MoT.S11S2

/-- A continuous injective map of an interval into an arc, read in the time of the arc. -/
theorem exists_time {η : ℝ → ℂ} {T : ℝ} (hc : ContinuousOn η (Icc 0 T)) (hi : InjOn η (Icc 0 T)) {c d : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc c d)) (hfi : InjOn f (Icc c d)) (hm : ∀ x ∈ Icc c d, f x ∈ η '' Icc 0 T) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc c d) ∧ InjOn τ (Icc c d) ∧ ∀ x ∈ Icc c d, τ x ∈ Icc 0 T ∧ f x = η (τ x) := by
  have h : ∀ x : ℝ, ∃ t, x ∈ Icc c d → t ∈ Icc 0 T ∧ f x = η t := fun x => by
    by_cases hx : x ∈ Icc c d
    · obtain ⟨t, ht, e⟩ := hm x hx
      exact ⟨t, fun _ => ⟨ht, e.symm⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose τ hτ using h
  refine ⟨τ, ?_, fun x hx y hy e => hfi hx hy ?_, hτ⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    have hK : IsClosed (η '' (C ∩ Icc 0 T)) :=
      ((isCompact_Icc.inter_left hC).image_of_continuousOn (hc.mono inter_subset_right)).isClosed
    obtain ⟨D, hD, e⟩ := continuousOn_iff_isClosed.1 hf _ hK
    refine ⟨D, hD, ?_⟩
    rw [← e]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    refine and_congr_left fun hx => ⟨fun h => ⟨τ x, ⟨h, (hτ x hx).1⟩, (hτ x hx).2.symm⟩, ?_⟩
    rintro ⟨t, ⟨htC, ht⟩, e⟩
    rwa [hi (hτ x hx).1 ht ((hτ x hx).2.symm.trans e.symm)]
  · rw [(hτ x hx).2, (hτ y hy).2, e]

/-- A continuous injective function on `(b, ∞)` which tends to `∞` is increasing. -/
theorem mono_of_top {g : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn g (Ioi b)) (hi : InjOn g (Ioi b)) (ht : Tendsto g atTop atTop) :
    StrictMonoOn g (Ioi b) := by
  intro x hx y hy hxy
  by_contra hle
  have hlt : g y < g x := lt_of_le_of_ne (not_lt.1 hle) fun e => hxy.ne' (hi hy hx e)
  obtain ⟨z, h1, h2⟩ := ((ht.eventually_ge_atTop (g x)).and (eventually_ge_atTop y)).exists
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc h2 (hc.mono fun u hu => lt_of_lt_of_le hy hu.1) ⟨hlt.le, h1⟩
  have := hi (lt_of_lt_of_le hy hu.1) hx e
  linarith [hu.1]

/-- The same at `-∞`. -/
theorem mono_of_bot {g : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn g (Iio a)) (hi : InjOn g (Iio a)) (ht : Tendsto g atBot atBot) :
    StrictMonoOn g (Iio a) := by
  intro x hx y hy hxy
  by_contra hle
  have hlt : g y < g x := lt_of_le_of_ne (not_lt.1 hle) fun e => hxy.ne' (hi hy hx e)
  obtain ⟨z, h1, h2⟩ := ((ht.eventually_le_atBot (g y)).and (eventually_le_atBot x)).exists
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc h2 (hc.mono fun u hu => lt_of_le_of_lt hu.2 hx) ⟨h1, hlt.le⟩
  have := hi (lt_of_le_of_lt hu.2 hx) hy e
  linarith [hu.2]

/-- **The boundary map of a simple slit.** `F` is the continuous extension of `fwdMapInv W T`; `a = 0₋` and `b` are the two accesses of the root. -/
theorem slit_boundary {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {η : ℝ → ℂ} (hη : IsSimpleChord η) {T : ℝ} (hT : 0 < T)
    (hK : fwdHull W T = η '' Ioc 0 T) :
    IsSimpleCurveHull (revHull (B2.vrev W T) T) ∧ DifferentiableOn ℂ (fwdMapInv W T) H ∧ BijOn (fwdMapInv W T) H (H \ η '' Icc 0 T) ∧
    Tendsto (fwdMapInv W T) (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ) ∧
    ∃ (F : ℝ → ℂ) (a b : ℝ), a = zeroMinus (B2.vrev W T) T ∧ a < 0 ∧ 0 < b ∧ (∀ x : ℝ, Tendsto (fwdMapInv W T) (𝓝[H] (x : ℂ)) (𝓝 (F x))) ∧
      (∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a 0) ∧ StrictMonoOn τ (Icc a 0) ∧ τ a = 0 ∧ τ 0 = T ∧ ∀ x ∈ Icc a 0, F x = η (τ x)) ∧
      (∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 b) ∧ StrictAntiOn τ (Icc 0 b) ∧ τ 0 = T ∧ τ b = 0 ∧ ∀ x ∈ Icc 0 b, F x = η (τ x)) ∧
      (∃ g : ℝ → ℝ, StrictMonoOn g (Iio a) ∧ g '' Iio a = Iio 0 ∧ ∀ x < a, F x = (g x : ℂ)) ∧
      ∃ g : ℝ → ℝ, StrictMonoOn g (Ioi b) ∧ g '' Ioi b = Ioi 0 ∧ ∀ x > b, F x = (g x : ℂ) := by
  obtain ⟨hη0, hηc, hηi, hηH, -⟩ := id hη
  set V := B2.vrev W T with hV
  have hVc : Continuous V := B2.continuous_vrev hW T
  have hV0 : V 0 = 0 := B2.vrev_zero hT.le
  have hrev : revHull V T = η '' Ioc 0 T := by
    rw [LoewnerAlgebra.revHull_eq_fwdHull_timeRev _ hVc hV0 hT, ← hK]
    refine Thm14FromThm13.fwdHull_eq_of_eqOn (by fun_prop) hW hT.le fun s hs => ?_
    show V (T - s) - V T = W s
    rw [hV, B2.vrev_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩, B2.vrev_of_mem ⟨hT.le, le_rfl⟩, sub_sub_cancel, sub_self, hW0]
    ring
  let γ : ℝ → ℂ := fun u => η (T * u)
  have hmap : MapsTo (fun u : ℝ => T * u) (Icc 0 1) (Icc 0 T) := fun u hu =>
    ⟨mul_nonneg hT.le hu.1, by nlinarith [hu.2]⟩
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (hηc.mono Icc_subset_Ici_self).comp (continuous_const.mul continuous_id).continuousOn hmap
  have hγi : InjOn γ (Icc 0 1) := fun x hx y hy e => mul_left_cancel₀ hT.ne' (hηi (hmap hx).1 (hmap hy).1 e)
  have hγ00 : γ 0 = 0 := by simp only [γ, mul_zero, hη0]
  have hγ0 : (γ 0).im = 0 := by rw [hγ00]; rfl
  have hγ1 : γ 1 = η T := by simp only [γ, mul_one]
  have hγH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H := fun u hu => hηH _ (mul_pos hT hu.1)
  have himg : γ '' Ioc 0 1 = η '' Ioc 0 T := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨T * u, ⟨mul_pos hT hu.1, by nlinarith [hu.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / T, ⟨div_pos ht.1 hT, (div_le_one hT).2 ht.2⟩, ?_⟩
      show η (T * (t / T)) = η t
      rw [mul_div_cancel₀ _ hT.ne']
  have hKγ : revHull V T = γ '' Ioc 0 1 := hrev.trans himg.symm
  have hsimple : IsSimpleCurveHull (revHull V T) := ⟨γ, hγc, hγi, hγ0, hγH, hKγ⟩
  obtain ⟨F, hF⟩ := CaraR.extExists V hVc hV0 T hT γ hγc hγi hγ0 hγH hKγ
  have htip := CaraR.revExt_zero_eq_tip CaraR.extExists hVc hV0 hT hγc hγi hγ0 hγH hKγ hF
  obtain ⟨a, b, -, -, hS⟩ := CaraR.swallowedSet_eq_Icc hVc hV0 hT.le
  obtain ⟨ha0, hb0, ha, hb⟩ := CaraR.revExt_ends CaraR.extExists hVc hV0 hT hγc hγi hγ0 hγH hKγ hF htip hS
  obtain ⟨hleft, hright, htop, hbot⟩ := CaraR.revExt_real_outside hVc hV0 hT hF hS
  obtain ⟨hmid, hinjL, hinjR, hpair⟩ :=
    CaraR.revExt_structure_S hγc hγi hγH hF hγ00 htip ha0 hb0 ha hb hleft hright htop hbot
  have hcar := CaraR.isCaratheodoryRevExt_of_structure hVc hT hγc hγi hγH hKγ hF hγ00 ha0 hb0 ha hb hleft hright hmid hinjL hinjR hpair
  obtain ⟨hm, hp, -⟩ := WeldingConsistency.car_basic hVc hT hcar (WeldingConsistency.simpleCurveHull_nonempty hsimple)
  have hEq : EqOn (fwdMapInv W T) (revMap V T) H := fun z hz => B2.fwdMapInv_eq_revMap_vrev hW hW0 hT.le hz
  have hxb : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => by show (0 : ℝ) ≤ (x : ℂ).im; simp
  have hFr : Continuous fun x : ℝ => F x := hF.cont.comp_continuous Complex.continuous_ofReal hxb
  have hIcc : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hηc' : ContinuousOn η (Icc 0 T) := hηc.mono Icc_subset_Ici_self
  have hηi' : InjOn η (Icc 0 T) := hηi.mono Icc_subset_Ici_self
  have hF0 : F ((0 : ℝ) : ℂ) = η T := by rw [Complex.ofReal_zero, htip, hγ1]
  have hin : ∀ x ∈ Icc a b, F x ∈ η '' Icc 0 T := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · exact ⟨0, h0T, by rw [← h, ha, hη0]⟩
    rcases hx.2.eq_or_lt with h' | h'
    · exact ⟨0, h0T, by rw [h', hb, hη0]⟩
    · exact image_mono hIcc (himg ▸ hmid x ⟨h, h'⟩)
  refine ⟨hsimple, (differentiableOn_revMap V hVc hT.le).congr hEq, ?_, ?_, fun x => F x, a, b,
    WeldingConsistency.car_eq_zeroMinus hcar hm hp ha0.le ha, ha0, hb0, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · have h := (CaraR.bijOn_revMap_revHull hVc hT.le).congr hEq.symm
    have e : H \ revHull V T = H \ η '' Icc 0 T := by
      rw [hrev]
      ext z
      refine and_congr_right fun hz => not_congr ⟨fun h => image_mono hIcc h, ?_⟩
      rintro ⟨t, ht, rfl⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, ht.2⟩, rfl⟩
      rw [← e, hη0] at hz
      exact lt_irrefl (0 : ℝ) hz
    exact e ▸ h
  · refine (CaraR.tendsto_revMap_cobounded hVc hT).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using (hEq hz).symm
  · exact CA.Car.tendsto_nhdsWithin_H_of_extension (fun z hz => (hF.eqOn hz).trans (hEq hz).symm) hF.cont (hxb x)
  · obtain ⟨τ, h1, h2, h3⟩ := exists_time hηc' hηi' (c := a) (d := 0) (f := fun x => F x) hFr.continuousOn hinjL
      fun x hx => hin x ⟨hx.1, hx.2.trans hb0.le⟩
    have ma : a ∈ Icc a 0 := ⟨le_rfl, ha0.le⟩
    have m0 : (0 : ℝ) ∈ Icc a 0 := ⟨ha0.le, le_rfl⟩
    have ea : τ a = 0 := hηi' (h3 a ma).1 h0T (by rw [← (h3 a ma).2, hη0]; exact ha)
    have e0 : τ 0 = T := hηi' (h3 0 m0).1 hTT (by rw [← (h3 0 m0).2]; exact hF0)
    refine ⟨τ, h1, (h1.strictMonoOn_of_injOn_Icc' ha0.le h2).resolve_right fun h => ?_, ea, e0, fun x hx => (h3 x hx).2⟩
    have := h ma m0 ha0
    rw [ea, e0] at this
    linarith
  · obtain ⟨τ, h1, h2, h3⟩ := exists_time hηc' hηi' (c := 0) (d := b) (f := fun x => F x) hFr.continuousOn hinjR
      fun x hx => hin x ⟨ha0.le.trans hx.1, hx.2⟩
    have mb : b ∈ Icc 0 b := ⟨hb0.le, le_rfl⟩
    have m0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb0.le⟩
    have eb : τ b = 0 := hηi' (h3 b mb).1 h0T (by rw [← (h3 b mb).2, hη0]; exact hb)
    have e0 : τ 0 = T := hηi' (h3 0 m0).1 hTT (by rw [← (h3 0 m0).2]; exact hF0)
    refine ⟨τ, h1, (h1.strictMonoOn_of_injOn_Icc' hb0.le h2).resolve_left fun h => ?_, e0, eb, fun x hx => (h3 x hx).2⟩
    have := h m0 mb hb0
    rw [eb, e0] at this
    linarith
  · have hval : ∀ x < a, F x = ((F x).re : ℂ) := fun x hx => Complex.ext (by simp) (by simpa using (hleft x hx).1)
    refine ⟨fun x => (F x).re, mono_of_bot (Complex.continuous_re.comp hFr).continuousOn (fun x hx y hy e => ?_) hbot, ?_, hval⟩
    · have e' : F x = F y := by rw [hval x hx, hval y hy]; exact congrArg _ e
      refine hF.inj_real (F x) (hleft x hx).1 (fun h => ?_) x y rfl e'.symm
      have := (hleft x hx).2
      rw [h, hγ00] at this
      exact lt_irrefl (0 : ℝ) this
    · ext r
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hleft x hx).2
      · intro (hr : r < 0)
        obtain ⟨x, hx⟩ := hF.surj (r : ℂ) (Or.inl (Complex.ofReal_im r))
        refine ⟨x, ?_, by simp only [hx, Complex.ofReal_re]⟩
        by_contra h
        have h : a ≤ x := not_lt.1 h
        rcases h.eq_or_lt with h | h
        · rw [← h, ha] at hx
          exact hr.ne (Complex.ofReal_eq_zero.1 hx.symm)
        rcases lt_trichotomy x b with h' | h' | h'
        · obtain ⟨u, hu, e⟩ := hmid x ⟨h, h'⟩
          have := hγH u hu
          rw [e, hx] at this
          simp [H] at this
        · rw [h', hb] at hx
          exact hr.ne (Complex.ofReal_eq_zero.1 hx.symm)
        · have := (hright x h').2
          rw [hx, Complex.ofReal_re] at this
          linarith
  · have hval : ∀ x > b, F x = ((F x).re : ℂ) := fun x hx => Complex.ext (by simp) (by simpa using (hright x hx).1)
    refine ⟨fun x => (F x).re, mono_of_top (Complex.continuous_re.comp hFr).continuousOn (fun x hx y hy e => ?_) htop, ?_, hval⟩
    · have e' : F x = F y := by rw [hval x hx, hval y hy]; exact congrArg _ e
      refine hF.inj_real (F x) (hright x hx).1 (fun h => ?_) x y rfl e'.symm
      have := (hright x hx).2
      rw [h, hγ00] at this
      exact lt_irrefl (0 : ℝ) this
    · ext r
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hright x hx).2
      · intro (hr : 0 < r)
        obtain ⟨x, hx⟩ := hF.surj (r : ℂ) (Or.inl (Complex.ofReal_im r))
        refine ⟨x, ?_, by simp only [hx, Complex.ofReal_re]⟩
        by_contra h
        have h : x ≤ b := not_lt.1 h
        rcases h.eq_or_lt with h | h
        · rw [h, hb] at hx
          exact hr.ne (Complex.ofReal_eq_zero.1 hx.symm).symm
        rcases lt_trichotomy x a with h' | h' | h'
        · have := (hleft x h').2
          rw [hx, Complex.ofReal_re] at this
          linarith
        · rw [h', ha] at hx
          exact hr.ne (Complex.ofReal_eq_zero.1 hx.symm).symm
        · obtain ⟨u, hu, e⟩ := hmid x ⟨h', h⟩
          have := hγH u hu
          rw [e, hx] at this
          simp [H] at this

end MoT.S11S2
