import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N28_4FinGerm

/-!
# Node 43.2: a path which stays on one side of an arc at each contact

`one_side`: a path in `D₁ ∪ D₂ ∪ T` which at each contact with `T` stays in the closure of one of the two sides, and which
never runs in `T`, does not visit both sides. `no_run`: a simple path without a common arc does not run in the arc.
`side_near`: near a contact with a flattened arc the path stays on one side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N28_4Fin (pass)

variable {β x : ℝ → ℂ} {J : Set ℝ} {D₁ D₂ T : Set ℂ} {s t : ℝ}

theorem one_side (hJ : IsPreconnected J) (hJo : IsOpen J) (h1 : IsOpen D₁) (h2 : IsOpen D₂) (hd : Disjoint D₁ D₂)
    (hc : ContinuousOn x J) (hcov : ∀ t ∈ J, x t ∈ D₁ ∪ D₂ ∪ T)
    (hT : ∀ t ∈ J, x t ∈ T → (∀ᶠ u in 𝓝 t, x u ∈ D₁ ∪ T) ∨ ∀ᶠ u in 𝓝 t, x u ∈ D₂ ∪ T)
    (hno : ∀ t ∈ J, ¬ ∀ᶠ u in 𝓝 t, x u ∈ T) {t₁ t₂ : ℝ} (m1 : t₁ ∈ J) (m2 : t₂ ∈ J) (h3 : x t₁ ∈ D₁)
    (h4 : x t₂ ∈ D₂) : False := by
  have hop : ∀ D : Set ℂ, IsOpen {t | ∀ᶠ u in 𝓝 t, x u ∈ D ∪ T} := fun D => isOpen_setOfPred_eventually_nhds
  have hcD : ∀ {D : Set ℂ}, IsOpen D → ∀ t ∈ J, x t ∈ D → ∀ᶠ u in 𝓝 t, x u ∈ D ∪ T := fun hD t ht hx =>
    ((hc.continuousAt (hJo.mem_nhds ht)).eventually (hD.mem_nhds hx)).mono fun _ => Or.inl
  obtain ⟨t, ht, a, b⟩ := hJ _ _ (hop D₁) (hop D₂) (fun t ht => by
    rcases hcov t ht with (h | h) | h
    · exact Or.inl (hcD h1 t ht h)
    · exact Or.inr (hcD h2 t ht h)
    · exact hT t ht h) ⟨t₁, m1, hcD h1 t₁ m1 h3⟩ ⟨t₂, m2, hcD h2 t₂ m2 h4⟩
  refine hno t ht ?_
  filter_upwards [a, b] with u hu hu'
  rcases hu with h | h
  · rcases hu' with h' | h'
    · exact absurd h' (disjoint_left.1 hd h)
    · exact h'
  · exact h

/-- The inverse of an injective continuous function on a compact set. -/
theorem continuousOn_inv {K : Set ℝ} (hK : IsCompact K) (hZ : ContinuousOn β K) (hinj : InjOn β K) :
    ContinuousOn (Function.invFunOn β K) (β '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨β '' (K ∩ s),
    ((hK.inter_right hs).image_of_continuousOn (hZ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h1, r, hr, rfl⟩
    exact ⟨⟨r, ⟨hr, by rwa [hinj.leftInvOn_invFunOn hr] at h1⟩, rfl⟩, ⟨r, hr, rfl⟩⟩
  · rintro ⟨⟨r, ⟨hr, hrs⟩, rfl⟩, -⟩
    exact ⟨by rwa [hinj.leftInvOn_invFunOn hr], ⟨r, hr, rfl⟩⟩

/-- **A simple path without a common arc does not run in the arc.** -/
theorem no_run (hβ : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1)) (hx : LocArc x t) (hs : s ∈ Icc (0 : ℝ) 1)
    (hst : β s = x t) (h1 : ¬ Co β x s t) (h2 : ¬ Co β (neg x) s (-t)) : ¬ ∀ᶠ u in 𝓝 t, x u ∈ β '' Icc 0 1 := by
  intro h
  obtain ⟨d, hd, hxc, hxi⟩ := hx
  obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff_ball.1 h
  set c := min d (e / 2)
  have hc : 0 < c := lt_min hd (by linarith)
  have hsub : Icc (t - c) (t + c) ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (e / 2)]) (by linarith [min_le_left d (e / 2)])
  have h4 : ∀ r ∈ Icc (t - c) (t + c), x r ∈ β '' Icc 0 1 := fun r hr => h3 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_right d (e / 2)])
  let R := Function.invFunOn β (Icc 0 1) ∘ x
  have hR : ∀ r ∈ Icc (t - c) (t + c), β (R r) = x r := fun r hr => Function.invFunOn_eq (h4 r hr)
  have hRc : ContinuousOn R (Icc (t - c) (t + c)) :=
    ContinuousOn.comp (g := Function.invFunOn β (Icc 0 1)) (f := x) (t := β '' Icc 0 1)
      (continuousOn_inv isCompact_Icc hβ hβi) (hxc.mono hsub) fun r hr => h4 r hr
  have hRi : InjOn R (Icc (t - c) (t + c)) := fun p hp q hq he =>
    hxi (hsub hp) (hsub hq) (by rw [← hR p hp, ← hR q hq, he])
  have ht : t ∈ Icc (t - c) (t + c) := ⟨by linarith, by linarith⟩
  have hRt : R t = s := hβi (Function.invFunOn_mem (h4 t ht)) hs ((hR t ht).trans hst.symm)
  rcases hRc.strictMonoOn_of_injOn_Icc' (by linarith) hRi with hm | hm
  · refine h1 (N28_2Fin.Co.symm ⟨t + c, by linarith, R, hRt, ?_⟩)
    have h5 : Icc t (t + c) ⊆ Icc (t - c) (t + c) := Icc_subset_Icc (by linarith) le_rfl
    exact ⟨hRc.mono h5, hm.mono h5, fun r hr => hR r (h5 hr)⟩
  · refine h2 (N28_2Fin.Co.symm ⟨-t + c, by linarith, fun r => R (-r), by simpa using hRt, ?_⟩)
    have hn : ∀ r ∈ Icc (-t) (-t + c), -r ∈ Icc (t - c) (t + c) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact ⟨hRc.comp continuousOn_neg hn, fun p hp q hq hpq => hm (hn q hq) (hn p hp) (by linarith),
      fun r hr => hR _ (hn r hr)⟩

/-- **Near a contact the path stays on one side.** `T` agrees near `β s` with the arc. -/
theorem side_near {e : Side} {f : Flattening} (hf : f.straight (pass β) s) (hβN : ∀ᶠ r in 𝓝 s, ContinuousAt β r)
    (hTc : ∀ N ∈ 𝓝 s, ∃ O ∈ 𝓝 (β s), ∀ w ∈ O, w ∈ T → w ∈ β '' N) (hβT : ∀ᶠ r in 𝓝 s, β r ∈ T)
    (h1 : IsOpen D₁) (h2 : IsOpen D₂) (hd : Disjoint D₁ D₂) (hcov : ∀ᶠ w in 𝓝 (β s), w ∈ D₁ ∪ D₂ ∪ T)
    (hst : β s = x t) (hxc : ContinuousAt x t) (hh : ∀ᶠ u in 𝓝 t, 0 ≤ f.height e (pass x) u) :
    (∀ᶠ u in 𝓝 t, x u ∈ D₁ ∪ T) ∨ ∀ᶠ u in 𝓝 t, x u ∈ D₂ ∪ T := by
  obtain ⟨-, hf0, N, hN, hmono, hreal⟩ := hf
  change f.F (β s) = 0 at hf0
  change StrictMonoOn (fun t => (f.F (β t)).re) N at hmono
  change ∀ t ∈ N, (f.F (β t)).im = 0 at hreal
  obtain ⟨O, hO, hOT⟩ := hTc N hN
  have hsym : f.F.symm 0 = β s := by rw [← hf0, f.F.symm_apply_apply]
  have he : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  -- the arc near the contact
  obtain ⟨d, hd0, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hN hβT) hβN)
  rw [Real.closedBall_eq_Icc] at hdN
  have m0 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m1 : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have m2 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have ha : (f.F (β (s - d))).re < 0 := by
    have := hmono (hdN m1).1.1 (hdN m0).1.1 (by linarith)
    simpa [hf0] using this
  have hb : 0 < (f.F (β (s + d))).re := by
    have := hmono (hdN m0).1.1 (hdN m2).1.1 (by linarith)
    simpa [hf0] using this
  have hivt : ∀ c ∈ Icc (f.F (β (s - d))).re (f.F (β (s + d))).re, ∃ r ∈ Icc (s - d) (s + d), (f.F (β r)).re = c :=
    fun c hc => intermediate_value_Icc (by linarith) (Complex.continuous_re.comp_continuousOn
      (f.F.continuous.comp_continuousOn fun r hr => (hdN hr).2.continuousWithinAt)) hc
  -- a round chart
  have hV : ∀ᶠ v in 𝓝 (0 : ℂ), f.F.symm v ∈ O ∧ f.F.symm v ∈ D₁ ∪ D₂ ∪ T := by
    have h5 := f.F.symm.continuous.tendsto 0
    rw [hsym] at h5
    exact (h5.eventually hO).and (h5.eventually hcov)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.eventually_nhds_iff_ball.1 hV
  set ρ' := min ρ (min (-(f.F (β (s - d))).re) (f.F (β (s + d))).re)
  have hρ' : 0 < ρ' := lt_min hρ (lt_min (by linarith) hb)
  set P : Set ℂ := f.F.symm '' (ball 0 ρ' ∩ {v | 0 < -e.sign * v.im}) with hP
  have hPc : IsPreconnected P := by
    refine IsPreconnected.image ?_ _ f.F.symm.continuous.continuousOn
    refine ((convex_ball _ _).inter ?_).isPreconnected
    intro v hv w hw a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hv hw ⊢
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa using hw
    · nlinarith [mul_pos ha hv, mul_nonneg hb hw.le]
  have hPT : ∀ w ∈ P, w ∈ D₁ ∪ D₂ := by
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    obtain ⟨h5, h6⟩ := hρV v (ball_subset_ball (min_le_left _ _) hv)
    refine h6.resolve_right fun h7 => ?_
    obtain ⟨r, hr, hrv⟩ := hOT _ h5 h7
    have h8 := hreal r hr
    rw [hrv, f.F.apply_symm_apply] at h8
    simp [h8] at hv'
  -- the path near the contact
  have hx : ∀ᶠ u in 𝓝 t, x u ∈ P ∪ T := by
    have h5 : ContinuousAt (fun u => f.F (x u)) t := f.F.continuous.continuousAt.comp hxc
    have h6 : ∀ᶠ u in 𝓝 t, f.F (x u) ∈ ball (0 : ℂ) ρ' := h5.eventually_mem (by
      rw [← hst, hf0]; exact ball_mem_nhds _ hρ')
    filter_upwards [h6, hh] with u h7 h8
    change 0 ≤ -e.sign * (f.F (x u)).im at h8
    rcases h8.eq_or_lt with h9 | h9
    · right
      have h10 : (f.F (x u)).im = 0 := by
        rcases mul_eq_zero.1 h9.symm with h | h
        · exact absurd (neg_eq_zero.1 h) he
        · exact h
      have h11 : |(f.F (x u)).re| < ρ' := (Complex.abs_re_le_norm _).trans_lt (by simpa using h7)
      obtain ⟨h12, h13⟩ := abs_lt.1 h11
      have h14 : ρ' ≤ -(f.F (β (s - d))).re := (min_le_right _ _).trans (min_le_left _ _)
      have h15 : ρ' ≤ (f.F (β (s + d))).re := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨r, hr, hre⟩ := hivt _ ⟨by linarith, by linarith⟩
      have h16 : β r = x u := f.F.injective (Complex.ext hre ((hreal r (hdN hr).1.1).trans h10.symm))
      rw [← h16]; exact (hdN hr).1.2
    · left
      exact ⟨f.F (x u), ⟨h7, h9⟩, f.F.symm_apply_apply _⟩
  rcases hPc.subset_or_subset h1 h2 hd hPT with h | h
  · exact Or.inl (hx.mono fun u hu => hu.imp (fun h5 => h h5) id)
  · exact Or.inr (hx.mono fun u hu => hu.imp (fun h5 => h h5) id)

end IGBlueprint.Lib.N43_2Fin
