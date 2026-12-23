import IGBlueprint.Lib.N63_3FinDefs

/-!
# Node 63.3: the comparison in one host

`hostStep_of`: the step `HostStep` from the steps for the bank, the steps for the completion, and the two steps for both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib

variable {d : Host} {s : Side} {f g : ℝ → Sph} {T t v : ℝ} {l : ℕ}

theorem Inc.comp (H : Inc f g T t) (O : SphereMap) : Inc (O ∘ f) (O ∘ g) T t := by
  obtain ⟨T₀, h0, t₀, φ, h1, h2, h3, h4, h5⟩ := H
  exact ⟨T₀, h0, t₀, φ, h1, h2, h3, h4, fun r hr => congrArg O (h5 r hr)⟩

/-- A ray which arrives with `f` arrives with `g`. -/
theorem Arr.move (h : Arr d s f T l v) (H : Inc f g T t) : Arr d s g t l v := ⟨h.1, (H.symm.comp d.outC).trans h.2⟩

/-- An agreement of the images under an injective map, near times inside the curves. -/
theorem out_of_comp {O : SphereMap} (hO : InjOn O (closure half)) {R S : ℝ} (hf : ∀ r ∈ Icc 0 R, f r ∈ closure half) (hg : ∀ r ∈ Icc 0 S, g r ∈ closure half)
    (hT : T ∈ Ico 0 R) (ht : t ∈ Ico 0 S) (H : Out (O ∘ f) (O ∘ g) T t) : Out f g T t := by
  obtain ⟨T₁, h0, t₁, φ, H⟩ := H
  -- a smaller interval
  have hc := H.cont T ⟨le_rfl, h0.le⟩
  have h1 : ∀ᶠ x in 𝓝[Icc T T₁] T, φ x < S := hc.eventually (gt_mem_nhds (by rw [H.lo]; exact ht.2))
  obtain ⟨T₂, h2, h3, h4⟩ : ∃ T₂ > T, T₂ ≤ min T₁ R ∧ φ T₂ < S := by
    have h5 : 𝓝[Ioc T (min T₁ R)] T ≤ 𝓝[Icc T T₁] T := nhdsWithin_mono _ fun x hx => ⟨hx.1.le, hx.2.trans (min_le_left _ _)⟩
    have h6 : (𝓝[Ioc T (min T₁ R)] T).NeBot := left_nhdsWithin_Ioc_neBot (lt_min h0 hT.2)
    obtain ⟨x, h7, h8⟩ := ((show ∀ᶠ x in 𝓝[Ioc T (min T₁ R)] T, φ x < S from h5 h1).and self_mem_nhdsWithin).exists
    exact ⟨x, h8.1, h8.2, h7⟩
  have h5 := H.part le_rfl (h3.trans (min_le_left _ _))
  rw [H.lo] at h5
  refine ⟨T₂, h2, _, φ, h5.cont, h5.mono, h5.lo, h5.hi, fun r hr => hO (hf r ⟨hT.1.trans hr.1, (hr.2.trans h3).trans (min_le_right _ _)⟩) (hg _ ?_) (h5.eq r hr)⟩
  have h6 := h5.maps h2.le hr
  exact ⟨ht.1.trans h6.1, h6.2.trans h4.le⟩

/-- A curve which opens does not go on with a ray which runs along a wall. -/
theorem Opens.off {R : ℝ} (h : Opens f R) (hO : InjOn d.outC (closure half)) (hf : ∀ r ∈ Icc 0 R, f r ∈ closure half) (hT : T ∈ Ico 0 R)
    (H : Out (d.outC ∘ f) (Ps (ray d l s)) T v) : ¬ Onw d (ray d l s) v := by
  rintro ⟨v', hv, h1⟩
  obtain ⟨T₁, h0, t₁, φ, H⟩ := H
  have hc := H.cont T ⟨le_rfl, h0.le⟩
  have h2 : ∀ᶠ x in 𝓝[Icc T T₁] T, φ x < v' := hc.eventually (gt_mem_nhds (by rw [H.lo]; exact hv))
  obtain ⟨T₂, h3, h4⟩ : ∃ T₂ > T, ∀ x ∈ Ioo T T₂, x ∈ Icc T T₁ ∧ φ x < v' ∧ x < R := by
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨min (min (T + δ) T₁) R, lt_min (lt_min (by linarith) h0) hT.2, fun x hx => ?_⟩
    obtain ⟨h6, h7⟩ := lt_min_iff.1 hx.2
    obtain ⟨h8, h9⟩ := lt_min_iff.1 h6
    have h10 : x ∈ Icc T T₁ := ⟨hx.1.le, h9.le⟩
    exact ⟨h10, h5 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1], h10⟩, h7⟩
  obtain ⟨r, hr, hh⟩ := h T hT T₂ h3
  obtain ⟨h5, h6, h7⟩ := h4 r hr
  obtain ⟨x, hx⟩ := h1 (φ r) ⟨(H.maps h0.le h5).1, h6.le⟩
  have h8 : d.outC (f r) = d.outC (realPt x) := (H.eq r h5).trans hx
  have h9 := hO (hf r ⟨hT.1.trans h5.1, h7.le⟩) (N62_7Fin.Slit.realPt_closure x) h8
  rw [h9] at hh
  obtain ⟨z, hz, h10⟩ := hh
  have h11 : z = (x : ℂ) := OnePoint.coe_injective h10
  rw [h11] at hz
  exact absurd (show 0 < ((x : ℂ)).im from hz) (by simp)

theorem agn_one {a : Arrival} (h : Agn a t) : 1 ≤ t := by
  rcases h with ⟨h, -⟩ | ⟨r, hr, h, -⟩
  · exact h.ge
  · rw [h]; have : (0 : ℝ) ≤ a.turns := Nat.cast_nonneg _; linarith [hr.1]

/-- **One host.** -/
theorem hostStep_of (h1 : BankStep) (h2 : PlaneStep) (h3 : SwitchStep) (h4 : RecordStep) (h5 : ReturnStep) (h6 : CopyStep) (h7 : JointStep)
    (h8 : LandStep) (h9 : AgainstStep) (h10 : OrderStep) (h11 : LaunchStep) (h12 : FreshStep) : HostStep := by
  intro I I₁ I₂ u hu K z L R hK hR
  filter_upwards [h1 I I₁ K z L R hK hR, h2 I I₁ K z L R hK hR, h3 I I₁ K z L R hK hR, h4 I I₁ K z L R hK hR, h5 I u hu K z L R hK hR,
    h6 I u hu K z L R hK hR, h7 I I₂ u hu K z L R hK hR, h8 I u hu K z L R hK hR, h9 I u hu K z L R hK hR, h10 I u hu K z L R hK hR,
    h11 I I₁ u hu K z L R hK hR, h12 I I₁ u hu K z L R hK hR] with h k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  intro i j hc s
  replace k1 := k1 i j hc s; replace k2 := k2 i j hc s; replace k3 := k3 i j hc s; replace k4 := k4 i j hc s; replace k5 := k5 i j hc s
  replace k6 := k6 i j hc s; replace k7 := k7 i j hc s; replace k8 := k8 i j hc s; replace k9 := k9 i j hc s; replace k10 := k10 i j hc s
  replace k11 := k11 i j hc s; replace k12 := k12 i j hc s
  generalize hst K z L R h i j = d at *
  dsimp only at *
  set a := arr d u s with ha
  obtain ⟨q1, q2, -⟩ := k1
  obtain ⟨p1, p2⟩ := k2
  obtain ⟨-, z1, z2, -, z4⟩ := k5
  have hO : InjOn d.outC (closure half) := N63_1Fin.outC_inj hc
  have hze : (1 : ℝ) < ze a := by unfold ze; have : (0 : ℝ) ≤ a.turns := Nat.cast_nonneg _; linarith
  intro p hp T₀ T₁ φ hT₁ hT₀ _ _ H
  -- the completion is followed off the bad times
  have fol : ∀ t ∈ Ico 1 (ze a), ¬ Agn a t → Follows d s (zr a) t := fun t ht hn => by
    rcases ht.1.eq_or_lt with e | e
    · subst e; exact k8 hn
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (n + 1 : ℝ) < t ∧ t ≤ n + 2 := by
      have e1 := Nat.ceil_lt_add_one (show 0 ≤ t - 1 by linarith)
      have e2 := Nat.le_ceil (t - 1)
      have e3 : 0 < ⌈t - 1⌉₊ := Nat.ceil_pos.2 (by linarith)
      obtain ⟨n, e4⟩ := Nat.exists_eq_succ_of_ne_zero e3.ne'
      rw [e4] at e1 e2; push_cast at e1 e2
      exact ⟨n, by linarith, by linarith⟩
    have hnN : (n : ℝ) < a.turns + 1 := by have := ht.2; unfold ze at this; linarith
    have hnN' : n ≤ a.turns := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hnN)
    rcases hn2.eq_or_lt with e1 | e1
    · have e2 : t = ((n + 1 : ℕ) : ℝ) + 1 := by rw [e1]; push_cast; ring
      rw [e2]
      refine k7 (n + 1) (by omega) ?_
      have := ht.2; unfold ze at this
      have : (n : ℝ) < a.turns := by linarith
      exact_mod_cast this
    · exact k6 n hnN' t ⟨hn1, e1⟩ hn
  have key : ∀ T ∈ Ico 0 (qe d s), ∀ t ∈ Ico 1 (ze a), Inc (qr d s) (zr a) T t → Plane d s (qr d s) T → ¬ Agn a t ∧ Out (qr d s) (zr a) T t := by
    rintro T hT t ht hi ⟨l, v, e1, e2⟩
    have e3 := e1.move hi
    have e4 : ¬ Agn a t := fun hA => q2.off hO q1.sub hT e2 (k9 t ht hA l v e3)
    refine ⟨e4, out_of_comp hO q1.sub z1.sub hT ⟨by linarith [ht.1], ht.2⟩ (e2.trans (fol t ht e4 l v e3).symm)⟩
  refine compare (Pl := Plane d s (qr d s)) (Ag := Agn a) (A := 1) (q1.cont.mono (Icc_subset_Icc_left hT₁.1)) (z1.cont.mono (Icc_subset_Icc_left hp.1))
    hT₁.2 (hT₀.trans (by unfold qe; split_ifs <;> norm_num)) hze.le hT₀ H ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun T hT h' => p1 T ⟨(hT₁.1.trans_lt hT₁.2).trans_le hT.1, h'⟩
  · exact fun T hT t ht hi hP => key T ⟨(hT₁.1.trans_lt hT₁.2).le.trans hT.1, hT.2⟩ t ht hi hP
  · intro hlt t ht hi
    have hac : active d s := by by_contra h'; unfold qe at hlt; rw [ite_eq_right h'] at hlt; exact lt_irrefl _ hlt
    have e4 : Agn a t := by
      by_contra hn
      obtain ⟨l, v, e1, e2⟩ := k3 hac
      have e3 := e1.move hi
      exact z2.off hO z1.sub ⟨by linarith [ht.1], ht.2⟩ (fol t ht hn l v e3) e2
    refine ⟨e4, k11 hac t ht e4 ?_ hi⟩
    obtain ⟨r₀, h6, h7⟩ := hi.near (show t - 1 < t by linarith) (zero_lt_one' ℝ)
    obtain ⟨r', h8, h9⟩ := z4 t ht e4 r₀ h6.2 fun q hq hA => by
      obtain ⟨T', h8, i1, i2⟩ := h7 q hq
      exact (key T' ⟨h8.1.le, h8.2.trans hlt⟩ q ⟨agn_one hA, hq.2.trans ht.2⟩ i1 (p1 T' h8)).1 hA
    exact ⟨r', h8.2, h9⟩
  · intro T hT t ht hi hA hP
    exact k12 T t ((p2 T hT).resolve_left hP) ht hA hi
  · intro T hT t ht r hr e1 e2 hP hA
    obtain ⟨e, x, hx, x₁, h6, h7, h8⟩ := k4 T ((p2 T hT).resolve_left hP)
    by_contra hn
    exact k10 r ⟨hr.1, hr.2.trans ht.2⟩ t ⟨hr.2, ht.2⟩ hA hn e x hx x₁ (e1 ▸ h6) (e2 ▸ h7) h8
  · exact fun T hT h' => q1.only T ⟨(hT₁.1.trans_lt hT₁.2).le.trans hT.1, hT.2⟩ (h'.trans z1.last)
  · exact fun t ht h' => z1.only t ⟨by linarith [ht.1], ht.2⟩ (h'.trans q1.last)

end IGBlueprint.Lib.N63_3Fin
