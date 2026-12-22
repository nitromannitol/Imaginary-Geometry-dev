import IGBlueprint.Lib.N27_5FinHRDet

/-!
# Node 27.5, the heights read from the field: the normalized chart is unique

`aut_id`: a conformal automorphism of the half-plane which fixes `i` and the boundary point `0` is the identity.
`NChart.unique`: so a component has at most one normalized chart. `Exit.after`: after a fresh exit the arc runs in
one component of the disc without the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb)

/-- **An automorphism of the half-plane which fixes `i` and the origin is the identity.** -/
theorem aut_id {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ IGBlueprint.H) (hb : BijOn ψ IGBlueprint.H IGBlueprint.H)
    (hI : ψ Complex.I = Complex.I) {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → ℂ} (hu : Tendsto u l (𝓝 0))
    (huH : ∀ᶠ i in l, u i ∈ IGBlueprint.H) (hv : Tendsto (fun i => ψ (u i)) l (𝓝 0)) :
    ∀ z ∈ IGBlueprint.H, ψ z = z := by
  have hne : ∀ z ∈ IGBlueprint.H, z + Complex.I ≠ 0 := fun z hz =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < z.im from hz))
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  have hci : BijOn QuantumZipper.CA.cayleyInv (ball (0 : ℂ) 1) IGBlueprint.H := by
    refine ⟨fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw, fun x hx y hy h => ?_, fun z hz => ?_⟩
    · rw [← QuantumZipper.CA.cayley_cayleyInv (h1 x hx), h, QuantumZipper.CA.cayley_cayleyInv (h1 y hy)]
    · exact ⟨QuantumZipper.CA.cayley z, QuantumZipper.CA.cayley_mem_ball hz, QuantumZipper.CA.cayleyInv_cayley (hne z hz)⟩
  have hf : DifferentiableOn ℂ (QuantumZipper.CA.cayley ∘ ψ ∘ QuantumZipper.CA.cayleyInv) (ball 0 1) := by
    refine DifferentiableOn.comp (t := IGBlueprint.H) (fun z hz =>
      (QuantumZipper.CA.differentiableAt_cayley (hne z hz)).differentiableWithinAt) ?_
      (hb.mapsTo.comp hci.mapsTo)
    exact hd.comp (fun w hw => (QuantumZipper.CA.differentiableAt_cayleyInv (h1 w hw)).differentiableWithinAt)
      hci.mapsTo
  have hfb : BijOn (QuantumZipper.CA.cayley ∘ ψ ∘ QuantumZipper.CA.cayleyInv) (ball 0 1) (ball 0 1) :=
    QuantumZipper.CA.bijOn_cayley_H.comp (hb.comp hci)
  have hf0 : (QuantumZipper.CA.cayley ∘ ψ ∘ QuantumZipper.CA.cayleyInv) 0 = 0 := by
    have e : QuantumZipper.CA.cayleyInv 0 = Complex.I := by simp [QuantumZipper.CA.cayleyInv]
    show QuantumZipper.CA.cayley (ψ (QuantumZipper.CA.cayleyInv 0)) = 0
    rw [e, hI]; simp [QuantumZipper.CA.cayley]
  obtain ⟨c, -, hc⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball hf hfb hf0
  have key : ∀ z ∈ IGBlueprint.H, QuantumZipper.CA.cayley (ψ z) = c * QuantumZipper.CA.cayley z := fun z hz => by
    have := hc (QuantumZipper.CA.cayley_mem_ball hz)
    simp only [Function.comp_apply] at this
    rwa [QuantumZipper.CA.cayleyInv_cayley (hne z hz)] at this
  have hc0 : ContinuousAt QuantumZipper.CA.cayley 0 :=
    (QuantumZipper.CA.differentiableAt_cayley (by simp)).continuousAt
  have e0 : QuantumZipper.CA.cayley 0 = -1 := by simp [QuantumZipper.CA.cayley]
  have hc1 : c = 1 := by
    have a1 : Tendsto (fun i => QuantumZipper.CA.cayley (ψ (u i))) l (𝓝 (-1)) := by rw [← e0]; exact hc0.tendsto.comp hv
    have a2 : Tendsto (fun i => c * QuantumZipper.CA.cayley (u i)) l (𝓝 (c * -1)) := by
      rw [← e0]; exact (hc0.tendsto.comp hu).const_mul c
    have a3 := tendsto_nhds_unique a1 (a2.congr' (huH.mono fun i hi => (key _ hi).symm))
    linear_combination a3
  intro z hz
  have := key z hz
  rw [hc1, one_mul] at this
  exact QuantumZipper.CA.bijOn_cayley_H.injOn (hb.mapsTo hz) hz this

/-- **The normalized chart is unique.** -/
theorem NChart.unique {R : Set ℂ} {w : ℂ} {γ : ℝ → ℂ} {T : ℝ} {Φ Ψ : ℂ → ℂ} (h : NChart R w γ T Φ)
    (h' : NChart R w γ T Ψ) (hR : ∃ᶠ t in 𝓝[>] T, γ t ∈ R) : EqOn Φ Ψ IGBlueprint.H := by
  have hinv : ∀ z ∈ IGBlueprint.H, Function.invFunOn Φ IGBlueprint.H (Φ z) = z := fun z hz =>
    h.bij.injOn.leftInvOn_invFunOn hz
  have hinv' : ∀ z ∈ IGBlueprint.H, Function.invFunOn Ψ IGBlueprint.H (Ψ z) = z := fun z hz =>
    h'.bij.injOn.leftInvOn_invFunOn hz
  have hd' : DifferentiableOn ℂ (Function.invFunOn Ψ IGBlueprint.H) R := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv (show IsOpen IGBlueprint.H from QuantumZipper.isOpen_H)
      h'.diff h'.bij.injOn (fun u hu => hinv' u hu)
    rwa [h'.bij.image_eq] at this
  have hbi : BijOn (Function.invFunOn Ψ IGBlueprint.H) R IGBlueprint.H := by
    refine ⟨fun z hz => (h'.inv_mem hz).1, fun x hx y hy he => ?_, fun z hz => ?_⟩
    · rw [← (h'.inv_mem hx).2, he, (h'.inv_mem hy).2]
    · exact ⟨Ψ z, h'.bij.mapsTo hz, hinv' z hz⟩
  have : NeBot (𝓝[>] T ⊓ 𝓟 {t | γ t ∈ R}) := frequently_mem_iff_neBot.1 hR
  have hl : ∀ᶠ t in 𝓝[>] T ⊓ 𝓟 {t | γ t ∈ R}, γ t ∈ R := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  have hfix := aut_id (ψ := Function.invFunOn Ψ IGBlueprint.H ∘ Φ) (hd'.comp h.diff h.bij.mapsTo) (hbi.comp h.bij)
    (by show Function.invFunOn Ψ IGBlueprint.H (Φ Complex.I) = _
        rw [h.base, ← h'.base]
        exact hinv' _ (show 0 < Complex.I.im by simp))
    (h.tip.mono_left inf_le_left) (hl.mono fun t ht => (h.inv_mem ht).1)
    ((h'.tip.mono_left inf_le_left).congr' (hl.mono fun t ht => by
      show _ = Function.invFunOn Ψ IGBlueprint.H (Φ _)
      rw [(h.inv_mem ht).2]))
  intro z hz
  have h1 := hfix z hz
  have h2 := (h'.inv_mem (h.bij.mapsTo hz)).2
  rw [show Function.invFunOn Ψ IGBlueprint.H (Φ z) = z from h1] at h2
  exact h2.symm

/-! ### The arc after a fresh time -/

variable {a : Passage} {T β : ℝ}

/-- Right after a fresh time the arc is off the past. -/
theorem fresh_after (h : a.fresh T) : ∀ᶠ t in 𝓝[>] T, a.pos t ∉ a.earlier T := by
  obtain ⟨⟨d, hd, hI, hc, hi, -⟩, -, hN⟩ := id h
  have hT : T ∈ a.I := hI ⟨by linarith, by linarith⟩
  have h1 := hN (Icc (T - d) (T + d)) (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ t in 𝓝 T, a.pos t ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Icc (T - d) (T + d))) :=
    (localArc_cont h.1).eventually_mem (isClosed_closure.isOpen_compl.mem_nhds h1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, Ioo_mem_nhdsGT (show T < T + d by linarith)] with t t1 t2 t3
  have h3 : a.pos '' (a.I ∩ Iic T) ⊆ a.pos '' ((a.I ∩ Iic T) \ Icc (T - d) (T + d)) ∪ a.pos '' Icc (T - d) T := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h4 : x ∈ Icc (T - d) (T + d)
    · exact Or.inr ⟨x, ⟨h4.1, hx.2⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, h4⟩, rfl⟩
  have h4 := closure_mono h3 t3
  have h5 : Icc (T - d) T ⊆ Icc (T - d) (T + d) := Icc_subset_Icc_right (by linarith)
  rw [closure_union, (isCompact_Icc.image_of_continuousOn (hc.mono h5)).isClosed.closure_eq] at h4
  rcases h4 with h4 | ⟨x, hx, he⟩
  · exact t1 h4
  · have := hi (h5 hx) ⟨by linarith [t2.1], t2.2.le⟩ he
    exact absurd (this ▸ hx.2) (not_le.2 t2.1)

/-- **The arc after an exit runs in one component.** -/
theorem Exit.after {O : Window} {z : ℂ} {q : ℚ} {b c : ℚ × ℚ × ℚ} {w : ℚ × ℚ}
    (h : Exit a O z T q b c w) (hβ : T < β) : ∃ t₂, T < t₂ ∧ t₂ < β ∧ t₂ ∈ a.I ∧ InjOn a.pos (Icc T t₂) ∧
      ∀ t ∈ Ioc T t₂, a.pos t ∈ Rg a T c (rp w) := by
  obtain ⟨d, hd, hI, hc, hi, -⟩ := h.fresh.1
  have h1 : ∀ᶠ t in 𝓝[>] T, a.pos t ∈ rb c \ a.earlier T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((localArc_cont h.fresh.1).eventually_mem (isOpen_ball.mem_nhds h.mem)),
      fresh_after h.fresh] with t t1 t2 using ⟨t1, t2⟩
  obtain ⟨t₀, h2, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  set t₂ := min (min t₀ (T + d)) ((T + β) / 2) with ht₂
  have a1 : T < t₂ := lt_min (lt_min h2 (by linarith)) (by linarith)
  have a2 : t₂ ≤ T + d := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : t₂ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hs : Icc T t₂ ⊆ Icc (T - d) (T + d) := Icc_subset_Icc (by linarith) a2
  refine ⟨t₂, a1, (min_le_right _ _).trans_lt (by linarith), hI (hs ⟨a1.le, le_rfl⟩), hi.mono hs, ?_⟩
  obtain ⟨t, t1, t2⟩ := (h.next.and_eventually (Ioc_mem_nhdsGT a1)).exists
  have h4 : IsPreconnected (a.pos '' Ioc T t₂) := isPreconnected_Ioc.image _
    (hc.mono (Ioc_subset_Icc_self.trans hs))
  unfold Rg at t1 ⊢
  rw [connectedComponentIn_eq t1]
  exact image_subset_iff.1 (h4.subset_connectedComponentIn ⟨t, t2, rfl⟩
    (image_subset_iff.2 fun x hx => h3 ⟨hx.1, hx.2.trans a3⟩))

end IGBlueprint.Lib.N27_5FinHR
