import IGBlueprint.Lib.N79_1FedPtrLop

/-!
# Two paths across the disc with a common arc at the circle

`apart_low`: a path with a contact on the lower half circle and a path with a contact on the upper half circle have no common arc at these contacts, also when the arcs
are compared by a map `μ` which is nearly affine. `apart_up` is its mirror image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_1FedPtr

open InteractingSLE.Orientation
open InteractingSLE.WangWu (crossRange semiArc)

/-- The mirror image of a loop turns in the other direction. -/
theorem wind_conj {γ : ℝ → ℂ} {w : ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hl : γ 0 = γ 1) (hw : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ w) :
    windNum (fun t => conj (γ t)) (conj w) = -windNum γ w := by
  obtain ⟨L, hL, he⟩ := exists_lift hγ hw
  have e1 := windNum_spec hγ hw hl hL he
  have e2 := windNum_spec (γ := fun t => conj (γ t)) (w := conj w) (Complex.continuous_conj.comp_continuousOn hγ)
    (fun t ht e => hw t ht ((starRingEnd ℂ).injective e)) (congrArg _ hl) (L := fun t => conj (L t)) (Complex.continuous_conj.comp_continuousOn hL) fun t ht => by
      rw [Complex.exp_conj, he t ht, map_sub]
  have e3 : ((windNum (fun t => conj (γ t)) (conj w) : ℤ) : ℂ) * (2 * π * Complex.I) = ((-windNum γ w : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [← e2, ← map_sub, e1, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' e3

theorem rng_conj {α : ℝ → ℂ} {w : ℂ} : w ∈ crossRange (fun t => conj (α t)) ↔ conj w ∈ crossRange α := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (Complex.conj_conj _).symm⟩
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, by rw [← Complex.conj_conj w, ← e]⟩

theorem norm_conj' (w : ℂ) : ‖conj w‖ = ‖w‖ := Complex.norm_conj w

/-- The mirror image of a path across the disc. -/
theorem Crs.conj {α : ℝ → ℂ} (h : Crs α) : Crs fun t => conj (α t) where
  cont := Complex.continuous_conj.comp_continuousOn h.cont
  zero := by simp [h.zero]
  one := by simp [h.one]
  inj := fun s hs t ht e => h.inj hs ht ((starRingEnd ℂ).injective e)
  disc := fun w hw => by
    have := h.disc (rng_conj.1 hw)
    rw [mem_closedBall_zero_iff, norm_conj'] at this
    exact mem_closedBall_zero_iff.2 this
  up := by
    obtain ⟨u, u1, u2, u3⟩ := h.down
    exact ⟨starRingEnd ℂ u, by rwa [norm_conj'], by simpa using u2, fun h => u3 (by simpa using rng_conj.1 h)⟩
  down := by
    obtain ⟨u, u1, u2, u3⟩ := h.up
    exact ⟨starRingEnd ℂ u, by rwa [norm_conj'], by simpa using u2, fun h => u3 (by simpa using rng_conj.1 h)⟩
  side := fun w hw hn => by
    obtain ⟨K, k1, k2, k3, k4, u, u1, u2, u3⟩ := h.side (starRingEnd ℂ w) (by rwa [mem_ball_zero_iff, norm_conj', ← mem_ball_zero_iff]) fun h => hn (rng_conj.2 h)
    refine ⟨starRingEnd ℂ '' K, k1.image _ Complex.continuous_conj.continuousOn, ⟨_, k2, Complex.conj_conj w⟩, ?_, Set.disjoint_left.2 ?_,
      starRingEnd ℂ u, image_closure_subset_closure_image Complex.continuous_conj ⟨u, u1, rfl⟩, by rwa [norm_conj'], fun h => u3 (by simpa using rng_conj.1 h)⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := k3 hz
      rwa [mem_ball_zero_iff, norm_conj'] at *
    · rintro _ ⟨z, hz, rfl⟩ h
      exact Set.disjoint_left.1 k4 hz (by simpa using rng_conj.1 h)

/-- **A common arc at contacts on different half circles is impossible.** `φ` is the common clock of the two paths. -/
theorem apart_low {α β : ℝ → ℂ} (hα : Crs α) (hβ : Crs β) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (φ0 : φ 0 = 0) (φ1 : φ 1 = 1) (hm : MapsTo φ (Icc 0 1) (Icc 0 1))
    {σ s₀ s₁ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (hs : σ ∈ Ioo s₀ s₁) (hs1 : s₁ ≤ 1) (hsφ : ∀ t ∈ Icc (0:ℝ) 1, φ t = φ σ → t ∈ Ioo s₀ s₁) {μ : ℂ → ℂ} {m : ℂ} (hm0 : m ≠ 0) {B : Set ℂ}
    (hB : B ∈ 𝓝 (α σ)) (hBi : ∀ z ∈ B, z.im < 0 ∧ 0 < (μ z).im) (hμ : ∀ z ∈ B, ∀ ζ ∈ B, ‖μ ζ - μ z - m * (ζ - z)‖ ≤ ‖m‖ / 4 * ‖ζ - z‖)
    (hin : ∀ t ∈ Icc s₀ s₁, t ∈ Icc (0:ℝ) 1 → α t ∈ B ∧ β (φ t) = μ (α t)) (hex : ∀ r > 0, ∃ z ∈ ball (α σ) r, 1 < ‖z‖ ∧ 1 < ‖μ z‖) : False := by
  have hσI := Ioo_subset_Icc_self hσ
  have hP := hBi _ (mem_of_mem_nhds hB)
  have hPe : β (φ σ) = μ (α σ) := (hin σ (Ioo_subset_Icc_self hs) hσI).2
  set ψ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then φ (2 * t) / 2 else t with hψ
  have ψl : ∀ {t : ℝ}, t ≤ 1 / 2 → ψ t = φ (2 * t) / 2 := fun ht => by simp only [hψ, ht, ↓reduceIte]
  have ψh : ∀ {t : ℝ}, 1 / 2 < t → ψ t = t := fun ht => by simp only [hψ, not_le.2 ht, ↓reduceIte]
  have m2 : ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0:ℝ) 1 := fun ht h => ⟨by linarith [ht.1], by linarith⟩
  have ψc : ContinuousOn ψ (Icc 0 1) := by
    have h1 : ContinuousOn ψ (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (f := fun t => φ (2 * t) / 2) ?_ fun t ht => ψl ht.2
      exact (hφ.comp (g := φ) (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).div_const _
    have h2 : ContinuousOn ψ (Icc (1 / 2) 1) := by
      refine ContinuousOn.congr (f := fun t => t) continuousOn_id fun t ht => ?_
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, ψl le_rfl]; norm_num [φ1]
      · exact ψh h
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have ψm : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · have := hm (m2 ht h); rw [ψl h]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rwa [ψh h]
  have ψ0 : ψ 0 = 0 := by rw [ψl (by norm_num), mul_zero, φ0, zero_div]
  have ψ1 : ψ 1 = 1 := ψh (by norm_num)
  have hβc := hβ.conj
  set δ : ℝ → ℂ := fun t => conj (rim (fun t => conj (β t)) t) with hδ
  have δc : ContinuousOn δ (Icc 0 1) := Complex.continuous_conj.comp_continuousOn (rim_cont hβc)
  have δl : δ 0 = δ 1 := congrArg (starRingEnd ℂ) (rim_loop hβc)
  have cl : ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 1 → t ≤ 1 / 2 → (δ ∘ ψ) t = β (φ (2 * t)) := fun ht h => by
    have := hm (m2 ht h)
    show conj (rim _ (ψ _)) = _
    rw [ψl h, rim_low (by linarith [this.2]), mul_div_cancel₀ _ two_ne_zero, Complex.conj_conj]
  -- the winding number of the second loop
  have turn : ∀ w : ℂ, windNum (δ ∘ ψ) w = -windNum (rim fun t => conj (β t)) (conj w) := fun w => by
    by_cases h : ∀ t ∈ Icc (0:ℝ) 1, rim (fun t => conj (β t)) t ≠ conj w
    · have h1 : ∀ t ∈ Icc (0:ℝ) 1, δ t ≠ w := fun t ht e => h t ht (by rw [← e]; exact (Complex.conj_conj _).symm)
      rw [N18_1Fin.windNum_comp δc h1 δl ψc ψm ψ0 ψ1, ← wind_conj (rim_cont hβc) (rim_loop hβc) h, Complex.conj_conj]
    · push Not at h
      obtain ⟨t, ht, e⟩ := h
      rw [InteractingSLE.Theorem14.SB.windNum_eq_zero_of_mem_image ⟨t, ht, e⟩, neg_zero]
      obtain ⟨s, hs, e'⟩ := intermediate_value_Icc zero_le_one ψc (by rw [ψ0, ψ1]; exact ht)
      refine InteractingSLE.Theorem14.SB.windNum_eq_zero_of_mem_image ⟨s, hs, ?_⟩
      show conj (rim _ (ψ s)) = w
      rw [e', e, Complex.conj_conj]
  obtain ⟨r, hr, key⟩ := wind_local (γ := rim α) (β := δ ∘ ψ) (μ := μ) (P := α σ) (m := m) (B := B) (s₀ := s₀ / 2) (s₁ := s₁ / 2) (rim_cont hα) (δc.comp ψc ψm) (rim_loop hα)
    (by simp only [Function.comp, ψ0, ψ1, δl]) hm0 hB hμ (fun t ht h1 => by
      have h : t ≤ 1 / 2 := by linarith [ht.2]
      rw [rim_low h, cl h1 h]
      exact hin (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (m2 h1 h)) (fun t ht hn => by
      rcases le_or_gt t (1 / 2) with h | h
      · rw [rim_low h, cl ht h, ← hPe]
        have h2 : 2 * t ∉ Ioo s₀ s₁ := fun h3 => hn ⟨by linarith [h3.1], by linarith [h3.2]⟩
        exact ⟨fun e => h2 (hα.inj (m2 ht h) hσI e ▸ hs), fun e => h2 (hsφ _ (m2 ht h) (hβ.inj (hm (m2 ht h)) (hm hσI) e))⟩
      · have h2 := far_im (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨fun e => ?_, fun e => ?_⟩
        · rw [rim_high h] at e; rw [e] at h2; linarith [hP.1]
        · have e : conj (rim (fun t => conj (β t)) (ψ t)) = μ (α σ) := e
          rw [ψh h, rim_high h] at e
          have := hP.2; rw [← e, Complex.conj_im] at this; linarith)
  obtain ⟨r', hr', hrB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨z₁, a1, a2, a3⟩ := hex (min r r') (lt_min hr hr')
  obtain ⟨z₂, b1, b2⟩ := rim_pos hα hσ (lt_min hr hr')
  have c1 := hBi z₁ (hrB (ball_subset_ball (min_le_right _ _) a1))
  have c2 := hBi z₂ (hrB (ball_subset_ball (min_le_right _ _) b1))
  have n1 : z₁ ∉ rim α '' Icc 0 1 := by
    rintro ⟨t, ht, e⟩
    rcases le_or_gt t (1 / 2) with h | h
    · rw [rim_low h] at e; have := hα.le (m2 ht h); rw [e] at this; linarith
    · rw [rim_high h] at e; have := far_im (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩; rw [e] at this; linarith [c1.1]
  have n2 : z₂ ∉ rim α '' Icc 0 1 := fun h => b2 (InteractingSLE.Theorem14.SB.windNum_eq_zero_of_mem_image h)
  have h1 := key z₁ (ball_subset_ball (min_le_left _ _) a1) z₂ (ball_subset_ball (min_le_left _ _) b1) n1 n2
  rw [turn, turn, rim_out hα a2.le c1.1, rim_out hβc (by rw [norm_conj']; exact a3.le) (by rw [Complex.conj_im]; linarith [c1.2])] at h1
  have h2 := rim_nonneg hα c2.1
  have h3 := rim_nonneg hβc (w := conj (μ z₂)) (by rw [Complex.conj_im]; linarith [c2.2])
  omega

/-- The mirror image of `apart_low`. -/
theorem apart_up {α β : ℝ → ℂ} (hα : Crs α) (hβ : Crs β) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (φ0 : φ 0 = 0) (φ1 : φ 1 = 1) (hm : MapsTo φ (Icc 0 1) (Icc 0 1))
    {σ s₀ s₁ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (hs : σ ∈ Ioo s₀ s₁) (hs1 : s₁ ≤ 1) (hsφ : ∀ t ∈ Icc (0:ℝ) 1, φ t = φ σ → t ∈ Ioo s₀ s₁) {μ : ℂ → ℂ} {m : ℂ} (hm0 : m ≠ 0) {B : Set ℂ}
    (hB : B ∈ 𝓝 (α σ)) (hBi : ∀ z ∈ B, 0 < z.im ∧ (μ z).im < 0) (hμ : ∀ z ∈ B, ∀ ζ ∈ B, ‖μ ζ - μ z - m * (ζ - z)‖ ≤ ‖m‖ / 4 * ‖ζ - z‖)
    (hin : ∀ t ∈ Icc s₀ s₁, t ∈ Icc (0:ℝ) 1 → α t ∈ B ∧ β (φ t) = μ (α t)) (hex : ∀ r > 0, ∃ z ∈ ball (α σ) r, 1 < ‖z‖ ∧ 1 < ‖μ z‖) : False := by
  refine apart_low hα.conj hβ.conj hφ φ0 φ1 hm hσ hs hs1 hsφ (μ := fun z => conj (μ (conj z))) (m := conj m) (B := starRingEnd ℂ ⁻¹' B) (by simpa using hm0) ?_ ?_ ?_ ?_ ?_
  · exact Complex.continuous_conj.continuousAt.preimage_mem_nhds (by rwa [Complex.conj_conj])
  · intro z hz; have := hBi _ hz; simp only [Complex.conj_im] at *; exact ⟨by linarith, by linarith⟩
  · intro z hz ζ hζ
    have := hμ _ hz _ hζ
    rw [← map_sub, ← norm_conj' (ζ - z), norm_conj' m, map_sub, ← norm_conj'] 
    simpa using this
  · intro t ht h
    obtain ⟨h1, h2⟩ := hin t ht h
    exact ⟨by rw [mem_preimage, Complex.conj_conj]; exact h1, by rw [Complex.conj_conj, h2]⟩
  · intro r hr
    obtain ⟨z, h1, h2, h3⟩ := hex r hr
    refine ⟨conj z, ?_, by rwa [norm_conj'], by rwa [Complex.conj_conj, norm_conj']⟩
    rw [mem_ball_iff_norm, ← map_sub, norm_conj']; exact mem_ball_iff_norm.1 h1

end IGBlueprint.Lib.N79_1FedPtr
