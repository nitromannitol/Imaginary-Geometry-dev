import IGBlueprint.Lib.N53_1FinGenArr

/-!
# Node 53.1: the clauses of a flow path at a contact

`Vis.goE`: a good stage which comes to the contact along the path goes on along the path. `Mrg`: from the contact on the ray `C` runs along the wall `A`.
`Vis.stopE`, `Vis.stopL`: at such a contact no good stage comes along the path, and there is no cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn)

variable {K : ℝ} {e : Side} {S : Set Sample} {h : HField} {β : ℝ → ℂ} {t s₀ s₁ x₀ s' t' : ℝ} {U O : Window} {T₀ : Fld U} {d : Receiver} {A C : Passage} {σ : ℝ → ℝ}
  {r₀ : ℝ} {N : Set ℂ} {s : Side} {ρ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ}

/-- The stage goes on along the path. -/
theorem Vis.goE (hk : flowing (dual K)) (hRg : Rigid (dual K) S) (hRd : ∀ p ∈ S, Reads (dual K) p.1 p.2.2)
    (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (hlt : t < s₁) (C₀ : Cap K S h e β r₀ N s ρ X g f α) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    {τ₀ : ℝ → ℝ} (hτ : τ₀ t₁ = t) (hr : Rid X f β 0 t₁ τ₀) : ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ t₁ = t ∧ τ t₂ ≤ s₁ ∧ Rid X f β t₁ t₂ τ := by
  obtain ⟨t₂, ht₂, τ, τ0, τc, τm, hτa⟩ := V.arrive hk hRg hRd C₀ ht₁ hτ hr
  have mt : t ∈ Icc s₀ s₁ := ⟨V.lt.le, V.le⟩
  have hσ0 := V.mono ⟨le_rfl, V.lt.le.trans V.le⟩ mt V.lt
  have hσ1 := V.mono mt ⟨V.lt.le.trans V.le, le_rfl⟩ hlt
  rw [V.time] at hσ0 hσ1
  obtain ⟨m, hm, hmI⟩ : ∃ m, τ m < σ s₁ ∧ m ∈ Ioc t₁ t₂ := by
    have h1 : ∀ᶠ r in 𝓝[>] t₁, τ r < σ s₁ := by
      refine ((τc t₁ ⟨le_rfl, ht₂.1.le⟩).eventually_lt_const (τ0.symm ▸ hσ1)).filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht₂.1]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (h1.and (Ioc_mem_nhdsGT ht₂.1)).exists
  have hsub : Icc t₁ m ⊆ Icc t₁ t₂ := Icc_subset_Icc_right hmI.2
  have hI : MapsTo τ (Icc t₁ m) (Icc (σ s₀) (σ s₁)) := fun u hu => by
    have h1 := τm.monotoneOn ⟨le_rfl, ht₂.1.le⟩ (hsub hu) hu.1
    have h2 := τm.monotoneOn (hsub hu) (hsub ⟨hmI.1.le, le_rfl⟩) hu.2
    rw [τ0] at h1; exact ⟨hσ0.le.trans h1, h2.trans hm.le⟩
  obtain ⟨ς, ςc, ςm, hς, hς'⟩ := inv_clk (V.lt.le.trans V.le) V.cont V.mono
  refine ⟨m, ⟨hmI.1, hmI.2.trans_lt ht₂.2⟩, ς ∘ τ, ?_, (hς _ (hI ⟨hmI.1.le, le_rfl⟩)).1.2, ςc.comp (τc.mono hsub) hI, ςm.comp (τm.mono hsub) hI, fun u hu => ?_⟩
  · rw [Function.comp_apply, τ0, ← V.time, hς' t mt]
  · obtain ⟨z, h1, h2, h3, h4, h5⟩ := hτa u (hsub hu)
    obtain ⟨a1, a2⟩ := hς _ (hI hu)
    have h6 := V.mem _ a1
    rw [a2] at h6
    exact ⟨z, h1, h2, pt_inj (V.rcn.inj h3 h6.1 (h5.trans h6.2.2.symm))⟩

/-- From the time `t'` on the ray `C` runs along the wall `A`. -/
def Mrg (A C : Passage) (s' t' : ℝ) : Prop :=
  ∃ u > t', ∃ κ : ℝ → ℝ, κ t' = s' ∧ ContinuousOn κ (Icc t' u) ∧ StrictMonoOn κ (Icc t' u) ∧ ∀ r ∈ Icc t' u, C.pos r = A.pos (κ r)

/-- Shortly after the merge the points of the ray are points of the line. -/
theorem Vis.mrg (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (hM : Mrg A C s' t') : ∃ u > t', ∃ y : ℝ → ℝ, y t' = x₀ ∧ ContinuousOn y (Icc t' u) ∧
    StrictMonoOn (fun r => d.s.sign * y r) (Icc t' u) ∧ ∀ r ∈ Icc t' u, y r ∈ d.base ∧ d.F (realPt (y r)) = pt (C.pos r) := by
  obtain ⟨ε, hε, ρ, r1, r2, r3, r4, r5⟩ := V.rcn.wall
  obtain ⟨u, hu, κ, k0, kc, km, kk⟩ := hM
  -- the inverse of the clock of the wall
  have hsq : d.s.sign * d.s.sign = 1 := by cases d.s <;> simp [Side.sign]
  have hin : ∀ x ∈ Icc (0 : ℝ) ε, x₀ + d.s.sign * x ∈ Icc (x₀ - ε) (x₀ + ε) := fun x hx => by
    cases d.s <;> simp only [Side.sign] <;> constructor <;> linarith [hx.1, hx.2]
  have hψc : ContinuousOn (fun x => ρ (x₀ + d.s.sign * x)) (Icc 0 ε) := r3.comp (by fun_prop) hin
  have hψm : StrictMonoOn (fun x => ρ (x₀ + d.s.sign * x)) (Icc 0 ε) := fun x hx y hy hxy => by
    have h1 := hin x hx; have h2 := hin y hy
    dsimp only
    cases hs : d.s <;> rw [hs] at h1 h2 r4 <;> simp only [Side.sign] at h1 h2 r4 ⊢
    · have := r4 h2 h1 (by linarith); dsimp only at this; linarith
    · have := r4 h1 h2 (by linarith); dsimp only at this; linarith
  obtain ⟨R, Rc, Rm, hR, hR'⟩ := inv_clk hε.le hψc hψm
  have m0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hψ0 : ρ (x₀ + d.s.sign * 0) = s' := by rw [mul_zero, add_zero, r1]
  have hψ1 := hψm m0 ⟨hε.le, le_rfl⟩ hε
  dsimp only at hψ1 Rc Rm hR hR'
  rw [hψ0] at hψ1 Rc Rm hR
  obtain ⟨m, hm, hmI⟩ : ∃ m, κ m < ρ (x₀ + d.s.sign * ε) ∧ m ∈ Ioc t' u := by
    have h1 : ∀ᶠ r in 𝓝[>] t', κ r < ρ (x₀ + d.s.sign * ε) := by
      refine ((kc t' ⟨le_rfl, hu.le⟩).eventually_lt_const (k0.symm ▸ hψ1)).filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hu]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (h1.and (Ioc_mem_nhdsGT hu)).exists
  have hsub : Icc t' m ⊆ Icc t' u := Icc_subset_Icc_right hmI.2
  have hκ : MapsTo κ (Icc t' m) (Icc s' (ρ (x₀ + d.s.sign * ε))) := fun r hr =>
    ⟨k0 ▸ km.monotoneOn ⟨le_rfl, hu.le⟩ (hsub hr) hr.1, (km.monotoneOn (hsub hr) (hsub ⟨hmI.1.le, le_rfl⟩) hr.2).trans hm.le⟩
  refine ⟨m, hmI.1, fun r => x₀ + d.s.sign * R (κ r), ?_, continuousOn_const.add (continuousOn_const.mul (Rc.comp (kc.mono hsub) hκ)), fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
  · have h1 := hR' 0 m0
    rw [hψ0] at h1
    dsimp only; rw [k0, h1, mul_zero, add_zero]
  · have h1 := Rm (hκ hr) (hκ hr') (km (hsub hr) (hsub hr') hrr)
    dsimp only
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hsq]; linarith
  · obtain ⟨h1, h2⟩ := hR _ (hκ hr)
    have h3 := hin _ h1
    refine ⟨r2 h3, ?_⟩
    rw [(r5 _ h3).2, h2, kk r (hsub hr)]

/-- **No good stage comes to a merge along the path.** -/
theorem Vis.stopE (hk : flowing (dual K)) (hRg : Rigid (dual K) S) (hRd : ∀ p ∈ S, Reads (dual K) p.1 p.2.2)
    (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (hM : Mrg A C s' t') (C₀ : Cap K S h e β r₀ N s ρ X g f α) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    {τ₀ : ℝ → ℝ} (hτ : τ₀ t₁ = t) : ¬ Rid X f β 0 t₁ τ₀ := by
  intro hr
  obtain ⟨t₂, ht₂, τ, τ0, τc, τm, hτa⟩ := V.arrive hk hRg hRd C₀ ht₁ hτ hr
  obtain ⟨u, hu, y, -, -, -, hy⟩ := V.mrg hM
  obtain ⟨m, hm, hmI⟩ : ∃ m, τ m < u ∧ m ∈ Ioc t₁ t₂ := by
    have h1 : ∀ᶠ r in 𝓝[>] t₁, τ r < u := by
      refine ((τc t₁ ⟨le_rfl, ht₂.1.le⟩).eventually_lt_const (τ0.symm ▸ hu)).filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht₂.1]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (h1.and (Ioc_mem_nhdsGT ht₂.1)).exists
  obtain ⟨r, hr', w, hw, hrw⟩ := C₀.good.leaves t₁ m ht₁.1.le hmI.1 (hmI.2.trans_lt ht₂.2)
  have hrI : r ∈ Icc t₁ t₂ := ⟨hr'.1.le, hr'.2.le.trans hmI.2⟩
  obtain ⟨z, h1, h2, h3, h4, h5⟩ := hτa r hrI
  have h6 : z = w := pt_inj (h2.symm.trans hrw.symm)
  have h7 : 0 < (f z).im := C₀.up ⟨h6 ▸ hw, by rw [mem_ball_zero_iff]; exact h1.2⟩
  have h8 := τm.monotoneOn ⟨le_rfl, ht₂.1.le⟩ hrI hr'.1.le
  have h9 := τm.monotoneOn hrI (show m ∈ Icc t₁ t₂ from ⟨hmI.1.le, hmI.2⟩) hr'.2.le
  rw [τ0] at h8
  obtain ⟨b1, b2⟩ := hy (τ r) ⟨h8, h9.trans hm.le⟩
  have h10 := V.rcn.inj h3 (real_mem_rim ⟨b1.1.le, b1.2.le⟩ V.rcn.pos) (h5.trans b2.symm)
  rw [pt_inj h10] at h7
  simp at h7

end IGBlueprint.Lib.N53_1Fin
