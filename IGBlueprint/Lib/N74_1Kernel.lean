import IGBlueprint.Lib.N74_1Scale
import QuantumZipper.Proofs.Complex.KernelTheorem
import QuantumZipper.Proofs.Complex.KoebeCovering

/-!
# Node 74.1: kernel convergence of normalized exterior maps

For compact sets `K k ∋ 0` whose sphere complement is connected, with normalized exterior maps
`F k` (`reciprocalDisk (K k) (s k) (F k)`), convergence of `K k` to `K₀` in the sense of
Carathéodory's kernel (no part of `K k` stays near a point off `K₀`, every point of `K₀` is a
limit of points of `K k`) gives

* `recip_tendsto`: the reciprocal charts `recip (F k)` converge locally uniformly on `D` to
  `recip F₀`, and the log capacities converge, `s k → s₀`.

The image of `recip F` is the complement of the reciprocal set `Kinv K` (`image_recip`), and
Leo's `QuantumZipper.CA.Kernel.caratheodory_kernel_theorem` applies with `w₀ = 0`.
Further:

* `exp_le_of_subset`, `subset_closedBall`: size of a hull from its log capacity (Schwarz, Koebe
  covering); for traces `exp_le_of_trace_subset`, `trace_subset`, `exists_far`.
* `mem_of_norm_eq_one`: boundary values of an exterior map lie on the hull.
* `image_side`: an arc of the unit circle from the seed access to the tip access is mapped
  onto the whole trace; `exists_far_side`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N74_1Kernel

open IGBlueprint IGBlueprint.Lib.N74_1Ray

/-- The reciprocal set `{w ≠ 0 | w⁻¹ ∈ K}`. -/
def Kinv (K : Set ℂ) : Set ℂ := {w | w ≠ 0 ∧ w⁻¹ ∈ K}

theorem isClosed_Kinv {K : Set ℂ} (hK : IsCompact K) : IsClosed (Kinv K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨R, hR, hKR⟩ : ∃ R > 0, K ⊆ closedBall 0 R := by
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hKR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  by_cases hw0 : w = 0
  · subst hw0
    refine Filter.mem_of_superset (ball_mem_nhds 0 (inv_pos.2 hR)) fun v hv ⟨hv0, hvK⟩ => ?_
    have h1 := mem_closedBall_zero_iff.1 (hKR hvK)
    have h2 : ‖v‖ < R⁻¹ := mem_ball_zero_iff.1 hv
    rw [norm_inv] at h1
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have := (lt_inv_comm₀ hvpos hR).1 h2
    linarith
  · have hwK : w⁻¹ ∉ K := fun h => hw ⟨hw0, h⟩
    have hc : ContinuousAt (fun v : ℂ => v⁻¹) w := continuousAt_inv₀ hw0
    have hn : Kᶜ ∈ 𝓝 w⁻¹ := hK.isClosed.isOpen_compl.mem_nhds hwK
    filter_upwards [hc.preimage_mem_nhds hn] with v hv ⟨_, hvK⟩
    exact hv hvK

theorem interior_Kinv {K : Set ℂ} (hint : interior K = ∅) : interior (Kinv K) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨r, hr, hrw⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  have hwK := interior_subset hw
  have hV : IsOpen ({0}ᶜ ∩ (fun v : ℂ => v⁻¹) ⁻¹' ball w r) :=
    continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton isOpen_ball
  have hsub : {0}ᶜ ∩ (fun v : ℂ => v⁻¹) ⁻¹' ball w r ⊆ K := by
    rintro z ⟨_, hz⟩
    have := (interior_subset (hrw hz) : z⁻¹ ∈ Kinv K).2
    rwa [inv_inv] at this
  have hmem : w⁻¹ ∈ {0}ᶜ ∩ (fun v : ℂ => v⁻¹) ⁻¹' ball w r :=
    ⟨inv_ne_zero hwK.1, by simp only [mem_preimage, inv_inv]; exact mem_ball_self hr⟩
  have := interior_maximal hsub hV hmem
  rw [hint] at this
  exact this

/-- The image of the reciprocal chart is the complement of the reciprocal set. -/
theorem image_recip {K : Set ℂ} {s : ℝ} {F : SphereMap} (hF : reciprocalDisk K s F)
    (hU : unboundedComp K = (pt '' K)ᶜ) : recip F '' D = (Kinv K)ᶜ := by
  have himg : F '' disc = (pt '' K)ᶜ := by rw [← hU]; exact hF.1.1.2.2.1.image_eq
  have h1 : recip F '' D = (fun y => (value y)⁻¹) '' (F '' disc) := by
    rw [image_image, disc, image_image]
    exact image_congr fun z _ => recip_apply F z
  rw [h1, himg]
  ext v
  simp only [mem_image, mem_compl_iff, Kinv, mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨y, hy, rfl⟩ hv0
    induction y using OnePoint.rec with
    | infty => exact absurd (show (value pole)⁻¹ = 0 by show (0 : ℂ)⁻¹ = 0; exact inv_zero) hv0
    | coe w =>
      show (value (pt w))⁻¹⁻¹ ∉ K
      rw [inv_inv]
      exact fun hw => hy ⟨w, hw, rfl⟩
  · intro hv
    by_cases hv0 : v = 0
    · refine ⟨pole, fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz, ?_⟩
      rw [hv0]
      show (0 : ℂ)⁻¹ = 0
      exact inv_zero
    · refine ⟨pt v⁻¹, fun ⟨z, hz, hzv⟩ => hv hv0 ?_, ?_⟩
      · rwa [← OnePoint.coe_injective hzv]
      · show (v⁻¹)⁻¹ = v
        exact inv_inv v

theorem subset_frontier {F : Set ℂ} (hF : IsClosed F) (hint : interior F = ∅) :
    F ⊆ frontier Fᶜ := by
  rw [frontier_compl, frontier, hint, sdiff_empty, hF.closure_eq]

/-- **Kernel convergence of normalized exterior maps.** -/
theorem recip_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} {s : ℕ → ℝ} {s₀ : ℝ}
    {F : ℕ → SphereMap} {F₀ : SphereMap}
    (hF : ∀ k, reciprocalDisk (K k) (s k) (F k)) (hF₀ : reciprocalDisk K₀ s₀ F₀)
    (h0 : ∀ k, (0 : ℂ) ∈ K k) (h00 : (0 : ℂ) ∈ K₀) (hK₀ : IsCompact K₀)
    (hU : ∀ k, unboundedComp (K k) = (pt '' K k)ᶜ) (hU₀ : unboundedComp K₀ = (pt '' K₀)ᶜ)
    (hcK : ∀ k, IsClosed (K k)) (hint : ∀ k, interior (K k) = ∅)
    (hnt : ∀ k, ∃ z ∈ K k, z ≠ 0) (hnt₀ : ∃ z ∈ K₀, z ≠ 0)
    (hR : ∃ R > 0, ∀ k, K k ⊆ closedBall 0 R)
    (hup : ∀ z ∉ K₀, ∃ r > 0, ∀ᶠ k in atTop, Disjoint (ball z r) (K k))
    (hlow : ∀ z ∈ K₀, ∃ u : ℕ → ℂ, (∀ k, u k ∈ K k) ∧ Tendsto u atTop (𝓝 z)) :
    TendstoLocallyUniformlyOn (fun k => recip (F k)) (recip F₀) atTop D ∧
      Tendsto s atTop (𝓝 s₀) := by
  have hD0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set G : ℕ → Set ℂ := fun k => (Kinv (K k))ᶜ with hG
  set G₀ : Set ℂ := (Kinv K₀)ᶜ with hG₀
  have him : ∀ k, recip (F k) '' D = G k := fun k => image_recip (hF k) (hU k)
  have him₀ : recip F₀ '' D = G₀ := image_recip hF₀ hU₀
  have hpos : ∀ {K' : Set ℂ} {s' : ℝ} {F' : SphereMap}, reciprocalDisk K' s' F' →
      0 < deriv (recip F') 0 := fun h => by
    rw [show deriv (recip _) 0 = _ from h.2.2]
    exact Complex.zero_lt_real.2 (Real.exp_pos _)
  have hcl₀ : IsClosed (Kinv K₀) := isClosed_Kinv hK₀
  -- kernel convergence
  have hker : QuantumZipper.CA.Kernel.KernelConvergesTo G G₀ 0 := by
    refine ⟨Or.inr ⟨hcl₀.isOpen_compl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← him₀]
      exact (isConnected_ball one_pos).image _ (differentiableOn_recip hF₀ h00).continuousOn
    · obtain ⟨z, hz, hz0⟩ := hnt₀
      intro h
      have : z⁻¹ ∈ G₀ := h ▸ mem_univ _
      exact this ⟨inv_ne_zero hz0, by rw [inv_inv]; exact hz⟩
    · exact fun h => h.1 rfl
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        obtain ⟨R, hR0, hKR⟩ := hR
        refine ⟨ball 0 R⁻¹, ball_mem_nhds 0 (inv_pos.2 hR0), Eventually.of_forall fun k v hv => ?_⟩
        rintro ⟨hv0, hvK⟩
        have h1 := mem_closedBall_zero_iff.1 (hKR k hvK)
        have h2 : ‖v‖ < R⁻¹ := mem_ball_zero_iff.1 hv
        rw [norm_inv] at h1
        have := (lt_inv_comm₀ (norm_pos_iff.2 hv0) hR0).1 h2
        linarith
      · have hwK : w⁻¹ ∉ K₀ := fun h => hw ⟨hw0, h⟩
        obtain ⟨r, hr, hev⟩ := hup _ hwK
        have hc : ContinuousAt (fun v : ℂ => v⁻¹) w := continuousAt_inv₀ hw0
        refine ⟨(fun v : ℂ => v⁻¹) ⁻¹' ball w⁻¹ r, hc.preimage_mem_nhds (ball_mem_nhds _ hr), ?_⟩
        filter_upwards [hev] with k hk v hv ⟨_, hvK⟩
        exact hk.notMem_of_mem_left hv hvK
    · intro w hw
      have hwK : w ∈ Kinv K₀ := by
        have : frontier G₀ ⊆ Kinv K₀ := by
          rw [hG₀, frontier_compl]
          exact hcl₀.frontier_subset
        exact this hw
      obtain ⟨u, huK, hu⟩ := hlow _ hwK.2
      have hev : ∀ᶠ k in atTop, u k ≠ 0 :=
        hu.eventually (isOpen_compl_singleton.mem_nhds (inv_ne_zero hwK.1))
      classical
      let v : ℕ → ℂ := fun k => if u k = 0 then (hnt k).choose⁻¹ else (u k)⁻¹
      refine ⟨v, fun k => ?_, ?_⟩
      · refine subset_frontier (isClosed_Kinv ?_) (interior_Kinv (hint k)) ?_
        · obtain ⟨R, -, hKR⟩ := hR
          exact (isCompact_closedBall 0 R).of_isClosed_subset (hcK k) (hKR k)
        · by_cases hk : u k = 0
          · simp only [v, hk, ↓reduceIte]
            exact ⟨inv_ne_zero (hnt k).choose_spec.2, by rw [inv_inv]; exact (hnt k).choose_spec.1⟩
          · simp only [v, hk, ↓reduceIte]
            exact ⟨inv_ne_zero hk, by rw [inv_inv]; exact huK k⟩
      · have h1 : Tendsto (fun k => (u k)⁻¹) atTop (𝓝 w⁻¹⁻¹) :=
          hu.inv₀ (inv_ne_zero hwK.1)
        rw [inv_inv] at h1
        refine h1.congr' ?_
        filter_upwards [hev] with k hk
        simp only [v, hk, ↓reduceIte]
  have hT := QuantumZipper.CA.Kernel.caratheodory_kernel_theorem
    (fun k => differentiableOn_recip (hF k) (h0 k)) (fun k => injOn_recip (hF k) (h0 k)) him
    (fun k => recip_zero (hF k)) (fun k => hpos (hF k))
    (differentiableOn_recip hF₀ h00) (injOn_recip hF₀ h00) him₀ (recip_zero hF₀) (hpos hF₀) hker
  refine ⟨hT, ?_⟩
  have hd := (hT.deriv (Eventually.of_forall fun k => differentiableOn_recip (hF k) (h0 k))
    isOpen_ball).tendsto_at hD0
  have he : Tendsto (fun k => Real.exp (-s k)) atTop (𝓝 (Real.exp (-s₀))) := by
    have h1 : (fun k => (deriv ∘ fun k => recip (F k)) k 0) = fun k => ((Real.exp (-s k) : ℝ) : ℂ) :=
      funext fun k => (hF k).2.2
    rw [h1, show deriv (recip F₀) 0 = _ from hF₀.2.2] at hd
    have := (Complex.continuous_re.tendsto _).comp hd
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  have hl := ((Real.continuousAt_log (Real.exp_pos (-s₀)).ne').tendsto.comp he).neg
  simpa [Function.comp_def, Real.log_exp] using hl

/-! ### Size of a hull from its capacity -/

/-- A disc around `0` inside the image of the reciprocal chart has radius at most `exp (-s)`
(Schwarz's lemma for the inverse chart). -/
theorem radius_le {K : Set ℂ} {s : ℝ} {F : SphereMap} (hF : reciprocalDisk K s F)
    (h0 : (0 : ℂ) ∈ K) {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball 0 ρ ⊆ recip F '' D) :
    ρ ≤ Real.exp (-s) := by
  have hD : IsOpen D := isOpen_ball
  have hd := differentiableOn_recip hF h0
  have hi := injOn_recip hF h0
  set E := QuantumZipper.CA.univalentOPH hD hd hi with hE
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set g : ℂ → ℂ := fun z => (ρ : ℂ) * z with hg
  have hgD : ∀ z ∈ D, g z ∈ recip F '' D := fun z hz => hsub (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z])
  set φ : ℂ → ℂ := fun z => E.symm (g z) with hφ
  have hφD : MapsTo φ D D := fun z hz => E.map_target (hgD z hz)
  have hgd : DifferentiableOn ℂ g D := (differentiable_id.const_mul _).differentiableOn
  have hφd : DifferentiableOn ℂ φ D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hd hi).comp hgd hgD
  have hφ0 : φ 0 = 0 := by
    show E.symm (g 0) = 0
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hD hd hi h0D
    rw [recip_zero hF] at h
    rw [show g 0 = 0 by simp [g]]
    exact h
  have hcomp : ∀ z ∈ D, recip F (φ z) = g z := fun z hz =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hD hd hi (hgD z hz)
  have hev : g =ᶠ[𝓝 0] recip F ∘ φ := by
    filter_upwards [hD.mem_nhds h0D] with z hz
    exact (hcomp z hz).symm
  have hdφ : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hD.mem_nhds h0D)
  have hd2 : DifferentiableAt ℂ (recip F) (φ 0) := by
    rw [hφ0]
    exact hd.differentiableAt (hD.mem_nhds h0D)
  have hch : deriv g 0 = deriv (recip F) 0 * deriv φ 0 := by
    rw [hev.deriv_eq, deriv_comp 0 hd2 hdφ, hφ0]
  have hg' : deriv g 0 = (ρ : ℂ) := by
    simp only [g]
    rw [deriv_const_mul_field', deriv_id'']
    simp
  rw [hg', show deriv (recip F) 0 = _ from hF.2.2] at hch
  have hsch : ‖deriv φ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hφd (fun z hz => ?_) one_pos
    rw [hφ0]
    exact ball_subset_closedBall (hφD hz)
  have := congrArg norm hch
  rw [Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at this
  rw [this]
  calc Real.exp (-s) * ‖deriv φ 0‖ ≤ Real.exp (-s) * 1 :=
        mul_le_mul_of_nonneg_left hsch (Real.exp_pos _).le
    _ = Real.exp (-s) := mul_one _

/-- **Lower size bound.** A hull of log capacity `s` inside `closedBall 0 r` has `exp s ≤ r`. -/
theorem exp_le_of_subset {K : Set ℂ} {s : ℝ} {F : SphereMap} (hF : reciprocalDisk K s F)
    (h0 : (0 : ℂ) ∈ K) (hU : unboundedComp K = (pt '' K)ᶜ) {r : ℝ} (hr : 0 < r)
    (hKr : K ⊆ closedBall 0 r) : Real.exp s ≤ r := by
  have hsub : ball 0 r⁻¹ ⊆ recip F '' D := by
    rw [image_recip hF hU]
    rintro v hv ⟨hv0, hvK⟩
    have h1 := mem_closedBall_zero_iff.1 (hKr hvK)
    have h2 : ‖v‖ < r⁻¹ := mem_ball_zero_iff.1 hv
    rw [norm_inv] at h1
    have := (lt_inv_comm₀ (norm_pos_iff.2 hv0) hr).1 h2
    linarith
  have h := radius_le hF h0 (inv_pos.2 hr) hsub
  rw [Real.exp_neg] at h
  exact (inv_le_inv₀ hr (Real.exp_pos s)).1 h

/-- **Upper size bound** (Koebe covering, constant `1/48`). -/
theorem subset_closedBall {K : Set ℂ} {s : ℝ} {F : SphereMap} (hF : reciprocalDisk K s F)
    (h0 : (0 : ℂ) ∈ K) (hU : unboundedComp K = (pt '' K)ᶜ) :
    K ⊆ closedBall 0 (Real.exp s / QuantumZipper.CA.Koebe.koebeCovConst) := by
  have hc := QuantumZipper.CA.Koebe.koebeCovConst_pos
  have hcov := QuantumZipper.CA.Koebe.ball_subset_image_koebe (differentiableOn_recip hF h0)
    (injOn_recip hF h0)
  rw [recip_zero hF, show deriv (recip F) 0 = _ from hF.2.2, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_one,
    show ball (0 : ℂ) 1 = D from rfl, image_recip hF hU] at hcov
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]
    positivity
  have hzi : z⁻¹ ∈ Kinv K := ⟨inv_ne_zero hz0, by rw [inv_inv]; exact hz⟩
  have hn : ¬ ‖z⁻¹‖ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-s) := fun h =>
    hcov (mem_ball_zero_iff.2 h) hzi
  push Not at hn
  rw [norm_inv, Real.exp_neg] at hn
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [le_div_iff₀ hc]
  have h1 := (le_inv_comm₀ (by positivity) hzp).1 hn
  rw [mul_inv, inv_inv] at h1
  calc ‖z‖ * QuantumZipper.CA.Koebe.koebeCovConst
      ≤ (QuantumZipper.CA.Koebe.koebeCovConst⁻¹ * Real.exp s) *
          QuantumZipper.CA.Koebe.koebeCovConst := mul_le_mul_of_nonneg_right h1 hc.le
    _ = Real.exp s := by field_simp

/-! ### The traces of a simple transient ray -/

/-- An injective arc has empty interior. -/
theorem interior_arc_eq_empty {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hinj : InjOn g (Icc 0 1)) : interior (g '' Icc 0 1) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨r, hr, hrz⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨τ, hτ, rfl⟩ := interior_subset hz
  -- a parameter inside `(0,1)` whose image stays in the ball
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg τ hτ) r hr
  set σ : ℝ := if τ ≤ 1/2 then τ + min (δ/2) (1/4) else τ - min (δ/2) (1/4) with hσ
  have hm0 : 0 < min (δ/2) (1/4) := lt_min (by linarith) (by norm_num)
  have hm1 : min (δ/2) (1/4) ≤ δ/2 := min_le_left _ _
  have hm2 : min (δ/2) (1/4) ≤ 1/4 := min_le_right _ _
  have hσ01 : 0 < σ ∧ σ < 1 := by
    by_cases h : τ ≤ 1/2
    · simp only [hσ, h, ↓reduceIte]
      constructor <;> linarith [hτ.1]
    · simp only [hσ, h, ↓reduceIte]
      push Not at h
      constructor <;> linarith [hτ.2]
  have hστ : dist σ τ < δ := by
    rw [Real.dist_eq]
    by_cases h : τ ≤ 1/2
    · simp only [hσ, h, ↓reduceIte]
      rw [abs_lt]
      constructor <;> linarith
    · simp only [hσ, h, ↓reduceIte]
      rw [abs_lt]
      constructor <;> linarith
  have hgσ : dist (g σ) (g τ) < r := hδg ⟨hσ01.1.le, hσ01.2.le⟩ hστ
  have hball : ball (g σ) (r - dist (g σ) (g τ)) ⊆ g '' Icc 0 1 := fun w hw =>
    interior_subset (hrz (ball_subset_ball' (by linarith) hw))
  exact N74_1Ray.not_ball_subset_arc hg hinj hσ01.1 hσ01.2 (by linarith) hball

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

omit ht hs in
theorem isCompact_trace (u : ℝ) : IsCompact (e.trace u) := by
  rw [← image_arcFun e u]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_arcFun hg u)

theorem interior_trace (u : ℝ) : interior (e.trace u) = ∅ := by
  rw [← image_arcFun e u]
  exact interior_arc_eq_empty (continuousOn_arcFun hg u) (injOn_arcFun hg ht hs u)

theorem unboundedComp_trace (u : ℝ) : unboundedComp (e.trace u) = (pt '' e.trace u)ᶜ :=
  domain_eq hg ht hs u

/-- **Size of a trace, from below**: `exp u ≤ r` when the trace at cut `u` lies in `closedBall 0 r`. -/
theorem exp_le_of_trace_subset (u : ℝ) {r : ℝ} (hr : 0 < r) (hK : e.trace u ⊆ closedBall 0 r) :
    Real.exp u ≤ r :=
  exp_le_of_subset (N74_1Scale.inv_spec hg u).1 (zero_mem_trace e u)
    (unboundedComp_trace hg ht hs u) hr hK

/-- **Size of a trace, from above** (Koebe covering). -/
theorem trace_subset (u : ℝ) :
    e.trace u ⊆ closedBall 0 (Real.exp u / QuantumZipper.CA.Koebe.koebeCovConst) :=
  subset_closedBall (N74_1Scale.inv_spec hg u).1 (zero_mem_trace e u)
    (unboundedComp_trace hg ht hs u)

/-- The trace at cut `u` reaches out to distance `exp u`. -/
theorem exists_far (u : ℝ) : ∃ z ∈ e.trace u, Real.exp u ≤ ‖z‖ := by
  by_contra h
  push Not at h
  obtain ⟨z, hz, hmax⟩ := (isCompact_trace hg u).exists_isMaxOn
    ⟨0, zero_mem_trace e u⟩ continuous_norm.continuousOn
  have hz0 : 0 < Real.exp u := Real.exp_pos u
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · -- the trace is `{0}`: impossible, since `exp u ≤ r` for every `r > 0`
    have hsub : e.trace u ⊆ closedBall 0 (Real.exp u / 2) := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have := hmax hw
      simp only [mem_ofPred_eq] at this
      rw [← h0] at this
      linarith
    have := exp_le_of_trace_subset hg ht hs u (by positivity) hsub
    linarith
  · have hsub : e.trace u ⊆ closedBall 0 ‖z‖ := fun w hw => by
      rw [mem_closedBall_zero_iff]
      exact hmax hw
    have := exp_le_of_trace_subset hg ht hs u h0 hsub
    linarith [h z hz]

end Ray

/-! ### Boundary values of an exterior map -/

theorem continuousAt_invValue {y : Sph} (hy : y ≠ pt 0) :
    ContinuousAt (fun y : Sph => (value y)⁻¹) y := by
  induction y using OnePoint.rec with
  | infty =>
    show Tendsto _ (𝓝 (OnePoint.infty : Sph)) _
    rw [OnePoint.nhds_infty_eq]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_map'_iff, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h1 : (fun y : Sph => (value y)⁻¹) ∘ ((↑) : ℂ → Sph) = fun w => w⁻¹ := rfl
      have h2 : (value (OnePoint.infty : Sph))⁻¹ = 0 := inv_zero
      rw [h1]
      show Tendsto (fun w : ℂ => w⁻¹) _ (𝓝 (value (OnePoint.infty : Sph))⁻¹)
      rw [h2]
      exact tendsto_inv₀_cobounded
    · exact tendsto_pure_nhds _ _
  | coe w =>
    have hw : w ≠ 0 := fun h => hy (by rw [h]; rfl)
    have hv : ContinuousAt value ((w : OnePoint ℂ)) := by
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact hv.inv₀ hw

section Boundary

variable {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K)
  (hU : unboundedComp K = (pt '' K)ᶜ)
include hf hK hU

/-- **Boundary values lie on the hull.** -/
theorem mem_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : f (pt ζ) ∈ pt '' K := by
  by_contra hy
  have hyU : f (pt ζ) ∈ unboundedComp K := by rw [hU]; exact hy
  have hy0 : f (pt ζ) ≠ pt 0 := fun h => pt_zero_notMem_unboundedComp hK (h ▸ hyU)
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀e⟩ := hf.1.1.2.2.1.surjOn hyU
  have hD : IsOpen D := isOpen_ball
  have hd := differentiableOn_recip hf hK
  have hi := injOn_recip hf hK
  have hn₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  set r : ℝ := (1 - ‖z₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hWD : ball z₀ r ⊆ D := fun z hz => by
    rw [mem_ball] at hz
    show z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z z₀
    rw [← dist_eq_norm] at this
    linarith
  have hO : IsOpen (recip f '' ball z₀ r) :=
    QuantumZipper.CA.isOpen_image_of_injOn hD hd hi isOpen_ball hWD
  have hw : recip f ζ ∈ recip f '' ball z₀ r :=
    ⟨z₀, mem_ball_self hr0, by rw [recip_apply, recip_apply, hz₀e]⟩
  -- continuity of `recip f` at `ζ` within the closed disc
  have hcl : MapsTo pt (closedBall 0 1) (closure disc) := by
    intro z hz
    have : z ∈ closure D := by
      show z ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]; exact hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hc : ContinuousWithinAt (recip f) (closedBall 0 1) ζ := by
    have h1 : ContinuousWithinAt (f ∘ pt) (closedBall 0 1) ζ :=
      (hf.1.2 _ (hcl hζc)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    have h2 := ContinuousAt.comp_continuousWithinAt (g := fun y : Sph => (value y)⁻¹)
      (f := f ∘ pt) (continuousAt_invValue hy0) h1
    refine h2.congr (fun z _ => recip_apply f z) (recip_apply f ζ)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 hc _
    (Metric.isOpen_iff.1 hO _ hw).choose_spec.1
  set ε := (Metric.isOpen_iff.1 hO _ hw).choose with hε
  have hεO := (Metric.isOpen_iff.1 hO _ hw).choose_spec.2
  set t : ℝ := min (min δ r) 1 / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min (lt_min hδ hr0) one_pos)
  have htδ : t < δ := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_left δ r]
  have htr : t < r := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_right δ r]
  have ht1 : t < 1 := by rw [ht]; linarith [min_le_right (min δ r) 1]
  set z : ℂ := ((1 - t : ℝ) : ℂ) * ζ with hz
  have hnz : ‖z‖ = 1 - t := by
    rw [hz, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdz : dist z ζ = t := by
    rw [dist_eq_norm, hz]
    have : ((1 - t : ℝ) : ℂ) * ζ - ζ = -((t : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg ht0.le]
  have hzD : z ∈ D := mem_ball_zero_iff.2 (by rw [hnz]; linarith)
  have hzO : recip f z ∈ recip f '' ball z₀ r :=
    hεO (hδc (mem_closedBall_zero_iff.2 (by rw [hnz]; linarith)) (by rw [hdz]; exact htδ))
  obtain ⟨z', hz', hzz'⟩ := hzO
  have := hi (hWD hz') hzD hzz'
  rw [this, mem_ball] at hz'
  have h3 : dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle _ _ _
  have h5 : dist ζ z = t := by rw [dist_comm]; exact hdz
  have h4 : 1 - ‖z₀‖ ≤ dist ζ z₀ := by
    rw [dist_eq_norm]
    have := norm_sub_norm_le ζ z₀
    rw [hζ] at this
    linarith
  linarith

end Boundary

/-! ### Each side of the trace is the whole trace -/

/-- A preconnected part of an injective arc containing both ends is the whole arc. -/
theorem eq_arc_of_isPreconnected {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hinj : InjOn g (Icc 0 1)) {C : Set ℂ} (hC : C ⊆ g '' Icc 0 1) (hCc : IsPreconnected C)
    (h0 : g 0 ∈ C) (h1 : g 1 ∈ C) : C = g '' Icc 0 1 := by
  refine hC.antisymm ?_
  rintro _ ⟨τ, hτ, rfl⟩
  by_contra hp
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (fun h => hp (h ▸ h0))
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 (fun h => hp (h ▸ h1))
  have hcomp : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsClosed (g '' Icc a b) := fun a b ha hb =>
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc ha hb))).isClosed
  have hsub : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → Icc a b ⊆ Icc (0 : ℝ) 1 := fun a b ha hb =>
    Icc_subset_Icc ha hb
  have hcov : C ⊆ g '' Icc 0 τ ∪ g '' Icc τ 1 := by
    intro z hz
    obtain ⟨σ, hσ, rfl⟩ := hC hz
    rcases le_total σ τ with h | h
    · exact Or.inl ⟨σ, ⟨hσ.1, h⟩, rfl⟩
    · exact Or.inr ⟨σ, ⟨h, hσ.2⟩, rfl⟩
  have hdisj : C ∩ (g '' Icc 0 τ ∩ g '' Icc τ 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hzC, ⟨σ, hσ, rfl⟩, ⟨σ', hσ', hσe⟩⟩
    have := hinj (hsub τ 1 hτ.1 le_rfl hσ') (hsub 0 τ le_rfl hτ.2 hσ) hσe
    have hστ : σ = τ := le_antisymm hσ.2 (this ▸ hσ'.1)
    exact hp (hστ ▸ hzC)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hCc (g '' Icc 0 τ) (g '' Icc τ 1)
    (hcomp 0 τ le_rfl hτ.2) (hcomp τ 1 hτ.1 le_rfl) hcov hdisj with h | h
  · obtain ⟨σ, hσ, hσe⟩ := h h1
    have := hinj (hsub 0 τ le_rfl hτ.2 hσ) ⟨zero_le_one, le_rfl⟩ hσe
    linarith [hσ.2]
  · obtain ⟨σ, hσ, hσe⟩ := h h0
    have := hinj (hsub τ 1 hτ.1 le_rfl hσ) ⟨le_rfl, zero_le_one⟩ hσe
    linarith [hσ.1]

section Side

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- **Each side covers the trace.** A connected arc of the unit circle from the seed access to
the tip access is mapped by `e.inv u` onto the whole trace. -/
theorem image_side (u : ℝ) {I : Set ℂ} (hI : I ⊆ sphere 0 1) (hIc : IsPreconnected I)
    (h1 : seed e u ∈ I) (h2 : cis (e.w u) ∈ I) :
    e.inv u '' (pt '' I) = pt '' e.trace u := by
  have hf := (N74_1Scale.inv_spec hg u).1
  have hK := zero_mem_trace e u
  have hU := unboundedComp_trace hg ht hs u
  have hsub : e.inv u '' (pt '' I) ⊆ pt '' e.trace u := by
    rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
    exact mem_of_norm_eq_one hf hK hU (mem_sphere_zero_iff_norm.1 (hI hζ))
  -- continuity on the closed disc
  have hcl : pt '' I ⊆ closure disc := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ closure D := by
      show z ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall (hI hz)
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
  have hpc : IsPreconnected (e.inv u '' (pt '' I)) :=
    (hIc.image _ OnePoint.continuous_coe.continuousOn).image _ (hf.1.2.mono hcl)
  set C : Set ℂ := pt ⁻¹' (e.inv u '' (pt '' I)) with hC
  have hCimg : pt '' C = e.inv u '' (pt '' I) := by
    rw [hC, image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
  have hCc : IsPreconnected C := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    show IsPreconnected (pt '' C)
    rw [hCimg]
    exact hpc
  have hCK : C ⊆ e.trace u := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hsub hz
    rwa [← OnePoint.coe_injective hwz]
  have hseed : (0 : ℂ) ∈ C := by
    show pt 0 ∈ e.inv u '' (pt '' I)
    rw [← (seed_spec hg ht hs u).2]
    exact mem_image_of_mem _ (mem_image_of_mem _ h1)
  have htip : e.η u ∈ C := by
    show pt (e.η u) ∈ e.inv u '' (pt '' I)
    rw [← (atTip_of_generated hg u).2]
    exact mem_image_of_mem _ (mem_image_of_mem _ h2)
  have ha0 : arcFun e u 0 = 0 := by simp [arcFun]
  have ha1 : arcFun e u 1 = e.η u := by simp [arcFun]
  have := eq_arc_of_isPreconnected (continuousOn_arcFun hg u) (injOn_arcFun hg ht hs u)
    (by rw [image_arcFun]; exact hCK) hCc (by rw [ha0]; exact hseed) (by rw [ha1]; exact htip)
  rw [image_arcFun] at this
  rw [← hCimg, this]

/-- **A side reaches far out**: some point of the side is mapped to distance at least `exp u`. -/
theorem exists_far_side (u : ℝ) {I : Set ℂ} (hI : I ⊆ sphere 0 1) (hIc : IsPreconnected I)
    (h1 : seed e u ∈ I) (h2 : cis (e.w u) ∈ I) :
    ∃ ζ ∈ I, ∃ z : ℂ, e.inv u (pt ζ) = pt z ∧ Real.exp u ≤ ‖z‖ := by
  obtain ⟨z, hz, hzn⟩ := exists_far hg ht hs u
  have : pt z ∈ e.inv u '' (pt '' I) := by
    rw [image_side hg ht hs u hI hIc h1 h2]
    exact mem_image_of_mem _ hz
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, hζz⟩ := this
  exact ⟨ζ, hζ, z, hζz, hzn⟩

end Side

end IGBlueprint.Lib.N74_1Kernel
