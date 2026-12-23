import IGBlueprint.Lib.N12_1FinNear
import IGBlueprint.Lib.N9_3FinJoin
import IGBlueprint.Lib.N4_5U

/-!
# Node 12.1: charts which agree near the root up to a symmetric map

`LC f f'`: near the root `f = f' ∘ Q` for a symmetric local map `Q`. `lc_of_regions`: two charts of
regions which agree near a common boundary point are related in this way (Schwarz reflection).
`LC.near`: such charts carry sets which correspond under `Q` to sets which agree near the image of the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N5_2Fin (Sym)

/-- The charts agree near the root up to a symmetric local map. -/
def LC (f f' : SphereMap) : Prop :=
  ∃ R Q, Sym R Q ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → f (pt z) = f' (pt (Q z))

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := N17_2Chart.mem_half

theorem closure_ball_half {z : ℂ} (hz : 0 ≤ z.im) {ρ : ℝ} (hρ : ‖z‖ < ρ) :
    pt z ∈ closure (pt '' {w : ℂ | 0 < w.im ∧ ‖w‖ < ρ}) := by
  refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
  have h1 : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  have h2 : ∀ᶠ w in 𝓝 z, ‖w‖ < ρ := (continuous_norm.tendsto z).eventually (gt_mem_nhds hρ)
  filter_upwards [h1.eventually h2, self_mem_nhdsWithin] with t ht ht0
  refine ⟨?_, ht⟩
  have : 0 < t := ht0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero]
  linarith

/-- A solution of `F' ∘ ψ = F` is holomorphic. -/
theorem hasDerivAt_lift {F F' ψ : ℂ → ℂ} {z a b : ℂ} (h1 : HasStrictDerivAt F' a (ψ z)) (ha : a ≠ 0)
    (h2 : HasDerivAt F b z) (hc : ContinuousAt ψ z) (he : ∀ᶠ w in 𝓝 z, F' (ψ w) = F w) :
    HasDerivAt ψ (a⁻¹ * b) z := by
  have e0 : F' (ψ z) = F z := he.self_of_nhds
  have h3 := (h1.to_localInverse ha).hasDerivAt
  rw [e0] at h3
  refine (h3.comp z h2).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (h1.eventually_left_inverse ha), he] with w h4 h5
  show ψ w = h1.localInverse F' a (ψ z) ha (F w)
  rw [← h5, h4]

theorem cht_diffAt {f : SphereMap} (hf : Cht f) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (localCoord f) z :=
  hf.diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

theorem cht_strict {f : SphereMap} (hf : Cht f) {z : ℂ} (hz : 0 < z.im) :
    HasStrictDerivAt (localCoord f) (deriv (localCoord f) z) z ∧ deriv (localCoord f) z ≠ 0 := by
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  exact ⟨((hf.diff.analyticOnNhd ho) z hz).hasStrictDerivAt,
    QuantumZipper.CA.deriv_ne_zero_of_injOn ho hf.diff hf.injH hz⟩

/-- **Charts of regions which agree near a boundary point.** -/
theorem lc_of_regions {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h0 : f (pt 0) = f' (pt 0))
    {r : ℝ} (hr : 0 < r) (h1 : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → f (pt z) ∈ f' '' half)
    (h2 : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → f' (pt z) ∈ f '' half) : LC f f' := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set K' := f' '' closure half with hK'
  have hKc : IsClosed K' := (hK.image_of_continuousOn hf'.cont).isClosed
  set j := InverseOn f' (closure half) with hj
  have hjc : ContinuousOn j K' := N14_1.continuousOn_inverseOn hK hf'.cont hf'.inj
  have hjs : ∀ q ∈ K', j q ∈ closure half ∧ f' (j q) = q := fun q hq => N14_1.inverseOn_spec hq
  have hsub : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → f (pt z) ∈ K' := fun z hz hzr => by
    have h3 : pt '' {w : ℂ | 0 < w.im ∧ ‖w‖ < r} ⊆ closure half := by
      rintro _ ⟨w, hw, rfl⟩; exact mem_cl.2 hw.1.le
    have h4 := ((hf.cont _ (mem_cl.2 hz)).mono h3).mem_closure_image (closure_ball_half hz hzr)
    refine closure_minimal ?_ hKc h4
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact image_mono subset_closure (h1 w hw.1 hw.2)
  have h0m : pt 0 ∈ closure half := mem_cl.2 le_rfl
  have hj0 : j (f (pt 0)) = pt 0 := by
    rw [h0]
    obtain ⟨a, b⟩ := hjs _ ⟨_, h0m, rfl⟩
    exact hf'.inj a h0m b
  set S : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ ball 0 r with hS
  have hSm : ∀ z ∈ S, pt z ∈ closure half ∧ f (pt z) ∈ K' := fun z hz =>
    ⟨mem_cl.2 hz.1, hsub z hz.1 (mem_ball_zero_iff.1 hz.2)⟩
  have hφ : ContinuousOn (fun z => j (f (pt z))) S :=
    hjc.comp (hf.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => (hSm z hz).1)
      fun z hz => (hSm z hz).2
  have h0S : (0 : ℂ) ∈ S := ⟨(le_rfl : (0 : ℝ) ≤ 0), mem_ball_self hr⟩
  obtain ⟨ρ, hρ, hρr, hsm⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ →
      j (f (pt z)) ∈ pt '' ball (0 : ℂ) r := by
    have h5 : ∀ᶠ z in 𝓝[S] (0 : ℂ), j (f (pt z)) ∈ pt '' ball (0 : ℂ) r := by
      have h6 := (hφ 0 h0S).tendsto
      rw [hj0] at h6
      exact h6.eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩)
    obtain ⟨ε, hε, h7⟩ := Metric.mem_nhdsWithin_iff.1 h5
    refine ⟨min ε r, lt_min hε hr, min_le_right _ _, fun z hz hzr => h7 ⟨?_, hz, ?_⟩⟩
    · exact mem_ball_zero_iff.2 (hzr.trans_le (min_le_left _ _))
    · exact mem_ball_zero_iff.2 (hzr.trans_le (min_le_right _ _))
  set ψ : ℂ → ℂ := fun z => value (j (f (pt z))) with hψ
  have hψe : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ → pt (ψ z) = j (f (pt z)) ∧ ‖ψ z‖ < r := fun z hz hzr => by
    obtain ⟨w, hw, he⟩ := hsm z hz hzr
    have : ψ z = w := by show value (j (f (pt z))) = w; rw [← he]; rfl
    rw [this]
    exact ⟨he, mem_ball_zero_iff.1 hw⟩
  have hfe : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ → f' (pt (ψ z)) = f (pt z) ∧ 0 ≤ (ψ z).im := fun z hz hzr => by
    obtain ⟨a, b⟩ := hjs _ (hsub z hz (hzr.trans_le hρr))
    rw [← (hψe z hz hzr).1] at a b
    exact ⟨b, mem_cl.1 a⟩
  have hup : ∀ z : ℂ, 0 < z.im → ‖z‖ < ρ → 0 < (ψ z).im := fun z hz hzr => by
    obtain ⟨a, b⟩ := hfe z hz.le hzr
    obtain ⟨p, hp, he⟩ := h1 z hz (hzr.trans_le hρr)
    have h5 := hf'.inj (subset_closure hp) (mem_cl.2 b) (he.trans a.symm)
    exact mem_half.1 (h5 ▸ hp)
  have hreal : ∀ z ∈ ball (0 : ℂ) ρ, z.im = 0 → (ψ z).im = 0 := fun z hz hz0 => by
    have hzr := mem_ball_zero_iff.1 hz
    obtain ⟨a, b⟩ := hfe z hz0.ge hzr
    by_contra hn
    obtain ⟨p, hp, he⟩ := h2 (ψ z) (lt_of_le_of_ne b (Ne.symm hn)) (hψe z hz0.ge hzr).2
    have h5 := hf.inj (subset_closure hp) (mem_cl.2 hz0.ge) (he.trans a)
    have := mem_half.1 (h5 ▸ hp)
    linarith
  have hcont : ContinuousOn ψ ({z : ℂ | 0 ≤ z.im} ∩ ball 0 ρ) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    refine (hφ.mono (inter_subset_inter_right _ (ball_subset_ball hρr))).congr fun z hz => ?_
    exact (hψe z hz.1 (mem_ball_zero_iff.1 hz.2)).1
  have hHo : IsOpen (QuantumZipper.H ∩ ball (0 : ℂ) ρ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hdiff : DifferentiableOn ℂ ψ (QuantumZipper.H ∩ ball 0 ρ) := fun z hz => by
    have hzi : 0 < z.im := hz.1
    have hzr := mem_ball_zero_iff.1 hz.2
    obtain ⟨a1, a2⟩ := cht_strict hf' (hup z hzi hzr)
    refine (hasDerivAt_lift a1 a2 (cht_diffAt hf hzi).hasDerivAt ?_ ?_).differentiableAt.differentiableWithinAt
    · exact hcont.continuousAt (mem_of_superset (hHo.mem_nhds hz) fun w hw =>
        ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩)
    · filter_upwards [hHo.mem_nhds hz] with w hw
      exact congrArg value (hfe w (le_of_lt (show 0 < w.im from hw.1)) (mem_ball_zero_iff.1 hw.2)).1
  have hinj : InjOn ψ (QuantumZipper.H ∩ ball 0 ρ) := fun z hz w hw he => by
    have hzi : 0 < z.im := hz.1
    have hwi : 0 < w.im := hw.1
    have a := (hfe z hzi.le (mem_ball_zero_iff.1 hz.2)).1
    have b := (hfe w hwi.le (mem_ball_zero_iff.1 hw.2)).1
    exact pt_inj (hf.inj (mem_cl.2 hzi.le) (mem_cl.2 hwi.le) (by rw [← a, ← b, he]))
  obtain ⟨G, g1, g2, g3⟩ := N4_5U.exists_univalent_reflection hdiff hinj
    (fun z hz => hup z hz.1 (mem_ball_zero_iff.1 hz.2)) hcont hreal
  have hGe : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ → G z = ψ z := fun z hz hzr => g3 ⟨hz, mem_ball_zero_iff.2 hzr⟩
  refine ⟨ρ, G, ⟨hρ, g1, g2, fun x hx => ?_, fun z hz hzi => ?_, ?_⟩, fun z hz hzr => ?_⟩
  · have hx' : ‖(x : ℂ)‖ < ρ := by simpa using hx
    rw [hGe _ (by simp) hx']
    exact hreal _ (mem_ball_zero_iff.2 hx') (by simp)
  · rw [hGe z hzi.le (mem_ball_zero_iff.1 hz)]
    exact hup z hzi (mem_ball_zero_iff.1 hz)
  · rw [hGe 0 le_rfl (by simpa using hρ)]
    show value (j (f (pt 0))) = 0
    rw [hj0]; rfl
  · rw [hGe z hz hzr]
    exact (hfe z hz hzr).1.symm

/-- A symmetric map reaches every point near the root, from the same side. -/
theorem sym_onto {R : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → ∃ z : ℂ, ‖z‖ < r ∧ ‖z‖ < R ∧ Q z = w ∧ (0 ≤ w.im → 0 ≤ z.im) ∧
      (0 < w.im → 0 < z.im) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hQ.pos
  have h1 := ((hQ.diff.analyticOnNhd isOpen_ball) 0 h0).hasStrictDerivAt.map_nhds_eq (hQ.deriv_ne h0)
  rw [hQ.zero] at h1
  have h2 : Q '' ball 0 (min r R) ∈ 𝓝 (0 : ℂ) := by
    rw [← h1]
    exact image_mem_map (ball_mem_nhds _ (lt_min hr hQ.pos))
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := h3 (mem_ball_zero_iff.2 hw)
  have hz' := mem_ball_zero_iff.1 hz
  have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz'.trans_le (min_le_right _ _))
  refine ⟨z, hz'.trans_le (min_le_left _ _), hz'.trans_le (min_le_right _ _), he, fun h => ?_, fun h => ?_⟩
  · by_contra hn
    have := hQ.down hzR (not_le.1 hn)
    rw [he] at this
    linarith
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h4 | h4
    · have := hQ.down hzR h4
      rw [he] at this
      linarith
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4)
      have := hQ.real z.re (Sym.mem_ball_real.1 (e ▸ hzR))
      rw [← e, he] at this
      linarith

theorem LC.zero {f f' : SphereMap} (h : LC f f') : f (pt 0) = f' (pt 0) := by
  obtain ⟨R, Q, hQ, he⟩ := h
  have := he 0 le_rfl (by simpa using hQ.pos)
  rwa [hQ.zero] at this

theorem LC.symm {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h : LC f f') : LC f' f := by
  have h0 := h.zero
  obtain ⟨R, Q, hQ, he⟩ := h
  obtain ⟨δ, hδ, h1⟩ := sym_onto hQ hQ.pos
  refine lc_of_regions hf' hf h0.symm (lt_min hδ hQ.pos) (fun w hw hwr => ?_) fun z hz hzr => ?_
  · obtain ⟨z, h2, -, h3, -, h4⟩ := h1 w (hwr.trans_le (min_le_left _ _))
    exact ⟨pt z, mem_half.2 (h4 hw), by rw [he z (h4 hw).le h2, h3]⟩
  · have hzR := hzr.trans_le (min_le_right _ _)
    exact ⟨pt (Q z), mem_half.2 (hQ.up z (mem_ball_zero_iff.2 hzR) hz), (he z hz.le hzR).symm⟩

theorem sym_id : Sym 1 id where
  pos := one_pos
  diff := differentiableOn_id
  inj := injOn_id _
  real x _ := by simp
  up z _ h := h
  zero := rfl

theorem LC.refl (f : SphereMap) : LC f f := ⟨1, id, sym_id, fun _ _ _ => rfl⟩

/-- Points of the image near the image of the root come from points near the root. -/
theorem near_src {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ y in 𝓝 (f (pt 0)), ∀ p ∈ closure half, f p = y → ∃ z : ℂ, p = pt z ∧ 0 ≤ z.im ∧ ‖z‖ < r := by
  have hU : IsOpen (pt '' ball (0 : ℂ) r) := OnePoint.isOpenMap_coe _ isOpen_ball
  have hK : IsCompact (closure half \ pt '' ball (0 : ℂ) r) := (isClosed_closure.sdiff hU).isCompact
  have hK' : IsClosed (f '' (closure half \ pt '' ball (0 : ℂ) r)) :=
    (hK.image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hn : f (pt 0) ∉ f '' (closure half \ pt '' ball (0 : ℂ) r) := by
    rintro ⟨q, hq, he⟩
    exact hq.2 (hi hq.1 (mem_cl.2 le_rfl) he ▸ ⟨0, mem_ball_self hr, rfl⟩)
  filter_upwards [hK'.isOpen_compl.mem_nhds hn] with y hy p hp he
  have : p ∈ pt '' ball (0 : ℂ) r := by
    by_contra h'
    exact hy ⟨p, ⟨hp, h'⟩, he⟩
  obtain ⟨z, hz, rfl⟩ := this
  exact ⟨z, rfl, mem_cl.1 hp, mem_ball_zero_iff.1 hz⟩

/-- **Corresponding sets have images which agree near the image of the root.** -/
theorem lc_near {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') {R : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q)
    (he : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → f (pt z) = f' (pt (Q z))) {A A' : Set Sph} (hA : A ⊆ closure half)
    (hA' : A' ⊆ closure half) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → ‖z‖ < r → (pt z ∈ A ↔ pt (Q z) ∈ A')) :
    Near (f (pt 0)) (f '' A) (f' '' A') := by
  have h0 : f (pt 0) = f' (pt 0) := LC.zero ⟨R, Q, hQ, he⟩
  obtain ⟨δ, hδ, h1⟩ := sym_onto hQ hr
  have h2 := near_src hf.cont hf.inj (lt_min hr hQ.pos)
  have h3 := near_src hf'.cont hf'.inj hδ
  rw [← h0] at h3
  filter_upwards [h2, h3] with y h2 h3
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨z, rfl, hz, hzr⟩ := h2 p (hA hp) hy
    have hzR := hzr.trans_le (min_le_right _ _)
    exact ⟨_, (h z hz hzR (hzr.trans_le (min_le_left _ _))).1 hp, by rw [← he z hz hzR]; exact hy⟩
  · rintro ⟨p, hp, hy⟩
    obtain ⟨w, rfl, hw, hwr⟩ := h3 p (hA' hp) hy
    obtain ⟨z, a1, a2, rfl, a3, -⟩ := h1 w hwr
    exact ⟨pt z, (h z (a3 hw) a2 a1).2 hp, by rw [he z (a3 hw) a2]; exact hy⟩

/-- **Sets whose images agree correspond near the root.** -/
theorem lc_far {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') {R : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q)
    (he : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → f (pt z) = f' (pt (Q z))) {A A' : Set Sph} (hA : A ⊆ closure half)
    (hA' : A' ⊆ closure half) (h : Near (f (pt 0)) (f '' A) (f' '' A')) :
    ∃ r > 0, r ≤ R ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → (pt z ∈ A ↔ pt (Q z) ∈ A') := by
  have h1 : Tendsto (fun z : ℂ => f (pt z)) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) (𝓝 (f (pt 0))) :=
    ((hf.cont _ (mem_cl.2 le_rfl)).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => mem_cl.2 hz).tendsto
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually h)
  refine ⟨min ε R, lt_min hε hQ.pos, min_le_right _ _, fun z hz hzr => ?_⟩
  have h3 : f (pt z) ∈ f '' A ↔ f (pt z) ∈ f' '' A' := h2 ⟨mem_ball_zero_iff.2 (hzr.trans_le (min_le_left _ _)), hz⟩
  have hzR := hzr.trans_le (min_le_right _ _)
  have hQm : pt (Q z) ∈ closure half := mem_cl.2 (hQ.nonneg (mem_ball_zero_iff.2 hzR) hz)
  constructor
  · intro hz'
    obtain ⟨p, hp, e⟩ := h3.1 ⟨_, hz', rfl⟩
    rw [he z hz hzR] at e
    exact hf'.inj (hA' hp) hQm e ▸ hp
  · intro hz'
    obtain ⟨p, hp, e⟩ := h3.2 ⟨_, hz', (he z hz hzR).symm⟩
    exact hf.inj (hA hp) (mem_cl.2 hz) e ▸ hp

end IGBlueprint.Lib.N12_1Fin
