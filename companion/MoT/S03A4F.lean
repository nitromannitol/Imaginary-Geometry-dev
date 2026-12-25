import MoT.Anc3Def

/-!
# A4, part F: charts at a flat edge

"At the boundary use reflection and the oriented frames." A chart which carries the flat edge `I` into the flat edge `J` extends by
reflection to a holomorphic injective function near each point of `I`; its boundary values `g` have a positive derivative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S03A4

open MoT.Anc

variable {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}

/-- The reflection `Ψ` of `ψ` on the disk of radius `ρ` around the edge point `x₀`; the old domain is flat in the disk of radius `r`. -/
structure Refl (ψ : ℂ → ℂ) (V U : Window) (I : Set ℝ) (g : ℝ → ℝ) (x₀ : ℝ) (Ψ : ℂ → ℂ) (ρ r : ℝ) : Prop where
  pos : 0 < ρ
  diff : DifferentiableOn ℂ Ψ (Metric.ball (x₀ : ℂ) ρ)
  dom : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w ∈ points V ↔ 0 < w.im
  eqOn : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, 0 < w.im → Ψ w = ψ w
  up : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, 0 < w.im → 0 < (Ψ w).im
  real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ → x ∈ I ∧ Ψ x = g x
  low : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w.im < 0 → (Ψ w).im < 0
  sym : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, Ψ ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Ψ w)
  old : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, Ψ w ∈ Metric.ball (g x₀ : ℂ) r
  flat : points U ∩ Metric.ball (g x₀ : ℂ) r = Metric.ball (g x₀ : ℂ) r ∩ {z | 0 < z.im}

theorem closure_half {x₀ ρ : ℝ} : QuantumZipper.Hbar ∩ Metric.ball (x₀ : ℂ) ρ ⊆ closure (QuantumZipper.H ∩ Metric.ball (x₀ : ℂ) ρ) := by
  rintro w ⟨h1, h2⟩
  have h1 : 0 ≤ w.im := h1
  have hc : Tendsto (fun t : ℝ => w + t * Complex.I) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + t * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hc.eventually (Metric.isOpen_ball.mem_nhds h2), self_mem_nhdsWithin] with t ht ht0
  refine ⟨?_, ht⟩
  show 0 < (w + t * Complex.I).im
  have : 0 < t := ht0
  simp; linarith

theorem exists_refl (hJ : FlatEdge U J) (h : EdgeChart ψ V U I J g) {x₀ : ℝ} (hx : x₀ ∈ I) : ∃ Ψ ρ r, 0 < r ∧ Refl ψ V U I g x₀ Ψ ρ r := by
  obtain ⟨hψ, ⟨hIo, hI⟩, hlim⟩ := h
  obtain ⟨r₁, hr₁, e₁⟩ := hI x₀ hx
  obtain ⟨r, hr, e₂⟩ := hJ.2 (g x₀) (hlim x₀ hx).1
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 hIo x₀ hx
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.mem_nhdsWithin_iff.1 ((hlim x₀ hx).2 (Metric.ball_mem_nhds _ hr))
  set ρ := min r₁ (min r₂ r₃) with hρ
  have hρ0 : 0 < ρ := lt_min hr₁ (lt_min hr₂ hr₃)
  have b1 : Metric.ball (x₀ : ℂ) ρ ⊆ Metric.ball (x₀ : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have b3 : Metric.ball (x₀ : ℂ) ρ ⊆ Metric.ball (x₀ : ℂ) r₃ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hdom : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w ∈ points V ↔ 0 < w.im := fun w hw => by
    have := Set.ext_iff.1 e₁ w
    simp only [mem_inter_iff, b1 hw, and_true, true_and, mem_ofPred_eq] at this
    exact this
  have hreI : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ → x ∈ I := fun x hx' => hb₂ (by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hx'
    exact Metric.mem_ball.2 (hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  set A := QuantumZipper.H ∩ Metric.ball (x₀ : ℂ) ρ with hA
  have hAV : A ⊆ points V := fun w hw => (hdom w hw.2).2 hw.1
  have hAo : IsOpen A := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have hcA : ∀ w ∈ A, Tendsto ψ (𝓝[A] w) (𝓝 (ψ w)) := fun w hw =>
    ((hψ.diff.differentiableAt (V.isOpen.mem_nhds (hAV hw))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hcR : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ → Tendsto ψ (𝓝[A] (x : ℂ)) (𝓝 (g x : ℂ)) := fun x hx' =>
    (hlim x (hreI x hx')).2.mono_left (nhdsWithin_mono _ hAV)
  have hdich : ∀ w ∈ QuantumZipper.Hbar ∩ Metric.ball (x₀ : ℂ) ρ, w ∈ A ∨ ∃ x : ℝ, w = x := fun w hw => by
    rcases (show 0 ≤ w.im from hw.1).lt_or_eq with h0 | h0
    · exact Or.inl ⟨h0, hw.2⟩
    · exact Or.inr ⟨w.re, Complex.ext (by simp) (by simp [← h0])⟩
  set G := extendFrom A ψ with hG
  have hGA : ∀ w ∈ A, G w = ψ w := fun w hw => extendFrom_eq (subset_closure hw) (hcA w hw)
  have hGR : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ → G x = g x := fun x hx' =>
    extendFrom_eq (closure_half ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, hx'⟩) (hcR x hx')
  have hGc : ContinuousOn G (QuantumZipper.Hbar ∩ Metric.ball (x₀ : ℂ) ρ) := by
    refine continuousOn_extendFrom closure_half fun w hw => ?_
    rcases hdich w hw with h0 | ⟨x, rfl⟩
    · exact ⟨_, hcA w h0⟩
    · exact ⟨_, hcR x hw.2⟩
  have hGd : DifferentiableOn ℂ G A := (hψ.diff.mono hAV).congr hGA
  obtain ⟨Ψ, hΨ, hΨG, hΨc⟩ := QuantumZipper.CA.exists_reflection_extension hGd hGc fun z hz h0 => by
    have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [this] at hz ⊢
    rw [hGR _ hz, Complex.ofReal_im]
  have hup : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, 0 < w.im → Ψ w = ψ w := fun w hw h0 => by
    rw [hΨG ⟨h0.le, hw⟩, hGA w ⟨h0, hw⟩]
  have hold : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, 0 < w.im → ψ w ∈ Metric.ball (g x₀ : ℂ) r ∧ 0 < (ψ w).im := fun w hw h0 => by
    have hwV := (hdom w hw).2 h0
    have h1 := hb₃ ⟨b3 hw, hwV⟩
    have h2 : ψ w ∈ points U ∩ Metric.ball (g x₀ : ℂ) r := ⟨hψ.maps hwV, h1⟩
    rw [e₂] at h2
    exact ⟨h2.1, h2.2⟩
  have hre : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ → Ψ x = g x := fun x hx' => by
    rw [hΨG ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, hx'⟩, hGR x hx']
  have hcb : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, (starRingEnd ℂ) w ∈ Metric.ball (x₀ : ℂ) ρ := fun w hw => QuantumZipper.CA.conj_mem_ball_ofReal hw
  have hlow : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w.im < 0 → Ψ w = (starRingEnd ℂ) (ψ ((starRingEnd ℂ) w)) := fun w hw h0 => by
    rw [← hup _ (hcb w hw) (by simpa using h0), ← hΨc _ (hcb w hw), Complex.conj_conj]
  -- shrink the disk
  have hcont : ContinuousAt Ψ (x₀ : ℂ) := (hΨ.differentiableAt (Metric.ball_mem_nhds _ hρ0)).continuousAt
  have hx₀ : Ψ x₀ = g x₀ := hre x₀ (Metric.mem_ball_self hρ0)
  obtain ⟨ρ', hρ', hb'⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (by rw [hx₀]; exact Metric.ball_mem_nhds _ hr))
  have hs : Metric.ball (x₀ : ℂ) (min ρ ρ') ⊆ Metric.ball (x₀ : ℂ) ρ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨Ψ, min ρ ρ', r, hr, ⟨lt_min hρ0 hρ', hΨ.mono hs, fun w hw => hdom w (hs hw), fun w hw => hup w (hs hw), fun w hw h0 => ?_,
    fun x hx' => ⟨hreI x (hs hx'), hre x (hs hx')⟩, fun w hw h0 => ?_, fun w hw => hΨc w (hs hw),
    fun w hw => hb' (Metric.ball_subset_ball (min_le_right _ _) hw), e₂⟩⟩
  · rw [hup w (hs hw) h0]; exact (hold w (hs hw) h0).2
  · rw [hlow w (hs hw) h0, Complex.conj_im, neg_lt_zero]
    exact (hold _ (hcb w (hs hw)) (by simpa using h0)).2

theorem Refl.upper {x₀ ρ r : ℝ} {Ψ : ℂ → ℂ} (H : Refl ψ V U I g x₀ Ψ ρ r) {w : ℂ} (hw : w ∈ Metric.ball (x₀ : ℂ) ρ) (h : 0 < (Ψ w).im) :
    0 < w.im := by
  rcases lt_trichotomy w.im 0 with h0 | h0 | h0
  · exact absurd (H.low w hw h0) (not_lt.2 h.le)
  · have : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [this] at hw h
    rw [(H.real _ hw).2, Complex.ofReal_im] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

theorem Refl.center {x₀ ρ r : ℝ} {Ψ : ℂ → ℂ} (H : Refl ψ V U I g x₀ Ψ ρ r) : (x₀ : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ := Metric.mem_ball_self H.pos

/-- Near an edge point the image contains a neighbourhood. -/
theorem Refl.nhds_le {x₀ ρ r : ℝ} {Ψ : ℂ → ℂ} (H : Refl ψ V U I g x₀ Ψ ρ r) : 𝓝 (g x₀ : ℂ) ≤ map Ψ (𝓝 (x₀ : ℂ)) := by
  have ha : AnalyticAt ℂ Ψ (x₀ : ℂ) := H.diff.analyticAt (Metric.isOpen_ball.mem_nhds H.center)
  rw [← (H.real x₀ H.center).2]
  refine ha.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
  have hT : Tendsto (fun t : ℝ => (x₀ : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by
    have : Continuous fun t : ℝ => (x₀ : ℂ) + t * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3⟩ := ((hT.eventually hc).and ((hT.eventually (Metric.isOpen_ball.mem_nhds H.center)).and self_mem_nhdsWithin)).exists
  have h4 := H.up _ h2 (by simpa using h3)
  rw [h1, (H.real x₀ H.center).2, Complex.ofReal_im] at h4
  exact lt_irrefl 0 h4

theorem edge_inj (hJ : FlatEdge U J) (h : EdgeChart ψ V U I J g) : InjOn g I := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨Ψ₁, ρ₁, r₁, -, H₁⟩ := exists_refl hJ h hx
  obtain ⟨Ψ₂, ρ₂, r₂, -, H₂⟩ := exists_refl hJ h hy
  obtain ⟨A, B, hA, hB, hAB⟩ := t2_separation_nhds (fun h => hne (Complex.ofReal_injective h) : (x : ℂ) ≠ y)
  have h1 := H₁.nhds_le (image_mem_map (inter_mem hA (Metric.ball_mem_nhds _ H₁.pos)))
  have h2 := H₂.nhds_le (image_mem_map (inter_mem hB (Metric.ball_mem_nhds _ H₂.pos)))
  rw [← hxy] at h2
  have hT : Tendsto (fun t : ℝ => (g x : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝 (g x : ℂ)) := by
    have : Continuous fun t : ℝ => (g x : ℂ) + t * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩, ht⟩ := ((hT.eventually h1).and ((hT.eventually h2).and self_mem_nhdsWithin)).exists
  have him : 0 < ((g x : ℂ) + t * Complex.I).im := by simpa using ht
  have ha0 := H₁.upper ha.2 (by rw [ea]; exact him)
  have hb0 := H₂.upper hb.2 (by rw [eb]; exact him)
  have he : ψ a = ψ b := by rw [← H₁.eqOn a ha.2 ha0, ← H₂.eqOn b hb.2 hb0, ea, eb]
  have := h.1.inj ((H₁.dom a ha.2).2 ha0) ((H₂.dom b hb.2).2 hb0) he
  subst this
  exact (disjoint_left.1 hAB ha.1 hb.1).elim

theorem Refl.inj {x₀ ρ r : ℝ} {Ψ : ℂ → ℂ} (H : Refl ψ V U I g x₀ Ψ ρ r) (hg : InjOn g I) (hψ : InjOn ψ (points V)) :
    InjOn Ψ (Metric.ball (x₀ : ℂ) ρ) := by
  have hsign : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w.im = 0 → w = (w.re : ℂ) ∧ (Ψ w).im = 0 := fun w hw h0 => by
    have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨e, ?_⟩
    rw [e] at hw ⊢
    rw [(H.real _ hw).2, Complex.ofReal_im]
  have hu : ∀ a ∈ Metric.ball (x₀ : ℂ) ρ, ∀ b ∈ Metric.ball (x₀ : ℂ) ρ, Ψ a = Ψ b → 0 < a.im → a = b := fun a ha b hb hab h0 => by
    have hb0 := H.upper hb (by rw [← hab]; exact H.up a ha h0)
    rw [H.eqOn a ha h0, H.eqOn b hb hb0] at hab
    exact hψ ((H.dom a ha).2 h0) ((H.dom b hb).2 hb0) hab
  intro a ha b hb hab
  rcases lt_trichotomy a.im 0 with h0 | h0 | h0
  · have := hu _ (QuantumZipper.CA.conj_mem_ball_ofReal ha) _ (QuantumZipper.CA.conj_mem_ball_ofReal hb)
      (by rw [H.sym a ha, H.sym b hb, hab]) (by simpa using h0)
    exact (starRingEnd ℂ).injective this
  · obtain ⟨ea, h1⟩ := hsign a ha h0
    have hb0 : b.im = 0 := by
      rcases lt_trichotomy b.im 0 with h2 | h2 | h2
      · have := H.low b hb h2; rw [← hab, h1] at this; exact (lt_irrefl 0 this).elim
      · exact h2
      · have := H.up b hb h2; rw [← hab, h1] at this; exact (lt_irrefl 0 this).elim
    obtain ⟨eb, -⟩ := hsign b hb hb0
    rw [ea] at ha hab ⊢
    rw [eb] at hb hab ⊢
    rw [(H.real _ ha).2, (H.real _ hb).2] at hab
    rw [hg (H.real _ ha).1 (H.real _ hb).1 (Complex.ofReal_injective hab)]
  · exact hu a ha b hb hab h0

/-- The derivative of the boundary values. -/
theorem Refl.edge_deriv {x₀ ρ r : ℝ} {Ψ : ℂ → ℂ} (H : Refl ψ V U I g x₀ Ψ ρ r) (hg : InjOn g I) (hψ : InjOn ψ (points V)) {x : ℝ}
    (hx : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ) : HasStrictDerivAt g (deriv g x) x ∧ 0 < deriv g x ∧ deriv Ψ x = ((deriv g x : ℝ) : ℂ) := by
  have hB : Metric.ball (x₀ : ℂ) ρ ∈ 𝓝 (x : ℂ) := Metric.isOpen_ball.mem_nhds hx
  have hs : HasStrictDerivAt Ψ (deriv Ψ x) (x : ℂ) := (H.diff.analyticAt hB).hasStrictDerivAt
  have hB' : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ := Complex.continuous_ofReal.continuousAt.eventually hB
  have h1 : HasStrictDerivAt g (deriv Ψ x).re x :=
    hs.real_of_complex.congr_of_eventuallyEq (hB'.mono fun t ht => by simp only [(H.real t ht).2, Complex.ofReal_re])
  -- the derivative is real
  have h2 : (deriv Ψ x).im = 0 := by
    have h3 : HasDerivAt (fun t : ℝ => (Ψ t).im) (deriv Ψ x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hs.hasDerivAt.comp_ofReal
    have h4 : HasDerivAt (fun t : ℝ => (Ψ t).im) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hB'.mono fun t ht => by simp only [(H.real t ht).2, Complex.ofReal_im])
    exact h3.unique h4
  have h5 : deriv Ψ x = ((deriv Ψ x).re : ℂ) := Complex.ext (by simp) (by simp [h2])
  have h0 : deriv Ψ x ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball H.diff (H.inj hg hψ) hx
  -- it is nonnegative, since the upper side goes to the upper side
  have h6 : 0 ≤ (deriv Ψ x).re := by
    have h7 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
    have h8 : HasDerivAt (fun t : ℝ => (Ψ ((x : ℂ) + t * Complex.I)).im) (deriv Ψ x * Complex.I).im 0 := by
      refine Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.comp (0 : ℝ) (h₂ := Ψ) ?_ h7)
      simpa using hs.hasDerivAt
    have h9 : (deriv Ψ x * Complex.I).im = (deriv Ψ x).re := by simp
    rw [h9] at h8
    have h10 := h8.tendsto_slope_zero_right
    refine ge_of_tendsto h10 ?_
    have hT : Tendsto (fun t : ℝ => (x : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hT.eventually hB, self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have h11 := H.up _ ht (by simpa using ht0)
    have h12 : (Ψ ((x : ℂ) + (0 : ℝ) * Complex.I)).im = 0 := by simp [(H.real x hx).2]
    rw [zero_add, h12, sub_zero, smul_eq_mul]
    positivity
  have h7 : (deriv Ψ x).re ≠ 0 := fun h => h0 (by rw [h5, h, Complex.ofReal_zero])
  rw [h1.hasDerivAt.deriv]
  exact ⟨h1, lt_of_le_of_ne h6 h7.symm, h5⟩

end MoT.S03A4
