import IGBlueprint.Lib.N27_1FinCapC
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Node 27.3: a countable family of nests which is dense in every chart

`image_sub`: if a chart sends a closed circle cap off the image of the edge of a second cap under a
second chart, then the first image lies in the second image. Hence charts which are uniformly close
have nested image caps, and by separability countably many nests fit into every chart
(`exists_nests`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N27_1Fin

variable {g g' k k' : ℂ → ℂ} {δ δ' a a' d d' : ℝ}

/-- The edge of a circle cap. -/
def edgeS (h d : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.re ^ 2 + z.im ^ 2 - 2 * h * z.im = d ^ 2}

theorem edge_sub (ha : 0 < a) (hd : 0 < d) : edgeS a d ⊆ closure (kcap a d) := by
  rw [closure_kcap ha hd]; exact fun z hz => ⟨hz.1, hz.2.le⟩

theorem isCompact_edge (ha : 0 < a) (hd : 0 < d) : IsCompact (edgeS a d) := by
  refine (kcap_region ha hd).cpt.of_isClosed_subset ?_ (edge_sub ha hd)
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Points of a closed cap that are off the edge. -/
theorem off_edge (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : z ∈ closure (kcap a d)) (he : z ∉ edgeS a d) :
    z ∈ kcap a d ∨ (z.im = 0 ∧ |z.re| < d) := by
  rw [closure_kcap ha hd] at hz
  have h1 : z.re ^ 2 + z.im ^ 2 - 2 * a * z.im < d ^ 2 := lt_of_le_of_ne hz.2 fun h => he ⟨hz.1, h⟩
  rcases hz.1.eq_or_lt with h | h
  · right
    rw [← h] at h1
    refine ⟨h.symm, abs_lt_of_sq_lt_sq (by nlinarith) hd.le⟩
  · exact Or.inl ⟨h, h1⟩

theorem cap_disjoint_edge (ha : 0 < a) (hd : 0 < d) (haa : a ≤ a') (hdd : d < d') {z : ℂ}
    (hz : z ∈ closure (kcap a d)) : z ∉ edgeS a' d' := by
  rw [closure_kcap ha hd] at hz
  rintro ⟨-, h2⟩
  have h3 := mul_le_mul_of_nonneg_right haa hz.1
  have : d ^ 2 < d' ^ 2 := by nlinarith
  linarith [hz.2]

theorem zero_mem_cap (ha : 0 < a) (hd : 0 < d) : (0 : ℂ) ∈ closure (kcap a d) := by
  rw [closure_kcap ha hd]
  refine ⟨le_rfl, ?_⟩
  simp only [Complex.zero_re, Complex.zero_im]
  nlinarith

theorem im_hat_nonneg (h : CapChart g δ k) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {z : ℂ}
    (hz : z ∈ closure (kcap a d)) : 0 ≤ (hat g k z).im := by
  have hR := kcap_region ha hd
  have hzc := hz
  rw [closure_kcap ha hd] at hzc
  rcases hzc.1.eq_or_lt with h0 | h0
  · have hm := h.dom hR (by linarith) hdδ hz
    rcases hm with h1 | ⟨h1, h2⟩
    · exact absurd h0 h1.ne
    · rw [h.hat_ball h2, h.flat.real z (by rwa [ball_zero_cast]) h1]
  · rw [hat_up h0]; exact (h.maps h0).le

/-- The image of a closed cap without its edge is relatively open in the closed half-plane. -/
theorem nhd_cap (h : CapChart g δ k) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {ζ : ℂ}
    (hζ : ζ ∈ closure (kcap a d)) (he : ζ ∉ edgeS a d) :
    ∃ ρ > 0, ∀ w : ℂ, dist w (hat g k ζ) < ρ → 0 ≤ w.im →
      w ∈ hat g k '' (closure (kcap a d) \ edgeS a d) := by
  have hR := kcap_region ha hd
  rcases off_edge ha hd hζ he with h1 | ⟨h1, h2⟩
  · have ho : IsOpen (g '' kcap a d) := (h.image hR (by linarith) hdδ).op
    have hm : hat g k ζ ∈ g '' kcap a d := by rw [hat_up h1.1]; exact mem_image_of_mem _ h1
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 ho _ hm
    refine ⟨ρ, hρ, fun w hw _ => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hb hw
    exact ⟨u, ⟨subset_closure hu, fun h3 => hu.2.ne h3.2⟩, hat_up hu.1⟩
  · have hζr : ζ = (ζ.re : ℂ) := by apply Complex.ext <;> simp [h1]
    have hζb : ζ ∈ ball (0 : ℂ) δ := by
      rw [hζr, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hcont : ContinuousAt (fun z : ℂ => z.re ^ 2 + z.im ^ 2 - 2 * a * z.im) ζ := by fun_prop
    have hlt : ζ.re ^ 2 + ζ.im ^ 2 - 2 * a * ζ.im < d ^ 2 := by
      rw [h1]; have := sq_lt_sq' (neg_lt_of_abs_lt h2) (lt_of_abs_lt h2); nlinarith
    obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hcont.eventually_lt_const hlt) (isOpen_ball.mem_nhds hζb))
    have hf : FlatAt k ζ.re ρ₀ := h.flat.mono (by
      rw [← hζr, ball_zero_cast]; exact fun z hz => (hb hz).2)
    obtain ⟨r', hr', κ, -, hκm, hκ, -⟩ := hf.inverse hρ₀
    rw [← hζr] at hκm hκ
    refine ⟨r', hr', fun w hw him => ?_⟩
    have hv : hat g k ζ = ((k ζ).re : ℂ) := by
      have h3 := hf.value hρ₀
      rw [h.hat_ball hζb]
      rwa [← hζr] at h3
    rw [hv] at hw
    have h3 := hκm hw
    have h4 := hb h3
    have h5 : k (κ w) = w := hκ w hw
    have h6 : 0 ≤ (κ w).im := by
      by_contra h7
      have := h.flat.down (κ w) (by rw [ball_zero_cast]; exact h4.2) (not_le.1 h7)
      rw [h5] at this; linarith
    refine ⟨κ w, ⟨?_, fun h7 => (ne_of_lt h4.1) h7.2⟩, by rw [h.hat_ball h4.2, h5]⟩
    rw [closure_kcap ha hd]
    exact ⟨h6, (le_of_lt h4.1)⟩

/-- **Inclusion of image caps.** -/
theorem image_sub (h : CapChart g δ k) (h' : CapChart g' δ' k') (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ)
    (ha' : 0 < a') (hd' : 0 < d') (hdδ' : d' < δ')
    (hoff : ∀ z ∈ closure (kcap a d), ∀ w ∈ edgeS a' d', hat g k z ≠ hat g' k' w) :
    hat g k '' closure (kcap a d) ⊆ hat g' k' '' (closure (kcap a' d') \ edgeS a' d') := by
  have hR := kcap_region ha hd
  have hR' := kcap_region ha' hd'
  set S := hat g k '' closure (kcap a d) with hS
  set C := hat g' k' '' closure (kcap a' d') with hC
  set C' := hat g' k' '' (closure (kcap a' d') \ edgeS a' d') with hC'
  have hCc : IsClosed C := (hR'.cpt.image_of_continuousOn (h'.contOn hR' (by linarith) hdδ')).isClosed
  have hScon : IsPreconnected S :=
    (convex_kcap a d).isPreconnected.closure.image _ (h.contOn hR (by linarith) hdδ)
  have hSim : ∀ w ∈ S, 0 ≤ w.im := by
    rintro - ⟨z, hz, rfl⟩; exact im_hat_nonneg h ha hd hdδ hz
  let U : Set ℂ := {w | ∃ ρ > 0, ∀ w', dist w' w < ρ → 0 ≤ w'.im → w' ∈ C'}
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro w ⟨ρ, hρ, hw⟩
    refine ⟨ρ / 2, half_pos hρ, fun v hv => ⟨ρ / 2, half_pos hρ, fun w' hw' him => hw w' ?_ him⟩⟩
    have := dist_triangle w' v w
    rw [mem_ball] at hv
    linarith
  have hUC : ∀ w ∈ S, w ∈ U → w ∈ C' := fun w hw ⟨ρ, hρ, h1⟩ =>
    h1 w (by rwa [dist_self]) (hSim w hw)
  have hsub : S ⊆ U ∪ Cᶜ := by
    rintro - ⟨z, hz, rfl⟩
    by_cases h1 : hat g k z ∈ C
    · obtain ⟨ζ, hζ, he⟩ := h1
      obtain ⟨ρ, hρ, h2⟩ := nhd_cap h' ha' hd' hdδ' hζ fun h3 => hoff z hz ζ h3 he.symm
      exact Or.inl ⟨ρ, hρ, by rw [← he]; exact h2⟩
    · exact Or.inr h1
  have hdis : S ∩ (U ∩ Cᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨h1, h2, h3⟩
    exact h3 (image_mono sdiff_subset (hUC w h1 h2))
  rcases isPreconnected_iff_subset_of_disjoint.1 hScon U Cᶜ hUo hCc.isOpen_compl hsub hdis with h1 | h1
  · exact fun w hw => hUC w hw (h1 hw)
  · exfalso
    refine h1 (mem_image_of_mem _ (zero_mem_cap ha hd)) ?_
    rw [h.hat_zero, ← h'.hat_zero]
    exact mem_image_of_mem _ (zero_mem_cap ha' hd')

/-- Points and edges of strictly larger caps have separated images. -/
theorem exists_gap (h : CapChart g δ k) (ha : 0 < a) (hd : 0 < d) (haa : a ≤ a') (hdd : d < d')
    (hdδ : d' < δ) : ∃ m > 0, ∀ z ∈ closure (kcap a d), ∀ w ∈ edgeS a' d',
      m ≤ dist (hat g k z) (hat g k w) := by
  have ha' : 0 < a' := ha.trans_le haa
  have hd' : 0 < d' := hd.trans hdd
  have hR' := kcap_region ha' hd'
  have hsub : closure (kcap a d) ⊆ closure (kcap a' d') := by
    rw [closure_kcap ha hd, closure_kcap ha' hd']
    rintro z ⟨h1, h2⟩
    have h3 := mul_le_mul_of_nonneg_right haa h1
    exact ⟨h1, by nlinarith⟩
  have hc := h.contOn hR' (by linarith) hdδ
  have hK₁ := (kcap_region ha hd).cpt.image_of_continuousOn (hc.mono hsub)
  have hK₂ := (isCompact_edge ha' hd').image_of_continuousOn (hc.mono (edge_sub ha' hd'))
  have hdisj : Disjoint (hat g k '' closure (kcap a d)) (hat g k '' edgeS a' d') := by
    rw [Set.disjoint_left]
    rintro - ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have := h.injC hR' (by linarith) hdδ (edge_sub ha' hd' hw) (hsub hz) he
    exact cap_disjoint_edge ha hd haa hdd hz (this ▸ hw)
  obtain ⟨m, hm, h1⟩ := Metric.exists_pos_forall_lt_edist hK₁ hK₂.isClosed hdisj
  refine ⟨m, hm, fun z hz w hw => ?_⟩
  have h2 := h1 _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)
  rw [edist_nndist, ENNReal.coe_lt_coe] at h2
  exact h2.le

theorem cap_mono (ha : 0 < a) (hd : 0 < d) (haa : a ≤ a') (hdd : d ≤ d') :
    closure (kcap a d) ⊆ closure (kcap a' d') := by
  rw [closure_kcap ha hd, closure_kcap (ha.trans_le haa) (hd.trans_le hdd)]
  rintro z ⟨h1, h2⟩
  have h3 := mul_le_mul_of_nonneg_right haa h1
  exact ⟨h1, by nlinarith⟩

/-- What a nest must satisfy to be used in a chart at the scale `a`, `D`. -/
def Fits (g k : ℂ → ℂ) (a D : ℝ) (g' k' : ℂ → ℂ) : Prop :=
  hat g' k' '' closure (kcap (a + 2) (D / 2)) ⊆
      hat g k '' (closure (kcap (a + 3) (3 * D / 4)) \ edgeS (a + 3) (3 * D / 4)) ∧
    hat g k '' closure (kcap a (D / 5)) ⊆ hat g' k' '' (closure (kcap a (D / 4)) \ edgeS a (D / 4))

theorem fits_of_close (h : CapChart g δ k) {a D : ℝ} (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) : ∃ ε > 0, ∀ g' k' δ', CapChart g' δ' k' → D < δ' →
      (∀ z ∈ closure (kcap (a + 3) (3 * D / 4)), dist (hat g' k' z) (hat g k z) < ε) →
        Fits g k a D g' k' := by
  obtain ⟨m₁, hm₁, h₁⟩ := exists_gap h (a := a + 2) (a' := a + 3) (d := D / 2) (d' := 3 * D / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_gap h (a := a) (a' := a) (d := D / 5) (d' := D / 4)
    ha (by linarith) le_rfl (by linarith) (by linarith)
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun g' k' δ' h' hδ' hc => ⟨?_, ?_⟩⟩
  · refine image_sub h' h (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) fun z hz w hw he => ?_
    have h3 := hc z (cap_mono (by linarith) (by linarith) (by linarith) (by linarith) hz)
    have h4 := h₁ z hz w hw
    rw [he, dist_comm] at h3
    exact absurd (h3.trans_le (min_le_left _ _)) (not_lt.2 h4)
  · refine image_sub h h' ha (by linarith) (by linarith) ha (by linarith) (by linarith)
      fun z hz w hw he => ?_
    have h3 := hc w (cap_mono ha (by linarith) (by linarith) (by linarith)
      (edge_sub ha (by linarith) hw))
    have h4 := h₂ z hz w hw
    rw [← he] at h3
    exact absurd (h3.trans_le (min_le_right _ _)) (not_lt.2 h4)

/-- Countably many charts are dense at one scale. -/
theorem exists_dense {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (∀ c ∈ 𝒞, ∃ δ, D < δ ∧ CapChart c.1 δ c.2) ∧
      ∀ g k δ, CapChart g δ k → D < δ → ∃ c ∈ 𝒞, Fits g k a D c.1 c.2 := by
  set K := closure (kcap (a + 3) (3 * D / 4)) with hK
  have hR := kcap_region (h := a + 3) (d := 3 * D / 4) (by linarith) (by linarith)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hR.cpt
  let R : Set C(K, ℂ) := {f | ∃ c : (ℂ → ℂ) × (ℂ → ℂ), (∃ δ, D < δ ∧ CapChart c.1 δ c.2) ∧
    ∀ z : K, f z = hat c.1 c.2 z}
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose ch hch using fun f : R => f.2
  refine ⟨ch '' t, htc.image ch, ?_, fun g k δ h hδ => ?_⟩
  · rintro - ⟨f, -, rfl⟩; exact (hch f).1
  · have hcont : Continuous fun z : K => hat g k z :=
      continuousOn_iff_continuous_domRestrict.1 (h.contOn hR (by linarith) (by linarith))
    let f₀ : R := ⟨⟨fun z : K => hat g k z, hcont⟩, (g, k), ⟨δ, hδ, h⟩, fun z => rfl⟩
    obtain ⟨ε, hε, h1⟩ := fits_of_close h ha hD hδ
    obtain ⟨f, hf, hft⟩ := Metric.dense_iff.1 htd f₀ ε hε
    obtain ⟨⟨δ', hδ', h'⟩, h2⟩ := hch f
    refine ⟨ch f, mem_image_of_mem _ hft, h1 _ _ δ' h' hδ' fun z hz => ?_⟩
    have h3 : dist (f : C(K, ℂ)) f₀ < ε := hf
    have h4 := (ContinuousMap.dist_lt_iff hε).1 h3 ⟨z, hz⟩
    rwa [h2 ⟨z, hz⟩] at h4

/-- **A countable family of nests which fits into every chart.** -/
theorem exists_nests : ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧
    ∀ (g k : ℂ → ℂ) (δ : ℝ), CapChart g δ k → ∀ (a : ℕ) (D : ℚ), 0 < a → 0 < D → (D : ℝ) < δ →
      ∃ g' k' δ', CapChart g' δ' k' ∧ (D : ℝ) < δ' ∧ inest g' k' a D ∈ 𝒩 ∧ Fits g k a D g' k' := by
  have H : ∀ p : ℕ × ℚ, ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (0 < p.1 → 0 < p.2 →
      (∀ c ∈ 𝒞, ∃ δ, (p.2 : ℝ) < δ ∧ CapChart c.1 δ c.2) ∧
        ∀ g k δ, CapChart g δ k → (p.2 : ℝ) < δ → ∃ c ∈ 𝒞, Fits g k p.1 p.2 c.1 c.2) := fun p => by
    by_cases h : 0 < p.1 ∧ 0 < p.2
    · obtain ⟨𝒞, h1, h2⟩ := exists_dense (a := p.1) (D := p.2) (by exact_mod_cast h.1)
        (by exact_mod_cast h.2)
      exact ⟨𝒞, h1, fun _ _ => h2⟩
    · exact ⟨∅, countable_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose 𝒞 hc hp using H
  refine ⟨⋃ p : ℕ × ℚ, ⋃ _ : 0 < p.1 ∧ 0 < p.2, (fun c => inest c.1 c.2 p.1 p.2) '' 𝒞 p,
    countable_iUnion fun p => countable_iUnion fun _ => (hc p).image _, ?_, ?_⟩
  · intro N hN
    simp only [mem_iUnion, mem_image] at hN
    obtain ⟨p, h, c, h1, rfl⟩ := hN
    obtain ⟨δ, hδ, h2⟩ := (hp p h.1 h.2).1 c h1
    exact h2.inest_valid (by exact_mod_cast h.1) (by exact_mod_cast h.2) hδ
  · intro g k δ h a D ha hD hδ
    obtain ⟨c, h1, h2⟩ := (hp (a, D) ha hD).2 g k δ h hδ
    obtain ⟨δ', hδ', h3⟩ := (hp (a, D) ha hD).1 c h1
    refine ⟨c.1, c.2, δ', h3, hδ', ?_, h2⟩
    simp only [mem_iUnion, mem_image]
    exact ⟨(a, D), ⟨ha, hD⟩, c, h1, rfl⟩

end IGBlueprint.Lib.N27_3Fin
