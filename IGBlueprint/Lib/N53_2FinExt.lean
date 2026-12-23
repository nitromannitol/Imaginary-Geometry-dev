import IGBlueprint.Lib.N53_2FinFar

/-!
# Node 53.2: auxiliary facts for a joint

Extension of a monotone boundary function to its far end, the first common point of two tails, and contacts shortly before a contact.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt Below)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The boundary runs along the line `M` from `μ` to `σ₁`, upward from `X` to `β`. -/
def ShrU (f : SphereMap) (s : ℝ) (M : ℝ → ℂ) (μ σ₁ X β : ℝ) : Prop :=
  ∃ c : ℝ → ℝ, StrictMonoOn c (Icc μ σ₁) ∧ ContinuousOn c (Icc μ σ₁) ∧ c μ = X ∧ c σ₁ = β ∧ ∀ σ ∈ Icc μ σ₁, imp f s (c σ) = pt (lineArc M σ)

/-- The same downward. -/
def ShrD (f : SphereMap) (s : ℝ) (M : ℝ → ℂ) (μ σ₁ X β : ℝ) : Prop :=
  ∃ c : ℝ → ℝ, StrictAntiOn c (Icc μ σ₁) ∧ ContinuousOn c (Icc μ σ₁) ∧ c μ = X ∧ c σ₁ = β ∧ ∀ σ ∈ Icc μ σ₁, imp f s (c σ) = pt (lineArc M σ)

theorem ShrU.le {f : SphereMap} {s : ℝ} {M : ℝ → ℂ} {μ σ₁ X β : ℝ} (h : ShrU f s M μ σ₁ X β) (hμ : μ ≤ σ₁) : X ≤ β := by
  obtain ⟨c, h1, -, rfl, rfl, -⟩ := h
  exact h1.monotoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ

theorem ShrD.le {f : SphereMap} {s : ℝ} {M : ℝ → ℂ} {μ σ₁ X β : ℝ} (h : ShrD f s M μ σ₁ X β) (hμ : μ ≤ σ₁) : β ≤ X := by
  obtain ⟨c, h1, -, rfl, rfl, -⟩ := h
  exact h1.antitoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ

variable {b : ℝ → ℝ} {μ σ₁ β X : ℝ}

theorem ext_up (hμ : μ < σ₁) (h1 : StrictMonoOn b (Ico μ σ₁)) (h2 : ContinuousOn b (Ico μ σ₁)) (h3 : Tendsto b (𝓝[<] σ₁) (𝓝 β)) :
    ∃ c : ℝ → ℝ, StrictMonoOn c (Icc μ σ₁) ∧ ContinuousOn c (Icc μ σ₁) ∧ (∀ σ ∈ Ico μ σ₁, c σ = b σ) ∧ c σ₁ = β := by
  have hle : ∀ x ∈ Ico μ σ₁, b x ≤ β := fun x hx =>
    ge_of_tendsto h3 (by filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy using (h1 hx ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1).le)
  have he : ∀ σ ∈ Ico μ σ₁, Function.update b σ₁ β σ = b σ := fun σ hσ => Function.update_of_ne hσ.2.ne _ _
  refine ⟨Function.update b σ₁ β, fun x hx y hy hxy => ?_, ?_, he, Function.update_self _ _ _⟩
  · have hx' : x ∈ Ico μ σ₁ := ⟨hx.1, hxy.trans_le hy.2⟩
    rw [he x hx']
    rcases hy.2.lt_or_eq with h | rfl
    · rw [he y ⟨hy.1, h⟩]; exact h1 hx' ⟨hy.1, h⟩ hxy
    · rw [Function.update_self]
      have hm : (x + y) / 2 ∈ Ico μ y := ⟨by linarith [hx.1], by linarith⟩
      exact (h1 hx' hm (by linarith)).trans_le (hle _ hm)
  · have hd : Icc μ σ₁ \ {σ₁} = Ico μ σ₁ := Icc_sdiff_right
    rw [continuousOn_update_iff, hd]
    exact ⟨h2, fun _ => h3.mono_left (nhdsWithin_mono _ fun x hx => hx.2)⟩

theorem shr_up {f : SphereMap} {s : ℝ} {M : ℝ → ℂ} (hμ : μ < σ₁) (h1 : StrictMonoOn b (Ico μ σ₁)) (h2 : ContinuousOn b (Ico μ σ₁)) (h0 : b μ = X)
    (h3 : Tendsto b (𝓝[<] σ₁) (𝓝 β)) (hi : ∀ σ ∈ Ico μ σ₁, imp f s (b σ) = pt (lineArc M σ)) (hβ : imp f s β = pt (lineArc M σ₁)) :
    ShrU f s M μ σ₁ X β := by
  obtain ⟨c, c1, c2, c3, c4⟩ := ext_up hμ h1 h2 h3
  refine ⟨c, c1, c2, (c3 μ ⟨le_rfl, hμ⟩).trans h0, c4, fun σ hσ => ?_⟩
  rcases hσ.2.lt_or_eq with h | rfl
  · rw [c3 σ ⟨hσ.1, h⟩, hi σ ⟨hσ.1, h⟩]
  · rw [c4, hβ]

theorem shr_dn {f : SphereMap} {s : ℝ} {M : ℝ → ℂ} (hμ : μ < σ₁) (h1 : StrictAntiOn b (Ico μ σ₁)) (h2 : ContinuousOn b (Ico μ σ₁)) (h0 : b μ = X)
    (h3 : Tendsto b (𝓝[<] σ₁) (𝓝 β)) (hi : ∀ σ ∈ Ico μ σ₁, imp f s (b σ) = pt (lineArc M σ)) (hβ : imp f s β = pt (lineArc M σ₁)) :
    ShrD f s M μ σ₁ X β := by
  obtain ⟨c, c1, c2, c3, c4⟩ := ext_up (b := fun x => -b x) hμ (fun x hx y hy hxy => neg_lt_neg (h1 hx hy hxy)) h2.neg h3.neg
  refine ⟨fun x => -c x, fun x hx y hy hxy => neg_lt_neg (c1 hx hy hxy), c2.neg, ?_, ?_, fun σ hσ => ?_⟩
  · show -c μ = X
    rw [c3 μ ⟨le_rfl, hμ⟩, neg_neg, h0]
  · show -c σ₁ = β
    rw [c4, neg_neg]
  show imp f s (-c σ) = _
  rcases hσ.2.lt_or_eq with h | rfl
  · rw [c3 σ ⟨hσ.1, h⟩, neg_neg, hi σ ⟨hσ.1, h⟩]
  · rw [c4, neg_neg, hβ]

theorem shr_pt {f : SphereMap} {s : ℝ} {M : ℝ → ℂ} (hβ : imp f s X = pt (lineArc M σ₁)) : ShrU f s M σ₁ σ₁ X X ∧ ShrD f s M σ₁ σ₁ X X := by
  have h1 : (Icc σ₁ σ₁).Subsingleton := by rw [Icc_self]; exact subsingleton_singleton
  have h2 : ∀ σ ∈ Icc σ₁ σ₁, imp f s X = pt (lineArc M σ) := fun σ hσ => by rw [show σ = σ₁ from le_antisymm hσ.2 hσ.1, hβ]
  exact ⟨⟨fun _ => X, h1.strictMonoOn _, continuousOn_const, rfl, rfl, h2⟩, ⟨fun _ => X, h1.strictAntiOn _, continuousOn_const, rfl, rfl, h2⟩⟩

/-- A monotone function which is often near `X` tends to `X`. -/
theorem lim_up (hμ : μ < σ₁) (h1 : MonotoneOn b (Ico μ σ₁)) (h2 : ∀ ε > 0, ∃ᶠ σ in 𝓝[<] σ₁, |b σ - X| < ε) : Tendsto b (𝓝[<] σ₁) (𝓝 X) := by
  have hle : ∀ x ∈ Ico μ σ₁, b x ≤ X := fun x hx => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨y, h3, h4⟩ := ((h2 ε hε).and_eventually (Ioo_mem_nhdsLT hx.2)).exists
    linarith [(abs_lt.1 h3).2, h1 hx ⟨hx.1.trans h4.1.le, h4.2⟩ h4.1.le]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, h3, h4⟩ := ((h2 ε hε).and_eventually (Ico_mem_nhdsLT hμ)).exists
  filter_upwards [Ioo_mem_nhdsLT h4.2] with x hx
  have hx' : x ∈ Ico μ σ₁ := ⟨h4.1.trans hx.1.le, hx.2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.1 h3).1, h1 h4 hx' hx.1.le, hle x hx']

theorem lim_dn (hμ : μ < σ₁) (h1 : AntitoneOn b (Ico μ σ₁)) (h2 : ∀ ε > 0, ∃ᶠ σ in 𝓝[<] σ₁, |b σ - X| < ε) : Tendsto b (𝓝[<] σ₁) (𝓝 X) := by
  have := lim_up (b := fun x => -b x) (X := -X) hμ (fun x hx y hy hxy => neg_le_neg (h1 hx hy hxy)) fun ε hε =>
    (h2 ε hε).mono fun σ h => by rwa [neg_sub_neg, abs_sub_comm]
  simpa using this.neg

variable {f g : ℝ → ℂ} {ν τ₁ : ℝ}

/-- The first common point of the two tails. -/
theorem exists_first (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    ∃ σ₁ ∈ Icc μ 1, ∃ τ₁ ∈ Icc ν 1, lineArc f σ₁ = lineArc g τ₁ ∧
      ∀ σ ∈ Icc μ 1, ∀ τ ∈ Icc ν 1, lineArc f σ = lineArc g τ → σ₁ ≤ σ ∧ τ₁ ≤ τ := by
  have h1 : Icc μ 1 ⊆ Icc 0 1 := Icc_subset_Icc hμ.1.le le_rfl
  have h2 : Icc ν 1 ⊆ Icc 0 1 := Icc_subset_Icc hν.1.le le_rfl
  have hK : IsCompact (Icc μ 1 ∩ lineArc f ⁻¹' (lineArc g '' Icc ν 1)) :=
    isCompact_Icc.of_isClosed_subset (((N29_5Fin.lineArc_continuousOn hf).mono h1).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hg).mono h2)).isClosed) inter_subset_left
  obtain ⟨σ₁, ⟨h3, τ₁, h4, h5⟩, h6⟩ := hK.exists_isLeast
    ⟨1, ⟨hμ.2.le, le_rfl⟩, 1, ⟨hν.2.le, le_rfl⟩, by rw [N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]⟩
  refine ⟨σ₁, h3, τ₁, h4, h5.symm, fun σ hσ τ hτ e => ?_⟩
  have h7 : σ₁ ≤ σ := h6 ⟨hσ, τ, hτ, e.symm⟩
  exact ⟨h7, (N29_5Fin.contact_le_iff hf hg hfg (h1 h3) (h2 h4) (h1 hσ) (h2 hτ) h5.symm e).1 h7⟩

/-- Contacts shortly before a contact. -/
def Nr (f g : ℝ → ℂ) (σ₁ τ₁ : ℝ) : Prop :=
  ∀ a < σ₁, ∀ b < τ₁, ∃ σ ∈ Ioo a σ₁, ∃ τ ∈ Ioo b τ₁, 0 < σ ∧ 0 < τ ∧ lineArc f σ = lineArc g τ

theorem nr_of (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hσ : σ₁ ∈ Ioc (0 : ℝ) 1) (hτ : τ₁ ∈ Ioc (0 : ℝ) 1)
    (e : lineArc f σ₁ = lineArc g τ₁) (h : ∃ᶠ σ in 𝓝[<] σ₁, lineArc f σ ∈ lineArc g '' Icc 0 1) : Nr f g σ₁ τ₁ := by
  intro a ha b hb
  have hm : max 0 b < τ₁ := max_lt hτ.1 hb
  have h1 : Icc 0 (max 0 b) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hm.le.trans hτ.2)
  have hK : IsClosed (lineArc g '' Icc 0 (max 0 b)) := (isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hg).mono h1)).isClosed
  have hq : lineArc f σ₁ ∉ lineArc g '' Icc 0 (max 0 b) := by
    rintro ⟨τ, h2, h3⟩
    exact absurd (N29_5Fin.lineArc_injOn hg (h1 h2) ⟨hτ.1.le, hτ.2⟩ (h3.trans e)) (h2.2.trans_lt hm).ne
  have h4 : 𝓝[<] σ₁ ≤ 𝓝[Icc 0 1] σ₁ := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hσ.1]
    exact nhdsWithin_mono _ fun y hy => ⟨hy.1.le, hy.2.le.trans hσ.2⟩
  have h5 := h4 (N29_5Fin.lineArc_continuousOn hf σ₁ ⟨hσ.1.le, hσ.2⟩ (hK.isOpen_compl.mem_nhds hq))
  obtain ⟨σ, ⟨τ, h6, h7⟩, h8, h9⟩ := (h.and_eventually (Filter.inter_mem h5 (Ioo_mem_nhdsLT (max_lt hσ.1 ha)))).exists
  have h10 : max 0 b < τ := by
    by_contra hn
    exact h8 ⟨τ, ⟨h6.1, not_lt.1 hn⟩, h7⟩
  have h11 : 0 < σ := (le_max_left _ _).trans_lt h9.1
  exact ⟨σ, ⟨(le_max_right _ _).trans_lt h9.1, h9.2⟩, τ, ⟨(le_max_right _ _).trans_lt h10,
    N29_5Fin.contact_lt hf hg hfg ⟨h11.le, h9.2.le.trans hσ.2⟩ h6 ⟨hσ.1.le, hσ.2⟩ ⟨hτ.1.le, hτ.2⟩ h7.symm e h9.2⟩, h11, (le_max_left _ _).trans_lt h10, h7.symm⟩

theorem nr_of' (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hσ : σ₁ ∈ Ioc (0 : ℝ) 1) (hτ : τ₁ ∈ Ioc (0 : ℝ) 1)
    (e : lineArc f σ₁ = lineArc g τ₁) (h : ∃ᶠ τ in 𝓝[<] τ₁, lineArc g τ ∈ lineArc f '' Icc 0 1) : Nr f g σ₁ τ₁ := by
  intro a ha b hb
  have hm : max 0 a < σ₁ := max_lt hσ.1 ha
  have h1 : Icc 0 (max 0 a) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hm.le.trans hσ.2)
  have hK : IsClosed (lineArc f '' Icc 0 (max 0 a)) := (isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hf).mono h1)).isClosed
  have hq : lineArc g τ₁ ∉ lineArc f '' Icc 0 (max 0 a) := by
    rintro ⟨σ, h2, h3⟩
    exact absurd (N29_5Fin.lineArc_injOn hf (h1 h2) ⟨hσ.1.le, hσ.2⟩ (h3.trans e.symm)) (h2.2.trans_lt hm).ne
  have h4 : 𝓝[<] τ₁ ≤ 𝓝[Icc 0 1] τ₁ := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hτ.1]
    exact nhdsWithin_mono _ fun y hy => ⟨hy.1.le, hy.2.le.trans hτ.2⟩
  have h5 := h4 (N29_5Fin.lineArc_continuousOn hg τ₁ ⟨hτ.1.le, hτ.2⟩ (hK.isOpen_compl.mem_nhds hq))
  obtain ⟨τ, ⟨σ, h6, h7⟩, h8, h9⟩ := (h.and_eventually (Filter.inter_mem h5 (Ioo_mem_nhdsLT (max_lt hτ.1 hb)))).exists
  have h10 : max 0 a < σ := by
    by_contra hn
    exact h8 ⟨σ, ⟨h6.1, not_lt.1 hn⟩, h7⟩
  have h11 : 0 < τ := (le_max_left _ _).trans_lt h9.1
  exact ⟨σ, ⟨(le_max_right _ _).trans_lt h10, (N29_5Fin.contact_lt_iff hf hg hfg h6 ⟨h11.le, h9.2.le.trans hτ.2⟩ ⟨hσ.1.le, hσ.2⟩ ⟨hτ.1.le, hτ.2⟩ h7 e).2 h9.2⟩,
    τ, ⟨(le_max_right _ _).trans_lt h9.1, h9.2⟩, (le_max_left _ _).trans_lt h10, h11, h7⟩

/-- From the parameter of `lineArc` to the time of the line. -/
theorem ev_lt (hμ : μ ∈ Ioo (0 : ℝ) 1) {p : ℝ → Prop} (h : ∀ᶠ σ in 𝓝[<] μ, p σ) : ∀ᶠ t in 𝓝[<] (lt μ), ∃ σ ∈ Ioo 0 μ, lt σ = t ∧ p σ := by
  obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Filter.inter_mem h (Ioo_mem_nhdsLT hμ.1))
  have ha' : a < μ := ha
  have hc : (max a 0 + μ) / 2 ∈ Ioo 0 1 := ⟨by linarith [le_max_right a 0, hμ.1], by linarith [max_lt ha' hμ.1, hμ.2]⟩
  have hc' : (max a 0 + μ) / 2 < μ := by linarith [max_lt ha' hμ.1]
  filter_upwards [Ioo_mem_nhdsLT (N29_5Fin.lt_strictMono hc hμ hc')] with t ht
  obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt t
  have h2 := (N29_5Fin.lt_strictMono.lt_iff_lt hσ hμ).1 ht.2
  have h3 := (N29_5Fin.lt_strictMono.lt_iff_lt hc hσ).1 ht.1
  have h4 := h1 ⟨by linarith [le_max_left a 0, max_lt ha' hμ.1], h2⟩
  exact ⟨σ, ⟨hσ.1, h2⟩, rfl, h4.1⟩

end IGBlueprint.Lib.N53_2Fin
