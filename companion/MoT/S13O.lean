import MoT.S13OA
import MoT.S13OB
import MoT.S13C0
import MoT.S12N
import MoT.Sk13Def

/-!
# 13.O: every independent chord (`17-splits.tex` 100 to 125; `16-inverse.tex` 135 to 146)

* `S13O.n13_O`: the lists of the pieces exist, and `OuterReads` holds for all of them.
* `n13_O_limits`: the old conclusion, if the pieces have a length along the chord. `OuterReads.matches`: `Matches` from the agreement `SeamOK` alone
  (it replaces `Sk13.OuterMatches.matches`). `S13C1.walls_geometry` and 12.G are not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S13O

open MoT.Anc MoT.Sk13

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData}

/-! ## Deterministic part -/

theorem forget_some {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : r i = some (l, h, c)) : forget r i = some (l, h) := by
  simp [forget, RawChain.map, e]

theorem labelled_of_forget (h : S13C0.Labelled (forget r)) : S13C0.Labelled r := by
  have h1 : ∀ i, (forget r i).isSome = (r i).isSome := fun i => by simp [forget, RawChain.map]
  have h2 : ∀ i, lab (forget r) i = lab r i := fun i => by
    unfold lab forget RawChain.map; cases r i <;> rfl
  intro i j hi hj e
  exact h i j (by rwa [h1]) (by rwa [h1]) (by rwa [h2, h2])

/-- **13.O for one chain**: regular, and the curves are null sets. -/
theorem outerReads (hr : RegChain γ (forget r))
    (h0 : ∀ i l h c, r i = some (l, h, c) → qArea γ h (c 0).finiteTrace = 0 ∧ qLen γ h (c 0).realTrace = 0) (hd : IsCut γ r d) :
    OuterReads γ r d where
  limit := fun s m l' g hg => by
    obtain ⟨l, h, c, e, hp, rfl⟩ := (hd s).1 m l' g hg
    exact (piece_length (hr.length _ _ _ (forget_some e)).1 hp).1
  outer := fun s m l' g hg l h c e B hB hm => by
    obtain ⟨l₁, h₁, c₁, e₁, hp, rfl⟩ := (hd s).1 m l' g hg
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = l ∧ h₁ = h ∧ c₁ = c := by simpa using e₁.symm.trans e
    exact (piece_length (hr.length _ _ _ (forget_some e)).1 hp).2 B hB hm
  contact := fun i l h c e => ⟨(hr.length _ _ _ (forget_some e)).1.limit, (h0 i l h c e).2⟩
  area := fun s m l' g hg l h c e B hB hm => by
    obtain ⟨l₁, h₁, c₁, e₁, hp, rfl⟩ := (hd s).1 m l' g hg
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = l ∧ h₁ = h ∧ c₁ = c := by simpa using e₁.symm.trans e
    exact (hr.area _ _ _ (forget_some e)).1.chart hWin _ (piece_fin hp).1 B hB hm
  lost := fun i l h c e => ⟨(hr.area _ _ _ (forget_some e)).1.limit, (h0 i l h c e).1⟩

/-- **The old conclusion, if the pieces have a length along the chord.** -/
theorem OuterReads.outerMatches (H : OuterReads γ r d) (hi : InnerLimits γ d) : OuterMatches γ r d where
  outer := fun s m l' g hg l h c e B hB hm =>
    (bankLen_eq (H.limit s m l' g hg).1 (hi s m l' g hg) hB hm).trans (H.outer s m l' g hg l h c e B hB hm)
  contact := H.contact
  area := H.area
  lost := H.lost
  diffuse := fun s m l' g hg => by
    obtain ⟨h1, h2, h3⟩ := H.limit s m l' g hg
    have k := fun B hB hm => bankLen_eq h1 (hi s m l' g hg) (B := B) hB hm
    constructor
    · intro x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [k _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact h2 _
      · unfold bankLen
        rw [Measure.restrict_apply (measurableSet_singleton x), singleton_inter_eq_empty.2 hx, measure_empty]
    · intro B hB ho hn
      rw [k B hB ho.measurableSet]
      refine h3 _ (image_subset s hB) ?_ (hn.image _)
      rw [image_sign]; exact ho.preimage (continuous_const.mul continuous_id)

theorem OuterReads.outerMatches_iff (H : OuterReads γ r d) : OuterMatches γ r d ↔ InnerLimits γ d :=
  ⟨fun h s m l' g hg => innerLimit_of_diffuse (h.diffuse s m l' g hg) s, H.outerMatches⟩

/-- The agreement along the chord contains the existence of the inner lengths. -/
theorem innerLimits_of_seam (hs : SeamOK γ (d .left) (d .right)) : InnerLimits γ d := fun s m l' g hg => by
  cases s
  exacts [innerLimit_of_diffuse (hs.2.1 m l' g hg) _, innerLimit_of_diffuse (hs.2.2 m l' g hg) _]

/-- Regular pieces have a length along the chord. -/
theorem innerLimits_of_reg (h : ∀ s, RegChain γ (d s).out) : InnerLimits γ d := fun s m l' g hg =>
  innerLimit_of_limit ((h s).length m l' g hg).1.limit s

/-- **`Matches` from the agreement along the chord alone.** -/
theorem OuterReads.matches (H : OuterReads γ r d) (hs : SeamOK γ (d .left) (d .right)) : Matches γ r d :=
  (H.outerMatches (innerLimits_of_seam hs)).matches hs

/-! ## Almost surely -/

/-- **13.O** (`17-splits.tex` 100 to 125; `16-inverse.tex` 135 to 146). In a regular chain cut by independent chords the lists of the pieces exist, and for all of them
the outer lengths and the areas are the ambient ones, contacts have no length, the curve has no area. -/
theorem n13_O {γ x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    ∀ᵐ r ∂cutAux γ x y ρ, (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → OuterReads γ r d := by
  have hf : Measurable (forget (U := hWin) (n := 1)) := RawChain.measurable_map measurable_fst
  have h1 : (cutAux γ x y ρ).map forget = ρ := by
    unfold cutAux decorate
    rw [Measure.map_map hf S15O1.measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain HField) = Prod.fst := by
      funext x i
      show ((x.1 i).map _).map _ = x.1 i
      cases x.1 i <;> rfl
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : ∀ᵐ r ∂cutAux γ x y ρ, RegChain γ (forget r) := by
    rw [← h1] at hρ
    exact ae_of_ae_map hf.aemeasurable hρ
  filter_upwards [h2, (MoT.S12N.null_sets hγ).2.1 (x - 2) (y - 2) (by linarith) (by linarith) ρ] with r hr h0
  refine ⟨?_, fun d hd => outerReads hr h0 hd⟩
  choose d hd using fun s => S13C0.exists_list (γ := γ) (A := walls (sideOf s)) S13C0.isOpen_half (labelled_of_forget hr.labels)
  exact ⟨d, hd⟩

/-- **13.O with the old conclusion** `OuterMatches`, for the cuts whose pieces have a length along the chord. -/
theorem n13_O_limits {γ x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    ∀ᵐ r ∂cutAux γ x y ρ, (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → InnerLimits γ d → OuterMatches γ r d := by
  filter_upwards [n13_O hγ hx hy hρ] with r hr
  exact ⟨hr.1, fun d hd hi => (hr.2 d hd).outerMatches hi⟩

end MoT.S13O
