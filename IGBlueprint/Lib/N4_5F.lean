import IGBlueprint.Lib.N4_5E

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

/-! # Strip charts of a Jordan curve made of two arcs

For two arcs `α`, `β` from `p` to `q` meeting only at their ends, and a strip chart `f` of the
inside of `arc α ∪ arc β` from `p` to `q`:

* `GFv_mem`: each nonzero real point goes to the open part of one of the two arcs;
* `gdich`: each ray goes into the open part of one arc;
* `gcover`: each point of the open parts is the image of a nonzero real point.

These are the arguments of `N4_5B.dich` and `N4_5B.cover`, for any two arcs.
-/

namespace IGBlueprint.Lib.N4_5F

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {α β : ℝ → ℂ} {p q : ℂ} {f : SphereMap}

section Gen

variable (hα : IsArcFrom α p q) (hβ : IsArcFrom β p q) (hαβ : arc α ∩ arc β ⊆ {p, q})
  (hf : StripChart f (pt '' jordanIn (arc α ∪ arc β)) (pt p) (pt q))
  (himg : f '' closure half = pt '' (jordanIn (arc α ∪ arc β) ∪ (arc α ∪ arc β)))
  (hfr : f '' (closure half \ half) = pt '' (arc α ∪ arc β))

include hα hαβ in
theorem notMem_β {w : ℂ} (hw : w ∈ arcInt α) : w ∉ arc β := by
  intro hb
  rcases hαβ ⟨arcInt_subset_arc hw, hb⟩ with he | he
  · exact hα.left_not_mem_arcInt (he ▸ hw)
  · exact hα.right_not_mem_arcInt (he ▸ hw)

include hβ hαβ in
theorem notMem_α {w : ℂ} (hw : w ∈ arcInt β) : w ∉ arc α := by
  intro ha
  rcases hαβ ⟨ha, arcInt_subset_arc hw⟩ with he | he
  · exact hβ.left_not_mem_arcInt (he ▸ hw)
  · exact hβ.right_not_mem_arcInt (he ▸ hw)

include hα hαβ in
theorem gdisj {w : ℂ} (h1 : w ∈ arcInt α) : w ∉ arcInt β :=
  fun h2 => notMem_β hα hαβ h1 (arcInt_subset_arc h2)

include himg in
theorem gne_pole {x : Sph} (hx : x ∈ closure half) : f x ≠ pole := by
  intro he
  obtain ⟨w, -, hw⟩ : f x ∈ pt '' (jordanIn (arc α ∪ arc β) ∪ (arc α ∪ arc β)) :=
    himg ▸ mem_image_of_mem f hx
  rw [he] at hw
  exact OnePoint.coe_ne_infty w hw

include himg in
theorem gpt_Fv (x : ℝ) : pt (Fv f x) = f (realPt x) :=
  pt_value' (gne_pole himg (N9_8.realPt_mem_closure_half x))

include hfr in
theorem gFv_mem_J (x : ℝ) : Fv f x ∈ arc α ∪ arc β := by
  obtain ⟨w, hw, he⟩ : f (realPt x) ∈ pt '' (arc α ∪ arc β) :=
    hfr ▸ mem_image_of_mem f (realPt_mem_frontier x)
  have : Fv f x = w := by unfold Fv; rw [← he]; rfl
  exact this ▸ hw

include hf himg in
theorem gFv_ne {x : ℝ} (hx : x ≠ 0) : Fv f x ≠ p ∧ Fv f x ≠ q := by
  have hinj := hf.2
  have hx0 : realPt x ≠ pt 0 := fun he => hx (by exact_mod_cast OnePoint.coe_injective he)
  constructor
  · intro he
    have : f (realPt x) = f (pt 0) := by rw [← gpt_Fv himg, he, hf.1.2.1]
    exact hx0 (hinj (N9_8.realPt_mem_closure_half x) N17_2Chart.pt_zero_mem this)
  · intro he
    have : f (realPt x) = f pole := by rw [← gpt_Fv himg, he, hf.1.2.2]
    exact OnePoint.coe_ne_infty _ (hinj (N9_8.realPt_mem_closure_half x) N17_2Chart.pole_mem this)

include hf himg in
theorem gcontinuous_Fv : Continuous (Fv f) := by
  have hc : ContinuousOn (f ∘ realPt) univ :=
    hf.1.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      fun x _ => N9_8.realPt_mem_closure_half x
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx := (hc x (mem_univ x)).continuousAt univ_mem
  exact (continuousAt_value (gne_pole himg (N9_8.realPt_mem_closure_half x))).comp
    (f := f ∘ realPt) hx

include hα hβ hf himg hfr in
theorem gFv_mem {x : ℝ} (hx : x ≠ 0) : Fv f x ∈ arcInt α ∪ arcInt β := by
  obtain ⟨ha, hb⟩ := gFv_ne hf himg hx
  rcases gFv_mem_J hfr x with h1 | h2
  · rcases hα.mem_arc h1 with hi | he | he
    · exact Or.inl hi
    · exact absurd he ha
    · exact absurd he hb
  · rcases hβ.mem_arc h2 with hi | he | he
    · exact Or.inr hi
    · exact absurd he ha
    · exact absurd he hb

include hα hβ hαβ hf himg hfr in
theorem gdich (s : Side) :
    Fv f '' s.ray ⊆ arcInt α ∨ Fv f '' s.ray ⊆ arcInt β := by
  have hne0 : ∀ x ∈ s.ray, x ≠ 0 := fun x hx he => by
    rw [he] at hx; simp [Side.ray] at hx
  have hpre : IsPreconnected (Fv f '' s.ray) := by
    refine IsPreconnected.image ?_ _ (gcontinuous_Fv hf himg).continuousOn
    cases s
    · have : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Iio
    · have : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Ioi
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨_, ⟨x, hx, rfl⟩, hxA⟩, ⟨_, ⟨y, hy, rfl⟩, hyG⟩⟩ := hcon
  have hU1 : IsOpen (arc β)ᶜ := hβ.isCompact.isClosed.isOpen_compl
  have hU2 : IsOpen (arc α)ᶜ := hα.isCompact.isClosed.isOpen_compl
  have hcov : Fv f '' s.ray ⊆ (arc β)ᶜ ∪ (arc α)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    rcases gFv_mem hα hβ hf himg hfr (hne0 z hz) with hA | hG
    · exact Or.inl (notMem_β hα hαβ hA)
    · exact Or.inr (notMem_α hβ hαβ hG)
  have hn1 : (Fv f '' s.ray ∩ (arc β)ᶜ).Nonempty := by
    rcases gFv_mem hα hβ hf himg hfr (hne0 y hy) with hA | hG
    · exact ⟨_, ⟨y, hy, rfl⟩, notMem_β hα hαβ hA⟩
    · exact absurd hG hyG
  have hn2 : (Fv f '' s.ray ∩ (arc α)ᶜ).Nonempty := by
    rcases gFv_mem hα hβ hf himg hfr (hne0 x hx) with hA | hG
    · exact absurd hA hxA
    · exact ⟨_, ⟨x, hx, rfl⟩, notMem_α hβ hαβ hG⟩
  obtain ⟨_, ⟨z, -, rfl⟩, hz1, hz2⟩ := hpre _ _ hU1 hU2 hcov hn1 hn2
  rcases gFv_mem_J hfr z with hγ | hσ
  · exact hz2 hγ
  · exact hz1 hσ

include hα hβ hf hfr in
theorem gcover {w : ℂ} (hw : w ∈ arcInt α ∪ arcInt β) :
    ∃ x : ℝ, x ≠ 0 ∧ Fv f x = w := by
  have hwJ : w ∈ arc α ∪ arc β := by
    rcases hw with hA | hG
    · exact Or.inl (arcInt_subset_arc hA)
    · exact Or.inr (arcInt_subset_arc hG)
  have hwa : w ≠ p ∧ w ≠ q := by
    rcases hw with hA | hG
    · exact ⟨fun he => hα.left_not_mem_arcInt (he ▸ hA),
        fun he => hα.right_not_mem_arcInt (he ▸ hA)⟩
    · exact ⟨fun he => hβ.left_not_mem_arcInt (he ▸ hG),
        fun he => hβ.right_not_mem_arcInt (he ▸ hG)⟩
  obtain ⟨y, hy, hye⟩ : pt w ∈ f '' (closure half \ half) := hfr ▸ mem_image_of_mem pt hwJ
  have hpp : y ≠ pole := by
    rintro rfl
    rw [hf.1.2.2] at hye
    exact hwa.2 (OnePoint.coe_injective hye).symm
  obtain ⟨x, rfl⟩ := frontier_real hy hpp
  refine ⟨x, fun hx => ?_, ?_⟩
  · subst hx
    have : f (pt 0) = pt w := by simpa [realPt] using hye
    rw [hf.1.2.1] at this
    exact hwa.1 (OnePoint.coe_injective this).symm
  · unfold Fv; rw [hye]; rfl

end Gen

end IGBlueprint.Lib.N4_5F
