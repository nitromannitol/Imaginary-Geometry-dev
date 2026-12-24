import IGBlueprint.Lib.N79_1RulHldGap

/-!
# Step 1b of 79.1, `HoldStep`: two lines with new beginnings at one height

`Duo` collects the data. `Duo.conj`: complex conjugation exchanges the two lines. `Duo.comp_gap`: a component of the strip off the two
new lines, which lies between the old lines, lies between the new ones. `Duo.contacts`: the closure of a connected set between the new
lines contains at most two common points of them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin

variable {f g : ℝ → ℂ} {e e' s₀ s₀' H M Y Y' : ℝ}

/-! ### Conjugation -/

/-- The conjugate line. -/
def cj (f : ℝ → ℂ) (t : ℝ) : ℂ := star (f t)

def cjH : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph

theorem cjH_apply (z : ℂ) : cjH z = star z := rfl

theorem range_cj (f : ℝ → ℂ) : (range (cj f))ᶜ = cjH '' (range f)ᶜ := by
  rw [image_compl_eq cjH.bijective, ← range_comp]; rfl

theorem star_I (y : ℝ) : star ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem cc_cj (f : ℝ → ℂ) (y : ℝ) (z : ℂ) :
    star z ∈ connectedComponentIn (range (cj f))ᶜ (((-y : ℝ) : ℂ) * Complex.I) ↔
      z ∈ connectedComponentIn (range f)ᶜ ((y : ℂ) * Complex.I) := by
  by_cases hy : (y : ℂ) * Complex.I ∈ (range f)ᶜ
  · rw [range_cj, ← star_I, ← cjH_apply ((y : ℂ) * Complex.I), ← cjH.image_connectedComponentIn hy, ← cjH_apply z]
    exact cjH.injective.mem_set_image
  · have hy' : ((-y : ℝ) : ℂ) * Complex.I ∉ (range (cj f))ᶜ := by
      rw [range_cj, ← star_I, ← cjH_apply ((y : ℂ) * Complex.I)]
      rwa [cjH.injective.mem_set_image]
    rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty hy']; simp

theorem mem_down_cj (f : ℝ → ℂ) (z : ℂ) : star z ∈ downSet (cj f) ↔ z ∈ upSet f := by
  show (∀ᶠ y : ℝ in atBot, _) ↔ ∀ᶠ y : ℝ in atTop, _
  rw [← Filter.map_neg_atTop, eventually_map]
  exact eventually_congr (Eventually.of_forall fun y => cc_cj f y z)

theorem mem_up_cj (f : ℝ → ℂ) (z : ℂ) : star z ∈ upSet (cj f) ↔ z ∈ downSet f := by
  show (∀ᶠ y : ℝ in atTop, _) ↔ ∀ᶠ y : ℝ in atBot, _
  rw [← Filter.map_neg_atBot, eventually_map]
  exact eventually_congr (Eventually.of_forall fun y => cc_cj f y z)

theorem below_cj (h : Below f g) : Below (cj g) (cj f) := by
  constructor
  · intro z hz
    rw [← star_star z, mem_down_cj] at hz ⊢; exact h.2 hz
  · intro z hz
    rw [← star_star z, mem_up_cj] at hz ⊢; exact h.1 hz

theorem proper_cj (h : ProperLine f) : ProperLine (cj f) :=
  ⟨continuous_star.comp h.cont, star_injective.comp h.inj, h.lo, h.hi⟩

theorem dev_cj : dev (cj f) s₀ (-H) = cj (dev f s₀ H) := by
  funext t
  show dev (cj f) s₀ (-H) t = star (dev f s₀ H t)
  have hi : (cj f s₀).im = -(f s₀).im := rfl
  rcases le_or_gt t 0 with h | h
  · rw [dev_left h, dev_left h]; apply Complex.ext <;> simp
  rcases le_or_gt t 1 with h1 | h1
  · rw [dev_mid h.le h1, dev_mid h.le h1, star_I, hi]; congr 2; ring
  · unfold dev
    rw [if_neg (not_le.2 h), if_neg (not_le.2 h1), if_neg (not_le.2 h), if_neg (not_le.2 h1)]; rfl

theorem Dev.conj (D : Dev f e s₀ H) : Dev (cj f) (-e) s₀ (-H) := by
  refine ⟨proper_cj D.proper, fun t ht => ?_, D.pos, D.s0, D.re0, ?_, fun s hs h h' => D.off s hs h ?_⟩
  · show star (f t) = _
    rw [D.left t ht]; apply Complex.ext <;> simp
  · intro h; exact D.ne (neg_injective h)
  · have a : (cj f s).im = -(f s).im := rfl
    have b : (cj f s₀).im = -(f s₀).im := rfl
    rw [a, b, mem_uIcc] at h'
    rw [mem_uIcc]
    rcases h' with h' | h'
    · right; constructor <;> linarith [h'.1, h'.2]
    · left; constructor <;> linarith [h'.1, h'.2]

/-! ### The two lines -/

/-- Two ordered lines with new beginnings at height `H`. They reach the right edge `re = M` at time 1. -/
structure Duo (f g : ℝ → ℂ) (e e' s₀ s₀' H M Y Y' : ℝ) : Prop where
  D : Dev f e s₀ H
  D' : Dev g e' s₀' H
  low : e ≤ (f s₀).im
  lt : (f s₀).im < H
  lt' : H < (g s₀').im
  high : (g s₀').im ≤ e'
  old : Below f g
  new : Below (dev f s₀ H) (dev g s₀' H)
  wide : 0 < M
  s1 : s₀ ≤ 1
  s1' : s₀' ≤ 1
  re : ∀ t < 1, (f t).re < M
  re' : ∀ t < 1, (g t).re < M
  right : ∀ t, 1 ≤ t → f t = ((M + (t - 1) : ℝ) : ℂ) + (Y : ℂ) * Complex.I
  right' : ∀ t, 1 ≤ t → g t = ((M + (t - 1) : ℝ) : ℂ) + (Y' : ℂ) * Complex.I
  ends : Y < Y'

namespace Duo

theorem conj (X : Duo f g e e' s₀ s₀' H M Y Y') : Duo (cj g) (cj f) (-e') (-e) s₀' s₀ (-H) M (-Y') (-Y) := by
  refine ⟨X.D'.conj, X.D.conj, neg_le_neg X.high, neg_lt_neg X.lt', neg_lt_neg X.lt, neg_le_neg X.low, below_cj X.old, ?_, X.wide,
    X.s1', X.s1, X.re', X.re, fun t ht => ?_, fun t ht => ?_, neg_lt_neg X.ends⟩
  · rw [dev_cj, dev_cj]; exact below_cj X.new
  · show star (g t) = _
    rw [X.right' t ht]; apply Complex.ext <;> simp
  · show star (f t) = _
    rw [X.right t ht]; apply Complex.ext <;> simp

/-- The open strip off the new lines. -/
def room (f g : ℝ → ℂ) (s₀ s₀' H M : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo 0 M ∧ z ∉ range (dev f s₀ H) ∧ z ∉ range (dev g s₀' H)}

variable (X : Duo f g e e' s₀ s₀' H M Y Y')
include X

theorem comp_up {U : Set ℂ} (hR : U ⊆ room f g s₀ s₀' H M) (hG : U ⊆ Gap f g)
    (hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ room f g s₀ s₀' H M → (V ∩ U).Nonempty → V ⊆ U) : U ⊆ upSet (dev f s₀ H) := by
  intro z hz
  by_contra hup
  have hF := X.D.dev_proper
  have hdn : z ∈ downSet (dev f s₀ H) := by
    by_contra h; exact (hR hz).2.1 (mem_range_of_notMem hF hup h)
  have hb : Below f (dev f s₀ H) := below_of_up X.D.proper hF (X.D.above X.low X.lt)
  obtain ⟨r, hr, ⟨s, hs, he⟩, hrun⟩ := X.D.run_right hb ⟨(hG hz).1, hdn⟩ (hR hz).1.1
  have hre : 0 < (f s).re := by rw [he]; simp; linarith [(hR hz).1.1]
  have hM : (f s).re < M := X.re s (hs.trans_le X.s1)
  have hoff := X.D.early_off hs hre
  have hdown : ∀ r' ∈ Icc 0 r, z + (r' : ℂ) ∈ downSet (dev f s₀ H) := by
    intro r' hr'
    rcases hr'.2.lt_or_eq with h | h
    · exact (hrun r' ⟨hr'.1, h⟩).2
    · rw [h, ← he]
      have h1 : f s ∈ closure (downSet (dev f s₀ H)) := closure_mono hb.1 (X.D.proper.subset_closure_sides ⟨s, rfl⟩).2
      by_contra h2
      exact hoff (mem_range_of_notMem hF ((mem_closure_downSet hF).1 h1) h2)
  have hV := hmax ((fun r' : ℝ => z + (r' : ℂ)) '' Icc 0 r) (isPreconnected_Icc.image _ (by fun_prop)) (by
    rintro _ ⟨r', hr', rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have h3 : (z + (r' : ℂ)).re = z.re + r' := by simp
      have h4 : (f s).re = z.re + r := by rw [he]; simp
      exact ⟨by linarith [(hR hz).1.1, hr'.1], by linarith [hr'.2]⟩
    · rintro ⟨u, hu⟩; exact (range_notMem_sides hF u).2 (hu ▸ hdown r' hr')
    · rintro ⟨u, hu⟩; exact X.new.up X.D'.dev_proper u (hu ▸ hdown r' hr')) ⟨z, ⟨0, ⟨le_rfl, hr.le⟩, by simp⟩, hz⟩
  have h5 := hV ⟨r, ⟨hr.le, le_rfl⟩, rfl⟩
  have h6 : z + (r : ℂ) ∈ upSet f := (hG h5).1
  rw [← he] at h6
  exact (range_notMem_sides X.D.proper s).1 h6

/-- **A component of the strip off the new lines which lies between the old lines lies between the new ones.** -/
theorem comp_gap {U : Set ℂ} (hR : U ⊆ room f g s₀ s₀' H M) (hG : U ⊆ Gap f g)
    (hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ room f g s₀ s₀' H M → (V ∩ U).Nonempty → V ⊆ U) :
    U ⊆ Gap (dev f s₀ H) (dev g s₀' H) := by
  have room_cj : ∀ z : ℂ, star z ∈ room (cj g) (cj f) s₀' s₀ (-H) M ↔ z ∈ room f g s₀ s₀' H M := by
    intro z
    have key : ∀ (k : ℝ → ℂ) (s : ℝ), star z ∈ range (dev (cj k) s (-H)) ↔ z ∈ range (dev k s H) := by
      intro k s
      rw [dev_cj]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, star_injective ht⟩, fun ⟨t, ht⟩ => ⟨t, congrArg star ht⟩⟩
    show (z.re ∈ Ioo 0 M ∧ _ ∧ _) ↔ _
    rw [key, key]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  refine fun z hz => ⟨X.comp_up hR hG hmax hz, ?_⟩
  have h := X.conj.comp_up (U := star '' U) (by
      rintro _ ⟨w, hw, rfl⟩; exact (room_cj w).2 (hR hw)) (by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨(mem_up_cj g w).2 (hG hw).2, (mem_down_cj f w).2 (hG hw).1⟩) (by
      intro V hV hVR hVU
      have h1 := hmax (star '' V) (hV.image _ continuous_star.continuousOn) (by
        rintro _ ⟨w, hw, rfl⟩
        exact (room_cj _).1 (by rw [star_star]; exact hVR hw)) (by
        obtain ⟨_, hw1, w, hw2, rfl⟩ := hVU
        exact ⟨w, ⟨star w, hw1, star_star w⟩, hw2⟩)
      exact fun w hw => ⟨star w, h1 ⟨w, hw, rfl⟩, star_star w⟩) ⟨z, hz, rfl⟩
  rw [dev_cj] at h
  exact (mem_up_cj _ z).1 h

/-- **At most two contacts are in the closure of a connected set between the new lines.** -/
theorem contacts {U : Set ℂ} (hU : IsPreconnected U) (hG : U ⊆ Gap (dev f s₀ H) (dev g s₀' H)) :
    ∃ p₁ p₂ : ℂ, ∀ p ∈ closure U, p ∈ range (dev f s₀ H) → p ∈ range (dev g s₀' H) → p = p₁ ∨ p = p₂ := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, 0, fun p hp => by simp at hp⟩
  have hF := X.D.dev_proper
  have hK := X.D'.dev_proper
  set F := dev f s₀ H
  set K := dev g s₀' H
  obtain ⟨a, b, c, d, C, hz', -⟩ := exists_cell hF hK X.new (hG hz)
  have hJ := C.jordan hF hK
  have h1 : U ⊆ pk ⁻¹' jordanIn (loop F K a b c d) := by
    rw [← C.comp_eq hF hK X.new hz']; exact hU.subset_connectedComponentIn hz hG
  have h2 : closure U ⊆ pk ⁻¹' (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
    have h3 : IsClosed (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (h1.trans fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  have fin : ∀ σ p, lineArc F σ = pk p → p = unpk (lineArc F σ) := fun σ p h => by rw [h, unpk_pk]
  refine ⟨unpk (lineArc F a), unpk (lineArc F b), fun p hp hpF hpK => ?_⟩
  obtain ⟨u, hu⟩ := hpF
  obtain ⟨v, hv⟩ := hpK
  obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt u
  obtain ⟨τ, hτ, hτ'⟩ := N29_5Fin.exists_lt v
  have eσ : lineArc F σ = pk p := by rw [lineArc_mid hσ, hσ', hu]
  have eτ : lineArc K τ = pk p := by rw [lineArc_mid hτ, hτ', hv]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.le⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hloop : pk p ∈ loop F K a b c d := by
    rcases h2 hp with h | h
    · have := pk_image_iff.1 (C.inside_gap hF hK X.new h)
      exact absurd (hu ▸ this.1) (range_notMem_sides hF u).1
    · exact h
  have hab : σ ∈ Icc a b := by
    rcases hloop with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rwa [← lineArc_injOn hF (C.sIcc ht) hσI (he.trans eσ.symm)]
    · have h4 := lineArc_injOn hK (C.tIcc ht) hτI (he.trans eτ.symm)
      rw [h4] at ht
      constructor
      · by_contra h
        have := contact_lt hF hK X.new hσI hτI C.s0I C.t0I (eσ.trans eτ.symm) C.opening (not_le.1 h)
        exact absurd ht.1 (not_le.2 this)
      · by_contra h
        have := contact_lt hF hK X.new C.s1I C.t1I hσI hτI C.closing (eσ.trans eτ.symm) (not_le.1 h)
        exact absurd ht.2 (not_le.2 this)
  rcases hab.1.eq_or_lt with h | h
  · left; rw [h]; exact fin σ p eσ
  rcases hab.2.eq_or_lt with h' | h'
  · right; rw [← h']; exact fin σ p eσ
  · exact absurd (eσ.trans eτ.symm) (C.free σ ⟨h, h'⟩ τ hτI)

end Duo

end IGBlueprint.Lib.N79_1RulHld
