import IGBlueprint.Lib.N79_1RulNulJor
import IGBlueprint.Lib.N79_1RulNulLin

/-!
# `NullStep` (step 1b of 79.1): the components are Jordan domains

`Comp f g M U`: `U` is a component of the part of the gap in the open strip. `Comp.contacts`: at most two contacts of the lines are near `U`.
`Comp.jordan`: `U` is the inside of a Jordan curve. The component of the whole gap is one (`exists_cell`), and it is cut along the free parts of
the two edges of the strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin N79_1RulWal

structure Comp (f g : ℝ → ℂ) (M : ℝ) (U : Set ℂ) : Prop extends Cell f g M U where
  op : IsOpen U
  ne : U.Nonempty
  full : ∀ w ∈ closure U, w ∈ Gap f g → w.re ∈ Ioo 0 M → w ∈ U

variable {f g : ℝ → ℂ} {e e' M Y Y' : ℝ} {U : Set ℂ}

/-- What is kept in the two cuts. -/
structure Inv (f g : ℝ → ℂ) (U : Set ℂ) (Γ E : Set ℂ) : Prop where
  J : IsJordanCurve Γ
  sub : pk '' U ⊆ jordanIn Γ
  gap : jordanIn Γ ⊆ pk '' Gap f g
  wall : ∀ p, pk p ∈ Γ → p ∈ Gap f g → p ∈ E

namespace Comp
variable (X : Two f g e e' M Y Y') (C : Comp f g M U)

include C in
theorem re_cl {w : ℂ} (hw : w ∈ closure U) : w.re ∈ Icc 0 M :=
  closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 M}) (fun z hz => Ioo_subset_Icc_self (C.strip z hz)) (isClosed_Icc.preimage Complex.continuous_re) hw

include X C

theorem bdd : IsBounded U := by
  obtain ⟨c, hc⟩ := X.F.proper.exists_im_bound 0 M
  obtain ⟨c', hc'⟩ := X.G.proper.exists_im_bound 0 M
  refine isBounded_iff_forall_norm_le.2 ⟨M + (|c| + |c'|), fun z hz => ?_⟩
  have hre := C.strip z hz
  have h1 : z.im ≤ |c'| := by
    by_contra h
    refine Set.disjoint_left.1 X.G.proper.sides.2.2.1 (ray_up X.G.proper fun t ht => ?_) (C.gap hz).2
    have := hc' t (by rw [ht]; exact Ioo_subset_Icc_self hre)
    linarith [(abs_lt.1 this).2, le_abs_self c', not_le.1 h]
  have h2 : -|c| ≤ z.im := by
    by_contra h
    refine Set.disjoint_left.1 X.F.proper.sides.2.2.1 (C.gap hz).1 (ray_down X.F.proper fun t ht => ?_)
    have := hc t (by rw [ht]; exact Ioo_subset_Icc_self hre)
    linarith [(abs_lt.1 this).1, le_abs_self c, not_le.1 h]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h3 : |z.re| ≤ M := abs_le.2 ⟨by linarith [hre.1, hre.2], hre.2.le⟩
  have h4 : |z.im| ≤ |c| + |c'| := abs_le.2 ⟨by linarith [abs_nonneg c'], by linarith [abs_nonneg c]⟩
  linarith

/-- A point near `U` is on a line or in the gap. -/
theorem near {w : ℂ} (hw : w ∈ closure U) : w ∈ range f ∨ w ∈ range g ∨ w ∈ Gap f g := by
  have h1 := (mem_closure_upSet X.F.proper).1 (closure_mono (C.gap.trans inter_subset_left) hw)
  have h2 := (mem_closure_downSet X.G.proper).1 (closure_mono (C.gap.trans inter_subset_right) hw)
  by_cases h3 : w ∈ upSet f
  · by_cases h4 : w ∈ downSet g
    · exact Or.inr (Or.inr ⟨h3, h4⟩)
    · exact Or.inr (Or.inl (mem_range_of_notMem X.G.proper h2 h4))
  · exact Or.inl (mem_range_of_notMem X.F.proper h3 h1)

/-- **At most two contacts of the lines are near `U`.** -/
theorem contacts : ∃ p₁ p₂ : ℂ, ∀ p ∈ closure U, p ∈ range f → p ∈ range g → p = p₁ ∨ p = p₂ := by
  have hF := X.F.proper
  have hK := X.G.proper
  obtain ⟨z, hz⟩ := C.ne
  obtain ⟨a, b, c, d, L, hz', -⟩ := exists_cell hF hK X.b (C.gap hz)
  have hJ := L.jordan hF hK
  have h1 : U ⊆ pk ⁻¹' jordanIn (loop f g a b c d) := by
    rw [← L.comp_eq hF hK X.b hz']; exact C.conn.subset_connectedComponentIn hz C.gap
  have h2 : closure U ⊆ pk ⁻¹' (jordanIn (loop f g a b c d) ∪ loop f g a b c d) := by
    have h3 : IsClosed (jordanIn (loop f g a b c d) ∪ loop f g a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (h1.trans fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  have fin : ∀ σ p, lineArc f σ = pk p → p = unpk (lineArc f σ) := fun σ p h => by rw [h, unpk_pk]
  refine ⟨unpk (lineArc f a), unpk (lineArc f b), fun p hp hpF hpK => ?_⟩
  obtain ⟨u, hu⟩ := hpF
  obtain ⟨v, hv⟩ := hpK
  obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt u
  obtain ⟨τ, hτ, hτ'⟩ := N29_5Fin.exists_lt v
  have eσ : lineArc f σ = pk p := by rw [lineArc_mid hσ, hσ', hu]
  have eτ : lineArc g τ = pk p := by rw [lineArc_mid hτ, hτ', hv]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.le⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hloop : pk p ∈ loop f g a b c d := by
    rcases h2 hp with h | h
    · have := pk_image_iff.1 (L.inside_gap hF hK X.b h)
      exact absurd (hu ▸ this.1) (range_notMem_sides hF u).1
    · exact h
  have hab : σ ∈ Icc a b := by
    rcases hloop with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rwa [← lineArc_injOn hF (L.sIcc ht) hσI (he.trans eσ.symm)]
    · have h4 := lineArc_injOn hK (L.tIcc ht) hτI (he.trans eτ.symm)
      rw [h4] at ht
      constructor
      · by_contra h
        have := contact_lt hF hK X.b hσI hτI L.s0I L.t0I (eσ.trans eτ.symm) L.opening (not_le.1 h)
        exact absurd ht.1 (not_le.2 this)
      · by_contra h
        have := contact_lt hF hK X.b L.s1I L.t1I hσI hτI L.closing (eσ.trans eτ.symm) (not_le.1 h)
        exact absurd ht.2 (not_le.2 this)
  rcases hab.1.eq_or_lt with h | h
  · left; rw [h]; exact fin σ p eσ
  rcases hab.2.eq_or_lt with h' | h'
  · right; rw [← h']; exact fin σ p eσ
  · exact absurd (eσ.trans eτ.symm) (L.free σ ⟨h, h'⟩ τ hτI)

/-- The start: the component of the whole gap. -/
theorem inv_start : ∃ Γ, Inv f g U Γ ∅ := by
  obtain ⟨z, hz⟩ := C.ne
  obtain ⟨a, b, c, d, L, hz', -⟩ := exists_cell X.F.proper X.G.proper X.b (C.gap hz)
  refine ⟨_, L.jordan X.F.proper X.G.proper, ?_, L.inside_gap X.F.proper X.G.proper X.b, fun p hp hp' => ?_⟩
  · have h1 : U ⊆ pk ⁻¹' jordanIn (loop f g a b c d) := by
      rw [← L.comp_eq X.F.proper X.G.proper X.b hz']; exact C.conn.subset_connectedComponentIn hz C.gap
    exact image_subset_iff.2 h1
  · exact absurd hp (L.gap_off_loop X.F.proper X.G.proper hp')

/-- **One cut.** -/
theorem inv_step {Γ E : Set ℂ} (V : Inv f g U Γ E) {x : ℝ} (hx : x = 0 ∨ x = M) (hE : ∀ p ∈ E, p.re ≠ x) :
    ∃ Γ', Inv f g U Γ' (E ∪ {p | p.re = x}) ∧ jordanIn Γ' ⊆ jordanIn Γ ∧ ∀ p ∈ closure U, p.re = x → pk p ∉ jordanIn Γ' := by
  by_cases hne : ∃ p ∈ closure U, p.re = x ∧ pk p ∈ jordanIn Γ
  swap
  · push Not at hne
    exact ⟨Γ, ⟨V.J, V.sub, V.gap, fun p h1 h2 => Or.inl (V.wall p h1 h2)⟩, Subset.rfl, hne⟩
  obtain ⟨p, hp, hpx, hpJ⟩ := hne
  have hpG : p ∈ Gap f g := pk_image_iff.1 (V.gap hpJ)
  rw [eq_vp hpx] at hp hpG hpJ
  obtain ⟨c, c', hcc, n1, n2, hin, hall⟩ := X.ends C.toCell hx ⟨_, hp, hpG⟩
  have hcc' : 0 < c' - c := sub_pos.2 hcc
  set q : ℝ → ℝ := fun t => c + t * (c' - c) with hq
  have hqc : Continuous q := by fun_prop
  set w : ℝ → ℂ := fun t => pk (vp x (q t)) with hw
  have harc : IsArcFrom w (pk (vp x c)) (pk (vp x c')) := by
    refine ⟨(continuous_pk.comp ((vp_cont x).comp hqc)).continuousOn, fun s _ t _ he => ?_, by simp [hw, hq], by simp [hw, hq]⟩
    have h1 := vp_inj (pk_injective he)
    have h2 : (s - t) * (c' - c) = 0 := by simp only [hq] at h1; linarith
    rcases mul_eq_zero.1 h2 with h | h <;> linarith
  have hqI : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∈ Ioo c c' := fun t ht =>
    ⟨by have := mul_pos ht.1 hcc'; simp only [hq]; linarith, by have := mul_pos (sub_pos.2 ht.2) hcc'; simp only [hq]; nlinarith⟩
  have hqS : ∀ y ∈ Ioo c c', ∃ t ∈ Ioo (0 : ℝ) 1, q t = y := fun y hy =>
    ⟨(y - c) / (c' - c), ⟨div_pos (sub_pos.2 hy.1) hcc', (div_lt_one hcc').2 (by linarith [hy.2])⟩, by simp only [hq]; field_simp; ring⟩
  have hint : arcInt w ⊆ jordanIn Γ := by
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn V.J harc.isPreconnected_arcInt (Set.disjoint_left.2 ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩ h
      exact hE _ (V.wall _ h (hin _ (hqI t ht))) (by simp)
    · obtain ⟨t, ht, he⟩ := hqS _ (hall _ hp hpG)
      exact ⟨_, ⟨t, ht, rfl⟩, by simp only [hw, he]; exact hpJ⟩
  have hcl : ∀ y ∈ Icc c c', vp x y ∉ Gap f g → pk (vp x y) ∈ Γ := fun y hy hn => by
    have h1 : pk (vp x y) ∈ closure (jordanIn Γ) := by
      refine closure_mono hint ?_
      have h2 : y ∈ closure (Ioo c c') := by rw [closure_Ioo hcc.ne]; exact hy
      refine closure_mono ?_ (image_closure_subset_closure_image (continuous_pk.comp (vp_cont x)) ⟨y, h2, rfl⟩)
      rintro _ ⟨y', hy', rfl⟩
      obtain ⟨t, ht, he⟩ := hqS y' hy'
      exact ⟨t, ht, by simp only [hw, he]; rfl⟩
    rw [InteractingSLE.WangWu.closure_jordanIn V.J] at h1
    exact h1.resolve_left fun h => hn (pk_image_iff.1 (V.gap h))
  have hx' : ∀ z ∈ U, z.re ≠ x := fun z hz h => by
    have := C.strip z hz
    rcases hx with rfl | rfl
    · exact this.1.ne' h
    · exact this.2.ne h
  obtain ⟨Γ', J', b1, b2, b3, b4⟩ := cut V.J (hcl c ⟨le_rfl, hcc.le⟩ n1) (hcl c' ⟨hcc.le, le_rfl⟩ n2) harc hint
    (C.conn.image _ continuous_pk.continuousOn) (C.ne.image _) V.sub (by
      rintro _ ⟨z, hz, rfl⟩ ⟨t, -, he⟩
      exact hx' z hz (by rw [← pk_injective he]; simp))
  refine ⟨Γ', ⟨J', b1, b2.trans V.gap, fun p h1 h2 => ?_⟩, b2, fun p h1 h2 h3 => ?_⟩
  · rcases b4 h1 with h | ⟨t, -, he⟩
    · exact Or.inl (V.wall p h h2)
    · exact Or.inr (by rw [← pk_injective he]; simp)
  · have h4 : p ∈ Gap f g := pk_image_iff.1 (V.gap (b2 h3))
    rw [eq_vp h2] at h1 h3 h4
    obtain ⟨t, ht, he⟩ := hqS _ (hall _ h1 h4)
    exact b3 _ h3 ⟨t, Ioo_subset_Icc_self ht, by simp only [hw, he]⟩

/-- **The components are Jordan domains.** -/
theorem jordan : ∃ Γ, IsJordanCurve Γ ∧ U = jordanIn Γ := by
  obtain ⟨Γ₀, V₀⟩ := C.inv_start X
  obtain ⟨Γ₁, V₁, -, h1⟩ := C.inv_step X V₀ (Or.inl rfl) (fun p hp => hp.elim)
  obtain ⟨Γ₂, V₂, h2, h3⟩ := C.inv_step X V₁ (Or.inr rfl) (by
    rintro p (hp | hp)
    · exact hp.elim
    · have hp : p.re = 0 := hp
      rw [hp]; exact X.wide.ne)
  refine jordan_pull V₂.J C.op C.conn C.ne (C.bdd X) (Subset.antisymm V₂.sub ?_)
  have hD : jordanIn Γ₂ ⊆ Diam := V₂.gap.trans (by rintro _ ⟨z, -, rfl⟩; exact pk_mem z)
  have hP : IsPreconnected (unpk '' jordanIn Γ₂) := (InteractingSLE.WangWu.isPreconnected_jordanIn V₂.J).image _ (continuousOn_unpk.mono hD)
  obtain ⟨z, hz⟩ := C.ne
  have key : unpk '' jordanIn Γ₂ ⊆ U := by
    refine hP.subset_of_closure_inter_subset C.op ⟨z, ⟨pk z, V₂.sub ⟨z, hz, rfl⟩, unpk_pk z⟩, hz⟩ ?_
    rintro _ ⟨hw, ⟨v, hv, rfl⟩⟩
    have e1 : pk (unpk v) = v := pk_unpk (hD hv)
    have hre := C.re_cl hw
    refine C.full _ hw (pk_image_iff.1 (V₂.gap (e1.symm ▸ hv))) ⟨lt_of_le_of_ne hre.1 fun h => ?_, lt_of_le_of_ne hre.2 fun h => ?_⟩
    · exact h1 _ hw h.symm (h2 (e1.symm ▸ hv))
    · exact h3 _ hw h (e1.symm ▸ hv)
  exact fun v hv => ⟨unpk v, key ⟨v, hv, rfl⟩, pk_unpk (hD hv)⟩

end Comp

end IGBlueprint.Lib.N79_1RulNul
